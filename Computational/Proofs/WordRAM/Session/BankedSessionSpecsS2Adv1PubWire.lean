/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import SessAdv1Spec and sess* caps/predicates appear in exported theorem types
import Computational.Proofs.WordRAM.Session.DynIdsTransducers
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight -- proof-setup: allow-public-import dynSessionRAMRedsTight appears in exported theorem types
public import Computational.Proofs.WordRAM.Session.LinkInst -- proof-setup: allow-public-import pos_of_ramWordWindow appears in exported theorem types
public import Computational.Proofs.WordRAM.Session.SpkCompile -- proof-setup: allow-public-import SessBaseRedParams and SessCoinBaseRedParams appear in exported theorem types
public import Computational.Specifications.LibsignalCli.CliBudgets -- proof-setup: allow-public-import wireAnsBudget appears in exported theorem types
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryPad
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CanonLoops
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse
import Computational.Proofs.WordRAM.Compile.InlineWordOps
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.UnifSampRand
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.BankedRegimeS2Adv1Core
import Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Base
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Canon
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1PhaseCore
import Computational.Proofs.WordRAM.Session.AutoSessBankedS2Core
import Computational.Proofs.WordRAM.Session.AutoSessBankedS2TwoStage
import Computational.Proofs.WordRAM.Session.DynFsCompiledRedsStatic
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.DynIdsFsSim
import Computational.Proofs.WordRAM.Session.ElimDynTransfer
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.FsAssembly
import Computational.Proofs.WordRAM.Session.FsCodeDefs
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.FsPhaseCodec
import Computational.Proofs.WordRAM.Session.FsReSamp
import Computational.Proofs.WordRAM.Session.FsSim1Inst
import Computational.Proofs.WordRAM.Session.FsSim2Base
import Computational.Proofs.WordRAM.Session.FsSimBase
import Computational.Proofs.WordRAM.Session.FsSimLWireBase
import Computational.Proofs.WordRAM.Session.FsSimLWireInst
import Computational.Proofs.WordRAM.Session.FsSimPubInst
import Computational.Proofs.WordRAM.Session.FsSimPubXStep
import Computational.Proofs.WordRAM.Session.FsSimSlotBase
import Computational.Proofs.WordRAM.Session.FsSliceInst
import Computational.Proofs.WordRAM.Session.FsWireSurj
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.NatFieldsFit
import Computational.Proofs.WordRAM.Session.PrependConstIds
import Computational.Proofs.WordRAM.Session.SessTargetQueryCharFs
import Computational.Proofs.WordRAM.Session.SessionTouchedClose
import Computational.Proofs.WordRAM.Session.SessionTouchedLWire
import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFs
import Computational.Proofs.WordRAM.Session.SessionTouchedSlices
import Computational.Proofs.WordRAM.Session.SpkEpoch0Side
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkSessCodec
import Computational.Proofs.WordRAM.Session.SpkSessQuery
import Computational.Proofs.WordRAM.Session.WireSurjIso
import Computational.Proofs.WordRAM.Session.WireTransport
import Computational.Proofs.IntermediateSpecs.ReductionDsl.AtomicOps
import Computational.Proofs.IntermediateSpecs.ReductionDsl.TargetCodecs
import ProofLib.Solvers

/-!
# Unconditional `#22` (`TCH-2` Slice `s2`) Banked Phase Specs for Dynamic `pubRed` & `lWireRed` (`BankedSessionSpecsS2Adv1PubWire`)

**Not trusted.** Proves `BankedSessionSpecs.SessAdv1Spec` unconditionally (zero `Fits w (qep + 1)`
side conditions) for `(dynFsCompiledReds …).pubRed` and `(dynFsCompiledReds …).lWireRed` — and their
`dynSessionRAMRedsTight` projections — matching `SessionRedsPhaseSpecs.pubRed` and
`SessionRedsPhaseSpecs.lWireRed` verbatim, plus closed `0`-hypothesis Regime A (`w = 64`) and
Regime B (`w = 192`) witnesses.

LEAVES: `#22` (`TCH-2` Slice `s2` `pubRed`, `lWireRed`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Dh x25519EncPt x25519EncT)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart lIds lPubOf)
open CryptoGames.SM.Construction (Header)
open CryptoVerification.E2E (Bytes fsRatchetCostBudgetN idsOf ratchetCostBudgetN
  ratchetFsAdapterBudgetN spkHopBudgetN spkLeakRedUBudgetN)
open CryptoVerification.E2E.Abstract (instBitCodecX25519PtAbstract instInhabitedX25519PtAbstract
  wireAnsBudget)
open CryptoVerification.E2E.RAM (FsG FsPubG PtPrfG SessPrimArgs SlotG WireG fsQ gameOf
  sessionRAMTimeMax)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (LCt)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.SignalSession (realPEParams)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer OracleRangeCodec RAMMacros
  RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt ansBudgetSum packBits ramProgramBits stepFuel)
open MainSecurity.RAMBound (nativeWire ramQueryIOK ramTime ramTime0 ramTimeK)
open ReductionDsl (AtomicPureOp B BV256 Comp CostedReduction Env Expr IdKey Iface Ops PK PlainT
  PtT Sig Ty U32 U64 U8 Var atomicFsOps atomicPureOps atomicSig extractPtPrfBaseIface foldML
  fsaeadPubCodec fsaeadPubTargetIface get_liftRen iterM lctT lctV liftRen lpubOfV lpubT lpubV
  salt32OfV salt32V slotAdOfV slotAdT slotAdV slotOtccaCodec wireOtccaTargetIface wireSaltCtOfV
  wireSaltCtT wireSaltCtV wireSignalHdrOfV wireSignalHdrT wireSignalHdrV)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length lawfulBitCodec_bitVec)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst fsLWireRedAtomic
  fsPubRedAtomic lWireMacroBundle pubMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (compilePureComp compilePureExpr
  compilePureRed)
open Computational.Proofs.ReductionDsl.FsAtomicOps (clampedProtoSignalCodec eqSaltExpr
  eqWireSignalHdrExpr fitPlainExpr lHeaderExpr lIdsExpr lPubOfExpr lPubOfExpr_eval
  opPtEncPk opPure optBytesEqExpr pkLitExpr saltOfSlotAdExpr)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQTbl RestQ SampQTbl
  TEmbed guardQ inlRed liftC liftE liftRed qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (fsCov padRestL)
open Computational.Proofs.ReductionDsl.OpQuerySess (fsTbl noStbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_option_none_len
  encode_option_some_len encode_prod_len encode_sum_inl_len encode_sum_inr_len encode_unit_len
  shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Compile.CanonLoops (concreteLoopCanonOK)
open Computational.Proofs.WordRAM.Compile.CanonQueries (GenCanonC)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR ExtRC compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compEMF compEMF_extOKOn_opB compMFOpB
  compSz)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode compileExpr exprExtra exprLen
  exprReq loopX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCode SampCodeOK asmExtCodeC
   asmExtRC concreteCompMapCfmCode concreteCompMapCfmCode_R)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW gsupp numRegs
  opFitsK wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InOK LayoutOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC queries_reSampC reSampC
  reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Simulation (stepFuel_nil_of)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_wireG_domain)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainStages (PhaseQSpec StagePhaseQBound)
open Computational.Proofs.WordRAM.Link.BankedChainStep (PassAInMode)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl fsaeadPubCod_adm wireOtccaCod_adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec sLayPt)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ (NoChalInLoops)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessAdv1Spec fsNatFit60 fsQueryFit
  pubNatFit60 pubPairFit pubQueryFit sessAdv1Spec_hQOutSem_of_qGame_le sessAllPrimCap sessFsAnsCap
  sessFsQPred sessFsQPred_encode_le sessPhaseTimePub sessPhaseTimeSlot sessPubAnsCap
  sessPubAnsCap_pos sessPubQPred sessPubQPred_encode_le sessQueryMaxFs sessQueryMaxPub
  sessQueryMaxSlot sessQueryMaxWire sessSendMaxFs sessSendMaxPub sessSendMaxSlot sessSlotAnsCap
  sessSlotQPred sessSlotQPred_encode_le shortAnsNonemptyAt_sessAllPrimCap slotNatFit60 slotPairFit
  slotQueryFit)
open Computational.Proofs.WordRAM.Session.AutoSessBankedS2Core (compXBSum_of_compXB
  inlR_renameM_comm)
open Computational.Proofs.WordRAM.Session.BankedRegimeS2Adv1Core (compFitsW_dynFinishWrap
  compFitsW_dynHandleWrap compFitsW_dynInitWrap compQFit_dynFinishWrap compQFit_dynHandleWrap
  compQFit_dynInitWrap compQFit_mono compQFit_of_q_eq comp_renameM_renameM dynFinishWrap
  dynHandleWrap dynInitWrap dynWrap_cost_nodes_queries elimDynRed_fsLiftRest1_eqs exactX_bind_le
  exactX_bind_ret_add_any_le exactX_bind_ret_add_le exactX_bind_ret_le exactX_bind_ret_sfx_le
  exactX_bind_ret_val_le exactX_caseOpt_le exactX_dynFinishWrap_le exactX_dynHandleWrap_le
  exactX_dynInitWrap_le exactX_ite_le fsSlot_total_time_le_shared genCanonC_of_q_eq
  if_true_eq_local inOK_fsHB_of_slot_le liftE_of_qFree_eq mem_gsupp_dynHandleWrap
  mem_gsupp_dynInitWrap natFieldsFit_fs_of_natFit60 natFieldsFit_slot_of_natFit60
  noChalInLoops_inlR_iff noChalInLoops_of_eq of_mem_gsupp_bind_any of_mem_gsupp_bind_ret
  postStep_of_slotRespOK_shared qFree_renameM queriesIn_inlR_iff queriesIn_of_eq queries_congr_wQ
  queries_inlR_eq queries_renameM_eq sSup_image_le sessAllPrimCap_eq_local
  shortAnsNonemptyAt_sum_default wireEval_ite_cases)
open Computational.Proofs.WordRAM.Session.AutoSessBankedS2TwoStage (sessAdv1Spec_of_phases_closed)
open Computational.Proofs.WordRAM.Session.DynFsCompiledRedsStatic (dynFsCompiledReds_static)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Base (dynFsLWireRed_fsPreSmall
  dynFsPubRed_fsPreSmall fsLiftRest1_reSampR_small_and_ops fsPadSmallTag)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Canon (asmCompileComp_canonOn_at
  fsPubPadClamp fsPubPadRawA shortAnsAt_fsPad_game_pad shortAnsAt_fsPad_prim
  shortAnsAt_to_fsWirePadA stageQBufOKWhereLocal stageQBufOKWhere_of_fsPad wireOtccaQC_canonAt)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1PhaseCore (
  dynFsPubCCTight dynFsPubRed_clamp_and_canon dynFsPubRed_phases_closed dynFsSlot1_phases_closed
  fsPubActualXF fsPubActualXI fsPubActualXS fsPubTightDelta fsPubTightTD fsPubTightTS
  fsPubTight_bank_and_fits fsSlotActualXF fsSlotActualXI fsSlotActualXS fsSlotTightDelta
  fsSlotTight_bank_and_fits fsSlot_wPrimExtra_sum_le mul_1536_wtStageExtra_le_fsaeadPubQC_XQ
  mul_1536_wtStageExtra_le_wireOtccaQC_XQ)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT PureOpLift appendEnv defaultIdKey
  defaultIdOf dynExtOps dynInTy elimDynComp elimDynExpr elimDynRed instDynComp instDynExpr
  instDynRed liftC_elimDynComp_queries_eq noLIdsC prependIdsRed pureOpLiftFs ren2 ren3)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynFsPubRed)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynFsLWireRed dynFsLWireRedExt
  dynFsLWireRedExt_inst_fs dynFsLWireRedR_ops0 dynFsLWireRedR_safeAt_isLeft)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFsCompileCodeInst dynFsCompiledReds
  dynFsPubCC dynFsPubRedR_ops dynFsSlotCC)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynSessionRAMRedsTight)
open Computational.Proofs.WordRAM.Session.ElimDynTransfer (compFitsW_liftC_elimDynComp
  exactX_liftC_elimDynComp_le lIdsRhsExtra)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (compFitsW_inlR_iff
  compFitsW_renameM_iff compNodes_inlR compQFit_inlR_iff compQFit_renameM_iff cost_inlR
  exactX_inlR_eq exactX_renameM_eq gsupp_inlR_eq reSampC_elimDynComp reSampC_instDynComp
  reSampC_renameM unpadEC wireEval_renameM_eq)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (PureOpEmb
  compQFit_liftC_elimDynComp_iff cost_liftC_elimDynComp_le maxLIdsC maxLIdsC_eq_zero_of_noLIds
  maxLIdsE pureOpEmbFs wireEval_liftC_elimDynComp_eq)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (fsG_sigma_split)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsLiftRest1 fsPadIface fsPadSurj fsTblAdv)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsCompileCodeInst fsDst fsFB fsHB fsOtherTD
  fsOtherTS fsOtherXMax fsPrimAnsCap fsPubAnsCap fsPubXMax fsWireAnsCap fsaeadPubQC wireOtccaQC)
open Computational.Proofs.WordRAM.Session.FsExtCode (compileExpr_sumInl_okOn fsAdvSampCode
  fsAdvSampCode_R fsAdvSampCode_ok35 fsEMF fsEMF0 fsEMF0_extR fsOpB fsOpB0 lWireAd66)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (fsPubQL fsPubQLOfQ fsPubQL_adm
  fsPubQL_layEnc fsPubRTSer fsPubRTSer_bits_arm0 fsPubRTSer_bits_arm1 fsPubRTSer_bits_arm2
  fsPubRTSer_bits_arm3 slotQ_adm slotQ_layEnc slotRTSer slotRTSer_bits_inl slotRTSer_bits_inr)
open Computational.Proofs.WordRAM.Session.FsReSamp (fsSampFn fsaeadPubTargetIfaceR
  fsaeadPubWireSurjR wireOtccaSurjR wireOtccaTargetIfaceR)
open Computational.Proofs.WordRAM.Session.FsSim1Inst (compQFit_of_queriesIn fsG_range_lawful
  gsuppFiniteAll_of_padA nativeWire_decodeOut slotG_range_lawful valFitsW_fsPubQLOfQ)
open Computational.Proofs.WordRAM.Session.FsSimBase (fsPubG_sigma_split fsPubPadA fsWirePadA
  fsaeadPub_ans_layEnc padDomCodec padPairCodec redQueriesIn_liftRestRed_isLeft wireG_sigma_split
  wireOtcca_ans_layEnc)
open Computational.Proofs.WordRAM.Session.FsSimLWireBase (LWireOK bv256Eq_opX_le bytesEq32_opX_le
  bytesLit66_opX_le compCost_renameM_eq encode_ids_len encode_signalHeader_len encode_slotAd_pub_le
  fitPlain_opX_le fits_fsQ fits_of_le_pow32 fsCov_ptEnc_XQ_le fsEMF0_opX_le lWireQ lWireReach
  lWire_handle_cost lWire_init_cost lWire_finish_cost lWire_ioW_fits loopX_le_mul pbytesLit32_opX_le
  pkEq_opX_le pkOfPbytes_opX_le u32Eq_opX_le u32OfNat_opX_le u8Eq_opX_le u8Lit_opX_le
  valFitsW_bv256 valFitsW_bytes_fixed valFitsW_pk valFitsW_plain valFitsW_slotQenc valFitsW_u32
  valFitsW_u64 valFitsW_u8 valFitsW_wireSaltList wireQC_XQ_dec_le wireQC_XQ_enc_le)
open Computational.Proofs.WordRAM.Session.FsSimLWireInst (lWire_step_qFit_runtime)
open Computational.Proofs.WordRAM.Session.FsSimPubInst (pubRT_bits_ch pubRT_bits_cr pubRT_bits_cs
  pubRT_bits_tr pubRT_time_arm0 pubRT_time_arm1 pubRT_time_arm2 pubRT_time_arm3 pub_step_runtime)
open Computational.Proofs.WordRAM.Session.FsSimSlotBase (SlotRespOK slotRTSer_time_le)
open Computational.Proofs.WordRAM.Session.FsSliceInst (fits_fsPrimAnsCap fits_fsPubAnsCap
  fits_fsWireAnsCap)
open Computational.Proofs.WordRAM.Session.FsWireSurj (fsaeadPubWireBij slotAdOfV_slotAdV
  wireOtccaSurj)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.PrependConstIds (encode_idKey_length encode_pair_length)
open Computational.Proofs.WordRAM.Session.SessTargetQueryCharFs (encode_lPubOf_le_encode_lct)
open Computational.Proofs.WordRAM.Session.SessionTouchedClose (compileExpr_fsEMF97_okT)
open Computational.Proofs.WordRAM.Session.SessionTouchedSliceFs (dynLWireRed_genHT dynPubRed_genHT)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams)
open Computational.Proofs.WordRAM.Session.SpkExtCode (nativeRC)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (liftC_renameM_eq liftE_renameM_eq)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (compNodes_renameM)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireIso.ofSurj)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)

open CryptoGames.FSAEAD.Costed (fsaeadIface pubCodec pubHandle pubRedProg withPubE)
open CryptoGames.Ratchet.LibsignalInst.Costed (eqHdrE eqSaltE fitPlainE hdrOfE idsOfE lWireDecC
  lWireEncC lWireFinishC lWireRedProg orE queryWireDecC queryWireEncC saltOfE sampleWireBoolC
  wireSlotE)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (pubBaseTy swBaseTy swOpMacro)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (castHandle compWkTop1 mapPureCtx mapPureVar)
open Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables (lctTy saltWireOps
  slotAdTy wireIface wireOps wireRedIface)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (encode_bytes_length)
open Computational.Proofs.WordRAM.Session.DynIdBase (liftStaticC liftStaticE)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (fsLWireRedAtomicExt lWireMacroBundleExt
  swOpsOf)
open Computational.Proofs.WordRAM.Session.FsSimPubXStep (qFree_lPubOfExpr)
open Computational.Proofs.WordRAM.Session.FsWireSurj (fig8PubAdOfV_fig8PubAdV lctOfV_lctV)

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1PubWire

/-! ## §1. Shared Bridges & Generic `SessAdv1Spec` Closer -/

section SharedBridges

private theorem wireEval_bind {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ : List (Ty S)} {a b : Ty S}
    (c : Comp O I Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ) :
    wireEval (.bind c k) ρ = (wireEval c ρ >>= fun x => wireEval k (.cons x ρ)) := rfl

private theorem wireEval_ret {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ : List (Ty S)} {a : Ty S} (e : Expr O Γ a) (ρ : Env Γ) :
    wireEval (I := I) (.ret e) ρ = pure (e.eval ρ) := rfl

end SharedBridges

/-! ## §2. Dynamic `pubRed` (`D.fs.pubRed`) Closer -/

section PubRedCloser

private theorem lPubOfExpr_renameM_local {Pt : Type} {ℓ : ℕ} {C : Crypto} {encT : Pt → PublicKey}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (cV : Expr (atomicFsOps ℓ Pt C encT) Γ wireSaltCtT) :
    Expr.renameM ξ (lPubOfExpr ℓ Pt C encT cV) = lPubOfExpr ℓ Pt C encT (Expr.renameM ξ cV) := rfl

private theorem fsG_decSplit {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt] {ℓ : ℕ}
    (hLaw : LawfulBitCodec Pt) (t : (FsG Pt ℓ).Domain) (outBits : List Bool) (r₀ : (FsG Pt ℓ).Range t)
    (hout : outBits = (OracleRangeCodec.codec (G := FsG Pt ℓ) t).encode r₀) :
    BitCodec.encode (⟨t, (gameOf (FsG Pt ℓ)).decR t outBits⟩ : Σ q', (FsG Pt ℓ).Range q') =
      BitCodec.encode t ++ outBits := by
  rw [hout]
  have hd := @nativeWire_decodeOut _ (OracleRangeCodec.codec (G := FsG Pt ℓ) t)
    (fsG_range_lawful hLaw t) (OracleRangeCodec.dflt (G := FsG Pt ℓ) t) r₀
  change BitCodec.encode (⟨_, (@nativeWire _ (OracleRangeCodec.codec (G := FsG Pt ℓ) t)
    (OracleRangeCodec.dflt (G := FsG Pt ℓ) t)).decodeOut _⟩ : Σ q', (FsG Pt ℓ).Range q') = _
  rw [hd, fsG_sigma_split]

private theorem pubRed_arm3_len_le {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n_red q : ℕ}
    (a : Header Pt) (c : ℕ × LCt) (p : LibsignalMsgPublicPart)
    (gTag : ReductionDsl.FSAEADTag) (hg : gTag = .dl ∨ gTag = .ij)
    (hp : lPubOf protoSignalCodec c.2 = some p)
    (hLenC : (BitCodec.encode a).length + (BitCodec.encode c).length + 1 ≤ sessQueryMaxFs ℓ n_red)
    (x1 : ((fsaeadPubTargetIface ℓ Pt).cod gTag).denote)
    (hA1 : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod gTag)
        (adm_noTbl _ (fsaeadPubCod_adm (ℓ := ℓ) (Pt := Pt) gTag))) x1).length ≤ fsPubAnsCap ℓ q gTag) :
    let rV : (ReductionDsl.fsRrT (lpubT (ℓ := ℓ) (Pt := Pt) |>.prod PlainT)).opt.denote :=
      match gTag, x1 with
      | .dl, x1 | .ij, x1 => match x1 with
        | none => none
        | some (.inl _) => some (.inl ())
        | some (.inr y) => some (.inr (y.1, match y.2 with | none => none | some m => some (lpubV p, m)))
      | _, _ => none
    ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (.inr (.inr (.inr rV)))).length ≤
      sessQueryMaxFs ℓ n_red + 9 * ℓ + 2 ^ 13 := by
  intro rV
  have hlpub_all : lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV p) = p := by rcases p with ⟨pn, pqmsg, salt, addrs⟩; simp [lpubOfV, lpubV]
  have hpLen := encode_lPubOf_le_encode_lct hp; have hc_split := encode_prod_len c
  rcases hg with rfl | rfl <;>
  · rw [fsPubRTSer_bits_arm3]
    rcases x1 with _ | (_ | ⟨st, _ | m⟩)
    · exact (Nat.le_of_ble_eq_true rfl : _ ≤ 3).trans (by dsimp only [sessQueryMaxFs]; omega)
    · exact (Nat.le_of_ble_eq_true rfl : _ ≤ 3).trans (by dsimp only [sessQueryMaxFs]; omega)
    · rw [fsaeadPub_ans_layEnc (ℓ := ℓ) (Pt := Pt) .dl ((a, lpubV p), lctV c) (some (.inr (st, none)))] at hA1
      dsimp only [rV, fsaeadPubWireBij, ReductionDsl.fsRrDec, OracleRangeCodec.codec, fsPubAnsCap] at hA1 ⊢
      exact hA1.trans (by dsimp only [sessQueryMaxFs]; omega)
    · change (true :: true :: (BitCodec.encode st ++ (true :: (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV p)) ++ BitCodec.encode m)))).length ≤ _
      rw [hlpub_all]
      rw [fsaeadPub_ans_layEnc (ℓ := ℓ) (Pt := Pt) .dl ((a, lpubV p), lctV c) (some (.inr (st, some m)))] at hA1
      change (true :: true :: (BitCodec.encode st ++ (true :: BitCodec.encode m))).length ≤ 9 * ℓ + 2 ^ 12 at hA1
      simp only [List.length_cons, List.length_append] at hA1 ⊢; dsimp only [sessQueryMaxFs] at hLenC ⊢; omega

private theorem pubRed_tight_ser_and_post_dl {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n_red q : ℕ}
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (encT : Pt → PublicKey) (a : Header Pt) (c : ℕ × LCt) (s : Bool)
    (hQt : sessFsQPred ℓ n_red (.inl (.inr (a, c)))) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := fsaeadPubWireSurjR ℓ Pt w hw0
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
    let I_pad := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) I_R
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let A := fsPubPadA ℓ Pt C encT w hw0 n_red q
    let Q_dom : ∀ g : I_pad.Tag, (I_pad.dom g).denote → Prop := fun g x =>
      g.isLeft = true ∧ match g, x with
        | .inl (.inr (.inr g₀)), x₀ => sessPubQPred ℓ n_red (hI.toQ g₀ x₀) ∧
            (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ sessQueryMaxPub ℓ n_red
        | _, _ => True
    let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
    compQFit A Q_dom RL0.handle (.cons (t := RL0.σ) s (.cons ((fsaeadPubCodec ℓ Pt).qenc (.inl (.inr (a, c)))) .nil)) ∧
    ∀ v ∈ gsupp I_pad A (wireEval RL0.handle (.cons (t := RL0.σ) s (.cons ((fsaeadPubCodec ℓ Pt).qenc (.inl (.inr (a, c)))) .nil))),
      2 * (5 + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time v.1 + 5) ≤ fsPubTightTS ℓ n_red q ∧
      ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1).length ≤ sessFsAnsCap ℓ q n_red (.inl (.inr (a, c))) ∧
      BitCodec.encode (⟨.inl (.inr (a, c)), (gameOf (FsG Pt ℓ)).decR (.inl (.inr (a, c))) ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1)⟩ :
          Σ q', (FsG Pt ℓ).Range q') = BitCodec.encode (.inl (.inr (a, c)) : (FsG Pt ℓ).Domain) ++ (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1 := by
  let _ := hℓ; rcases hQt with ⟨hqf, hNat60⟩
  intro hw0 hI I_R I_pad _ _ A Q_dom RL0
  have h1_z : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)} (x : u.denote) (ρ : Env Γ), (Env.cons x ρ).get Var.zero = x := fun _ _ => rfl
  have h1_s : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {u v : Ty (atomicSig ℓ Pt)} (x : v.denote) (ρ : Env Γ) (vr : Var Γ u), (Env.cons x ρ).get (Var.succ vr) = ρ.get vr := fun _ _ _ => rfl
  have hwsc_lct : ∀ c' : ℕ × LCt, wireSaltCtOfV (ℓ := ℓ) (Pt := Pt) (lctV (ℓ := ℓ) (Pt := Pt) c').2 = c'.2 :=
    fun c' => congrArg Prod.snd (lctOfV_lctV c')
  dsimp only [fsQueryFit] at hqf; simp only [encode_sum_inl_len, encode_sum_inr_len, encode_prod_len (a, c)] at hqf
  dsimp only [RL0, I_pad, fsPadIface, Q_dom, I_R, fsaeadPubTargetIfaceR, fsaeadPubTargetIface, reSampI, hw0,
    fsLiftRest1, liftRestRed, liftRed, reSampR, inlRed, fsPubRedAtomic, compilePureRed,
    pubRedProg, pubHandle, pubMacroBundle,
    compilePureComp, compilePureExpr, castHandle,
    mapTy, pubBaseTy,
    fsaeadPubCodec, liftC, reSampC, Comp.inlR, ReductionDsl.Expr.wkTop1, lPubOfExpr_renameM_local,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7, withPubE,
    pubCodec, fsaeadIface,
    compWkTop1, mapPureVar,
    mapPureCtx, Comp.renameM, Expr.renameM, fsTblAdv, fsTbl]
  simp only [qFree_lPubOfExpr, qFree, Bool.and_self, ↓reduceIte]
  dsimp only [liftE, guardQ, qFree]; simp only [Bool.and_self, ↓reduceIte]
  dsimp only [Comp.inlR]; simp only [compQFit, wireEval, lPubOfExpr_eval, Expr.eval, h1_s, h1_z, hwsc_lct]
  rcases hp : lPubOf protoSignalCodec c.2 with _ | p
  · dsimp only [Option.map, compQFit, wireEval]
    refine ⟨trivial, fun v hv => ?_⟩; cases mem_gsupp_pure hv
    have hlen : ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (.inr (.inr (.inr none)))).length = 1 := by
      rw [fsPubRTSer_bits_arm3, Option.map_none, encode_option_none_len]
    have ht0 := pubRT_time_arm3 (ℓ := ℓ) (Pt := Pt) w none
    exact ⟨by dsimp only [fsPubTightTS] at hlen ht0 ⊢; omega, by dsimp only [sessFsAnsCap] at hlen ⊢; omega,
      fsG_decSplit hLaw _ _ _ (fsPubRTSer_bits_arm3 (ℓ := ℓ) (Pt := Pt) w [] none)⟩
  · dsimp only [Option.map, Comp.inlR, compQFit, wireEval, Expr.eval, Env.get]
    have hpLen := encode_lPubOf_le_encode_lct hp; have hc_split := encode_prod_len c
    have hlct : ReductionDsl.lctOfV (ℓ := ℓ) (Pt := Pt) (lctV (ℓ := ℓ) (Pt := Pt) c) = c :=
      lctOfV_lctV c
    have hPred : sessPubQPred (Pt := Pt) ℓ n_red (.inl (.inr ((a, p), c))) := by
      refine ⟨?_, hNat60, ?_, by omega⟩
      · dsimp only [pubQueryFit, sessQueryMaxPub, sessQueryMaxFs] at hqf ⊢
        simp only [encode_sum_inl_len, encode_sum_inr_len, encode_prod_len (((a, p), c)),
          encode_prod_len (a, p)] at hqf ⊢
        omega
      · rw [encode_prod_len (a, p)]; dsimp only [sessQueryMaxFs] at hqf ⊢; omega
    refine ⟨⟨⟨trivial, fun y hy => by
        cases mem_gsupp_pure hy; refine ⟨rfl, ?_⟩
        have htoQ : hI.toQ .dl (ReductionDsl.fig8PubAdV (a, p), lctV c) = .inl (.inr ((a, p), c)) := by
          change (.inl (.inr (ReductionDsl.fig8PubAdOfV (ReductionDsl.fig8PubAdV (a, p)), ReductionDsl.lctOfV (lctV c))) : (FsPubG Pt ℓ).Domain) = _
          rw [fig8PubAdOfV_fig8PubAdV, hlct]
        show sessPubQPred ℓ n_red (hI.toQ .dl (ReductionDsl.fig8PubAdV (a, p), lctV c)) ∧
          (BitCodec.encode (hI.toQ .dl (ReductionDsl.fig8PubAdV (a, p), lctV c))).length ≤ sessQueryMaxPub ℓ n_red
        rw [htoQ]; exact ⟨hPred, sessPubQPred_encode_le hPred⟩⟩, fun _ _ => trivial⟩, fun v hv => ?_⟩
    obtain ⟨x1, hx1, hv'⟩ := mem_gsupp_bind hv; obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx1; cases mem_gsupp_pure hy
    have hA1 := (gsupp_query_inr_subset A _ _ hx').1
    let rV : (ReductionDsl.fsRrT (Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)).opt.denote :=
      match x1 with
      | none => none
      | some (.inl _) => some (.inl ())
      | some (.inr y) => some (.inr (y.1, match y.2 with | none => none | some m => some (lpubV p, m)))
    have hv1_eq : v.1 = .inr (.inr (.inr rV)) := by
      have h := congrArg Prod.fst (mem_gsupp_pure hv'); dsimp only [Expr.eval, Env.get, Option.elim, Sum.elim] at h
      rcases x1 with _ | (_ | ⟨st, _ | m⟩) <;> (dsimp only [rV]; exact h)
    have hlen : ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (.inr (.inr (.inr rV)))).length ≤
        sessQueryMaxFs ℓ n_red + 9 * ℓ + 2 ^ 13 := by
      have h0 := pubRed_arm3_len_le (ℓ := ℓ) (w := w) (n_red := n_red) (q := q) a c p .dl (Or.inl rfl) hp (by omega) x1 hA1
      rcases x1 with _ | (_ | ⟨st, _ | m⟩) <;> exact h0
    have ht0 := pubRT_time_arm3 (ℓ := ℓ) (Pt := Pt) w rV; rw [hv1_eq]
    exact ⟨by dsimp only [sessQueryMaxFs, fsPubTightTS] at hlen ht0 ⊢; omega,
      hlen.trans (by dsimp only [sessQueryMaxFs, sessFsAnsCap]; omega),
      fsG_decSplit hLaw _ _ _ (fsPubRTSer_bits_arm3 (ℓ := ℓ) (Pt := Pt) w [] rV)⟩

private theorem pubRed_tight_ser_and_post_ij {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n_red q : ℕ}
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (encT : Pt → PublicKey) (a : Header Pt) (c : ℕ × LCt) (s : Bool)
    (hQt : sessFsQPred ℓ n_red (.inr (a, c))) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := fsaeadPubWireSurjR ℓ Pt w hw0
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
    let I_pad := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) I_R
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let A := fsPubPadA ℓ Pt C encT w hw0 n_red q
    let Q_dom : ∀ g : I_pad.Tag, (I_pad.dom g).denote → Prop := fun g x =>
      g.isLeft = true ∧ match g, x with
        | .inl (.inr (.inr g₀)), x₀ => sessPubQPred ℓ n_red (hI.toQ g₀ x₀) ∧
            (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ sessQueryMaxPub ℓ n_red
        | _, _ => True
    let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
    compQFit A Q_dom RL0.handle (.cons (t := RL0.σ) s (.cons ((fsaeadPubCodec ℓ Pt).qenc (.inr (a, c))) .nil)) ∧
    ∀ v ∈ gsupp I_pad A (wireEval RL0.handle (.cons (t := RL0.σ) s (.cons ((fsaeadPubCodec ℓ Pt).qenc (.inr (a, c))) .nil))),
      2 * (5 + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time v.1 + 5) ≤ fsPubTightTS ℓ n_red q ∧
      ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1).length ≤ sessFsAnsCap ℓ q n_red (.inr (a, c)) ∧
      BitCodec.encode (⟨.inr (a, c), (gameOf (FsG Pt ℓ)).decR (.inr (a, c)) ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1)⟩ :
          Σ q', (FsG Pt ℓ).Range q') = BitCodec.encode (.inr (a, c) : (FsG Pt ℓ).Domain) ++ (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1 := by
  let _ := hℓ; rcases hQt with ⟨hqf, hNat60⟩
  intro hw0 hI I_R I_pad _ _ A Q_dom RL0
  have h1_z : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)} (x : u.denote) (ρ : Env Γ), (Env.cons x ρ).get Var.zero = x := fun _ _ => rfl
  have h1_s : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {u v : Ty (atomicSig ℓ Pt)} (x : v.denote) (ρ : Env Γ) (vr : Var Γ u), (Env.cons x ρ).get (Var.succ vr) = ρ.get vr := fun _ _ _ => rfl
  have hwsc_lct : ∀ c' : ℕ × LCt, wireSaltCtOfV (ℓ := ℓ) (Pt := Pt) (lctV (ℓ := ℓ) (Pt := Pt) c').2 = c'.2 :=
    fun c' => congrArg Prod.snd (lctOfV_lctV c')
  dsimp only [fsQueryFit] at hqf; simp only [encode_sum_inr_len, encode_prod_len (a, c)] at hqf
  dsimp only [RL0, I_pad, fsPadIface, Q_dom, I_R, fsaeadPubTargetIfaceR, fsaeadPubTargetIface, reSampI, hw0,
    fsLiftRest1, liftRestRed, liftRed, reSampR, inlRed, fsPubRedAtomic, compilePureRed,
    pubRedProg, pubHandle, pubMacroBundle,
    compilePureComp, compilePureExpr, castHandle,
    mapTy, pubBaseTy,
    fsaeadPubCodec, liftC, reSampC, Comp.inlR, ReductionDsl.Expr.wkTop1, lPubOfExpr_renameM_local,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7, withPubE,
    pubCodec, fsaeadIface,
    compWkTop1, mapPureVar,
    mapPureCtx, Comp.renameM, Expr.renameM, fsTblAdv, fsTbl]
  simp only [qFree_lPubOfExpr, qFree, Bool.and_self, ↓reduceIte]
  dsimp only [liftE, guardQ, qFree]; simp only [Bool.and_self, ↓reduceIte]
  dsimp only [Comp.inlR]; simp only [compQFit, wireEval, lPubOfExpr_eval, Expr.eval, h1_s, h1_z, hwsc_lct]
  rcases hp : lPubOf protoSignalCodec c.2 with _ | p
  · rcases s with _ | _ <;>
    · dsimp only [Option.map, cond, compQFit, wireEval]
      refine ⟨trivial, fun v hv => ?_⟩; cases mem_gsupp_pure hv
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hClose : ∀ r0 : (ReductionDsl.fsRrT (Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)).opt.denote,
          ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (.inr (.inr (.inr r0)))).length ≤ 3 →
          2 * (5 + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time (.inr (.inr (.inr r0))) + 5) ≤ fsPubTightTS ℓ n_red q ∧
          ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (.inr (.inr (.inr r0)))).length ≤ sessFsAnsCap ℓ q n_red (.inr (a, c)) ∧
          BitCodec.encode (⟨.inr (a, c), (gameOf (FsG Pt ℓ)).decR (.inr (a, c)) ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (.inr (.inr (.inr r0))))⟩ :
              Σ q', (FsG Pt ℓ).Range q') =
                  BitCodec.encode (.inr (a, c) : (FsG Pt ℓ).Domain) ++ (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (.inr (.inr (.inr r0))) := fun r0 hlen =>
        have ht0 := pubRT_time_arm3 (ℓ := ℓ) (Pt := Pt) w r0
        ⟨by dsimp only [fsPubTightTS] at hlen ht0 ⊢; omega, hlen.trans (by dsimp only [sessFsAnsCap]; omega),
          fsG_decSplit hLaw _ _ _ (fsPubRTSer_bits_arm3 (ℓ := ℓ) (Pt := Pt) w [] r0)⟩
      exact hClose _ (by rw [fsPubRTSer_bits_arm3]; exact Nat.le_of_ble_eq_true rfl)
  · dsimp only [Option.map, Comp.inlR, compQFit, wireEval, Expr.eval, Env.get]
    have hpLen := encode_lPubOf_le_encode_lct hp; have hc_split := encode_prod_len c
    have hlct : ReductionDsl.lctOfV (ℓ := ℓ) (Pt := Pt) (lctV (ℓ := ℓ) (Pt := Pt) c) = c :=
      lctOfV_lctV c
    have hPred : sessPubQPred (Pt := Pt) ℓ n_red (.inr ((a, p), c)) := by
      refine ⟨?_, hNat60, ?_, by omega⟩
      · dsimp only [pubQueryFit, sessQueryMaxPub, sessQueryMaxFs] at hqf ⊢
        simp only [encode_sum_inr_len, encode_prod_len (((a, p), c)), encode_prod_len (a, p)] at hqf ⊢; omega
      · rw [encode_prod_len (a, p)]; dsimp only [sessQueryMaxFs] at hqf ⊢; omega
    refine ⟨⟨⟨trivial, fun y hy => by
        cases mem_gsupp_pure hy; refine ⟨rfl, ?_⟩
        have htoQ : hI.toQ .ij (ReductionDsl.fig8PubAdV (a, p), lctV c) = .inr ((a, p), c) := by
          change (.inr (ReductionDsl.fig8PubAdOfV (ReductionDsl.fig8PubAdV (a, p)), ReductionDsl.lctOfV (lctV c)) : (FsPubG Pt ℓ).Domain) = _
          rw [fig8PubAdOfV_fig8PubAdV, hlct]
        show sessPubQPred ℓ n_red (hI.toQ .ij (ReductionDsl.fig8PubAdV (a, p), lctV c)) ∧
          (BitCodec.encode (hI.toQ .ij (ReductionDsl.fig8PubAdV (a, p), lctV c))).length ≤ sessQueryMaxPub ℓ n_red
        rw [htoQ]; exact ⟨hPred, sessPubQPred_encode_le hPred⟩⟩, fun _ _ => trivial⟩, fun v hv => ?_⟩
    obtain ⟨x1, hx1, hv'⟩ := mem_gsupp_bind hv; obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx1; cases mem_gsupp_pure hy
    have hA1 := (gsupp_query_inr_subset A _ _ hx').1
    let rV : (ReductionDsl.fsRrT (Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)).opt.denote :=
      match x1 with
      | none => none
      | some (.inl _) => some (.inl ())
      | some (.inr y) => some (.inr (y.1, match y.2 with | none => none | some m => some (lpubV p, m)))
    have hv1_eq : v.1 = .inr (.inr (.inr rV)) := by
      have h := congrArg Prod.fst (mem_gsupp_pure hv'); dsimp only [Expr.eval, Env.get, Option.elim, Sum.elim] at h
      rcases x1 with _ | (_ | ⟨st, _ | m⟩) <;> (dsimp only [rV]; exact h)
    have hlen : ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (.inr (.inr (.inr rV)))).length ≤
        sessQueryMaxFs ℓ n_red + 9 * ℓ + 2 ^ 13 := by
      have h0 := pubRed_arm3_len_le (ℓ := ℓ) (w := w) (n_red := n_red) (q := q) a c p .ij (Or.inr rfl) hp (by omega) x1 hA1
      rcases x1 with _ | (_ | ⟨st, _ | m⟩) <;> exact h0
    have ht0 := pubRT_time_arm3 (ℓ := ℓ) (Pt := Pt) w rV; rw [hv1_eq]
    exact ⟨by dsimp only [sessQueryMaxFs, fsPubTightTS] at hlen ht0 ⊢; omega,
      hlen.trans (by dsimp only [sessQueryMaxFs, sessFsAnsCap]; omega),
      fsG_decSplit hLaw _ _ _ (fsPubRTSer_bits_arm3 (ℓ := ℓ) (Pt := Pt) w [] rV)⟩

private theorem pubRed_tight_ser_and_post_t4 {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n_red q : ℕ}
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (encT : Pt → PublicKey) (t4) (s : Bool)
    (hQt : sessFsQPred ℓ n_red (.inl (.inl t4))) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := fsaeadPubWireSurjR ℓ Pt w hw0
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
    let I_pad := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) I_R
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let A := fsPubPadA ℓ Pt C encT w hw0 n_red q
    let Q_dom : ∀ g : I_pad.Tag, (I_pad.dom g).denote → Prop := fun g x =>
      g.isLeft = true ∧
        match g, x with
        | .inl (.inr (.inr g₀)), x₀ =>
            sessPubQPred ℓ n_red (hI.toQ g₀ x₀) ∧ (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ sessQueryMaxPub ℓ n_red
        | _, _ => True
    let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
    compQFit A Q_dom RL0.handle (.cons (t := RL0.σ) s (.cons ((fsaeadPubCodec ℓ Pt).qenc (.inl (.inl t4))) .nil)) ∧
    ∀ v ∈ gsupp I_pad A (wireEval RL0.handle (.cons (t := RL0.σ) s (.cons ((fsaeadPubCodec ℓ Pt).qenc (.inl (.inl t4))) .nil))),
      2 * (5 + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time v.1 + 5) ≤ fsPubTightTS ℓ n_red q ∧
      ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1).length ≤ sessFsAnsCap ℓ q n_red (.inl (.inl t4)) ∧
      BitCodec.encode (⟨.inl (.inl t4), (gameOf (FsG Pt ℓ)).decR (.inl (.inl t4)) ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1)⟩ :
          Σ q', (FsG Pt ℓ).Range q') = BitCodec.encode (.inl (.inl t4) : (FsG Pt ℓ).Domain) ++ (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1 := by
  intro hw0 hI I_R I_pad _ _ A Q_dom RL0
  rcases hQt with ⟨hqf, hNat60⟩
  have h1_z : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)} (x : u.denote) (ρ : Env Γ), (Env.cons x ρ).get Var.zero = x := fun _ _ => rfl
  have h1_s : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {u v : Ty (atomicSig ℓ Pt)} (x : v.denote) (ρ : Env Γ) (vr : Var Γ u), (Env.cons x ρ).get (Var.succ vr) = ρ.get vr := fun _ _ _ => rfl
  dsimp only [RL0, I_pad, fsPadIface, Q_dom, I_R, fsaeadPubTargetIfaceR, fsaeadPubTargetIface,
    reSampI, hw0, fsLiftRest1, liftRestRed, liftRed, reSampR, inlRed, fsPubRedAtomic, compilePureRed,
    pubRedProg, pubHandle, pubMacroBundle,
    compilePureComp, compilePureExpr, castHandle,
    mapTy, pubBaseTy,
    fsaeadPubCodec]
  rcases t4 with (((⟨h, p, msg⟩ | ⟨h, ⟨p0, m0⟩, ⟨p1, m1⟩⟩) | ⟨⟩) | ⟨⟩)
  all_goals
    dsimp only [liftC, liftE, guardQ, reSampC, Comp.inlR, compilePureExpr, ReductionDsl.Expr.wkTop1,
      lPubOfExpr_renameM_local, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v7,
      withPubE, pubCodec,
      fsaeadIface,
      compWkTop1,
      mapPureVar,
      mapPureCtx,
      mapTy,
      pubBaseTy,
      Comp.renameM, Expr.renameM, fsTblAdv, fsTbl]
    simp only [qFree_lPubOfExpr, qFree,
      Bool.and_self, ↓reduceIte, Comp.inlR, Expr.eval, wireEval, h1_s, h1_z]
    dsimp only [compQFit, wireEval, Expr.eval, Env.get]
  · -- `.tr`
    have hPred : sessPubQPred ℓ n_red (.inl (.inl (.inl (.inl (.inl ((h, p), msg)))))) := by
      refine ⟨?_, hNat60, trivial⟩
      dsimp only [fsQueryFit, pubQueryFit, sessSendMaxFs, sessSendMaxPub] at hqf ⊢
      simp only [encode_sum_inl_len, encode_prod_len] at hqf ⊢; clear * - hqf; bound_solve
    refine ⟨⟨⟨trivial, fun y hy => by
        cases mem_gsupp_pure hy; refine ⟨rfl, ?_⟩
        have htoQ : hI.toQ .tr (ReductionDsl.fig8PubAdV (h, p), msg) =
            .inl (.inl (.inl (.inl (.inl ((h, p), msg))))) := by
          change (.inl (.inl (.inl (.inl (.inl (ReductionDsl.fig8PubAdOfV
            (ReductionDsl.fig8PubAdV (h, p)), msg))))) : (FsPubG Pt ℓ).Domain) = _
          rw [fig8PubAdOfV_fig8PubAdV]
        show sessPubQPred ℓ n_red (hI.toQ .tr (ReductionDsl.fig8PubAdV (h, p), msg)) ∧
          (BitCodec.encode (hI.toQ .tr (ReductionDsl.fig8PubAdV (h, p), msg))).length ≤
            sessQueryMaxPub ℓ n_red
        rw [htoQ]; exact ⟨hPred, sessPubQPred_encode_le hPred⟩⟩, fun _ _ => trivial⟩, fun v hv => ?_⟩
    obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv; rcases mem_gsupp_pure hv' with rfl; dsimp only
    obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx; cases mem_gsupp_pure hy
    have hA1 : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod .tr)
        (adm_noTbl _ (fsaeadPubCod_adm .tr))) x).length ≤ fsPubAnsCap ℓ q .tr :=
      (gsupp_query_inr_subset A _ _ hx').1
    have ht0 := pubRT_time_arm0 (ℓ := ℓ) (Pt := Pt) w x
    have hbits := (pubRT_bits_tr (ℓ := ℓ) (Pt := Pt) w x).trans_le hA1
    exact ⟨by dsimp only [fsPubAnsCap, fsPubTightTS] at hbits ht0 ⊢; omega,
      hbits.trans (by dsimp only [fsPubAnsCap, sessFsAnsCap]; clear * -; bound_solve),
      fsG_decSplit hLaw _ _ _ (fsPubRTSer_bits_arm0 (ℓ := ℓ) (Pt := Pt) w [] x)⟩
  · -- `.ch`
    have hPred : sessPubQPred ℓ n_red (.inl (.inl (.inl (.inl (.inr ((h, p0), m0, m1)))))) := by
      refine ⟨?_, hNat60, trivial⟩
      dsimp only [fsQueryFit, pubQueryFit, sessSendMaxFs, sessSendMaxPub] at hqf ⊢
      simp only [encode_sum_inl_len, encode_sum_inr_len, encode_prod_len] at hqf ⊢
      clear * - hqf; bound_solve
    refine ⟨⟨⟨trivial, fun y hy => by
        cases mem_gsupp_pure hy; refine ⟨rfl, ?_⟩
        have htoQ : hI.toQ .ch (ReductionDsl.fig8PubAdV (h, p0), (m0, m1)) =
            .inl (.inl (.inl (.inl (.inr ((h, p0), (m0, m1)))))) := by
          change (.inl (.inl (.inl (.inl (.inr (ReductionDsl.fig8PubAdOfV
            (ReductionDsl.fig8PubAdV (h, p0)), (m0, m1)))))) : (FsPubG Pt ℓ).Domain) = _
          rw [fig8PubAdOfV_fig8PubAdV]
        show sessPubQPred ℓ n_red (hI.toQ .ch (ReductionDsl.fig8PubAdV (h, p0), (m0, m1))) ∧
          (BitCodec.encode (hI.toQ .ch (ReductionDsl.fig8PubAdV (h, p0), (m0, m1)))).length ≤
            sessQueryMaxPub ℓ n_red
        rw [htoQ]; exact ⟨hPred, sessPubQPred_encode_le hPred⟩⟩, fun _ _ => trivial⟩, fun v hv => ?_⟩
    obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv; rcases mem_gsupp_pure hv' with rfl; dsimp only
    obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx; cases mem_gsupp_pure hy
    have hA1 : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod .ch)
        (adm_noTbl _ (fsaeadPubCod_adm .ch))) x).length ≤ fsPubAnsCap ℓ q .ch :=
      (gsupp_query_inr_subset A _ _ hx').1
    have ht0 := pubRT_time_arm0 (ℓ := ℓ) (Pt := Pt) w x
    have hbits := (pubRT_bits_ch (ℓ := ℓ) (Pt := Pt) w x).trans_le hA1
    exact ⟨by dsimp only [fsPubAnsCap, fsPubTightTS] at hbits ht0 ⊢; omega,
      hbits.trans (by dsimp only [fsPubAnsCap, sessFsAnsCap]; clear * -; bound_solve),
      fsG_decSplit hLaw _ _ _ (fsPubRTSer_bits_arm0 (ℓ := ℓ) (Pt := Pt) w [] x)⟩
  · -- `.cs`
    have hPred : sessPubQPred (Pt := Pt) ℓ n_red (.inl (.inl (.inl (.inr ())))) :=
      ⟨by simp only [pubQueryFit, sessQueryMaxPub, encode_sum_inl_len, encode_sum_inr_len,
          encode_unit_len]; clear * -; bound_solve, trivial, trivial⟩
    refine ⟨⟨⟨trivial, fun y hy => by
        cases mem_gsupp_pure hy; exact ⟨rfl, hPred, sessPubQPred_encode_le hPred⟩⟩,
      fun _ _ => trivial⟩, fun v hv => ?_⟩
    obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv; rcases mem_gsupp_pure hv' with rfl; dsimp only
    obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx; cases mem_gsupp_pure hy
    have hA1 : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod .cs)
        (adm_noTbl _ (fsaeadPubCod_adm .cs))) x).length ≤ fsPubAnsCap ℓ q .cs :=
      (gsupp_query_inr_subset A _ _ hx').1
    have ht0 := pubRT_time_arm1 (ℓ := ℓ) (Pt := Pt) w x
    have hbits := (pubRT_bits_cs (ℓ := ℓ) (Pt := Pt) w x).trans_le hA1
    exact ⟨by dsimp only [fsPubAnsCap, fsPubTightTS] at hbits ht0 ⊢; omega,
      hbits.trans (by dsimp only [fsPubAnsCap, sessFsAnsCap]; clear * -; bound_solve),
      fsG_decSplit hLaw _ _ _ (fsPubRTSer_bits_arm1 (ℓ := ℓ) (Pt := Pt) w [] x)⟩
  · -- `.cr`
    have hPred : sessPubQPred (Pt := Pt) ℓ n_red (.inl (.inl (.inr ()))) :=
      ⟨by simp only [pubQueryFit, sessQueryMaxPub, encode_sum_inl_len, encode_sum_inr_len,
          encode_unit_len]; clear * -; bound_solve, trivial, trivial⟩
    refine ⟨⟨⟨trivial, fun y hy => by
        cases mem_gsupp_pure hy; exact ⟨rfl, hPred, sessPubQPred_encode_le hPred⟩⟩,
      fun _ _ => trivial⟩, fun v hv => ?_⟩
    obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv; rcases mem_gsupp_pure hv' with rfl; dsimp only
    obtain ⟨y, hy, hx'⟩ := mem_gsupp_bind hx; cases mem_gsupp_pure hy
    have hA1 : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fsaeadPubTargetIface ℓ Pt).cod .cr)
        (adm_noTbl _ (fsaeadPubCod_adm .cr))) x).length ≤ fsPubAnsCap ℓ q .cr :=
      (gsupp_query_inr_subset A _ _ hx').1
    have ht0 := pubRT_time_arm2 (ℓ := ℓ) (Pt := Pt) w x
    have hbits := (pubRT_bits_cr (ℓ := ℓ) (Pt := Pt) w x).trans_le hA1
    exact ⟨by dsimp only [fsPubAnsCap, fsPubTightTS] at hbits ht0 ⊢; omega,
      hbits.trans (by dsimp only [fsPubAnsCap, sessFsAnsCap]; clear * -; bound_solve),
      fsG_decSplit hLaw _ _ _ (fsPubRTSer_bits_arm2 (ℓ := ℓ) (Pt := Pt) w [] x)⟩

section PubRedTightDispatch
attribute [local irreducible] wireEval compQFit gsupp

private theorem pubRed_tight_ser_and_post {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n_red q : ℕ}
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := fsaeadPubWireSurjR ℓ Pt w hw0
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
    let I_pad := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) I_R
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let A := fsPubPadA ℓ Pt C encT w hw0 n_red q
    let Q_dom : ∀ g : I_pad.Tag, (I_pad.dom g).denote → Prop := fun g x =>
      g.isLeft = true ∧
        match g, x with
        | .inl (.inr (.inr g₀)), x₀ =>
            sessPubQPred ℓ n_red (hI.toQ g₀ x₀) ∧ (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ sessQueryMaxPub ℓ n_red
        | _, _ => True
    let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
    ∀ (t : (FsG Pt ℓ).Domain) (s : RL0.σ.denote), sessFsQPred ℓ n_red t →
      compQFit A Q_dom RL0.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil)) ∧
      ∀ v ∈ gsupp I_pad A (wireEval RL0.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil))),
        2 * (5 + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time v.1 + 5) ≤ fsPubTightTS ℓ n_red q ∧
        ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1).length ≤ sessFsAnsCap ℓ q n_red t ∧
        BitCodec.encode (⟨t, (gameOf (FsG Pt ℓ)).decR t ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1)⟩ :
            Σ q', (FsG Pt ℓ).Range q') = BitCodec.encode t ++ (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1 := by
  intro hw0 hI I_R I_pad _ _ A Q_dom RL0 t s hQt
  rcases t with (t4 | ⟨a, c⟩) | ⟨a, c⟩
  · exact pubRed_tight_ser_and_post_t4 (n_red := n_red) (q := q) hWin hLaw hℓ C encT t4 s hQt
  · exact pubRed_tight_ser_and_post_dl (n_red := n_red) (q := q) hWin hLaw hℓ C encT a c s hQt
  · exact pubRed_tight_ser_and_post_ij (n_red := n_red) (q := q) hWin hLaw hℓ C encT a c s hQt

end PubRedTightDispatch

private theorem pubRed_noChalInLoops_and_noPrim {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hℓ : ℓ < 10 ^ 6) (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    let I_pub := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
    let R := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0) (dynFsPubRed (Pt := Pt) ℓ C encT))
    let U_prim : I_pub.Tag → Prop := fun g => match g with | .inl (.inl _) => True | _ => False
    let U_noPrim : I_pub.Tag → Prop := fun g => match g with | .inl (.inl _) => False | _ => True
    let wPrim : I_pub.Tag → ℕ := fun g => match g with | .inl (.inl _) => 1 | _ => 0
    let wGame : I_pub.Tag → ℕ := fun g => match g with | .inl (.inr (.inr _)) => 1 | _ => 0
    (NoChalInLoops U_prim R.init ∧ NoChalInLoops U_prim R.handle ∧ NoChalInLoops U_prim R.finish) ∧
    (QueriesIn U_noPrim R.init ∧ QueriesIn U_noPrim R.handle ∧ QueriesIn U_noPrim R.finish) ∧
    (R.init.queries wPrim (fun _ => 0) = 0 ∧ R.handle.queries wPrim (fun _ => 0) = 0 ∧ R.finish.queries wPrim (fun _ => 0) = 0) ∧
    (R.init.queries wGame (fun _ => 0) = 0 ∧ R.handle.queries wGame (fun _ => 0) ≤ 1 ∧ R.finish.queries wGame (fun _ => 0) = 0) := by
  intro I_pub R U_prim U_noPrim wPrim wGame
  let R_p := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
    (reSampR (fsSampFn ℓ Pt w hw0) (prependIdsRed (fsPubRedAtomic (Pt := Pt) C ℓ encT)))
  have hDyn : dynFsPubRed (Pt := Pt) ℓ C encT = prependIdsRed (fsPubRedAtomic (Pt := Pt) C ℓ encT) :=
    congrArg prependIdsRed (if_true_eq_local hℓ _ _)
  have hR_eq : R = R_p := by dsimp only [R, R_p]; rw [hDyn]
  rw [hR_eq]
  have hInitEq : R_p.init = .bind (.ret (.snd (.var .zero))) (.ret (.pair .unit (.bool false))) := rfl
  have hFinEq : R_p.finish = .ret (.var (.succ .zero)) := rfl
  let I_op_pub := withOpQ (fsaeadPubTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ))
    (fsTblAdv ℓ Pt C encT (FsPubG Pt ℓ)) (noStbl (fsaeadPubTargetIfaceR ℓ Pt w hw0))
  let restL_pub := padRestL ℓ Pt (FsPubG Pt ℓ) fsCov
  let cHdl_pub := liftC (fsaeadPubTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ))
    (fsTblAdv ℓ Pt C encT (FsPubG Pt ℓ)) (noStbl (fsaeadPubTargetIfaceR ℓ Pt w hw0))
    (reSampC (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT).handle)
  let U_prim0 : I_op_pub.Tag → Prop := fun g => match g with | .inl _ => True | _ => False
  let U_noPrim0 : I_op_pub.Tag → Prop := fun g => match g with | .inl _ => False | _ => True
  let wPrim0 : I_op_pub.Tag → ℕ := fun g => match g with | .inl _ => 1 | _ => 0
  let wGame0 : I_op_pub.Tag → ℕ := fun g => match g with | .inr (.inr _) => 1 | _ => 0
  have hBase0 : NoChalInLoops U_prim0 cHdl_pub ∧ QueriesIn U_noPrim0 cHdl_pub ∧
      cHdl_pub.queries wPrim0 (fun _ => 0) = 0 ∧ cHdl_pub.queries wGame0 (fun _ => 0) ≤ 1 := by
    dsimp only [I_op_pub, withOpQ, cHdl_pub, fsPubRedAtomic, compilePureRed, pubRedProg,
      pubHandle, pubMacroBundle, compilePureComp, compilePureExpr,
      castHandle, withPubE,
      compWkTop1, mapPureVar,
      mapPureCtx, mapTy,
      pubBaseTy, pubCodec,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7,
      ReductionDsl.Expr.wkTop1, lPubOfExpr_renameM_local, Comp.renameM, Expr.renameM, reSampC, liftC, liftE, guardQ, fsTblAdv, fsTbl]
    simp only [qFree_lPubOfExpr, qFree, Bool.and_self, ↓reduceIte]
    refine ⟨by dsimp only [NoChalInLoops]; repeat' first | exact True.intro | refine ⟨?_, ?_⟩,
      by dsimp only [QueriesIn, U_noPrim0]; repeat' first | exact True.intro | refine ⟨?_, ?_⟩,
      by simp only [Comp.queries, wPrim0]; omega, by simp only [Comp.queries, wGame0]; omega⟩
  have hHdlEq : R_p.handle = Comp.inlR I_op_pub restL_pub cHdl_pub := rfl
  rw [hHdlEq]
  exact ⟨⟨by rw [hInitEq]; exact ⟨trivial, trivial⟩,
      (noChalInLoops_inlR_iff I_op_pub restL_pub U_prim cHdl_pub).2 (noChalInLoops_of_eq (by rintro (_ | _ | _) <;> rfl) hBase0.1),
      by rw [hFinEq]; trivial⟩,
    ⟨by rw [hInitEq]; exact ⟨trivial, trivial⟩,
      (queriesIn_inlR_iff I_op_pub restL_pub U_noPrim cHdl_pub).2 (queriesIn_of_eq (by rintro (_ | _ | _) <;> rfl) hBase0.2.1),
      by rw [hFinEq]; trivial⟩,
    ⟨by rw [hInitEq]; rfl, (queries_inlR_eq I_op_pub restL_pub wPrim (fun _ => 0) cHdl_pub).trans
      ((queries_congr_wQ (by rintro (_ | _ | _) <;> rfl) (fun _ => 0) cHdl_pub).trans hBase0.2.2.1), by rw [hFinEq]; rfl⟩,
    ⟨by rw [hInitEq]; rfl, le_of_eq_of_le ((queries_inlR_eq I_op_pub restL_pub wGame (fun _ => 0) cHdl_pub).trans
      (queries_congr_wQ (by rintro (_ | _ | _) <;> rfl) (fun _ => 0) cHdl_pub)) hBase0.2.2.2, by rw [hFinEq]; rfl⟩⟩

private theorem pubRed_phaseTime_sum_le {ℓ n_red qep q cI cS cF : ℕ}
    (hℓ : ℓ < 10 ^ 6) (hcI : cI ≤ 40 * ℓ + 2 ^ 18) (hcS : cS ≤ 40 * ℓ + 2 ^ 18) (hcF : cF ≤ 40 * ℓ + 2 ^ 18) :
    let tI := (1 + (fsPubTightTD ℓ n_red + 5)) + (35 * cI + fsPubActualXI) + (7 + (2 + fsPubTightTS ℓ n_red q)) + 1
    let tS := (fsPubTightTD ℓ n_red + 5) + (35 * cS + fsPubActualXS ℓ n_red q) + (7 + (2 + fsPubTightTS ℓ n_red q)) + 1
    let tF := (fsPubTightTD ℓ n_red + 5) + (35 * cF + fsPubActualXF) + (3 + (2 + fsPubTightTS ℓ n_red q)) + 1
    tI + fsQ q * tS + tF ≤ sessPhaseTimePub ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red := by
  intro tI tS tF
  have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _; have hℓ' : ℓ ≤ 1000000 := by norm_num at hℓ; omega
  have htI_le : tI ≤ 340 * (n_red + 1) + 2 ^ 20 * ℓ + 2 ^ 35 * (q + 3) + 2 ^ 34 := by dsimp only [tI, fsPubTightTD, fsPubActualXI, fsPubTightTS]; omega
  have htF_le : tF ≤ 340 * (n_red + 1) + 2 ^ 20 * ℓ + 2 ^ 35 * (q + 3) + 2 ^ 34 := by dsimp only [tF, fsPubTightTD, fsPubActualXF, fsPubTightTS]; omega
  have htS_le : tS ≤ 820 * (n_red + 1) + 2 ^ 21 * (ℓ + 1) + 2 ^ 38 * (q + 3) := by dsimp only [tS, fsPubTightTD, fsPubActualXS, fsPubXMax, fsPubTightTS]; omega
  have hmul : fsQ q * tS ≤ fsQ q * (820 * (n_red + 1)) + fsQ q * (2 ^ 21 * (ℓ + 1)) + fsQ q * (2 ^ 38 * (q + 3)) := by
    have := Nat.mul_le_mul_left (fsQ q) htS_le; nlinarith
  have hmul_q : fsQ q * (2 ^ 38 * (q + 3)) ≤ 2 ^ 38 * (q + 3) ^ 2 := by nlinarith
  have hmul_l : fsQ q * (2 ^ 21 * (ℓ + 1)) ≤ 2 ^ 21 * (q + 2) * (ℓ + 1) := by nlinarith
  dsimp only [sessPhaseTimePub]; norm_num at htI_le htF_le hmul hmul_q hmul_l ⊢; nlinarith

private theorem exactX_pubRed_init_rp {ℓ w n_red q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (xIn : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote) :
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
    let I_pub := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) I_R
    let A := fsPubPadA ℓ Pt C encT w hw0 n_red q
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC (O := atomicFsOps ℓ Pt C encT) (fsAdvSampCode ℓ Pt C encT (FsPubG Pt ℓ) (J := I_R) w hw0)
      (fsaeadPubQC ℓ Pt C encT w hw0 n_red q) concreteCompMapCfmCode
    exactX (I := I_pub) A E EC (.bind (.ret (.snd (.var .zero))) (.ret (.pair .unit (.bool false)))) (.cons xIn .nil) ≤ fsPubActualXI := by
  intro I_R I_pub A E EC
  dsimp only [exactX]
  exact (Nat.add_le_add_left (sSup_image_le _ 0 fun _ _ => le_rfl) 0).trans (Nat.zero_le _)

private theorem exactX_pubRed_fin_rp {ℓ w n_red q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (s b : Bool) :
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
    let I_pub := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) I_R
    let A := fsPubPadA ℓ Pt C encT w hw0 n_red q
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC (O := atomicFsOps ℓ Pt C encT) (fsAdvSampCode ℓ Pt C encT (FsPubG Pt ℓ) (J := I_R) w hw0)
      (fsaeadPubQC ℓ Pt C encT w hw0 n_red q) concreteCompMapCfmCode
    exactX (I := I_pub) A E EC (.ret (.var (.succ .zero))) (.cons (t := .bool) s (.cons (t := .bool) b .nil)) ≤ fsPubActualXF :=
  Nat.zero_le _

private theorem compFitsW_pubRed_init_rp {ℓ w n_red q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (xIn : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote) :
    compFitsW (O := atomicFsOps ℓ Pt C encT) (I := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0))
      w (aEnc ℓ Pt) (fsPubPadA ℓ Pt C encT w hw0 n_red q)
      (.bind (.ret (.snd (.var .zero))) (.ret (.pair .unit (.bool false)))) (.cons xIn .nil) :=
  ⟨trivial, fun _ hx => by cases mem_gsupp_pure hx; exact ⟨trivial, trivial, trivial⟩⟩

private theorem compQFit_pubRed_init_rp {ℓ w n_red q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (Q_dom : ∀ g : (fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)).Tag,
      ((fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)).dom g).denote → Prop)
    (xIn : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote) :
    compQFit (O := atomicFsOps ℓ Pt C encT) (I := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0))
      (fsPubPadA ℓ Pt C encT w hw0 n_red q) Q_dom
      (.bind (.ret (.snd (.var .zero))) (.ret (.pair .unit (.bool false)))) (.cons xIn .nil) :=
  ⟨trivial, fun _ _ => trivial⟩

private theorem compQFit_pubRed_fin_rp {ℓ w n_red q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (Q_dom : ∀ g : (fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)).Tag,
      ((fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)).dom g).denote → Prop)
    (s b : Bool) :
    compQFit (O := atomicFsOps ℓ Pt C encT) (I := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0))
      (fsPubPadA ℓ Pt C encT w hw0 n_red q) Q_dom
      (.ret (.var (.succ .zero))) (.cons (t := .bool) s (.cons (t := .bool) b .nil)) :=
  trivial

section PubRedBundleIrred
attribute [local irreducible] wireEval exactX compFitsW compQFit gsupp

private theorem pubRed_dyn_runtime_bundle {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := fsaeadPubWireSurjR ℓ Pt w hw0; let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI; let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let I_pub := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) I_R
    let A := fsPubPadA ℓ Pt C encT w hw0 n_red q; let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC (O := atomicFsOps ℓ Pt C encT) (fsAdvSampCode ℓ Pt C encT (FsPubG Pt ℓ) (J := I_R) w hw0)
      (fsaeadPubQC ℓ Pt C encT w hw0 n_red q) concreteCompMapCfmCode
    let R : CostedReduction (atomicFsOps ℓ Pt C encT) I_pub (FsG Pt ℓ) (fsaeadPubCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool :=
      fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R (reSampR (fsSampFn ℓ Pt w hw0) (dynFsPubRed (Pt := Pt) ℓ C encT))
    let C_max := 40 * ℓ + 2 ^ 18
    let Q_dom : ∀ g : I_pub.Tag, (I_pub.dom g).denote → Prop := fun g x =>
      g.isLeft = true ∧ match g, x with
        | .inl (.inr (.inr g₀)), x₀ => sessPubQPred ℓ n_red (hI.toQ g₀ x₀) ∧
            (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ sessQueryMaxPub ℓ n_red
        | _, _ => True
    let PostStep : (FsG Pt ℓ).Domain → List Bool → Prop := fun t outBits =>
      outBits.length ≤ sessFsAnsCap ℓ q n_red t ∧
      BitCodec.encode (⟨t, (gameOf (FsG Pt ℓ)).decR t outBits⟩ : Σ q', (FsG Pt ℓ).Range q') = BitCodec.encode t ++ outBits
    (R.init.cost ≤ C_max ∧ R.handle.cost ≤ C_max ∧ R.finish.cost ≤ C_max) ∧
    (LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R.init) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R.handle) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R.finish)) ∧
    (∀ xIn, exactX A E EC R.init (.cons xIn .nil) ≤ fsPubActualXI) ∧
    (∀ (_ : (IdentityKey × IdentityKey) × Unit) (k : ℕ) t (s : R.σ.denote), k < fsQ q → sessFsQPred ℓ n_red t →
      exactX A E EC R.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil)) ≤ fsPubActualXS ℓ n_red q) ∧
    (∀ (_ : (IdentityKey × IdentityKey) × Unit) (k : ℕ) (s : R.σ.denote) b, k ≤ fsQ q →
      exactX A E EC R.finish (.cons s (.cons b .nil)) ≤ fsPubActualXF) ∧
    (∀ (_ : (IdentityKey × IdentityKey) × Unit) (k : ℕ) t (s : R.σ.denote), k < fsQ q → sessFsQPred ℓ n_red t →
      ∀ v ∈ gsupp I_pub A (wireEval R.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil))),
        2 * (5 + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time v.1 + 5) ≤ fsPubTightTS ℓ n_red q ∧
        PostStep t ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1)) ∧
    (∀ xIn, ValFitsW w (aEnc ℓ Pt) (dynInTy .unit) xIn → compFitsW w (aEnc ℓ Pt) A R.init (.cons xIn .nil)) ∧
    (∀ (_ : (IdentityKey × IdentityKey) × Unit) (k : ℕ) t (s : R.σ.denote), k < fsQ q → sessFsQPred ℓ n_red t →
      compFitsW w (aEnc ℓ Pt) A R.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil))) ∧
    (∀ (_ : (IdentityKey × IdentityKey) × Unit) (k : ℕ) (s : R.σ.denote) b, k ≤ fsQ q →
      compFitsW w (aEnc ℓ Pt) A R.finish (.cons s (.cons b .nil))) ∧
    (∀ xIn, compQFit A Q_dom R.init (.cons xIn .nil)) ∧
    (∀ (_ : (IdentityKey × IdentityKey) × Unit) (k : ℕ) t (s : R.σ.denote), k < fsQ q → sessFsQPred ℓ n_red t →
      compQFit A Q_dom R.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil))) ∧
    (∀ (_ : (IdentityKey × IdentityKey) × Unit) (k : ℕ) (s : R.σ.denote) b, k ≤ fsQ q →
      compQFit A Q_dom R.finish (.cons s (.cons b .nil))) := by
  intro hw0 hI I_R _ _ I_pub A E EC R C_max Q_dom PostStep
  have hw64 := hWin.1
  let R_p : CostedReduction (atomicFsOps ℓ Pt C encT) I_pub (FsG Pt ℓ) (fsaeadPubCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool :=
    fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R (reSampR (fsSampFn ℓ Pt w hw0) (prependIdsRed (fsPubRedAtomic (Pt := Pt) C ℓ encT)))
  let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
  have hDyn : dynFsPubRed (Pt := Pt) ℓ C encT = prependIdsRed (fsPubRedAtomic (Pt := Pt) C ℓ encT) :=
    congrArg prependIdsRed (if_true_eq_local hℓ _ _)
  have hR_eq : R = R_p := by dsimp only [R, R_p]; rw [hDyn]
  suffices hGoal : ∀ (R' : CostedReduction (atomicFsOps ℓ Pt C encT) I_pub (FsG Pt ℓ) (fsaeadPubCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool),
      R' = R_p →
      (R'.init.cost ≤ C_max ∧ R'.handle.cost ≤ C_max ∧ R'.finish.cost ≤ C_max) ∧
      (LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R'.init) ∧
       LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R'.handle) ∧
       LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R'.finish)) ∧
      (∀ xIn, exactX A E EC R'.init (.cons xIn .nil) ≤ fsPubActualXI) ∧
      (∀ (_ : (IdentityKey × IdentityKey) × Unit) (k : ℕ) t (s : R'.σ.denote), k < fsQ q → sessFsQPred ℓ n_red t →
        exactX A E EC R'.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil)) ≤ fsPubActualXS ℓ n_red q) ∧
      (∀ (_ : (IdentityKey × IdentityKey) × Unit) (k : ℕ) (s : R'.σ.denote) b, k ≤ fsQ q →
        exactX A E EC R'.finish (.cons s (.cons b .nil)) ≤ fsPubActualXF) ∧
      (∀ (_ : (IdentityKey × IdentityKey) × Unit) (k : ℕ) t (s : R'.σ.denote), k < fsQ q → sessFsQPred ℓ n_red t →
        ∀ v ∈ gsupp I_pub A (wireEval R'.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil))),
          2 * (5 + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time v.1 + 5) ≤ fsPubTightTS ℓ n_red q ∧
          PostStep t ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1)) ∧
      (∀ xIn, ValFitsW w (aEnc ℓ Pt) (dynInTy .unit) xIn → compFitsW w (aEnc ℓ Pt) A R'.init (.cons xIn .nil)) ∧
      (∀ (_ : (IdentityKey × IdentityKey) × Unit) (k : ℕ) t (s : R'.σ.denote), k < fsQ q → sessFsQPred ℓ n_red t →
        compFitsW w (aEnc ℓ Pt) A R'.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil))) ∧
      (∀ (_ : (IdentityKey × IdentityKey) × Unit) (k : ℕ) (s : R'.σ.denote) b, k ≤ fsQ q →
        compFitsW w (aEnc ℓ Pt) A R'.finish (.cons s (.cons b .nil))) ∧
      (∀ xIn, compQFit A Q_dom R'.init (.cons xIn .nil)) ∧
      (∀ (_ : (IdentityKey × IdentityKey) × Unit) (k : ℕ) t (s : R'.σ.denote), k < fsQ q → sessFsQPred ℓ n_red t →
        compQFit A Q_dom R'.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil))) ∧
      (∀ (_ : (IdentityKey × IdentityKey) × Unit) (k : ℕ) (s : R'.σ.denote) b, k ≤ fsQ q →
        compQFit A Q_dom R'.finish (.cons s (.cons b .nil))) from hGoal R hR_eq
  rintro _ rfl
  have hInitRp : R_p.init = .bind (.ret (.snd (.var .zero))) (.ret (.pair .unit (.bool false))) := rfl
  have hHdlRp : R_p.handle = RL0.handle := rfl
  have hFinRp : R_p.finish = RL0.finish := rfl
  have hFinRp0 : R_p.finish = .ret (.var (.succ .zero)) := rfl
  have hPubRt := pub_step_runtime hWin hLaw hPtF C defaultIdKey defaultIdKey encT hℓ hq32 hW
  dsimp only [fsCompileCodeInst] at hPubRt
  have hRtTight := pubRed_tight_ser_and_post (n_red := n_red) (q := q) hWin hLaw hℓ C encT
  have hLayOf : ∀ {r}, r ≤ 4000 → LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst r := fun hr =>
    ⟨by decide, by dsimp only [fsFB, fsHB]; omega, by dsimp only [fsHB, fsDst]; omega⟩
  refine ⟨⟨by rw [hInitRp]; exact (Nat.le_of_ble_eq_true rfl : _ ≤ 10).trans (by dsimp only [C_max]; omega),
      by rw [hHdlRp]; exact hPubRt.2.2.2.2.2.2.2.1.2.1.trans (by dsimp only [C_max]; omega),
      by rw [hFinRp]; exact hPubRt.2.2.2.2.2.2.2.1.2.2.trans (by dsimp only [C_max]; omega)⟩,
    ⟨hLayOf (by rw [hInitRp]; exact Nat.le_of_ble_eq_true rfl),
      hLayOf (by rw [hHdlRp]; exact hPubRt.2.2.2.2.2.2.1.2.1),
      hLayOf (by rw [hFinRp]; exact hPubRt.2.2.2.2.2.2.1.2.2)⟩,
    fun xIn => by rw [hInitRp]; exact exactX_pubRed_init_rp (n_red := n_red) (q := q) hw0 C encT xIn,
    fun _ _ t s _ ⟨hqf, hNat60⟩ => by rw [hHdlRp]; exact hPubRt.2.1 t s ⟨hqf, natFieldsFit_fs_of_natFit60 hw64 t hNat60⟩,
    fun _ _ s b _ => by rw [hFinRp0]; exact exactX_pubRed_fin_rp (n_red := n_red) (q := q) hw0 C encT s b,
    fun _ _ t s _ hQt v hv => by rw [hHdlRp] at hv; obtain ⟨h1, h2, h3⟩ := (hRtTight t s hQt).2 v hv; exact ⟨h1, h2, h3⟩,
    fun xIn _ => by rw [hInitRp]; exact compFitsW_pubRed_init_rp (n_red := n_red) (q := q) hw0 C encT xIn,
    fun _ _ t s _ ⟨hqf, hNat60⟩ => by rw [hHdlRp]; exact hPubRt.2.2.2.2.1 t s ⟨hqf, natFieldsFit_fs_of_natFit60 hw64 t hNat60⟩,
    fun _ _ s b _ => by rw [hFinRp]; exact hPubRt.2.2.2.2.2.1 s b,
    fun xIn => by rw [hInitRp]; exact compQFit_pubRed_init_rp (n_red := n_red) (q := q) hw0 C encT Q_dom xIn,
    fun _ _ t s _ hQt => by rw [hHdlRp]; exact compQFit_of_q_eq (by rintro ((_ | _ | _) | _) _ <;> rfl) (hRtTight t s hQt).1,
    fun _ _ s b _ => by rw [hFinRp0]; exact compQFit_pubRed_fin_rp (n_red := n_red) (q := q) hw0 C encT Q_dom s b⟩

end PubRedBundleIrred

/-- **Unconditional `bPrim`-parametric `SessAdv1Spec` for `(dynFsCompiledReds …).pubRed`**
(`0` `Fits w (qep + 1)` binders), matching `SessionRedsPhaseSpecs.pubRed` verbatim. -/
private theorem dynFsCompiledReds_pubRed_sessAdv1Spec_bPrim {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbPrim : ∀ pq, bPrim pq ≤ sessAllPrimCap ℓ pq.1)
    (hNE : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim) :
    SessAdv1Spec ℓ Pt (FsG Pt ℓ) (FsPubG Pt ℓ)
      (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red)
      (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimePub ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red)
      primImpl (dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).pubRed
      (sessFsQPred ℓ n_red) (sessPubQPred ℓ n_red) (fun _ _ => True) bPrim := by
  let hw0 := pos_of_ramWordWindow hWin; obtain ⟨hPtLe, hPtEq⟩ := ptBitsOf_spec hPtF
  have hw64 := hWin.1; have hw192 := hWin.2
  let C_max := 40 * ℓ + 2 ^ 18
  have hC_max : C_max ≤ 2 ^ 28 + 2 ^ 20 * fsQ q := by dsimp only [C_max]; omega
  obtain ⟨hBFits, hBBank⟩ := fsPubTight_bank_and_fits hWin hℓ hW hC_max
  have hcapP := fits_fsPrimAnsCap hWin hℓ hW; have hcapPub := fits_fsPubAnsCap (q := q) hWin hℓ hq32
  have hStatic := (dynFsCompiledReds_static C encT w hw0 n_red qep q hWin hℓ hW hPtLe).1
  let hI := fsaeadPubWireSurjR ℓ Pt w hw0; let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
  let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI; let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
  let I_pub := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) I_R
  let e := WireIso.ofSurj (fsPadSurj ℓ Pt C encT (FsPubG Pt ℓ) I_R hI)
  let A := fsPubPadA ℓ Pt C encT w hw0 n_red q; let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
  let sc := fsAdvSampCode ℓ Pt C encT (FsPubG Pt ℓ) (J := I_R) w hw0
  let qc := fsaeadPubQC ℓ Pt C encT w hw0 n_red q
  let EC := asmExtCodeC (O := atomicFsOps ℓ Pt C encT) sc qc concreteCompMapCfmCode
  let R : CostedReduction (atomicFsOps ℓ Pt C encT) I_pub (FsG Pt ℓ) (fsaeadPubCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool :=
    fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R (reSampR (fsSampFn ℓ Pt w hw0) (dynFsPubRed (Pt := Pt) ℓ C encT))
  have hFinA : GsuppFiniteAll I_pub A := gsuppFiniteAll_of_padA hLaw (fun _ _ _ h => h)
    (fun g₀ => ⟨fsaeadPubCod_adm g₀, fsPubAnsCap ℓ q g₀, fun _ _ h => h.1⟩) (fun _ _ _ h => h)
  let XI := exactX A E EC R.init; let XS := exactX A E EC R.handle; let XF := exactX A E EC R.finish
  have hXI := compXB_exactX A E EC hFinA R.init
  have hXS := compXB_exactX A E EC hFinA R.handle
  have hXF := compXB_exactX A E EC hFinA R.finish
  obtain ⟨⟨hcI, hcS, hcF⟩, ⟨hLI, hLS, hLF⟩, hXI_le, hXS_le0, hXF_le0, hRtime0,
    hFitsI, hFitsS0, hFitsF0, hQOutI, hQOutS0, hQOutF0⟩ :=
    pubRed_dyn_runtime_bundle (Pt := Pt) (n_red := n_red) (qep := qep) (q := q) hWin hLaw hPtF hℓ hq32 hW C encT
  have hansOut : ∀ g₀ x₀, sessPubAnsCap ℓ q (hI.toQ g₀ x₀) ≤ fsPubAnsCap ℓ q g₀ := fun g₀ _ => by cases g₀ <;> exact le_rfl
  let P_sa := ShortAnsAt (wireSpec I_pub) (ansBudgetSum bPrim (sessPubAnsCap ℓ q) ∘ e.toQ)
  have hbPrim0 : ∀ pq, bPrim pq ≤ Computational.Proofs.WordRAM.Session.SessionAllPrimCap.sessAllPrimCap ℓ pq.1 :=
    fun pq => (sessAllPrimCap_eq_local ℓ pq.1).symm ▸ hbPrim pq
  have hGenHT := dynPubRed_genHT (n := n_red) (q := q) C encT hw0 hw64 hw192 hLaw hPtEq hcapP hcapPub P_sa
    (fun o x r hr => shortAnsAt_fsPad_prim fsPubG_sigma_split hI hbPrim0 o x r hr)
    (fun g₀ x r hr => shortAnsAt_fsPad_game_pad fsPubG_sigma_split hI g₀ (fsPubAnsCap ℓ q g₀) x r (hansOut g₀ x) hr)
  have hO := dynFsPubRedR_ops (Pt := Pt) (ℓ := ℓ) C encT hw0
  have hQL := redQueriesIn_liftRestRed_isLeft (TEmbed.mid (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ))
    (fsTblAdv ℓ Pt C encT (FsPubG Pt ℓ)) (noStbl I_R) (padRestL ℓ Pt (FsPubG Pt ℓ) fsCov)
    (reSampR (fsSampFn ℓ Pt w hw0) (dynFsPubRed (Pt := Pt) ℓ C encT))
  have hQS := (fsLiftRest1_reSampR_small_and_ops (fsSampFn ℓ Pt w hw0) (dynFsPubRed (Pt := Pt) ℓ C encT) (dynFsPubRed_fsPreSmall C encT)).1
  obtain ⟨hNoChal, hNoPrim, hQPrim0, hQGame1⟩ := pubRed_noChalInLoops_and_noPrim (Pt := Pt) hℓ hw0 C encT
  have hExprPub := fun {Γ' t'} (ex : Expr (atomicFsOps ℓ Pt C encT) Γ' t') (hex : ExprOps fsOpB ex) =>
    (compileExpr_fsEMF97_okT (M := RAMMacros.none) hw64 (by decide : 28 ≤ 35) (by omega) ex hex).toGenOK
  obtain ⟨hClampI, hCanI⟩ := dynFsPubRed_clamp_and_canon hWin hLaw hPtF C encT hcapP hcapPub E hExprPub bPrim
    (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red) (sessPubQPred ℓ n_red) hXI hO.1 hQL.init
    (noChalInLoops_of_eq (by rintro ((_ | _ | _) | _) <;> rfl) hNoChal.1)
  obtain ⟨hClampS, hCanS⟩ := dynFsPubRed_clamp_and_canon hWin hLaw hPtF C encT hcapP hcapPub E hExprPub bPrim
    (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red) (sessPubQPred ℓ n_red) hXS hO.2.1 hQL.handle
    (noChalInLoops_of_eq (by rintro ((_ | _ | _) | _) <;> rfl) hNoChal.2.1)
  obtain ⟨hClampF, hCanF⟩ := dynFsPubRed_clamp_and_canon hWin hLaw hPtF C encT hcapP hcapPub E hExprPub bPrim
    (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red) (sessPubQPred ℓ n_red) hXF hO.2.2 hQL.finish
    (noChalInLoops_of_eq (by rintro ((_ | _ | _) | _) <;> rfl) hNoChal.2.2)
  let Q_init : PhaseQSpec := ⟨0, 0, 512, 0⟩
  let Q_step : PhaseQSpec := ⟨0, 1, 512, 0⟩
  let Q_fin : PhaseQSpec := ⟨0, 0, 512, 0⟩
  let PostStep : (FsG Pt ℓ).Domain → List Bool → Prop := fun t outBits =>
    outBits.length ≤ sessFsAnsCap ℓ q n_red t ∧
    BitCodec.encode (⟨t, (gameOf (FsG Pt ℓ)).decR t outBits⟩ : Σ q', (FsG Pt ℓ).Range q') = BitCodec.encode t ++ outBits
  obtain ⟨⟨_, hTK, htI, htS, htF⟩, Inv, hPhases0⟩ :=
    dynFsPubRed_phases_closed hWin hLaw hPtF C encT le_rfl hBFits hBBank hcapPub E sc qc R bPrim
      (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red) (sessPubQPred ℓ n_red) PostStep
      (shortAnsNonemptyAt_sum_default (FsPubG Pt ℓ) hNE fsPubG_sigma_split fun gq => by
        have := sessPubAnsCap_pos ℓ q gq; have hl : ((OracleRangeCodec.codec (G := FsPubG Pt ℓ) gq).encode default).length = 1 := by
          rcases gq with ((((_ | _) | _) | _) | _) | _ <;> rfl
        omega)
      hbPrim0 hansOut (mul_1536_wtStageExtra_le_fsaeadPubQC_XQ C encT hw64 hw0 hbPrim0)
      ⟨hQS.init, hQS.handle, hQS.finish⟩ ⟨hQL.init, hQL.handle, hQL.finish⟩ hcI hcS hcF hLI hLS hLF
      (Reach := fun _ _ _ => True) (Q_ok := sessFsQPred ℓ n_red)
      (fun t ht => by
        have hlen := sessFsQPred_encode_le ht; have hNat := natFieldsFit_fs_of_natFit60 hw64 t ht.2
        exact ⟨inOK_fsHB_of_slot_le hWin hℓ hW (hlen.trans (by dsimp only [sessQueryMaxFs, sessQueryMaxSlot]; omega)),
          valFitsW_fsPubQLOfQ hWin hℓ hW t ht.1 hNat, by dsimp only [sessQueryMaxFs, fsPubTightTD] at hlen ⊢; omega⟩)
      XI hXI hXI_le XS hXS (fun xIn k t s hk hQt _ => hXS_le0 xIn k t s hk hQt)
      XF hXF (fun xIn k s b hk _ => hXF_le0 xIn k s b hk)
      (hGenHT.init hXI) (hGenHT.handle hXS) (hGenHT.finish hXF) hClampI hClampS hClampF hCanI hCanS hCanF
      (fun xIn k t s hk hQt _ v hv => let h := hRtime0 xIn k t s hk hQt v hv; ⟨h.1, h.2, trivial⟩)
      (fun _ _ _ => trivial)
      hFitsI (fun xIn k t s hk hQt _ => hFitsS0 xIn k t s hk hQt) (fun xIn k s b hk _ => hFitsF0 xIn k s b hk)
      (fun xIn => compQFit_of_q_eq (by rintro ((_ | _ | _) | _) _ <;> rfl) (hQOutI xIn))
      (fun xIn k t s hk hQt _ => compQFit_of_q_eq (by rintro ((_ | _ | _) | _) _ <;> rfl) (hQOutS0 xIn k t s hk hQt))
      (fun xIn k s b hk _ => compQFit_of_q_eq (by rintro ((_ | _ | _) | _) _ <;> rfl) (hQOutF0 xIn k s b hk))
      Q_init Q_step Q_fin
      ⟨rfl, Or.inr (queriesIn_of_eq (by rintro ((_ | _ | _) | _) <;> rfl) hNoPrim.1),
        le_of_eq_of_le ((queries_congr_wQ (by rintro ((_ | _ | _) | _) <;> rfl) (fun _ => 0) R.init).trans hQPrim0.1) (Nat.zero_le _),
        le_of_eq_of_le ((queries_congr_wQ (by rintro ((_ | _ | _) | _) <;> rfl) (fun _ => 0) R.init).trans hQGame1.1) (Nat.zero_le _)⟩
      ⟨rfl, Or.inr (queriesIn_of_eq (by rintro ((_ | _ | _) | _) <;> rfl) hNoPrim.2.1),
        le_of_eq_of_le ((queries_congr_wQ (by rintro ((_ | _ | _) | _) <;> rfl) (fun _ => 0) R.handle).trans hQPrim0.2.1) (Nat.zero_le _),
        le_of_eq_of_le (queries_congr_wQ (by rintro ((_ | _ | _) | _) <;> rfl) (fun _ => 0) R.handle) hQGame1.2.1⟩
      ⟨rfl, Or.inr (queriesIn_of_eq (by rintro ((_ | _ | _) | _) <;> rfl) hNoPrim.2.2),
        le_of_eq_of_le ((queries_congr_wQ (by rintro ((_ | _ | _) | _) <;> rfl) (fun _ => 0) R.finish).trans hQPrim0.2.2) (Nat.zero_le _),
        le_of_eq_of_le ((queries_congr_wQ (by rintro ((_ | _ | _) | _) <;> rfl) (fun _ => 0) R.finish).trans hQGame1.2.2) (Nat.zero_le _)⟩
  let Tpub := Computational.Proofs.WordRAM.Compile.CompileSim.compileRedB 35 w E
    (asmExtCodeC sc qc concreteCompMapCfmCode) R
    (nativeRC E (asmExtCodeC sc qc concreteCompMapCfmCode) R
      (dynFsPubCC ℓ Pt w hw0 n_red q) (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst
      (fsPubXMax ℓ n_red q) (fsPubXMax ℓ n_red q) (fsPubXMax ℓ n_red q))
  have hTpub_eq : Tpub = (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).pubRed := rfl
  have hPubInitP : Tpub.initP = (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).pubRed.initP := rfl
  have hPubHdlP : Tpub.handleP = (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).pubRed.handleP := rfl
  have hPubFinP : Tpub.finishP = (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).pubRed.finishP := rfl
  dsimp only [Tpub] at hTpub_eq hPubInitP hPubHdlP hPubFinP
  rw [hTpub_eq] at hTK htI htS htF
  rw [hPubInitP, hPubHdlP, hPubFinP] at hPhases0
  let rcTight := nativeRC E EC R (dynFsPubCCTight ℓ Pt w hw0 n_red q) (fsFB ℓ n_red)
    (fsHB ℓ n_red) fsDst fsPubActualXI (fsPubActualXS ℓ n_red q) fsPubActualXF
  have hTimeSum : (rcTight.init.tPre + (35 * R.init.cost + rcTight.init.xMax) + rcTight.init.tSuf + 1) +
      fsQ q * (rcTight.step.tPre + (35 * R.handle.cost + rcTight.step.xMax) + rcTight.step.tSuf + 1) +
      (rcTight.fin.tPre + (35 * R.finish.cost + rcTight.fin.xMax) + rcTight.fin.tSuf + 1) ≤
      sessPhaseTimePub ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red := by
    have hEq : ∀ R_any : CostedReduction (atomicFsOps ℓ Pt C encT) I_pub (FsG Pt ℓ)
          (fsaeadPubCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool,
        let rc := nativeRC E EC R_any (dynFsPubCCTight ℓ Pt w hw0 n_red q) (fsFB ℓ n_red)
          (fsHB ℓ n_red) fsDst fsPubActualXI (fsPubActualXS ℓ n_red q) fsPubActualXF
        (rc.init.tPre + (35 * R_any.init.cost + rc.init.xMax) + rc.init.tSuf + 1) +
          fsQ q * (rc.step.tPre + (35 * R_any.handle.cost + rc.step.xMax) + rc.step.tSuf + 1) +
          (rc.fin.tPre + (35 * R_any.finish.cost + rc.fin.xMax) + rc.fin.tSuf + 1) =
        ((1 + (fsPubTightTD ℓ n_red + 5)) + (35 * R_any.init.cost + fsPubActualXI) +
            (7 + (2 + fsPubTightTS ℓ n_red q)) + 1) +
          fsQ q * ((fsPubTightTD ℓ n_red + 5) + (35 * R_any.handle.cost + fsPubActualXS ℓ n_red q) +
            (7 + (2 + fsPubTightTS ℓ n_red q)) + 1) +
          ((fsPubTightTD ℓ n_red + 5) + (35 * R_any.finish.cost + fsPubActualXF) +
            (3 + (2 + fsPubTightTS ℓ n_red q)) + 1) := fun _ => rfl
    dsimp only [rcTight]; rw [hEq R]; exact pubRed_phaseTime_sum_le hℓ hcI hcS hcF
  exact sessAdv1Spec_of_phases_closed (FsG Pt ℓ) (FsPubG Pt ℓ) primImpl
    (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).pubRed (sessFsQPred ℓ n_red)
    (sessPubQPred ℓ n_red) bPrim _ _ _ Q_init Q_step Q_fin Inv _ rfl
    (by change 6 ≤ numRegs; decide) (by change numRegs ≤ 256; decide)
    hStatic.1 hStatic.2 hTK htI htS htF hTimeSum
    (by dsimp only [Q_init, Q_step, Q_fin]; clear * -; bound_solve)
    (by dsimp only [Q_init, Q_step, Q_fin]; clear * -; bound_solve)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by dsimp only [Q_init, Q_step, Q_fin]; clear * -; bound_solve)
    (fun x => let ⟨hPI, hPS, hPF⟩ := hPhases0 x; ⟨hPI, fun f s h g hp _ => hPS f s h g hp, hPF⟩)

/-- **Unconditional `SessAdv1Spec` for `(dynSessionRAMRedsTight …).fs.pubRed`**
polymorphic over explicit `(hop2PrgParams, hop2PrfParams, xSFig8)`. -/
theorem dynSessionRAMRedsTight_pubRed_sessAdv1Spec {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ) :
    SessAdv1Spec ℓ Pt (FsG Pt ℓ) (FsPubG Pt ℓ)
      (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red)
      (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimePub ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red)
      primImpl
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w
        (pos_of_ramWordWindow hWin) n_red qep q hop2PrgParams hop2PrfParams xSFig8).fs.pubRed
      (sessFsQPred ℓ n_red) (sessPubQPred ℓ n_red) (fun _ _ => True)
      (fun pq => sessAllPrimCap ℓ pq.1) := by
  obtain ⟨k, hk, hEq⟩ := hPtF
  exact dynFsCompiledReds_pubRed_sessAdv1Spec_bPrim hWin hLaw ⟨k, hk, hEq⟩ hℓ hq32 hW
    C encT primImpl (fun pq => sessAllPrimCap ℓ pq.1) (fun _ => le_rfl)
    (shortAnsNonemptyAt_sessAllPrimCap (fun p => (hEq p).trans_le hk))

end PubRedCloser
/-! ## §3. `lWireRed` Tight Runtime Bounds & `SessAdv1Spec` Closers -/

section LWireRedCloser

private abbrev LW_I_R (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (hw0 : 0 < w) :=
  wireOtccaTargetIfaceR ℓ Pt w hw0
private abbrev LW_I_op (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) :=
  withOpQ (LW_I_R ℓ w Pt hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ)) (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (LW_I_R ℓ w Pt hw0))
private abbrev LW_RestL (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] := padRestL ℓ Pt (WireG ℓ) fsCov
private abbrev LW_I_pad (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) :=
  fsPadIface ℓ Pt C encT (WireG ℓ) (LW_I_R ℓ w Pt hw0)
private abbrev LW_EC (ℓ w n_red : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) :=
  asmExtCodeC (O := atomicFsOps ℓ Pt C encT) (fsAdvSampCode ℓ Pt C encT (WireG ℓ) (J := LW_I_R ℓ w Pt hw0) w hw0)
    (wireOtccaQC ℓ Pt C encT w hw0 n_red) concreteCompMapCfmCode
private abbrev LW_σ (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (.list (.prod BV256 .nat)) (.prod .bool .bool)
private abbrev LW_tQ (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .sum (.prod slotAdT PlainT) (.prod slotAdT wireSaltCtT)
private abbrev LW_Lift {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) (LW_I_R ℓ w Pt hw0) Γ t) :=
  liftC (LW_I_R ℓ w Pt hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ)) (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (LW_I_R ℓ w Pt hw0)) c

private def qPredStrongWire (ℓ n_red : ℕ) : (WireG ℓ).Domain → Prop
  | .inl (_, h, m) => (BitCodec.encode h).length + (BitCodec.encode m).length ≤ sessSendMaxSlot ℓ + 328
  | .inr (_, ser, _) => (BitCodec.encode ser).length ≤ sessQueryMaxSlot ℓ n_red

private theorem wireAnsBudget_le_cap_of_strong {ℓ n_red : ℕ} (wq : (WireG ℓ).Domain)
    (hq : qPredStrongWire ℓ n_red wq) :
    wireAnsBudget ℓ wq ≤ (match wq with | .inl _ => fsWireAnsCap ℓ n_red .enc | .inr _ => fsWireAnsCap ℓ n_red .dec) := by
  rcases wq with ⟨ids, h, m⟩ | ⟨ids, ser, tag⟩
  · have hids := encode_ids_len ids
    dsimp only [qPredStrongWire, wireAnsBudget, fsWireAnsCap, sessSendMaxSlot] at hq ⊢
    simp only [encode_sum_inl_len, encode_prod_len, hids]; omega
  · have hids := encode_ids_len ids; have htag : (BitCodec.encode tag).length = 64 := encode_bitVec_length tag
    dsimp only [qPredStrongWire, wireAnsBudget, fsWireAnsCap, sessQueryMaxSlot,
      LinkSlices.sessQueryMaxSlot] at hq ⊢
    simp only [encode_sum_inr_len, encode_prod_len, hids, htag]; omega

private def lwQDomWire (ℓ w n_red : ℕ) {Pt : Type} [BitCodec Pt] [Zero Pt] (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey) :
    ∀ g : (LW_I_pad ℓ w Pt C encT hw0).Tag, ((LW_I_pad ℓ w Pt C encT hw0).dom g).denote → Prop :=
  fun g x => g.isLeft = true ∧
    match g, x with
    | .inl (.inr (.inr g₀)), x₀ =>
        qPredStrongWire ℓ n_red ((wireOtccaSurjR ℓ Pt w hw0).toQ g₀ x₀) ∧
          (BitCodec.encode ((wireOtccaSurjR ℓ Pt w hw0).toQ g₀ x₀)).length ≤ sessQueryMaxWire ℓ n_red
    | _, _ => True

private theorem lWireQ_imp_qDomWire {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    ∀ g x, lWireQ ℓ w n_red hw0 C encT g x → lwQDomWire ℓ w n_red hw0 C encT g x := by
  rintro ((o | ⟨_, hs⟩ | (g₀ : ReductionDsl.OTCCATag)) | _) x hQ
  · exact ⟨rfl, trivial⟩
  · exact nomatch hs
  · refine ⟨rfl, ?_⟩
    cases g₀ with
    | enc =>
      rcases x with ⟨ids, hdr, m⟩; dsimp only [lWireQ] at hQ
      have hids := encode_ids_len (ReductionDsl.fitBytesN 66 ids)
      refine ⟨hQ, ?_⟩
      change (BitCodec.encode (.inl (ReductionDsl.fitBytesN 66 ids, wireSignalHdrOfV hdr, m) : (WireG ℓ).Domain)).length ≤ sessQueryMaxWire ℓ n_red
      simp only [encode_sum_inl_len, encode_prod_len, hids]
      dsimp only [sessSendMaxSlot, sessQueryMaxWire, LinkSlices.sessSendMaxSlot] at hQ ⊢; omega
    | dec =>
      rcases x with ⟨ids, ser, tag⟩; dsimp only [lWireQ] at hQ
      have hids := encode_ids_len (ReductionDsl.fitBytesN 66 ids)
      have htag : (BitCodec.encode tag).length = 64 := encode_bitVec_length tag
      refine ⟨hQ, ?_⟩
      change (BitCodec.encode (.inr (ReductionDsl.fitBytesN 66 ids, ser, tag) : (WireG ℓ).Domain)).length ≤ sessQueryMaxWire ℓ n_red
      simp only [encode_sum_inr_len, encode_prod_len, hids, htag]
      dsimp only [sessQueryMaxSlot, sessQueryMaxWire, LinkSlices.sessQueryMaxSlot] at hQ ⊢; omega
  · exact False.elim hQ

private theorem lIdsRhsExtra_fsEMF0_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    (hw64 : 64 ≤ w) (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) :
    lIdsRhsExtra (pureOpLiftFs ℓ Pt C encT) (fsEMF0 ℓ Pt C encT w) idA idB ≤ 2 ^ 18 := by
  have hSerLen : ∀ ik : IdentityKey, ((atomicPureOps ℓ Pt).eval .idKeySerialize ik).length = 33 :=
    fun ik => by change (0x05#8 :: ik.publicKey.bytes.toList).length = 33; simp [ik.publicKey.bytes.toList_length]
  have hSer : ∀ ik : IdentityKey, (fsEMF0 ℓ Pt C encT w).opX (.inl .idKeySerialize) ik ≤ 55000 := fun ik =>
    (fsEMF0_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT .idKeySerialize rfl ik).trans (by
      dsimp only [compSz, atomicPureOps, ReductionDsl.Ops.ioW, ReductionDsl.AtomicPureOp.dom,
        ReductionDsl.AtomicPureOp.cod, ReductionDsl.AtomicPureOp.cost, ReductionDsl.IdKey,
        ReductionDsl.B, ReductionDsl.Ty.io, ReductionDsl.AtomicSort.io]; rw [hSerLen ik]; omega)
  have hCat : ∀ k1 k2 : IdentityKey, (fsEMF0 ℓ Pt C encT w).opX (.inl (.bytesCat 33 33))
      (((atomicPureOps ℓ Pt).eval .idKeySerialize k1), ((atomicPureOps ℓ Pt).eval .idKeySerialize k2)) ≤ 110000 := fun k1 k2 => by
    have hCatLen : ((atomicPureOps ℓ Pt).eval (.bytesCat 33 33) (((atomicPureOps ℓ Pt).eval .idKeySerialize k1),
        ((atomicPureOps ℓ Pt).eval .idKeySerialize k2))).length = 66 := by
      change (((atomicPureOps ℓ Pt).eval .idKeySerialize k1) ++ ((atomicPureOps ℓ Pt).eval .idKeySerialize k2)).length = 66
      rw [List.length_append, hSerLen k1, hSerLen k2]
    exact (fsEMF0_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT (.bytesCat 33 33) rfl _).trans (by
      dsimp only [compSz, atomicPureOps, ReductionDsl.Ops.ioW, ReductionDsl.AtomicPureOp.dom,
        ReductionDsl.AtomicPureOp.cod, ReductionDsl.AtomicPureOp.cost, ReductionDsl.B,
        ReductionDsl.Ty.io, ReductionDsl.AtomicSort.io]
      rw [hSerLen k1, hSerLen k2, hCatLen]; dsimp only [PNat.val_ofNat]; omega)
  have hA := hSer idA; have hB := hSer idB; have hAB := hCat idA idB; have hBA := hCat idB idA
  change max
    ((0 + (fsEMF0 ℓ Pt C encT w).opX (.inl .idKeySerialize) idA +
      (0 + (fsEMF0 ℓ Pt C encT w).opX (.inl .idKeySerialize) idB)) +
      (fsEMF0 ℓ Pt C encT w).opX (.inl (.bytesCat 33 33)) (((atomicPureOps ℓ Pt).eval .idKeySerialize idA), ((atomicPureOps ℓ Pt).eval .idKeySerialize idB)))
    ((0 + (fsEMF0 ℓ Pt C encT w).opX (.inl .idKeySerialize) idB +
      (0 + (fsEMF0 ℓ Pt C encT w).opX (.inl .idKeySerialize) idA)) +
      (fsEMF0 ℓ Pt C encT w).opX (.inl (.bytesCat 33 33)) (((atomicPureOps ℓ Pt).eval .idKeySerialize idB), ((atomicPureOps ℓ Pt).eval .idKeySerialize idA))) ≤ 2 ^ 18
  omega

private theorem maxLIdsC_reSampC_eq_local {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (f : SampFn I) :
    ∀ {Γ t} (c : Comp (dynExtOps O) I Γ t), maxLIdsC (reSampC f c) = maxLIdsC c := by
  intro _ _ c; induction c <;> simp only [reSampC, maxLIdsC, *] <;> rfl

private theorem maxLIdsE_liftStaticE_local {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ t} (e : Expr O Γ t), maxLIdsE (liftStaticE e) = 0 := by
  intro _ _ e; induction e <;> simp only [liftStaticE, maxLIdsE, *, Nat.mul_zero, Nat.add_zero, max_self]

private theorem maxLIdsC_liftStaticC_local {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ t} (c : Comp O I Γ t), maxLIdsC (liftStaticC c) = 0 := by
  intro _ _ c; induction c <;> simp only [liftStaticC, maxLIdsC, maxLIdsE_liftStaticE_local, *, Nat.mul_zero, Nat.add_zero, max_self]

private theorem maxLIdsE_renameM_local {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ Δ t} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr (dynExtOps O) Γ t), maxLIdsE (e.renameM ξ) = maxLIdsE e := by
  intro Γ Δ t ξ e; induction e generalizing Δ with
  | op o _ ih => rcases o with _ | (_ | _) <;> simp only [Expr.renameM, maxLIdsE, ih]
  | _ => simp only [Expr.renameM, maxLIdsE, *]

private theorem maxLIdsC_renameM_local {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ Δ t} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp (dynExtOps O) I Γ t), maxLIdsC (c.renameM ξ) = maxLIdsC c := by
  intro Γ Δ t ξ c; induction c generalizing Δ <;> simp only [Comp.renameM, maxLIdsC, maxLIdsE_renameM_local, *]

private def srcMaxLIdsE {S : Sig} {O : Ops S} (fOp : O.Op → ℕ) : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 0
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a => srcMaxLIdsE fOp a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .letE a b => srcMaxLIdsE fOp a + srcMaxLIdsE fOp b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b => srcMaxLIdsE fOp c + max (srcMaxLIdsE fOp a) (srcMaxLIdsE fOp b)
  | _, _, .tset c a b => srcMaxLIdsE fOp c + srcMaxLIdsE fOp a + srcMaxLIdsE fOp b
  | _, _, .findB K l p | _, _, .anyB K l p | _, _, .mapB K l p => srcMaxLIdsE fOp l + K * srcMaxLIdsE fOp p
  | _, _, .foldrB K l z f => srcMaxLIdsE fOp l + srcMaxLIdsE fOp z + K * srcMaxLIdsE fOp f
  | _, _, .op o a => srcMaxLIdsE fOp a + fOp o

private def srcMaxLIdsC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (fOp : O.Op → ℕ) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => srcMaxLIdsE fOp e
  | _, _, .bind c k => srcMaxLIdsC fOp c + srcMaxLIdsC fOp k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => srcMaxLIdsE fOp b + max (srcMaxLIdsC fOp c) (srcMaxLIdsC fOp d)
  | _, _, .iter n e body | _, _, .findM n e body | _, _, .anyM n e body | _, _, .mapM n e body => srcMaxLIdsE fOp e + n * srcMaxLIdsC fOp body
  | _, _, .consumeFirstM K l p mk => srcMaxLIdsE fOp l + K * (srcMaxLIdsC fOp p + srcMaxLIdsE fOp mk)
  | _, _, .foldM K l z f => srcMaxLIdsE fOp l + srcMaxLIdsE fOp z + K * srcMaxLIdsC fOp f

private theorem maxLIdsE_compilePureExpr_eq {S₁ : Sig} {O₁ : Ops S₁} {ℓ : ℕ} {Pt : Type}
    {O₂ : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface (atomicSig ℓ Pt) T}
    (M : Computational.Proofs.ReductionDsl.FsAtomicMacros.PureMacroBundle O₁ (dynExtOps O₂) I₁ I₂)
    (fOp : O₁.Op → ℕ) (hOp : ∀ o, maxLIdsE (M.opMacro o) = fOp o) :
    ∀ {Γ t} (e : Expr O₁ Γ t), maxLIdsE (compilePureExpr M e) = srcMaxLIdsE fOp e := by
  intro _ _ e; induction e with
  | op o _ ih => dsimp only [compilePureExpr, maxLIdsE, srcMaxLIdsE, ReductionDsl.Expr.wkTop1]; rw [ih, maxLIdsE_renameM_local, hOp]
  | _ => simp only [compilePureExpr, maxLIdsE, srcMaxLIdsE, *]

private theorem maxLIdsC_compilePureComp_eq {S₁ : Sig} {O₁ : Ops S₁} {ℓ : ℕ} {Pt : Type}
    {O₂ : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface (atomicSig ℓ Pt) T}
    (M : Computational.Proofs.ReductionDsl.FsAtomicMacros.PureMacroBundle O₁ (dynExtOps O₂) I₁ I₂)
    (fOp : O₁.Op → ℕ) (hOp : ∀ o, maxLIdsE (M.opMacro o) = fOp o)
    (hSamp : ∀ s, maxLIdsC (M.sampMacro s) = 0) (hQuery : ∀ g, maxLIdsC (M.queryMacro g) = 0) :
    ∀ {Γ t} (c : Comp O₁ I₁ Γ t), maxLIdsC (compilePureComp M c) = srcMaxLIdsC fOp c := by
  have he := fun {Γ₀ t₀} (e : Expr O₁ Γ₀ t₀) => maxLIdsE_compilePureExpr_eq M fOp hOp e
  intro _ _ c; induction c with
  | sample s a => dsimp only [compilePureComp, maxLIdsC, srcMaxLIdsC, compWkTop1]; rw [he a, maxLIdsC_renameM_local, hSamp s, Nat.add_zero]
  | query g a => dsimp only [compilePureComp, maxLIdsC, srcMaxLIdsC, compWkTop1]; rw [he a, maxLIdsC_renameM_local, hQuery g, Nat.add_zero]
  | ret _ | ite _ _ _ _ _ | caseOpt _ _ _ _ _ | caseSum _ _ _ _ _ | iter _ _ _ _ | findM _ _ _ _ | anyM _ _ _ _ | mapM _ _ _ _ | consumeFirstM _ _ _ _ _ | foldM _ _ _ _ _ =>
    simp only [compilePureComp, maxLIdsC, srcMaxLIdsC, *]
  | bind _ _ _ _ => simp only [compilePureComp, maxLIdsC, srcMaxLIdsC, *]

private def swOpLIdsCnt {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (C : Crypto) (encT : Pt → PublicKey) :
    (swOpsOf (Pt := Pt) ℓ C encT defaultIdOf).Op → ℕ
  | .inr (.inr .idsOf) => 1
  | .inl .enc => maxLIdsE ((lWireMacroBundleExt (Pt := Pt) ℓ C encT).opMacro (.inl .enc))
  | .inl .dec => maxLIdsE ((lWireMacroBundleExt (Pt := Pt) ℓ C encT).opMacro (.inl .dec))
  | .inr (.inl .enc) => maxLIdsE ((lWireMacroBundleExt (Pt := Pt) ℓ C encT).opMacro (.inr (.inl .enc)))
  | .inr (.inl .dec) => maxLIdsE ((lWireMacroBundleExt (Pt := Pt) ℓ C encT).opMacro (.inr (.inl .dec)))
  | _ => 0

private theorem maxLIdsC_fsLWireRedAtomicExt_bounds {ℓ qR : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) :
    let X₀ := fsLWireRedAtomicExt (Pt := Pt) ℓ C encT qR
    maxLIdsC X₀.init = 0 ∧ maxLIdsC X₀.handle ≤ 4 ∧ maxLIdsC X₀.finish = 0 := by
  intro X₀; refine ⟨maxLIdsC_eq_zero_of_noLIds _ rfl, ?_, maxLIdsC_eq_zero_of_noLIds _ rfl⟩
  let M := lWireMacroBundleExt (Pt := Pt) ℓ C encT
  have hOp : ∀ o, maxLIdsE (M.opMacro o) = swOpLIdsCnt (Pt := Pt) (ℓ := ℓ) C encT o := by
    rintro (o1 | o2 | o3)
    · cases o1 with | enc | dec => rfl | _ => exact maxLIdsE_liftStaticE_local _
    · cases o2 with | enc | dec => rfl | _ => exact maxLIdsE_liftStaticE_local _
    · cases o3 with | idsOf => rfl | _ => exact maxLIdsE_liftStaticE_local _
  change maxLIdsC (compilePureComp M (lWireRedProg C clampedProtoSignalCodec ℓ encT defaultIdOf 1 0 qR).handle) ≤ 4
  rw [maxLIdsC_compilePureComp_eq M _ hOp (fun _ => maxLIdsC_liftStaticC_local _) (fun _ => maxLIdsC_liftStaticC_local _)]
  dsimp only [lWireRedProg, lWireEncC,
    lWireDecC, wireSlotE,
    queryWireEncC, queryWireDecC,
    saltOfE, eqSaltE,
    idsOfE, hdrOfE,
    eqHdrE, fitPlainE,
    orE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7,
    srcMaxLIdsC, srcMaxLIdsE, swOpLIdsCnt]; omega

private theorem qFree_opPure_fsTblAdv {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    {ιW : Type} {W : OracleSpec ιW} (C : Crypto) (encT : Pt → PublicKey) (o : AtomicPureOp)
    {Γ} (e : Expr (atomicFsOps ℓ Pt C encT) Γ (o.dom ℓ Pt)) :
    qFree (fsTblAdv ℓ Pt C encT W) (opPure ℓ Pt C encT o e) = qFree (fsTblAdv ℓ Pt C encT W) e := by
  have h : (fsTblAdv ℓ Pt C encT W (.inl o)).isSome = false := rfl
  simp only [opPure, qFree, h, Bool.not_false, Bool.true_and]; rfl

private theorem qFree_saltOfSlotAdExpr {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (encT : Pt → PublicKey) {Γ} (e : Expr (atomicFsOps ℓ Pt C encT) Γ slotAdT) :
    qFree (fsTblAdv ℓ Pt C encT W) (saltOfSlotAdExpr ℓ Pt C encT e) = qFree (fsTblAdv ℓ Pt C encT W) e := rfl
private theorem qFree_fitPlainExpr {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (encT : Pt → PublicKey) {Γ} (e : Expr (atomicFsOps ℓ Pt C encT) Γ (B 32)) :
    qFree (fsTblAdv ℓ Pt C encT W) (fitPlainExpr ℓ Pt C encT e) =
        qFree (fsTblAdv ℓ Pt C encT W) e := qFree_opPure_fsTblAdv C encT .fitPlain e
private theorem qFree_eqSaltExpr {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (encT : Pt → PublicKey) {Γ} (e1 e2 : Expr (atomicFsOps ℓ Pt C encT) Γ BV256) :
    qFree (fsTblAdv ℓ Pt C encT W) (eqSaltExpr ℓ Pt C encT e1 e2) =
        (qFree (fsTblAdv ℓ Pt C encT W) e1 && qFree (fsTblAdv ℓ Pt C encT W) e2) := by
  simp [eqSaltExpr, qFree_opPure_fsTblAdv, qFree]
private theorem qFree_lIdsExpr {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (encT : Pt → PublicKey) (idOf : CryptoGames.Party → IdentityKey) {Γ} (e : Expr (atomicFsOps ℓ Pt C encT) Γ .nat) :
    qFree (fsTblAdv ℓ Pt C encT W) (lIdsExpr ℓ Pt C encT idOf e) = qFree (fsTblAdv ℓ Pt C encT W) e := by
  simp [lIdsExpr, qFree_opPure_fsTblAdv, qFree]
private theorem qFree_eqWireSignalHdrExpr {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (encT : Pt → PublicKey) {Γ} (e1 e2 : Expr (atomicFsOps ℓ Pt C encT) Γ wireSignalHdrT) :
    qFree (fsTblAdv ℓ Pt C encT W) (eqWireSignalHdrExpr ℓ Pt C encT e1 e2) =
        (qFree (fsTblAdv ℓ Pt C encT W) e1 && qFree (fsTblAdv ℓ Pt C encT W) e2) := by
  simp [eqWireSignalHdrExpr, optBytesEqExpr, qFree_opPure_fsTblAdv, Expr.renameM, qFree]

private theorem liftE_eqWireSignalHdrExpr_eq {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ : ℕ} (I0 : Iface (atomicSig ℓ Pt) (unifSpec + WireG ℓ)) (C : Crypto) (encT : Pt → PublicKey) :
    liftE I0 (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ)) (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I0)
      (eqWireSignalHdrExpr ℓ Pt C encT (Γ := [.prod wireSignalHdrT wireSignalHdrT]) (.fst (.var .zero)) (.snd (.var .zero))) =
    .ret (eqWireSignalHdrExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))) :=
  liftE_of_qFree_eq I0 _ _ _ _ rfl

private theorem liftE_lHeaderExpr_eq {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ : ℕ} (I_R : Iface (atomicSig ℓ Pt) (unifSpec + WireG ℓ)) (C : Crypto) (encT : Pt → PublicKey) :
    liftE I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ)) (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)
      (lHeaderExpr ℓ Pt C encT (Γ := [slotAdT]) (.var .zero)) =
    .bind (.ret (.var .zero)) (.bind (.bind (.ret (opPure ℓ Pt C encT (.u8Lit CryptoGames.LibsignalSession.currentVersion) .unit))
      (.bind (.bind (.bind (.ret (.snd (.fst (.snd (.var (.succ .zero))))))
        (.caseOpt (.var .zero) (.ret (pkLitExpr ℓ Pt C encT CryptoGames.Ratchet.LibsignalInst.dummyKey))
          (.bind (.ret (.var .zero)) (.bind (.query (I := withOpQ I_R (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
            (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R)) (Sum.inl ⟨.inr (.inl .ptEncPk), rfl⟩) (.var .zero)) (.ret (.var .zero))))))
        (.bind (.ret (.pair (opPure ℓ Pt C encT .u32OfNat (.sub (.fst (.var (.succ (.succ .zero)))) (.nat 1)))
          (.fst (.snd (.snd (.var (.succ (.succ .zero)))))))) (.ret (.pair (.var (.succ .zero)) (.var .zero)))))
        (.ret (.pair (.var (.succ .zero)) (.var .zero)))))
      (.bind (.ret (.pair (.fst (.snd (.snd (.snd (.var (.succ .zero))))))
        (.snd (.snd (.snd (.snd (.snd (.var (.succ .zero))))))))) (.ret (.pair (.var (.succ .zero)) (.var .zero))))) := by
  dsimp only [lHeaderExpr, liftE, guardQ, qFree, opPure, opPtEncPk, pkLitExpr, fsTblAdv, fsTbl,
    Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum, Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none',
    Computational.Proofs.ReductionDsl.OpQuerySess.ptEncTbl]
  simp only [Option.isSome_none, Option.isSome_some, Option.map_none, Option.map_some, Option.get_some,
    Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_true, Bool.and_false, Bool.false_eq_true,
    ↓reduceDIte, ↓reduceIte, Comp.wk1, Comp.renameM, Expr.renameM]; rfl

private theorem lHeaderExpr_opX_and_post {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n_red : ℕ} (hWin : RAMWordWindow w) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (encT : Pt → PublicKey) (av : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote) (hav : ValFitsW w (aEnc ℓ Pt) slotAdT av) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_op := LW_I_op ℓ w Pt C encT hw0
    let A₀ : AnsPred I_op := fun g x y => fsWirePadA ℓ Pt C encT w hw0 n_red (.inl g) x y
    let EC₀ := unpadEC I_op (LW_RestL ℓ Pt) (LW_EC ℓ w n_red Pt C encT hw0)
    let cHdr := liftE (LW_I_R ℓ w Pt hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
      (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (LW_I_R ℓ w Pt hw0)) (lHeaderExpr ℓ Pt C encT (Γ := [slotAdT]) (.var .zero))
    exactX A₀ (fsEMF0 ℓ Pt C encT w) EC₀ cHdr (.cons av .nil) ≤ 2 ^ 22 ∧
    ∀ hdr ∈ gsupp I_op A₀ (wireEval cHdr (.cons av .nil)), hdr.2.1 = av.2.2.2.1 ∧ hdr.2.2 = av.2.2.2.2.2 := by
  intro hw0 I_op A₀ EC₀ cHdr
  rcases av with ⟨av_i, ⟨av_t, av_opt⟩, av_pub⟩
  have hpk32 : (CryptoVerification.E2E.vecU8 CryptoGames.Ratchet.LibsignalInst.dummyKey.bytes).length = 32 := by
    simp [CryptoVerification.E2E.vecU8, List.Vector.toList_length]
  have hu8 := u8Lit_opX_le (Pt := Pt) (ℓ := ℓ) hWin.1 C encT CryptoGames.LibsignalSession.currentVersion
  have hpb := pbytesLit32_opX_le (Pt := Pt) (ℓ := ℓ) hWin.1 C encT _ hpk32
  have hpk := pkOfPbytes_opX_le (Pt := Pt) (ℓ := ℓ) hWin.1 C encT _ hpk32
  have hu32_1 := u32OfNat_opX_le (Pt := Pt) (ℓ := ℓ) hWin.1 hWin.2 C encT (av_i - 1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hav.1)
  let qComp0 : Comp (atomicFsOps ℓ Pt C encT) I_op [PtT, PtT, .opt PtT, U8, slotAdT, slotAdT] PK :=
    .query (I := I_op) (Sum.inl ⟨.inr (.inl .ptEncPk), rfl⟩) (.var .zero)
  have hcHdr_eq : cHdr = _ := liftE_lHeaderExpr_eq (LW_I_R ℓ w Pt hw0) C encT
  change cHdr = .bind (.ret (.var .zero)) (.bind (.bind (.ret (opPure ℓ Pt C encT (.u8Lit CryptoGames.LibsignalSession.currentVersion) .unit))
      (.bind (.bind (.bind (.ret (.snd (.fst (.snd (.var (.succ .zero))))))
        (.caseOpt (.var .zero) (.ret (pkLitExpr ℓ Pt C encT CryptoGames.Ratchet.LibsignalInst.dummyKey))
          (.bind (.ret (.var .zero)) (.bind qComp0 (.ret (.var .zero))))))
        (.bind (.ret (.pair (opPure ℓ Pt C encT .u32OfNat (.sub (.fst (.var (.succ (.succ .zero)))) (.nat 1)))
          (.fst (.snd (.snd (.var (.succ (.succ .zero)))))))) (.ret (.pair (.var (.succ .zero)) (.var .zero)))))
        (.ret (.pair (.var (.succ .zero)) (.var .zero)))))
      (.bind (.ret (.pair (.fst (.snd (.snd (.snd (.var (.succ .zero))))))
        (.snd (.snd (.snd (.snd (.snd (.var (.succ .zero))))))))) (.ret (.pair (.var (.succ .zero)) (.var .zero))))) at hcHdr_eq
  generalize hqC : qComp0 = qComp at hcHdr_eq; rw [hcHdr_eq]
  have hOpPure : ∀ {Γ} (o : AtomicPureOp) (a : Expr (atomicFsOps ℓ Pt C encT) Γ (o.dom ℓ Pt)) (ρ : Env Γ),
      exprExtra (fsEMF0 ℓ Pt C encT w) (opPure ℓ Pt C encT o a) ρ =
          exprExtra (fsEMF0 ℓ Pt C encT w) a ρ + (fsEMF0 ℓ Pt C encT w).opX (.inl o) (a.eval ρ) := fun _ _ _ => rfl
  refine ⟨?_, ?_⟩
  · dsimp only [exactX, exprExtra, wireEval, Expr.eval, Env.get]
    refine (Nat.add_le_add_left (sSup_image_le _ (2 ^ 22) fun av0 hav0 => ?_) 0).trans (by omega)
    cases mem_gsupp_pure hav0
    rw [hOpPure, show exprExtra (fsEMF0 ℓ Pt C encT w) (.unit : Expr _ _ .unit) _ = 0 from rfl, Nat.zero_add, Nat.add_assoc]
    refine (Nat.add_le_add hu8 (Nat.add_le_add (sSup_image_le _ (2 ^ 21 + 2 ^ 19) fun u8v hu8v => ?_)
      (sSup_image_le _ 0 fun _ _ => (Nat.add_le_add_left (sSup_image_le _ 0 fun _ _ => le_rfl) 0).trans (by omega)))).trans (by omega)
    cases mem_gsupp_pure hu8v
    refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (sSup_image_le _ (2 ^ 21) fun optv hoptv => ?_) 0)
      (sSup_image_le _ (2 ^ 19) fun _ _ => (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left hu32_1 0) 0)
        (sSup_image_le _ 0 fun _ _ => le_rfl)).trans (by omega))) (sSup_image_le _ 0 fun _ _ => le_rfl)).trans (by omega)
    cases mem_gsupp_pure hoptv
    cases av_opt with
    | none =>
      dsimp only [exactX, exprExtra, Option.elim, pkLitExpr, Expr.eval, Env.get]; rw [hOpPure, hOpPure]
      exact (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hpb 0) hpk) 0).trans (by omega)
    | some ptVal =>
      dsimp only [exactX, exprExtra, Option.elim, wireEval, Expr.eval, Env.get]
      refine (Nat.add_le_add_left (Nat.add_le_add_left (sSup_image_le _ (2 ^ 21) fun ptv hpt => ?_) 0) 0).trans (by omega)
      cases mem_gsupp_pure hpt; subst hqC
      have hxq := fsCov_ptEnc_XQ_le (Pt := Pt) (ℓ := ℓ) (n := n_red) hw0 C encT hPtF ptVal
      dsimp only [qComp0, exactX, exprExtra, wireEval, Expr.eval, Env.get, EC₀, unpadEC, LW_EC, asmExtCodeC,
        Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles.mkExtCodeC]
      exact (Nat.add_le_add (show 0 + ((wireOtccaQC ℓ Pt C encT w hw0 n_red).XQ (.inl (.inl ⟨.inr (.inl .ptEncPk), rfl⟩)) ptVal + 6) ≤ 2 ^ 20 by omega)
        (sSup_image_le _ 0 fun _ _ => le_rfl)).trans (by omega)
  · intro hdr hhdr; dsimp only [wireEval, Expr.eval, Env.get] at hhdr
    obtain ⟨_, hav0, h0⟩ := mem_gsupp_bind hhdr; cases mem_gsupp_pure hav0
    obtain ⟨_, _, h1⟩ := mem_gsupp_bind h0
    obtain ⟨_, hp2, h2⟩ := mem_gsupp_bind h1; cases mem_gsupp_pure hp2; cases mem_gsupp_pure h2; exact ⟨rfl, rfl⟩

private theorem lWire_ws_step_helper {ℓ w q rem : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    (hw64 : 64 ≤ w) (C : Crypto) (encT : Pt → PublicKey)
    (salts : List (BitVec 256 × ℕ)) (aborted didEnc : Bool)
    (hReach : lWireReach q (rem + 1) (salts, (aborted, didEnc))) (salt : BitVec 256) :
    let r := Option.elim ((salts.take (fsQ q)).find? (fun x => x.1 == salt))
      (salts.length, (salt, salts.length) :: salts) (fun p => (p.2, salts))
    loopX (fsQ q) salts (fun x => (fsEMF0 ℓ Pt C encT w).opX (.inl .bv256Eq) (x.1, salt)) ≤ fsQ q * 2 ^ 16 ∧
    lWireReach q rem (r.2, (aborted, didEnc)) ∧ lWireReach q rem (r.2, (true, true)) ∧ lWireReach q rem (r.2, (aborted, true)) := by
  intro r
  dsimp only [lWireReach] at hReach
  have hlen_lt : salts.length < fsQ q := by have := hReach.1; omega
  have hloop := loopX_le_mul (fsQ q) salts _ (2 ^ 16) (fun x _ => bv256Eq_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT x.1 salt)
  have hr2 : r.2.length + rem ≤ fsQ q ∧ ∀ u ∈ r.2, u.2 < fsQ q := by
    dsimp only [r]; cases hf : (salts.take (fsQ q)).find? (fun x => x.1 == salt) with
    | none =>
      refine ⟨by simp only [Option.elim, List.length_cons]; have := hReach.1; omega, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hlen_lt
      · exact hReach.2 u hu
    | some p => exact ⟨by simp only [Option.elim]; have := hReach.1; omega, hReach.2⟩
  exact ⟨hloop, hr2, hr2, hr2⟩

section LWireHdrSubIrred
attribute [local irreducible] wireEval exactX gsupp

private theorem lWire_hdr_sub_helper {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n_red : ℕ} (hWin : RAMWordWindow w) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (encT : Pt → PublicKey) {Γ' : List (Ty (atomicSig ℓ Pt))}
    (ξ : ∀ ⦃u⦄, Var [slotAdT] u → Var (slotAdT :: Γ') u) (av : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote)
    (hav : ValFitsW w (aEnc ℓ Pt) slotAdT av) (hξ0 : ξ .zero = .zero) (ρ' : Env (slotAdT :: Γ')) (hρ0 : ρ'.get .zero = av) :
    exactX (fun g x y => fsWirePadA ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red (.inl g) x y) (fsEMF0 ℓ Pt C encT w)
      (unpadEC (LW_I_op ℓ w Pt C encT (pos_of_ramWordWindow hWin)) (LW_RestL ℓ Pt) (LW_EC ℓ w n_red Pt C encT (pos_of_ramWordWindow hWin)))
      ((liftE (LW_I_R ℓ w Pt (pos_of_ramWordWindow hWin)) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
        (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (LW_I_R ℓ w Pt (pos_of_ramWordWindow hWin)))
        (lHeaderExpr ℓ Pt C encT (Γ := [slotAdT]) (.var .zero))).renameM ξ) ρ' ≤ 2 ^ 22 ∧
    ∀ hdr ∈ gsupp (LW_I_op ℓ w Pt C encT (pos_of_ramWordWindow hWin))
        (fun g x y => fsWirePadA ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red (.inl g) x y)
        (wireEval ((liftE (LW_I_R ℓ w Pt (pos_of_ramWordWindow hWin)) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
          (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (LW_I_R ℓ w Pt (pos_of_ramWordWindow hWin)))
          (lHeaderExpr ℓ Pt C encT (Γ := [slotAdT]) (.var .zero))).renameM ξ) ρ'),
      hdr.2.1 = av.2.2.2.1 ∧ hdr.2.2 = av.2.2.2.2.2 := by
  let hw0 := pos_of_ramWordWindow hWin
  let I_op := LW_I_op ℓ w Pt C encT hw0
  let A₀ : AnsPred I_op := fun g x y => fsWirePadA ℓ Pt C encT w hw0 n_red (.inl g) x y
  let EC₀ := unpadEC I_op (LW_RestL ℓ Pt) (LW_EC ℓ w n_red Pt C encT hw0)
  let c0 := liftE (LW_I_R ℓ w Pt hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
    (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (LW_I_R ℓ w Pt hw0)) (lHeaderExpr ℓ Pt C encT (Γ := [slotAdT]) (.var .zero))
  have hξ : ∀ ⦃u⦄ (v : Var [slotAdT] u), ρ'.get (ξ v) = (Env.cons av .nil).get v := by
    intro _ v; cases v with
    | zero => rw [hξ0]; exact hρ0
    | succ v => exact nomatch v
  rw [exactX_renameM_eq A₀ (fsEMF0 ℓ Pt C encT w) EC₀ ξ c0 hξ, wireEval_renameM_eq ξ c0 hξ]
  exact lHeaderExpr_opX_and_post (n_red := n_red) hWin hPtF C encT av hav

private theorem lWire_hdr_sub_post {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n_red : ℕ} (hWin : RAMWordWindow w) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (encT : Pt → PublicKey) {Γ' : List (Ty (atomicSig ℓ Pt))}
    (ξ : ∀ ⦃u⦄, Var [slotAdT] u → Var (slotAdT :: Γ') u) (av : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote)
    (hav : ValFitsW w (aEnc ℓ Pt) slotAdT av) (hξ0 : ξ .zero = .zero) (ρ' : Env (slotAdT :: Γ')) (hρ0 : ρ'.get .zero = av)
    (hdr : wireSignalHdrT.denote)
    (hhdr : hdr ∈ gsupp (LW_I_op ℓ w Pt C encT (pos_of_ramWordWindow hWin))
      (fun g x y => fsWirePadA ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red (.inl g) x y)
      (wireEval ((liftE (LW_I_R ℓ w Pt (pos_of_ramWordWindow hWin)) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
        (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (LW_I_R ℓ w Pt (pos_of_ramWordWindow hWin)))
        (lHeaderExpr ℓ Pt C encT (Γ := [slotAdT]) (.var .zero))).renameM ξ) ρ')) :
    hdr.2.1 = av.2.2.2.1 ∧ hdr.2.2 = av.2.2.2.2.2 :=
  (lWire_hdr_sub_helper (n_red := n_red) hWin hPtF C encT ξ av hav hξ0 ρ' hρ0).2 hdr hhdr

end LWireHdrSubIrred

private theorem exactX_eqWireSignalHdrExpr_le {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] {ℓ w n_red : ℕ} (hw64 : 64 ≤ w) (C : Crypto) (encT : Pt → PublicKey)
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (A : AnsPred I)
    (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I) {Γ}
    (ξ : ∀ ⦃u⦄, Var [wireSignalHdrT.prod wireSignalHdrT] u → Var (wireSignalHdrT.prod wireSignalHdrT :: Γ) u)
    (hξ0 : ξ .zero = .zero) (h1 h2 : (wireSignalHdrT (ℓ := ℓ) (Pt := Pt)).denote)
    (a : ℕ × Header Pt × LibsignalMsgPublicPart)
    (hh2_1 : h2.2.1 = (slotAdV a).2.2.2.1) (hh2_2 : h2.2.2 = (slotAdV a).2.2.2.2.2)
    (hpq9 : 9 * a.2.2.pqmsg.length ≤ sessQueryMaxSlot ℓ n_red)
    (haddr_le : (BitCodec.encode a.2.2.addrs).length ≤ sessQueryMaxSlot ℓ n_red) (ρ : Env Γ) :
    exactX A (fsEMF0 ℓ Pt C encT w) EC
      ((Comp.ret (eqWireSignalHdrExpr ℓ Pt C encT (Expr.var Var.zero).fst (Expr.var Var.zero).snd)).renameM ξ)
      (.cons (h1, h2) ρ) ≤ 6 * sessQueryMaxSlot ℓ n_red + 2 ^ 20 := by
  dsimp only [slotAdV, ReductionDsl.fig8PubAdV, lpubV] at hh2_1 hh2_2
  have hξ : ∀ ⦃u⦄ (v : Var [wireSignalHdrT.prod wireSignalHdrT] u), (Env.cons (h1, h2) ρ).get (ξ v) =
      (Env.cons (h1, h2) .nil).get v := by
    intro _ v; cases v with
    | zero => rw [hξ0]; rfl
    | succ v => exact nomatch v
  rw [exactX_renameM_eq A (fsEMF0 ℓ Pt C encT w) EC ξ _ hξ]
  dsimp only [eqWireSignalHdrExpr, optBytesEqExpr, opPure, ReductionDsl.liftRen, Expr.renameM, exactX]
  simp only [exprExtra, Expr.eval, Env.get]
  have hu8 := u8Eq_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT h1.1.1 h2.1.1
  have hpk := pkEq_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT h1.1.2.1 h2.1.2.1
  have hc1 := u32Eq_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT h1.1.2.2.1 h2.1.2.2.1
  have hc2 := u32Eq_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT h1.1.2.2.2 h2.1.2.2.2
  have hpq := bytesEq32_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT h1.2.1 h2.2.1
  have hpq_w : min h1.2.1.length h2.2.1.length / w ≤ a.2.2.pqmsg.length / 64 := by
    rw [hh2_1]; exact (Nat.div_le_div_right (Nat.min_le_right _ _)).trans (Nat.div_le_div_left hw64 (by decide))
  have hpq_x : (fsEMF0 ℓ Pt C encT w).opX (.inl (.bytesEq 32 32)) (h1.2.1, h2.2.1) ≤ 3 * sessQueryMaxSlot ℓ n_red + 2 ^ 18 + 1377 := by
    have : 576 * (a.2.2.pqmsg.length / 64) ≤ 9 * a.2.2.pqmsg.length := by omega
    omega
  have hopt_x : Option.elim h1.2.2 (Option.elim h2.2.2 0 fun _ => 0) (fun b1 =>
      Option.elim h2.2.2 0 (fun b2 => (fsEMF0 ℓ Pt C encT w).opX (.inl (.bytesEq 32 32)) (b1, b2))) ≤
          3 * sessQueryMaxSlot ℓ n_red + 2 ^ 18 + 1377 := by
    cases h1.2.2 with
    | none => cases h2.2.2 <;> exact Nat.zero_le _
    | some b1 =>
      rw [hh2_2]; cases haddr : a.2.2.addrs with
      | none => exact Nat.zero_le _
      | some b2 =>
        dsimp only [Option.elim]; have had := bytesEq32_opX_le (Pt := Pt) (ℓ := ℓ) hw64 C encT b1 b2
        have hb2_9 : 9 * b2.length ≤ sessQueryMaxSlot ℓ n_red := by
          have hb2_enc : (BitCodec.encode b2).length ≤ (BitCodec.encode a.2.2.addrs).length := by rw [haddr, encode_option_some_len]; omega
          rw [encode_bytes_length] at hb2_enc; omega
        have had_w : min b1.length b2.length / w ≤ b2.length / 64 := (Nat.div_le_div_right (Nat.min_le_right _ _)).trans (Nat.div_le_div_left hw64 (by decide))
        have : 576 * (b2.length / 64) ≤ 9 * b2.length := by omega
        omega
  simp only [zero_add, add_zero]; omega

set_option linter.constructorNameAsVariable false in
private theorem lWire_static_handle_enc_tight_x {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n_red qep q : ℕ}
    (hWin : RAMWordWindow w) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_op := LW_I_op ℓ w Pt C encT hw0
    let A₀ : AnsPred I_op := fun g x y => fsWirePadA ℓ Pt C encT w hw0 n_red (.inl g) x y
    let EC₀ := unpadEC I_op (LW_RestL ℓ Pt) (LW_EC ℓ w n_red Pt C encT hw0)
    let cEnc0 : Comp (atomicFsOps ℓ Pt C encT) I_op [.prod slotAdT PlainT, LW_σ ℓ Pt, LW_tQ ℓ Pt] (.prod (slotOtccaCodec ℓ Pt).R (LW_σ ℓ Pt)) :=
      LW_Lift C encT hw0 (reSampC (fsSampFn ℓ Pt w hw0) (compilePureComp (lWireMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB))
        (lWireEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 0 (fsQ q)
          (Γ := [(Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.slotOtccaCodec Pt ℓ).Q]))))
    ∀ rem (a : ℕ × Header Pt × LibsignalMsgPublicPart) (m : Plain ℓ) (st : (LW_σ ℓ Pt).denote),
      sessSlotQPred ℓ n_red (.inl (a, m)) → lWireReach q (rem + 1) st →
      (∀ v ∈ gsupp I_op A₀ (wireEval cEnc0 (.cons (slotAdV a, m) (.cons (t := LW_σ ℓ Pt) st (.cons (t := LW_tQ ℓ Pt) (.inl (slotAdV a, m)) .nil)))), lWireReach q rem v.2) ∧
      exactX A₀ (fsEMF0 ℓ Pt C encT w) EC₀ cEnc0 (.cons (slotAdV a, m) (.cons (t := LW_σ ℓ Pt) st (.cons (t := LW_tQ ℓ Pt) (.inl (slotAdV a, m)) .nil))) ≤
        705 * n_red + 1300000 * ℓ + 2 ^ 16 * fsQ q + 2 ^ 33 := by
  intro hw0 I_op A₀ EC₀ cEnc0 rem a m st ⟨hqf, hNat60, _⟩ hReach
  let idOf := idsOf idA idB; let E := fsEMF0 ℓ Pt C encT w
  have hval_a : ValFitsW w (aEnc ℓ Pt) slotAdT (slotAdV a) :=
    (valFitsW_slotQenc hWin hℓ hW (.inl (a, m)) hqf (natFieldsFit_slot_of_natFit60 hWin.1 (.inl (a, m)) hNat60)).1
  rcases st with ⟨salts, aborted, didEnc⟩
  have hpub_a := encode_slotAd_pub_le a
  have ha_m_le : (BitCodec.encode a).length + (BitCodec.encode m).length + 1 ≤ sessSendMaxSlot ℓ := by
    dsimp only [BankedSessionSpecs.slotQueryFit, LinkSlices.slotQueryFit,
      sessSendMaxSlot, LinkSlices.sessSendMaxSlot] at hqf ⊢
    simp only [encode_sum_inl_len, encode_prod_len (a, m)] at hqf; omega
  have hqf_hdr : qFree (fsTblAdv ℓ Pt C encT (WireG ℓ)) (lHeaderExpr ℓ Pt C encT (Γ := [slotAdT]) (.var .zero)) = false := rfl
  have hOpt0 : ∀ {α : Type} (o : Option α), o.elim 0 (fun _ => 0) = 0 := fun o => by cases o <;> rfl
  dsimp only [cEnc0, LW_Lift, compilePureComp, compilePureExpr, lWireEncC,
    wireSlotE, queryWireEncC,
    saltOfE, eqSaltE,
    idsOfE, hdrOfE, lWireMacroBundle,
    swOpMacro, compWkTop1,
    mapPureVar, mapPureCtx,
    mapTy, swBaseTy,
    Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.slotOtccaCodec,
    Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.otccaCodec,
    slotAdTy,
    lctTy,
    saltWireOps,
    Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.otccaOps,
    wireOps, ReductionDsl.Ops.sum, Sum.elim,
    wireRedIface,
    wireIface, ReductionDsl.Iface.withSamp,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7, Comp.renameM, Expr.renameM, ReductionDsl.Expr.wkTop1]
  cases didEnc
  · obtain ⟨hloop, _, hR_tt, hR_at⟩ := lWire_ws_step_helper hWin.1 C encT salts aborted false hReach (slotAdV (ℓ := ℓ) a).2.2.2.2.1
    dsimp only [reSampC, liftC, liftE, guardQ, Comp.wk1]
    simp only [qFree_renameM, hqf_hdr, qFree_saltOfSlotAdExpr, qFree_eqSaltExpr, qFree_lIdsExpr, qFree,
      Bool.and_self, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    dsimp only [Comp.wk1, Comp.renameM, Expr.renameM]
    simp only [liftE_renameM_eq]
    simp only [comp_renameM_renameM]
    refine ⟨?_, ?_⟩
    · intro v hv; revert hv
      refine wireEval_ite_cases _ _ _ _ v (fun h => Bool.noConfusion h) fun _ => ?_
      let salt0 := (slotAdV (ℓ := ℓ) a).2.2.2.2.1
      let wsRes := Option.elim ((salts.take (fsQ q)).find? (fun x => x.1 == salt0)) (salts.length, (salt0, salts.length) :: salts) (fun p => (p.2, salts))
      refine of_mem_gsupp_bind_ret A₀ _ _ _ salts v rfl (of_mem_gsupp_bind_ret A₀ _ _ _ salt0 v rfl (of_mem_gsupp_bind_ret A₀ _ _ _ wsRes v (by
        have hbv : ∀ x y, (atomicFsOps ℓ Pt C encT).eval (.inl .bv256Eq) (x, y) = (x == y) := fun _ _ => rfl
        dsimp only [wsRes, salt0, eqSaltExpr, opPure, ReductionDsl.liftRen, Expr.renameM]
        simp only [Expr.eval, Env.get, hbv]
        cases (salts.take (fsQ q)).find? (fun x => x.1 == (slotAdV (ℓ := ℓ) a).2.2.2.2.1) <;> rfl) ?_))
      refine wireEval_ite_cases _ _ _ _ v (fun _ hv3 => by cases mem_gsupp_pure hv3; exact hR_tt) (fun _ hv3 => by
        rw [wireEval_bind] at hv3; obtain ⟨_, _, hv4⟩ := by with_reducible exact mem_gsupp_bind hv3
        rw [wireEval_ret] at hv4; rcases mem_gsupp_pure hv4 with rfl; exact hR_at)
    · have htot_enc : fsQ q * 2 ^ 16 + (2 ^ 14 * ℓ + 2 ^ 30) ≤ 705 * n_red + 1300000 * ℓ + 2 ^ 16 * fsQ q + 2 ^ 33 := by
        clear * - ℓ n_red q; omega
      refine exactX_ite_le A₀ E EC₀ _ _ _ _ _ (fun h => Bool.noConfusion h) fun _ => ?_
      dsimp only [exprExtra]; rw [Nat.zero_add]
      refine exactX_bind_ret_val_le A₀ E EC₀ _ _ _ salts _ rfl rfl (exactX_bind_ret_val_le A₀ E EC₀ _ _ _ (slotAdV (ℓ := ℓ) a).2.2.2.2.1 _ rfl rfl ?_)
      refine (exactX_bind_ret_add_le A₀ E EC₀ _ _ _ (fsQ q * 2 ^ 16) (2 ^ 14 * ℓ + 2 ^ 30) ?_ ?_).trans htot_enc
      · dsimp only [eqSaltExpr, opPure, ReductionDsl.liftRen, Expr.renameM]
        simp only [exprExtra, Expr.eval, Env.get, zero_add]
        rw [hOpt0, Nat.add_zero]
        exact hloop
      · refine exactX_ite_le A₀ E EC₀ _ _ _ _ _ (fun _ => by dsimp only [exactX, exprExtra]; exact Nat.zero_le _) fun _ => ?_
        dsimp only [exprExtra]; rw [Nat.zero_add]; dsimp only [exactX]
        refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (by dsimp only [lIdsExpr, opPure, ReductionDsl.liftRen, Expr.renameM]; simp only [exprExtra, Expr.eval, zero_add]
              exact max_le (bytesLit66_opX_le (Pt := Pt) (ℓ := ℓ) hWin.1 C encT _ (List.Vector.toList_length _))
                (bytesLit66_opX_le (Pt := Pt) (ℓ := ℓ) hWin.1 C encT _ (List.Vector.toList_length _)))
          (sSup_image_le _ (2 ^ 22) fun ids hids => ?_))
          (sSup_image_le _ (2 ^ 13 * ℓ + 2 ^ 29) fun qx hqx => ?_)) (sSup_image_le _ 0 fun rOut _ => ?_)).trans (by clear * - ℓ; omega)
        · cases mem_gsupp_pure hids; dsimp only [exactX, exprExtra, wireEval, Expr.eval, Env.get]
          refine le_of_le_of_eq (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (sSup_image_le _ (2 ^ 22) fun av1 hav1 => by
            cases mem_gsupp_pure hav1
            exact (lWire_hdr_sub_helper (n_red := n_red) hWin hPtF C encT _ (slotAdV a) hval_a rfl _ rfl).1) 0)
            (sSup_image_le _ 0 fun _ _ => le_of_le_of_eq (Nat.add_le_add_left (sSup_image_le _ 0 fun _ _ => le_rfl) 0) rfl))
            (sSup_image_le _ 0 fun _ _ => le_rfl)) (by rw [Nat.zero_add, Nat.add_zero])
        · rw [wireEval_bind] at hqx; obtain ⟨ids, _, hqx1⟩ := by with_reducible exact mem_gsupp_bind hqx
          rw [wireEval_bind] at hqx1; obtain ⟨p2, hp2, hqx2⟩ := by with_reducible exact mem_gsupp_bind hqx1
          rw [wireEval_ret] at hqx2; have hqx2_eq : qx = (ids, p2) := mem_gsupp_pure hqx2
          rw [wireEval_bind] at hp2; obtain ⟨hdr, hhdr, hp2'⟩ := by with_reducible exact mem_gsupp_bind hp2
          rw [wireEval_bind] at hhdr; obtain ⟨av1, hav1, hhdr'⟩ := by with_reducible exact mem_gsupp_bind hhdr
          have hav1_eq : av1 = slotAdV a := mem_gsupp_pure hav1
          have hav1_get : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} (ρ' : Env Γ'), (Env.cons av1 ρ').get .zero =
              slotAdV a := fun _ => hav1_eq
          have hhdr_eq : hdr.2.1 = (slotAdV a).2.2.2.1 ∧ hdr.2.2 = (slotAdV a).2.2.2.2.2 := by
            with_reducible exact lWire_hdr_sub_post (n_red := n_red) hWin hPtF C encT _ (slotAdV a) hval_a rfl (Env.cons av1 _) (hav1_get _) hdr hhdr'
          rw [wireEval_bind] at hp2'; obtain ⟨m1, hm1, hp2''⟩ := by with_reducible exact mem_gsupp_bind hp2'
          have hm1_len : (BitCodec.encode m1).length =
              (BitCodec.encode m).length := congrArg (fun x => (BitCodec.encode x).length) (mem_gsupp_pure hm1)
          rw [wireEval_ret] at hp2''
          have hqx_val : qx = (ids, (hdr, m1)) := hqx2_eq.trans (congrArg (Prod.mk ids) (mem_gsupp_pure hp2''))
          have hLiftQ : ∀ {Γ} (g : (LW_I_R ℓ w Pt hw0).Tag) (x : ((LW_I_R ℓ w Pt hw0).dom g).denote) (ρ : Env Γ),
              exactX A₀ E EC₀ (.query (I := I_op) (.inr (.inr g)) (.var .zero)) (.cons x ρ) =
                0 + ((wireOtccaQC ℓ Pt C encT w hw0 n_red).XQ (.inl (.inr (.inr g))) x + 6) := fun _ _ _ => rfl
          erw [hLiftQ (g := .enc) qx]; rw [hqx_val]
          have hlen_hdr : (BitCodec.encode (wireSignalHdrOfV hdr)).length =
              328 + (BitCodec.encode a.2.2.pqmsg).length + (BitCodec.encode a.2.2.addrs).length := by
            have hs := encode_signalHeader_len (wireSignalHdrOfV hdr)
            change _ = 328 + (BitCodec.encode hdr.2.1).length + (BitCodec.encode hdr.2.2).length at hs
            rw [hhdr_eq.1, hhdr_eq.2] at hs
            exact hs
          have hxq := wireQC_XQ_enc_le (Pt := Pt) (ℓ := ℓ) (n := n_red) hw0 C encT (ids, (hdr, m1))
          dsimp only [sessSendMaxSlot, fsWireAnsCap, LinkSlices.sessSendMaxSlot] at ha_m_le hxq ⊢; omega
        · simp only [exprExtra, Expr.eval, Env.get]; cases rOut <;> exact le_rfl
  · dsimp only [reSampC, liftC, liftE, guardQ, Comp.wk1]
    simp only [qFree_renameM, hqf_hdr, qFree_saltOfSlotAdExpr, qFree_eqSaltExpr, qFree_lIdsExpr, qFree,
      Bool.and_self, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    dsimp only [Comp.wk1, Comp.renameM, Expr.renameM]
    exact ⟨fun v hv => wireEval_ite_cases _ _ _ _ v (fun _ hv' => by cases mem_gsupp_pure hv'; dsimp only [lWireReach] at hReach; simp only [lWireReach, Expr.eval, Env.get]; exact ⟨by have := hReach.1; omega, hReach.2⟩) (fun h => Bool.noConfusion h) hv,
      exactX_ite_le A₀ E EC₀ _ _ _ _ _ (fun _ => by simp only [exactX, exprExtra]; exact Nat.zero_le _) (fun h => Bool.noConfusion h)⟩

set_option linter.constructorNameAsVariable false in
private theorem lWire_static_handle_dec_tight_x {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n_red qep q : ℕ}
    (hWin : RAMWordWindow w) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_op := LW_I_op ℓ w Pt C encT hw0
    let A₀ : AnsPred I_op := fun g x y => fsWirePadA ℓ Pt C encT w hw0 n_red (.inl g) x y
    let EC₀ := unpadEC I_op (LW_RestL ℓ Pt) (LW_EC ℓ w n_red Pt C encT hw0)
    let cDec0 : Comp (atomicFsOps ℓ Pt C encT) I_op [.prod slotAdT wireSaltCtT, LW_σ ℓ Pt, LW_tQ ℓ Pt] (.prod (slotOtccaCodec ℓ Pt).R (LW_σ ℓ Pt)) :=
      LW_Lift C encT hw0 (reSampC (fsSampFn ℓ Pt w hw0) (compilePureComp (lWireMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB))
        (lWireDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 0 (fsQ q)
          (Γ := [(Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.slotOtccaCodec Pt ℓ).Q]))))
    ∀ rem (a : ℕ × Header Pt × LibsignalMsgPublicPart) (ct : CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32) (st : (LW_σ ℓ Pt).denote),
      sessSlotQPred ℓ n_red (.inr (a, ct)) → lWireReach q (rem + 1) st →
      (∀ v ∈ gsupp I_op A₀ (wireEval cDec0 (.cons (slotAdV a, wireSaltCtV ct) (.cons (t := LW_σ ℓ Pt) st (.cons (t := LW_tQ ℓ Pt) (.inr (slotAdV a, wireSaltCtV ct)) .nil)))), lWireReach q rem v.2) ∧
      exactX A₀ (fsEMF0 ℓ Pt C encT w) EC₀ cDec0 (.cons (slotAdV a, wireSaltCtV ct) (.cons (t := LW_σ ℓ Pt) st (.cons (t := LW_tQ ℓ Pt) (.inr (slotAdV a, wireSaltCtV ct)) .nil))) ≤
        705 * n_red + 1300000 * ℓ + 2 ^ 16 * fsQ q + 2 ^ 33 := by
  intro hw0 I_op A₀ EC₀ cDec0 rem a ct st ⟨hqf, hNat60, _⟩ hReach
  rcases ct with ⟨⟨ser, tag⟩, ctSalt⟩; rcases st with ⟨salts, aborted, didEnc⟩
  let idOf := idsOf idA idB; let E := fsEMF0 ℓ Pt C encT w
  have hval_a : ValFitsW w (aEnc ℓ Pt) slotAdT (slotAdV a) :=
    (valFitsW_slotQenc hWin hℓ hW (.inr (a, ((ser, tag), ctSalt))) hqf (natFieldsFit_slot_of_natFit60 hWin.1 (.inr (a, ((ser, tag), ctSalt))) hNat60)).1
  have hpub_a := encode_slotAd_pub_le a
  have hdec_parts : (BitCodec.encode a).length + (BitCodec.encode ser).length + 1 ≤ sessQueryMaxSlot ℓ n_red := by
    dsimp only [BankedSessionSpecs.slotQueryFit, LinkSlices.slotQueryFit,
      sessQueryMaxSlot, LinkSlices.sessQueryMaxSlot] at hqf ⊢
    simp only [encode_sum_inr_len, encode_prod_len (a, ((ser, tag), ctSalt)), encode_prod_len ((ser,
      tag), ctSalt), encode_prod_len (ser, tag)] at hqf
    omega
  obtain ⟨hloop, hR_dec, _, _⟩ := lWire_ws_step_helper hWin.1 C encT salts aborted didEnc hReach (slotAdV (ℓ := ℓ) a).2.2.2.2.1
  have hbvX := bv256Eq_opX_le (Pt := Pt) (ℓ := ℓ) hWin.1 C encT (salt32V ctSalt) (slotAdV (ℓ := ℓ) a).2.2.2.2.1
  have hqf_hdr : qFree (fsTblAdv ℓ Pt C encT (WireG ℓ)) (lHeaderExpr ℓ Pt C encT (Γ := [slotAdT]) (.var .zero)) = false := rfl
  have hOpt0 : ∀ {α : Type} (o : Option α), o.elim 0 (fun _ => 0) = 0 := fun o => by cases o <;> rfl
  dsimp only [cDec0, LW_Lift, compilePureComp, compilePureExpr, lWireDecC,
    wireSlotE, queryWireDecC,
    saltOfE, eqSaltE,
    idsOfE, hdrOfE,
    eqHdrE, fitPlainE,
    orE, lWireMacroBundle,
    swOpMacro, compWkTop1,
    mapPureVar, mapPureCtx,
    mapTy, swBaseTy,
    Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.slotOtccaCodec,
    Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.otccaCodec,
    slotAdTy,
    lctTy,
    saltWireOps,
    Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.otccaOps,
    wireOps, ReductionDsl.Ops.sum, Sum.elim,
    wireRedIface,
    wireIface, ReductionDsl.Iface.withSamp,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7, Comp.renameM, Expr.renameM, ReductionDsl.Expr.wkTop1]
  dsimp only [reSampC, liftC, liftE, guardQ, Comp.wk1]
  simp only [qFree_renameM, hqf_hdr, qFree_saltOfSlotAdExpr, qFree_eqSaltExpr, qFree_lIdsExpr,
    qFree_eqWireSignalHdrExpr, qFree_fitPlainExpr, qFree, Bool.and_self, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  dsimp only [Comp.wk1, Comp.renameM, Expr.renameM]
  simp only [liftE_renameM_eq, liftE_eqWireSignalHdrExpr_eq]
  simp only [comp_renameM_renameM]
  refine ⟨?_, ?_⟩
  · intro v hv; revert hv
    refine wireEval_ite_cases _ _ _ _ v (fun _ hv => by cases mem_gsupp_pure hv; dsimp only [lWireReach] at hReach; simp only [lWireReach, Expr.eval, Env.get]; exact ⟨by have := hReach.1; omega, hReach.2⟩) fun _ => ?_
    let salt0 := (slotAdV (ℓ := ℓ) a).2.2.2.2.1
    let wsRes := Option.elim ((salts.take (fsQ q)).find? (fun x => x.1 == salt0)) (salts.length, (salt0, salts.length) :: salts) (fun p => (p.2, salts))
    refine of_mem_gsupp_bind_ret A₀ _ _ _ salts v rfl (of_mem_gsupp_bind_ret A₀ _ _ _ salt0 v rfl (of_mem_gsupp_bind_ret A₀ _ _ _ wsRes v (by
      have hbv : ∀ x y, (atomicFsOps ℓ Pt C encT).eval (.inl .bv256Eq) (x, y) = (x == y) := fun _ _ => rfl
      dsimp only [wsRes, salt0, eqSaltExpr, opPure, ReductionDsl.liftRen, Expr.renameM]
      simp only [Expr.eval, Env.get, hbv]
      cases (salts.take (fsQ q)).find? (fun x => x.1 == (slotAdV (ℓ := ℓ) a).2.2.2.2.1) <;> rfl) ?_))
    refine wireEval_ite_cases _ _ _ _ v (fun _ hv3 =>
      of_mem_gsupp_bind_any A₀ _ _ _ v (fun _ hv4 => of_mem_gsupp_bind_any A₀ _ _ _ v (fun _ hv5 =>
        of_mem_gsupp_bind_ret A₀ _ _ _ (wsRes.2, (aborted, didEnc)) v rfl (fun hv6 => by cases mem_gsupp_pure hv6; exact hR_dec) hv5) hv4) hv3)
      (fun _ hv3 => by cases mem_gsupp_pure hv3; exact hR_dec)
  · let xQ := 97 * (530 + sessQueryMaxSlot ℓ n_red + 64) + 67 * fsWireAnsCap ℓ n_red .dec + 2 ^ 18 + 6
    let xPost := 2 ^ 22 + (6 * sessQueryMaxSlot ℓ n_red + 2 ^ 20) + (5 * fsWireAnsCap ℓ n_red .dec + 100 * ℓ + 2 ^ 16)
    have htot : 2 ^ 16 + (fsQ q * 2 ^ 16 + (2 ^ 19 + xQ + xPost)) ≤ 705 * n_red + 1300000 * ℓ + 2 ^ 16 * fsQ q + 2 ^ 33 := by
      dsimp only [xQ, xPost, fsWireAnsCap, sessQueryMaxSlot, LinkSlices.sessQueryMaxSlot]; omega
    refine exactX_ite_le A₀ E EC₀ _ _ _ _ _
      (fun _ => (Nat.add_le_add (by dsimp only [eqSaltExpr, saltOfSlotAdExpr, opPure, ReductionDsl.liftRen, Expr.renameM]; simp only [exprExtra, Expr.eval, Env.get, zero_add]; exact max_le (Nat.zero_le _) hbvX)
        (by simp only [exactX, exprExtra]; exact le_rfl)).trans (Nat.le_trans (by decide : 2 ^ 16 + 0 ≤ 2 ^ 33) (Nat.le_add_left _ _)))
      (fun _ => (Nat.add_le_add (by dsimp only [eqSaltExpr, saltOfSlotAdExpr, opPure, ReductionDsl.liftRen, Expr.renameM]; simp only [exprExtra, Expr.eval, Env.get, zero_add]; exact max_le (Nat.zero_le _) hbvX) ?_).trans htot)
    refine exactX_bind_ret_val_le A₀ E EC₀ _ _ _ salts _ rfl rfl (exactX_bind_ret_val_le A₀ E EC₀ _ _ _ (slotAdV (ℓ := ℓ) a).2.2.2.2.1 _ rfl rfl ?_)
    refine exactX_bind_ret_add_any_le A₀ E EC₀ _ _ _ (fsQ q * 2 ^ 16) (2 ^ 19 + xQ + xPost)
      (by dsimp only [eqSaltExpr, opPure, ReductionDsl.liftRen, Expr.renameM]; simp only [exprExtra, Expr.eval, Env.get, zero_add]; rw [hOpt0, Nat.add_zero]; exact hloop)
      fun _ => exactX_ite_le A₀ E EC₀ _ _ _ _ _ (fun _ => ?_) (fun _ => Nat.zero_le _)
    dsimp only [exprExtra]; rw [Nat.zero_add]
    refine (exactX_bind_le A₀ E EC₀ _ _ _ (2 ^ 19 + xQ) xPost ?_ fun rOut hrOut => ?_).trans (by rw [Nat.add_assoc])
    · refine exactX_bind_le A₀ E EC₀ _ _ _ (2 ^ 19) xQ
        (by dsimp only [exactX, lIdsExpr, opPure, ReductionDsl.liftRen, Expr.renameM]; simp only [exprExtra, Expr.eval, zero_add]
            exact max_le (bytesLit66_opX_le (Pt := Pt) (ℓ := ℓ) hWin.1 C encT _ (List.Vector.toList_length _))
              (bytesLit66_opX_le (Pt := Pt) (ℓ := ℓ) hWin.1 C encT _ (List.Vector.toList_length _)))
        fun qx hqx => ?_
      rcases qx with ⟨ids, qx2⟩; have hqx2 : qx2 = (ser, tag) := congrArg Prod.snd (mem_gsupp_pure hqx); subst qx2
      have hLiftQ : ∀ {Γ} (g : (LW_I_R ℓ w Pt hw0).Tag) (x : ((LW_I_R ℓ w Pt hw0).dom g).denote) (ρ : Env Γ),
          exactX A₀ E EC₀ (.query (I := I_op) (.inr (.inr g)) (.var .zero)) (.cons x ρ) =
            0 + ((wireOtccaQC ℓ Pt C encT w hw0 n_red).XQ (.inl (.inr (.inr g))) x + 6) := fun _ _ _ => rfl
      erw [hLiftQ (g := .dec) (ids, (ser, tag))]
      have hxq := wireQC_XQ_dec_le (Pt := Pt) (ℓ := ℓ) (n := n_red) hw0 C encT (ids, (ser, tag))
      dsimp only [xQ, sessQueryMaxSlot, LinkSlices.sessQueryMaxSlot] at hdec_parts hxq ⊢; omega
    · obtain ⟨qx, _, hrOut'⟩ := mem_gsupp_bind hrOut
      have hA_dec : fsWirePadA ℓ Pt C encT w hw0 n_red (.inl (.inr (.inr .dec))) qx rOut :=
        gsupp_query_inr_subset A₀ (.inr (.inr .dec)) qx hrOut'
      refine (exactX_bind_le A₀ E EC₀ _ _ _ xPost 0 ?_ fun _ _ => exactX_bind_ret_le A₀ E EC₀ _ _ _ 0 rfl (Nat.zero_le _)).trans (Nat.add_zero _).le
      refine exactX_bind_ret_sfx_le A₀ E EC₀ _ _ _ xPost (exactX_bind_ret_le A₀ E EC₀ _ _ _ xPost rfl ?_) (fun _ => rfl)
      refine exactX_caseOpt_le A₀ E EC₀ _ _ _ _ xPost rfl (fun _ => Nat.zero_le _) fun v hv => ?_
      rcases rOut with _ | ⟨hdr, raw⟩; · cases hv
      cases hv
      have hlay := wireOtcca_ans_layEnc (ℓ := ℓ) (Pt := Pt) .dec qx (some (hdr, raw))
      dsimp only [fsWirePadA] at hA_dec; rw [hlay] at hA_dec
      change (true :: (BitCodec.encode (wireSignalHdrOfV hdr) ++ BitCodec.encode raw)).length ≤ fsWireAnsCap ℓ n_red .dec at hA_dec
      simp only [List.length_cons, List.length_append] at hA_dec
      have hraw9 : 9 * raw.length ≤ fsWireAnsCap ℓ n_red .dec := by
        have hraw_le : (BitCodec.encode raw).length ≤ fsWireAnsCap ℓ n_red .dec := by omega
        rw [encode_bytes_length] at hraw_le; omega
      have hpq9 : 9 * a.2.2.pqmsg.length ≤ sessQueryMaxSlot ℓ n_red := by
        have h1 : (BitCodec.encode a.2.2.pqmsg).length ≤ sessQueryMaxSlot ℓ n_red := by omega
        rw [encode_bytes_length] at h1; omega
      refine exactX_bind_le A₀ E EC₀ _ _ _ (2 ^ 22 + (6 * sessQueryMaxSlot ℓ n_red + 2 ^ 20))
        (5 * fsWireAnsCap ℓ n_red .dec + 100 * ℓ + 2 ^ 16) ?_ fun _ _ => ?_
      · refine exactX_bind_le A₀ E EC₀ _ _ _ (2 ^ 22) (6 * sessQueryMaxSlot ℓ n_red + 2 ^ 20)
          (exactX_bind_ret_le A₀ E EC₀ _ _ _ (2 ^ 22) rfl (exactX_bind_ret_sfx_le A₀ E EC₀ _ _ _ (2 ^ 22)
            (exactX_bind_ret_le A₀ E EC₀ _ _ _ (2 ^ 22) rfl (lWire_hdr_sub_helper (n_red := n_red) hWin hPtF C encT _ (slotAdV a) hval_a rfl _ rfl).1) (fun _ => rfl)))
          fun prHdr hprHdr => ?_
        rw [wireEval_bind] at hprHdr; obtain ⟨h1, hh1, hpr1⟩ := by with_reducible exact mem_gsupp_bind hprHdr
        have hh1_eq : h1 = hdr := mem_gsupp_pure hh1
        rw [wireEval_bind] at hpr1; obtain ⟨h2, hh2, hpr2⟩ := by with_reducible exact mem_gsupp_bind hpr1
        rw [wireEval_bind] at hh2; obtain ⟨av1, hav1, hh2'⟩ := by with_reducible exact mem_gsupp_bind hh2
        have hav1_eq : av1 = slotAdV a := mem_gsupp_pure hav1
        have hav1_get : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} (ρ' : Env Γ'), (Env.cons av1 ρ').get .zero = slotAdV a := fun _ => hav1_eq
        have hh2_eq : h2.2.1 = (slotAdV a).2.2.2.1 ∧ h2.2.2 = (slotAdV a).2.2.2.2.2 := by
          with_reducible exact lWire_hdr_sub_post (n_red := n_red) hWin hPtF C encT _ (slotAdV a) hval_a rfl (Env.cons av1 _) (hav1_get _) h2 hh2'
        rw [wireEval_ret] at hpr2; rw [mem_gsupp_pure hpr2, hh1_eq]
        exact exactX_eqWireSignalHdrExpr_le hWin.1 C encT A₀ EC₀ _ rfl hdr h2 a hh2_eq.1 hh2_eq.2 hpq9 (by omega) _
      · refine exactX_ite_le A₀ E EC₀ _ _ _ _ _ (fun _ => ?_) (fun _ => Nat.zero_le _)
        have hfp := fitPlain_opX_le (Pt := Pt) (ℓ := ℓ) hWin.1 C encT raw
        have : 288 * (raw.length / 32) ≤ 9 * raw.length := by omega
        have : (raw.length + 31) / 32 ≤ raw.length / 32 + 1 := by omega
        have : 1377 * (2 * (ℓ / 32)) ≤ 100 * ℓ := by omega
        change 0 + (0 + (0 + (fsEMF0 ℓ Pt C encT w).opX (.inl .fitPlain) raw)) ≤ _; omega

private theorem wireEval_caseSum_v1_inl {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {σ a b r : Ty S} (c1 : Comp O I [a, σ, .sum a b] r) (c2 : Comp O I [b, σ, .sum a b] r)
    (st : σ.denote) (qx : a.denote) :
    wireEval (Comp.caseSum (.var (.succ .zero)) c1 c2) (.cons st (.cons (t := .sum a b) (.inl qx) .nil)) =
      wireEval c1 (.cons qx (.cons st (.cons (t := .sum a b) (.inl qx) .nil))) := rfl

private theorem exactX_caseSum_v1_inl {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {σ a b r : Ty S} (c1 : Comp O I [a, σ, .sum a b] r) (c2 : Comp O I [b, σ, .sum a b] r)
    (st : σ.denote) (qx : a.denote) :
    exactX A E EC (Comp.caseSum (.var (.succ .zero)) c1 c2) (.cons st (.cons (t := .sum a b) (.inl qx) .nil)) =
      exactX A E EC c1 (.cons qx (.cons st (.cons (t := .sum a b) (.inl qx) .nil))) := Nat.zero_add _

private theorem wireEval_caseSum_v1_inr {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {σ a b r : Ty S} (c1 : Comp O I [a, σ, .sum a b] r) (c2 : Comp O I [b, σ, .sum a b] r)
    (st : σ.denote) (qy : b.denote) :
    wireEval (Comp.caseSum (.var (.succ .zero)) c1 c2) (.cons st (.cons (t := .sum a b) (.inr qy) .nil)) =
      wireEval c2 (.cons qy (.cons st (.cons (t := .sum a b) (.inr qy) .nil))) := rfl

private theorem exactX_caseSum_v1_inr {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {σ a b r : Ty S} (c1 : Comp O I [a, σ, .sum a b] r) (c2 : Comp O I [b, σ, .sum a b] r)
    (st : σ.denote) (qy : b.denote) :
    exactX A E EC (Comp.caseSum (.var (.succ .zero)) c1 c2) (.cons st (.cons (t := .sum a b) (.inr qy) .nil)) =
      exactX A E EC c2 (.cons qy (.cons st (.cons (t := .sum a b) (.inr qy) .nil))) := Nat.zero_add _

private theorem lWire_static_init_fin_x {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n_red q : ℕ}
    (hWin : RAMWordWindow w) (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_pad := LW_I_pad ℓ w Pt C encT hw0
    let A := fsWirePadA ℓ Pt C encT w hw0 n_red
    let E := fsEMF0 ℓ Pt C encT w
    let EC := LW_EC ℓ w n_red Pt C encT hw0
    let RL0 := fsLiftRest1 ℓ Pt C encT (WireG ℓ) (LW_I_R ℓ w Pt hw0) (reSampR (fsSampFn ℓ Pt w hw0) (fsLWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q)))
    exactX A E EC RL0.init (.cons () .nil) = 0 ∧
    (∀ (st : (LW_σ ℓ Pt).denote) b, exactX A E EC RL0.finish (.cons st (.cons b .nil)) ≤ 6) ∧
    (∀ v ∈ gsupp I_pad A (wireEval RL0.init (.cons () .nil)), lWireReach q (fsQ q) v.2) := by
  intro hw0 I_pad A E EC RL0
  have hInit0 : RL0.init = .ret (.pair .unit (.pair .nil (.pair (.bool false) (.bool false)))) := rfl
  refine ⟨by rw [hInit0]; rfl, ?_, fun v hv => by rw [hInit0] at hv; cases mem_gsupp_pure (I := I_pad) (A := A) hv; exact ⟨by change 0 + fsQ q ≤ fsQ q; omega, fun _ h => by cases h⟩⟩
  intro st b
  have hFinEq : RL0.finish = .ite (.ite (.fst (.snd (.var .zero))) (.bool true) (.and (.not (.snd (.snd (.var .zero)))) (.not (.eqN (.nat 0) (.nat 0)))))
      (.bind (.ret .unit) (.sample (I := I_pad) ReductionDsl.UniformSamplerTag.bool .unit)) (.ret (.var (.succ .zero))) := rfl
  rw [hFinEq]; dsimp only [exactX, exprExtra, wireEval]; split_ifs
  · have hxs : (fsAdvSampCode ℓ Pt C encT (WireG ℓ) (J := LW_I_R ℓ w Pt hw0) w hw0).XS (ReductionDsl.UniformSamplerTag.bool : I_pad.smp.Samp) () = 0 :=
      Computational.Proofs.WordRAM.Compile.UnifSampRand.unifSampCodeR_XS (I := I_pad)
        (Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic.atomicBaseRand ℓ Pt w hw0) rfl ReductionDsl.UniformSamplerTag.bool ()
    simp only [max_self, zero_add]
    exact sSup_image_le _ 6 fun _ _ => by dsimp only [exactX, exprExtra, EC, LW_EC, asmExtCodeC, Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles.mkExtCodeC, Expr.eval]; rw [hxs]
  · exact Nat.zero_le _

section LWireStaticTightIrred
attribute [local irreducible] wireEval exactX gsupp

private theorem lWire_static_handle_tight_x {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n_red qep q : ℕ}
    (hWin : RAMWordWindow w) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_pad := LW_I_pad ℓ w Pt C encT hw0
    let _ := padDomCodec ℓ Pt C encT (WireG ℓ) (LW_I_R ℓ w Pt hw0) (wireOtccaSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (WireG ℓ) (LW_I_R ℓ w Pt hw0) (wireOtccaSurjR ℓ Pt w hw0)
    let A := fsWirePadA ℓ Pt C encT w hw0 n_red
    let E := fsEMF0 ℓ Pt C encT w
    let EC := LW_EC ℓ w n_red Pt C encT hw0
    let RL0 := fsLiftRest1 ℓ Pt C encT (WireG ℓ) (LW_I_R ℓ w Pt hw0) (reSampR (fsSampFn ℓ Pt w hw0) (fsLWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q)))
    exactX A E EC RL0.init (.cons () .nil) = 0 ∧
    (∀ (st : (LW_σ ℓ Pt).denote) b, exactX A E EC RL0.finish (.cons st (.cons b .nil)) ≤ 6) ∧
    (∀ rem t (st : (LW_σ ℓ Pt).denote), sessSlotQPred ℓ n_red t → lWireReach q (rem + 1) st →
      (∀ v ∈ gsupp I_pad A (wireEval RL0.handle (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))), lWireReach q rem v.2) ∧
      exactX A E EC RL0.handle (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ≤
          705 * n_red + 1300000 * ℓ + 2 ^ 16 * fsQ q + 2 ^ 33) ∧
    (∀ v ∈ gsupp I_pad A (wireEval RL0.init (.cons () .nil)), lWireReach q (fsQ q) v.2) := by
  intro hw0 I_pad _ _ A E EC RL0
  obtain ⟨hInitX, hFinX, hInitR⟩ := lWire_static_init_fin_x (n_red := n_red) (q := q) hWin C idA idB encT
  refine ⟨hInitX, hFinX, ?_, hInitR⟩
  let I_op := LW_I_op ℓ w Pt C encT hw0; let restL := LW_RestL ℓ Pt
  let A₀ : AnsPred I_op := fun g x y => A (.inl g) x y; let EC₀ := unpadEC I_op restL EC
  intro rem t st hQt hReach
  let cHdl : Comp (atomicFsOps ℓ Pt C encT) I_op [LW_σ ℓ Pt, LW_tQ ℓ Pt] (.prod (slotOtccaCodec ℓ Pt).R (LW_σ ℓ Pt)) :=
    LW_Lift C encT hw0 (reSampC (fsSampFn ℓ Pt w hw0) (fsLWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q)).handle)
  have hG := gsupp_inlR_eq I_op restL A cHdl (.cons (t := LW_σ ℓ Pt) st (.cons (t := LW_tQ ℓ Pt) ((slotOtccaCodec ℓ Pt).qenc t) .nil))
  have hX := exactX_inlR_eq I_op restL A E EC cHdl (.cons (t := LW_σ ℓ Pt) st (.cons (t := LW_tQ ℓ Pt) ((slotOtccaCodec ℓ Pt).qenc t) .nil))
  suffices hB : (∀ v ∈ gsupp I_op A₀ (wireEval cHdl (.cons (t := LW_σ ℓ Pt) st (.cons (t := LW_tQ ℓ Pt) ((slotOtccaCodec ℓ Pt).qenc t) .nil))), lWireReach q rem v.2) ∧
      exactX A₀ E EC₀ cHdl (.cons (t := LW_σ ℓ Pt) st (.cons (t := LW_tQ ℓ Pt) ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ≤ 705 * n_red + 1300000 * ℓ + 2 ^ 16 * fsQ q + 2 ^ 33 from
    ⟨fun v hv => hB.1 v (hG ▸ hv), hX.trans_le hB.2⟩
  obtain ⟨cEnc0, hcEnc0⟩ : ∃ cEnc0 : Comp (atomicFsOps ℓ Pt C encT) I_op [.prod slotAdT PlainT, LW_σ ℓ Pt, LW_tQ ℓ Pt] (.prod (slotOtccaCodec ℓ Pt).R (LW_σ ℓ Pt)),
      cEnc0 = LW_Lift C encT hw0 (reSampC (fsSampFn ℓ Pt w hw0) (compilePureComp (lWireMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB))
        (lWireEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 0 (fsQ q)
          (Γ := [(Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.slotOtccaCodec Pt ℓ).Q])))) := ⟨_, rfl⟩
  obtain ⟨cDec0, hcDec0⟩ : ∃ cDec0 : Comp (atomicFsOps ℓ Pt C encT) I_op [.prod slotAdT wireSaltCtT, LW_σ ℓ Pt, LW_tQ ℓ Pt] (.prod (slotOtccaCodec ℓ Pt).R (LW_σ ℓ Pt)),
      cDec0 = LW_Lift C encT hw0 (reSampC (fsSampFn ℓ Pt w hw0) (compilePureComp (lWireMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB))
        (lWireDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 0 (fsQ q)
          (Γ := [(Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.slotOtccaCodec Pt ℓ).Q])))) := ⟨_, rfl⟩
  have hHdlSplit : cHdl = Comp.caseSum (.var (.succ .zero)) cEnc0 cDec0 := by rw [hcEnc0, hcDec0]; rfl
  rw [hHdlSplit]
  rcases t with ⟨a, m⟩ | ⟨a, ct⟩
  · dsimp only [slotOtccaCodec]
    rw [wireEval_caseSum_v1_inl cEnc0 cDec0 st (slotAdV a, m), exactX_caseSum_v1_inl A₀ E EC₀ cEnc0 cDec0 st (slotAdV a, m), hcEnc0]
    exact lWire_static_handle_enc_tight_x (n_red := n_red) (qep := qep) (q := q) hWin hPtF hℓ hW C idA idB encT rem a m st hQt hReach
  · dsimp only [slotOtccaCodec]
    rw [wireEval_caseSum_v1_inr cEnc0 cDec0 st (slotAdV a, wireSaltCtV ct), exactX_caseSum_v1_inr A₀ E EC₀ cEnc0 cDec0 st (slotAdV a, wireSaltCtV ct), hcDec0]
    exact lWire_static_handle_dec_tight_x (n_red := n_red) (qep := qep) (q := q) hWin hPtF hℓ hW C idA idB encT rem a ct st hQt hReach

end LWireStaticTightIrred

private theorem fsLWireRedAtomicExt_inst_eq {ℓ qR : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hℓ : ℓ < 10 ^ 6) (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) :
    instDynRed (pureOpLiftFs ℓ Pt C encT) idA idB (fsLWireRedAtomicExt (Pt := Pt) ℓ C encT qR) =
      fsLWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) qR :=
  (congrArg (instDynRed (pureOpLiftFs ℓ Pt C encT) idA idB) (if_true_eq_local hℓ _ _).symm).trans
    ((dynFsLWireRedExt_inst_fs (Pt := Pt) ℓ C encT idA idB qR).trans (if_true_eq_local hℓ _ _))

private theorem congr_instDynRed_reSampC_init_sigma {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O) {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (f : SampFn I) {G : OracleSpec κ} {Cd : ReductionDsl.GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out σ₀ : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    {X : CostedReduction (dynExtOps O) I G Cd rIn aIn aOut out} {R : CostedReduction O I G Cd rIn aIn aOut out}
    (hσX : X.σ = σ₀) (hσR : R.σ = σ₀) (h : instDynRed L idA idB X = R) {α : Sort _}
    (F : ∀ (σ : Ty (atomicSig ℓ Pt)), σ = σ₀ → Comp O (reSampI I f) [rIn] (.prod aIn σ) → α) :
    F X.σ hσX (instDynComp L idA idB (reSampC f X.init)) = F R.σ hσR (reSampC f R.init) := by
  subst h
  cases hσX
  have hh : hσR = rfl := Subsingleton.elim _ _
  subst hh
  rw [← reSampC_instDynComp L f idA idB X.init]

private theorem congr_instDynRed_reSampC_handle_sigma {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O) {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (f : SampFn I) {G : OracleSpec κ} {Cd : ReductionDsl.GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out σ₀ : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    {X : CostedReduction (dynExtOps O) I G Cd rIn aIn aOut out} {R : CostedReduction O I G Cd rIn aIn aOut out}
    (hσX : X.σ = σ₀) (hσR : R.σ = σ₀) (h : instDynRed L idA idB X = R) {α : Sort _}
    (F : ∀ (σ : Ty (atomicSig ℓ Pt)), σ = σ₀ → Comp O (reSampI I f) [σ, Cd.Q] (.prod Cd.R σ) → α) :
    F X.σ hσX (instDynComp L idA idB (reSampC f X.handle)) = F R.σ hσR (reSampC f R.handle) := by
  subst h
  cases hσX
  have hh : hσR = rfl := Subsingleton.elim _ _
  subst hh
  rw [← reSampC_instDynComp L f idA idB X.handle]

private theorem congr_instDynRed_reSampC_finish_sigma {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O) {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (f : SampFn I) {G : OracleSpec κ} {Cd : ReductionDsl.GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out σ₀ : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    {X : CostedReduction (dynExtOps O) I G Cd rIn aIn aOut out} {R : CostedReduction O I G Cd rIn aIn aOut out}
    (hσX : X.σ = σ₀) (hσR : R.σ = σ₀) (h : instDynRed L idA idB X = R) {α : Sort _}
    (F : ∀ (σ : Ty (atomicSig ℓ Pt)), σ = σ₀ → Comp O (reSampI I f) [σ, aOut] out → α) :
    F X.σ hσX (instDynComp L idA idB (reSampC f X.finish)) = F R.σ hσR (reSampC f R.finish) := by
  subst h
  cases hσX
  have hh : hσR = rfl := Subsingleton.elim _ _
  subst hh
  rw [← reSampC_instDynComp L f idA idB X.finish]

private theorem lWireRed_queries_bounds {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hℓ : ℓ < 10 ^ 6) (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    let I_pad := LW_I_pad ℓ w Pt C encT hw0
    let R := fsLiftRest1 ℓ Pt C encT (WireG ℓ) (LW_I_R ℓ w Pt hw0) (reSampR (fsSampFn ℓ Pt w hw0) (dynFsLWireRed (Pt := Pt) ℓ C encT (fsQ q)))
    let U_noPrim : I_pad.Tag → Prop := fun g => match g with | .inl (.inl _) => False | _ => True
    let wPrim : I_pad.Tag → ℕ := fun g => match g with | .inl (.inl _) => 1 | _ => 0
    let wGame : I_pad.Tag → ℕ := fun g => match g with | .inl (.inr (.inr _)) => 1 | _ => 0
    QueriesIn U_noPrim R.init ∧ QueriesIn U_noPrim R.finish ∧
    R.init.queries wPrim (fun _ => 0) = 0 ∧ R.init.queries wGame (fun _ => 0) = 0 ∧
    R.handle.queries wPrim (fun _ => 0) ≤ 2 ∧ R.handle.queries wGame (fun _ => 0) ≤ 1 ∧
    R.finish.queries wPrim (fun _ => 0) = 0 ∧ R.finish.queries wGame (fun _ => 0) = 0 := by
  intro I_pad R U_noPrim wPrim wGame
  let L := pureOpLiftFs ℓ Pt C encT; let f := fsSampFn ℓ Pt w hw0
  let X₀ := fsLWireRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q)
  let R₀ := fsLiftRest1 ℓ Pt C encT (WireG ℓ) (LW_I_R ℓ w Pt hw0) (reSampR f (elimDynRed L X₀))
  have hDyn : dynFsLWireRed (Pt := Pt) ℓ C encT (fsQ q) = elimDynRed L X₀ :=
    congrArg (elimDynRed L) (if_true_eq_local hℓ _ _)
  have hR_eq : R = R₀ := by dsimp only [R, R₀]; rw [hDyn]
  have hPure : ∀ p : AtomicPureOp, qFree (fsTblAdv ℓ Pt C encT (WireG ℓ)) (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true :=
    Computational.Proofs.WordRAM.Session.ElimDynTransferEval.emb_qFree_pure (pureOpEmbFs ℓ Pt C encT) _ (fun _ => rfl)
  have hInit0 : R₀.init = .bind (.ret (.fst (.var .zero))) (.bind (.ret (.snd (.var (.succ .zero))))
      (.bind (.ret (.pair .unit (.pair .nil (.pair (.bool false) (.bool false)))))
        (.ret (.pair (.fst (.var .zero)) (.pair (.snd (.var .zero)) (.var (.succ (.succ .zero)))))))) := rfl
  have hFin0 : R₀.finish = .bind (.ret (.snd (.var .zero))) (.bind (.ret (.var (.succ (.succ .zero))))
      (.bind (.ret (.fst (.var (.succ (.succ .zero))))) (.ite (.ite (.fst (.snd (.var .zero))) (.bool true)
        (.and (.not (.snd (.snd (.var .zero)))) (.not (.eqN (.nat 0) (.nat 0)))))
        (.bind (.ret .unit) (.sample (I := I_pad) ReductionDsl.UniformSamplerTag.bool .unit)) (.ret (.var (.succ .zero)))))) := rfl
  let I_op_w := LW_I_op ℓ w Pt C encT hw0; let idOf0 := idsOf defaultIdKey defaultIdKey
  let cHdl_dyn := LW_Lift C encT hw0 (reSampC f (elimDynRed L X₀).handle)
  let cHdl_stat := LW_Lift C encT hw0 (reSampC f (fsLWireRedAtomic (Pt := Pt) C ℓ encT idOf0 (fsQ q)).handle)
  let wPrim0 : I_op_w.Tag → ℕ := fun g => match g with | .inl _ => 1 | _ => 0
  let wGame0 : I_op_w.Tag → ℕ := fun g => match g with | .inr (.inr _) => 1 | _ => 0
  have hHdlQ0 : ∀ (wQ0 : I_op_w.Tag → ℕ), cHdl_dyn.queries wQ0 (fun _ => 0) = cHdl_stat.queries wQ0 (fun _ => 0) := fun wQ0 => by
    dsimp only [cHdl_dyn, cHdl_stat, LW_Lift, elimDynRed, Expr.v0, Expr.v2, Expr.v3, reSampC, liftC]
    repeat rw [liftE_of_qFree_eq _ _ _ _ _ rfl]
    dsimp only [Comp.queries]
    rw [Nat.zero_add, Nat.zero_add, Nat.zero_add, Nat.add_zero, reSampC_renameM, liftC_renameM_eq]
    refine (queries_renameM_eq wQ0 (fun _ => 0) ren3 _).trans ?_
    rw [reSampC_elimDynComp L f X₀.handle, liftC_elimDynComp_queries_eq L _ _ _ _ hPure defaultIdKey defaultIdKey wQ0 (fun _ => 0) _]
    have hEq := congr_instDynRed_reSampC_handle_sigma L f defaultIdKey defaultIdKey (σ₀ := LW_σ ℓ Pt) rfl rfl
      (fsLWireRedAtomicExt_inst_eq (Pt := Pt) (qR := fsQ q) hℓ C encT defaultIdKey defaultIdKey)
      (fun _ _ c => (liftC (LW_I_R ℓ w Pt hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
        (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (LW_I_R ℓ w Pt hw0)) c).queries wQ0 (fun _ => 0))
    exact hEq
  have hStaticQ0 : cHdl_stat.queries wPrim0 (fun _ => 0) ≤ 2 ∧ cHdl_stat.queries wGame0 (fun _ => 0) ≤ 1 := by
    have hqf_hdr : qFree (fsTblAdv ℓ Pt C encT (WireG ℓ)) (lHeaderExpr ℓ Pt C encT (Γ := [slotAdT]) (.var .zero)) = false := rfl
    refine ⟨?_, ?_⟩ <;> (
      dsimp only [cHdl_stat, LW_Lift, I_op_w, LW_I_op, LW_I_R, wireOtccaTargetIfaceR,
        wireOtccaTargetIface, reSampI,
        wPrim0, wGame0, fsLWireRedAtomic, compilePureRed, lWireRedProg,
        lWireEncC, lWireDecC,
        wireSlotE, queryWireEncC,
        queryWireDecC, saltOfE,
        eqSaltE, idsOfE,
        hdrOfE, eqHdrE,
        fitPlainE, orE,
        lWireMacroBundle, compilePureComp, compilePureExpr, castHandle,
        swOpMacro, compWkTop1,
        mapPureVar, mapPureCtx,
        mapTy, swBaseTy,
        slotOtccaCodec, wireSaltCtV, Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.slotOtccaCodec,
        Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.otccaCodec,
        slotAdTy,
        lctTy,
        saltWireOps,
        Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.otccaOps,
        wireOps, ReductionDsl.Ops.sum, Sum.elim,
        wireRedIface,
        wireIface, ReductionDsl.Iface.withSamp,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7, Comp.renameM, Expr.renameM,
        ReductionDsl.Expr.wkTop1, reSampC, liftC, liftE, guardQ, Comp.wk1]
      simp only [qFree_renameM, hqf_hdr, qFree_saltOfSlotAdExpr, qFree_eqSaltExpr, qFree_lIdsExpr,
        qFree_eqWireSignalHdrExpr, qFree_fitPlainExpr, qFree, Bool.and_self, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      dsimp only [Comp.wk1, Comp.renameM, Expr.renameM]
      simp only [liftE_renameM_eq, liftE_eqWireSignalHdrExpr_eq, liftE_lHeaderExpr_eq]
      dsimp only [Comp.renameM]; simp only [Comp.queries]; omega)
  rw [hR_eq]
  exact ⟨by rw [hInit0]; exact ⟨trivial, trivial, trivial, trivial⟩,
    by rw [hFin0]; exact ⟨trivial, trivial, trivial, ⟨trivial, trivial⟩, trivial⟩,
    by rw [hInit0]; rfl, by rw [hInit0]; rfl,
    le_of_eq_of_le ((queries_inlR_eq I_op_w (LW_RestL ℓ Pt) wPrim (fun _ => 0) cHdl_dyn).trans
      ((queries_congr_wQ (by rintro (_ | _ | _) <;> rfl) (fun _ => 0) cHdl_dyn).trans (hHdlQ0 wPrim0))) hStaticQ0.1,
    le_of_eq_of_le ((queries_inlR_eq I_op_w (LW_RestL ℓ Pt) wGame (fun _ => 0) cHdl_dyn).trans
      ((queries_congr_wQ (by rintro (_ | _ | _) <;> rfl) (fun _ => 0) cHdl_dyn).trans (hHdlQ0 wGame0))) hStaticQ0.2,
    by rw [hFin0]; rfl, by rw [hFin0]; rfl⟩

private theorem eDepth_eq_fs2 {S : Sig} {O : Ops S} :
    ∀ {Γ t} (e : Expr O Γ t), ElimDynTransferBase.eDepth e =
      FsSim2Base.eDepth e := by
  intro _ _ e; induction e <;> simp only [ElimDynTransferBase.eDepth, FsSim2Base.eDepth, *]

private theorem cDepth_eq_fs2 {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ t} (c : Comp O I Γ t), ElimDynTransferBase.cDepth c =
      FsSim2Base.cDepth c := by
  intro _ _ c; induction c <;> simp only [ElimDynTransferBase.cDepth, FsSim2Base.cDepth, eDepth_eq_fs2, *]

private def srcEDepth {S : Sig} {O : Ops S} (dOp : O.Op → ℕ) : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 1
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a => srcEDepth dOp a + 1
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b | _, _, .tget a b | _, _, .letE a b => max (srcEDepth dOp a) (srcEDepth dOp b) + 1
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => srcEDepth dOp a + srcEDepth dOp b + 1
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b => max (srcEDepth dOp c) (max (srcEDepth dOp a) (srcEDepth dOp b)) + 1
  | _, _, .foldrB _ c a b => srcEDepth dOp c + srcEDepth dOp a + srcEDepth dOp b + 1
  | _, _, .op o a => max (srcEDepth dOp a) (dOp o) + 1

private def srcCDepth {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (dOp : O.Op → ℕ) (dSQ : ℕ) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e => srcEDepth dOp e + 1
  | _, _, .sample _ e | _, _, .query _ e => max (srcEDepth dOp e + 1) dSQ + 1
  | _, _, .bind c k => max (srcCDepth dOp dSQ c) (srcCDepth dOp dSQ k) + 1
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => max (srcEDepth dOp b) (max (srcCDepth dOp dSQ c) (srcCDepth dOp dSQ d)) + 1
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => max (srcEDepth dOp e) (srcCDepth dOp dSQ b) + 1
  | _, _, .consumeFirstM _ l p mk => max (srcEDepth dOp l) (max (srcCDepth dOp dSQ p) (srcEDepth dOp mk)) + 1
  | _, _, .foldM _ l z f => max (srcEDepth dOp l) (max (srcEDepth dOp z) (srcCDepth dOp dSQ f)) + 1

private theorem eDepth_compilePureExpr_le_src {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : Computational.Proofs.ReductionDsl.FsAtomicMacros.PureMacroBundle O₁ O₂ I₁ I₂) (dOp : O₁.Op → ℕ)
    (hOp : ∀ o, FsSim2Base.eDepth (M.opMacro o) ≤ dOp o) :
    ∀ {Γ t} (e : Expr O₁ Γ t), FsSim2Base.eDepth (compilePureExpr M e) ≤ srcEDepth dOp e := by
  intro _ _ e; induction e with
  | op o _ _ => have := hOp o; simp only [compilePureExpr, FsSim2Base.eDepth, srcEDepth, ReductionDsl.Expr.wkTop1, FsSim2Base.eDepth_renameM]; omega
  | _ => simp only [compilePureExpr, FsSim2Base.eDepth, srcEDepth]; omega

private theorem cDepth_compilePureComp_le_src {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : Computational.Proofs.ReductionDsl.FsAtomicMacros.PureMacroBundle O₁ O₂ I₁ I₂) (dOp : O₁.Op → ℕ) (dSQ : ℕ)
    (hOp : ∀ o, FsSim2Base.eDepth (M.opMacro o) ≤ dOp o)
    (hSamp : ∀ s, FsSim2Base.cDepth (M.sampMacro s) ≤ dSQ)
    (hQuery : ∀ g, FsSim2Base.cDepth (M.queryMacro g) ≤ dSQ) :
    ∀ {Γ t} (c : Comp O₁ I₁ Γ t), FsSim2Base.cDepth (compilePureComp M c) ≤ srcCDepth dOp dSQ c := by
  have he := fun {Γ₀ t₀} (e : Expr O₁ Γ₀ t₀) => eDepth_compilePureExpr_le_src M dOp hOp e
  intro _ _ c; induction c with
  | ret e => have := he e; simp only [compilePureComp, FsSim2Base.cDepth, srcCDepth]; omega
  | sample s e => have := he e; have := hSamp s; simp only [compilePureComp, FsSim2Base.cDepth, srcCDepth, compWkTop1, FsSim2Base.cDepth_renameM]; omega
  | query g e => have := he e; have := hQuery g; simp only [compilePureComp, FsSim2Base.cDepth, srcCDepth, compWkTop1, FsSim2Base.cDepth_renameM]; omega
  | bind _ _ _ _ => simp only [compilePureComp, FsSim2Base.cDepth, srcCDepth]; omega
  | ite b _ _ _ _ | caseOpt b _ _ _ _ | caseSum b _ _ _ _ | iter _ b _ _ | findM _ b _ _ | anyM _ b _ _ | mapM _ b _ _ =>
    have := he b; simp only [compilePureComp, FsSim2Base.cDepth, srcCDepth]; omega
  | consumeFirstM _ l _ mk _ => have := he l; have := he mk; simp only [compilePureComp, FsSim2Base.cDepth, srcCDepth]; omega
  | foldM _ l z _ _ => have := he l; have := he z; simp only [compilePureComp, FsSim2Base.cDepth, srcCDepth]; omega

private theorem lWire_static_cDepth_bounds {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ qR : ℕ} (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    let R_st := fsLWireRedAtomic (Pt := Pt) C ℓ encT idOf qR
    FsSim2Base.cDepth R_st.init ≤ 20 ∧
    FsSim2Base.cDepth R_st.handle ≤ 120 ∧
    FsSim2Base.cDepth R_st.finish ≤ 30 := by
  intro R_st; let M := lWireMacroBundle (Pt := Pt) C ℓ encT idOf
  let dOp : (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1).Op → ℕ
    | .inl .saltOf | .inr (.inl .saltOf) | .inl .eqSalt | .inr (.inl .eqSalt)
    | .inr (.inr .idsOf) | .inr (.inr .hdrOf) | .inr (.inr .eqHdr) | .inr (.inr .fitPlainOp) => 25
    | o => FsSim2Base.eDepth (M.opMacro o)
  have hr : ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (y : Expr (atomicFsOps ℓ Pt C encT) Γ t),
      FsSim2Base.eDepth (y.renameM ξ) =
        FsSim2Base.eDepth y :=
    fun ξ y => FsSim2Base.eDepth_renameM y ξ
  have hOp : ∀ o, FsSim2Base.eDepth (M.opMacro o) ≤ dOp o := by
    rintro (op1 | op2 | op3)
    · cases op1 <;> first | exact le_rfl | (dsimp only [M, lWireMacroBundle, swOpMacro, saltOfSlotAdExpr, eqSaltExpr, opPure, dOp, FsSim2Base.eDepth]; omega)
    · cases op2 <;> first | exact le_rfl | (dsimp only [M, lWireMacroBundle, swOpMacro, saltOfSlotAdExpr, eqSaltExpr, opPure, dOp, FsSim2Base.eDepth]; omega)
    · cases op3 <;> (dsimp only [M, lWireMacroBundle, swOpMacro, lIdsExpr, lHeaderExpr, eqWireSignalHdrExpr, optBytesEqExpr, fitPlainExpr, pkLitExpr, opPure, opPtEncPk, ReductionDsl.Expr.wkTop1, dOp, FsSim2Base.eDepth]; (try simp only [hr, FsSim2Base.eDepth]); omega)
  have hSamp : ∀ s, FsSim2Base.cDepth (M.sampMacro s) ≤ 5 := by
    rintro (e | (_ | _ | e)) <;> first | exact nomatch e | (dsimp only [M, lWireMacroBundle, FsSim2Base.cDepth, FsSim2Base.eDepth]; omega)
  have hQuery : ∀ g, FsSim2Base.cDepth (M.queryMacro g) ≤ 5 := by
    intro g; cases g <;> (dsimp only [M, lWireMacroBundle, FsSim2Base.cDepth, FsSim2Base.eDepth]; omega)
  refine ⟨(cDepth_compilePureComp_le_src M dOp 5 hOp hSamp hQuery _).trans (by dsimp only [lWireRedProg, srcCDepth, srcEDepth]; omega),
    (cDepth_compilePureComp_le_src M dOp 5 hOp hSamp hQuery _).trans (by
      dsimp only [lWireRedProg, lWireEncC,
        lWireDecC, wireSlotE,
        queryWireEncC, queryWireDecC,
        saltOfE, eqSaltE,
        idsOfE, hdrOfE,
        eqHdrE, fitPlainE,
        orE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7, dOp, srcCDepth, srcEDepth]
      omega),
    (cDepth_compilePureComp_le_src M dOp 5 hOp hSamp hQuery _).trans (by
      dsimp only [lWireRedProg, lWireFinishC,
        orE, sampleWireBoolC, Expr.v0, Expr.v1, srcCDepth, srcEDepth]; omega)⟩

private theorem lWireRed_dyn_cost_and_layout {ℓ w n_red q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let E := fsEMF0 ℓ Pt C encT w; let EC := LW_EC ℓ w n_red Pt C encT hw0
    let R := fsLiftRest1 ℓ Pt C encT (WireG ℓ) (LW_I_R ℓ w Pt hw0) (reSampR (fsSampFn ℓ Pt w hw0) (dynFsLWireRed (Pt := Pt) ℓ C encT (fsQ q)))
    let C_max := 2 ^ 27 + 2 ^ 14 * fsQ q
    (R.init.cost ≤ C_max ∧ R.handle.cost ≤ C_max ∧ R.finish.cost ≤ C_max) ∧
    (LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R.init) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R.handle) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R.finish)) := by
  intro hw0 E EC R C_max
  let f := fsSampFn ℓ Pt w hw0; let L := pureOpLiftFs ℓ Pt C encT; let emb := pureOpEmbFs ℓ Pt C encT
  let X₀ := fsLWireRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q)
  let R₀ := fsLiftRest1 ℓ Pt C encT (WireG ℓ) (LW_I_R ℓ w Pt hw0) (reSampR f (elimDynRed L X₀))
  have hDyn : dynFsLWireRed (Pt := Pt) ℓ C encT (fsQ q) = elimDynRed L X₀ :=
    congrArg (elimDynRed L) (if_true_eq_local hℓ _ _)
  have hR_eq : R = R₀ := by dsimp only [R, R₀]; rw [hDyn]
  have hMaxLIds := maxLIdsC_fsLWireRedAtomicExt_bounds (Pt := Pt) (ℓ := ℓ) (qR := fsQ q) C encT
  have hInst0 := fsLWireRedAtomicExt_inst_eq (Pt := Pt) (qR := fsQ q) hℓ C encT defaultIdKey defaultIdKey
  obtain ⟨hR0_I, hR0_S, hR0_F⟩ := elimDynRed_fsLiftRest1_eqs (W := WireG ℓ) C encT f X₀
  have hWrap := dynWrap_cost_nodes_queries (fun _ => 0)
    (Comp.inlR (LW_I_op ℓ w Pt C encT hw0) (LW_RestL ℓ Pt)
      (LW_Lift C encT hw0 (elimDynComp L (reSampC f X₀.init))))
    (Comp.inlR (LW_I_op ℓ w Pt C encT hw0) (LW_RestL ℓ Pt)
      (LW_Lift C encT hw0 (elimDynComp L (reSampC f X₀.handle))))
    (Comp.inlR (LW_I_op ℓ w Pt C encT hw0) (LW_RestL ℓ Pt)
      (LW_Lift C encT hw0 (elimDynComp L (reSampC f X₀.finish))))
  have hPairD : ∀ {Γ a b c} (v0 : Var Γ (.prod a b)) (v1 : Var Γ c),
      ElimDynTransferBase.eDepth
        (Expr.pair (O := atomicFsOps ℓ Pt C encT) (.fst (.var v0))
          (.pair (.snd (.var v0)) (.var v1))) = 4 := fun _ _ => rfl
  have hCostPh : ∀ {Γ t} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (wireOtccaTargetIface ℓ Pt) Γ t),
      (LW_Lift C encT hw0 (elimDynComp L (reSampC f c))).cost ≤
        (LW_Lift C encT hw0 (instDynComp L defaultIdKey defaultIdKey (reSampC f c))).cost + 50 * maxLIdsC c := fun c => by
    have htr := cost_liftC_elimDynComp_le emb (LW_I_R ℓ w Pt hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
      (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl _) (fun _ => rfl) defaultIdKey defaultIdKey (reSampC f c)
    rw [maxLIdsC_reSampC_eq_local] at htr; exact htr.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _)
  have hDepPh : ∀ {Γ t} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (wireOtccaTargetIface ℓ Pt) Γ t),
      ElimDynTransferBase.cDepth (LW_Lift C encT hw0 (elimDynComp L (reSampC f c))) ≤
        4 * FsSim2Base.cDepth (LW_Lift C encT hw0 (instDynComp L defaultIdKey defaultIdKey (reSampC f c))) := fun c => by
    have htr := Computational.Proofs.WordRAM.Session.ElimDynTransferEval.cDepth_liftC_elimDynComp_le
      emb (LW_I_R ℓ w Pt hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ)) (fsTblAdv ℓ Pt C encT (WireG ℓ))
      (noStbl _) (fun _ => rfl) defaultIdKey defaultIdKey (reSampC f c)
    conv at htr => rhs; rw [cDepth_eq_fs2]
    exact htr
  have hDepSt : ∀ {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) (wireOtccaTargetIface ℓ Pt) Γ t),
      FsSim2Base.cDepth (LW_Lift C encT hw0 (reSampC f c)) ≤
        5 * FsSim2Base.cDepth c := fun c => by
    dsimp only [LW_Lift, LW_I_R, wireOtccaTargetIfaceR]
    rw [FsSim2Base.cDepth_liftC_reSampC]
    exact FsSim2Base.cDepth_liftC_le (wireOtccaTargetIface ℓ Pt)
      (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ)) (fsTblAdv ℓ Pt C encT (WireG ℓ))
      (FsSim2Base.fsTbl_postE_eDepth_le C encT _) c
  have hStI := lWire_init_cost (Pt := Pt) (ℓ := ℓ) hw0 C encT (idsOf defaultIdKey defaultIdKey) (fsQ q)
  have hStS := lWire_handle_cost (Pt := Pt) hw0 hℓ C encT (idsOf defaultIdKey defaultIdKey) (fsQ q)
  have hStF := lWire_finish_cost (Pt := Pt) (ℓ := ℓ) hw0 C encT (idsOf defaultIdKey defaultIdKey) (fsQ q)
  dsimp only [fsLiftRest1, liftRestRed, liftRed, reSampR, inlRed] at hStI hStS hStF
  rw [cost_inlR] at hStI hStS hStF
  have hExtR : ExtR 7 E := fsEMF0_extR ℓ Pt C encT w hWin.1
  have hsc5 : ∀ s, (fsAdvSampCode ℓ Pt C encT (WireG ℓ) (J := LW_I_R ℓ w Pt hw0) w hw0).rS s ≤ 5 := fun s => by
    have := (fsAdvSampCode_R ℓ Pt C encT (WireG ℓ) (J := LW_I_R ℓ w Pt hw0) (C_R := 7) hw0 (by decide)).req_le s; omega
  have hqc5 : ∀ g, (wireOtccaQC ℓ Pt C encT w hw0 n_red).rQ g ≤ 5 := by
    rintro ((_ | ⟨_, hs⟩ | _) | _) <;> first | exact nomatch hs | exact show 1 ≤ 5 by decide
  have hReq := fun {Γ t} (c : Comp _ _ Γ t) =>
    ElimDynTransferBase.compReq_asm_le_cDepth E hExtR _ _ hsc5 hqc5 c
  have hStD := lWire_static_cDepth_bounds (Pt := Pt) (ℓ := ℓ) (qR := fsQ q) C encT (idsOf defaultIdKey defaultIdKey)
  have hLayOf : ∀ {Γ t} (c : Comp _ _ Γ t), ElimDynTransferBase.cDepth c ≤ 2500 →
      LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC c) := fun c hd =>
    ⟨by decide, by dsimp only [fsFB, fsHB]; omega,
      (Nat.add_le_add_left ((hReq c).trans (Nat.mul_le_mul_left 7 hd)) _).trans (by dsimp only [fsHB, fsFB, fsDst]; omega)⟩
  rw [hR_eq]
  refine ⟨⟨?_, ?_, ?_⟩, hLayOf _ ?_, hLayOf _ ?_, hLayOf _ ?_⟩
  · rw [hR0_I]; refine hWrap.1.1.trans ?_; erw [cost_inlR]
    have h1 := hCostPh X₀.init
    have hEq := congr_instDynRed_reSampC_init_sigma L f defaultIdKey defaultIdKey (σ₀ := LW_σ ℓ Pt)
      rfl rfl hInst0 (fun _ _ c => (LW_Lift C encT hw0 c).cost)
    rw [hEq, hMaxLIds.1] at h1
    dsimp only [LW_Lift, LW_I_R, wireOtccaTargetIfaceR, f, L, C_max] at h1 hStI ⊢; omega
  · rw [hR0_S]; refine hWrap.1.2.1.trans ?_; erw [cost_inlR]
    have h1 := hCostPh X₀.handle
    have hEq := congr_instDynRed_reSampC_handle_sigma L f defaultIdKey defaultIdKey (σ₀ := LW_σ ℓ Pt)
      rfl rfl hInst0 (fun _ _ c => (LW_Lift C encT hw0 c).cost)
    rw [hEq] at h1; have hm := hMaxLIds.2.1
    dsimp only [LW_Lift, LW_I_R, wireOtccaTargetIfaceR, f, L, X₀, C_max] at h1 hStS hm ⊢; omega
  · rw [hR0_F]; refine hWrap.1.2.2.trans ?_; erw [cost_inlR]
    have h1 := hCostPh X₀.finish
    have hEq := congr_instDynRed_reSampC_finish_sigma L f defaultIdKey defaultIdKey (σ₀ := LW_σ ℓ Pt)
      rfl rfl hInst0 (fun _ _ c => (LW_Lift C encT hw0 c).cost)
    rw [hEq, hMaxLIds.2.2] at h1
    dsimp only [LW_Lift, LW_I_R, wireOtccaTargetIfaceR, f, L, C_max] at h1 hStF ⊢; omega
  · rw [hR0_I]
    dsimp only [dynInitWrap, Expr.v0, Expr.v1, Expr.v2,
      ElimDynTransferBase.cDepth,
      ElimDynTransferBase.eDepth]
    erw [ElimDynTransferBase.cDepth_renameM,
      ElimDynTransferBase.cDepth_inlR, hPairD]
    have h1 := hDepPh X₀.init
    have hEq := congr_instDynRed_reSampC_init_sigma L f defaultIdKey defaultIdKey (σ₀ := LW_σ ℓ Pt)
      rfl rfl hInst0 (fun _ _ c =>
        FsSim2Base.cDepth (LW_Lift C encT hw0 c))
    rw [hEq] at h1
    have h2 := hDepSt (fsLWireRedAtomic (Pt := Pt) C ℓ encT
      (idsOf defaultIdKey defaultIdKey) (fsQ q)).init
    have h3 := hStD.1; dsimp only [LW_Lift, LW_I_R, wireOtccaTargetIfaceR, f, L] at h1 h2 ⊢; omega
  · rw [hR0_S]
    dsimp only [dynHandleWrap, Expr.v0, Expr.v2, Expr.v3,
      ElimDynTransferBase.cDepth,
      ElimDynTransferBase.eDepth]
    erw [ElimDynTransferBase.cDepth_renameM,
      ElimDynTransferBase.cDepth_inlR, hPairD]
    have h1 := hDepPh X₀.handle
    have hEq := congr_instDynRed_reSampC_handle_sigma L f defaultIdKey defaultIdKey (σ₀ := LW_σ ℓ Pt)
      rfl rfl hInst0 (fun _ _ c =>
        FsSim2Base.cDepth (LW_Lift C encT hw0 c))
    rw [hEq] at h1
    have h2 := hDepSt (fsLWireRedAtomic (Pt := Pt) C ℓ encT
      (idsOf defaultIdKey defaultIdKey) (fsQ q)).handle
    have h3 := hStD.2.1; dsimp only [LW_Lift, LW_I_R, wireOtccaTargetIfaceR, f, L] at h1 h2 ⊢; omega
  · rw [hR0_F]
    dsimp only [dynFinishWrap, Expr.v0, Expr.v2,
      ElimDynTransferBase.cDepth,
      ElimDynTransferBase.eDepth]
    erw [ElimDynTransferBase.cDepth_renameM,
      ElimDynTransferBase.cDepth_inlR]
    have h1 := hDepPh X₀.finish
    have hEq := congr_instDynRed_reSampC_finish_sigma L f defaultIdKey defaultIdKey (σ₀ := LW_σ ℓ Pt)
      rfl rfl hInst0 (fun _ _ c =>
        FsSim2Base.cDepth (LW_Lift C encT hw0 c))
    rw [hEq] at h1
    have h2 := hDepSt (fsLWireRedAtomic (Pt := Pt) C ℓ encT
      (idsOf defaultIdKey defaultIdKey) (fsQ q)).finish
    have h3 := hStD.2.2; dsimp only [LW_Lift, LW_I_R, wireOtccaTargetIfaceR, f, L] at h1 h2 ⊢; omega

private theorem lWireR0_sigma_eq {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    (fsLiftRest1 ℓ Pt C encT (WireG ℓ) (LW_I_R ℓ w Pt hw0) (reSampR (fsSampFn ℓ Pt w hw0)
      (elimDynRed (pureOpLiftFs ℓ Pt C encT) (fsLWireRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q))))).σ =
    (LW_σ ℓ Pt).prod (IdsT ℓ Pt) := rfl

private theorem mem_gsupp_ret_self {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {Γ a} (e : Expr O Γ a) (ρ : Env Γ) :
    e.eval ρ ∈ gsupp I A (wireEval (.ret e) ρ) := by
  simp [wireEval, gsupp]

section LWireAtomicRtIrred
attribute [local irreducible] wireEval compFitsW compQFit gsupp

private theorem lWire_atomic_rt {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin; let I_R := LW_I_R ℓ w Pt hw0; let f := fsSampFn ℓ Pt w hw0
    let I_pad := LW_I_pad ℓ w Pt C encT hw0; let A := fsWirePadA ℓ Pt C encT w hw0 n_red
    ∃ Reach : IdentityKey → IdentityKey → ℕ → (LW_σ ℓ Pt).denote → Prop,
      ∀ idA idB,
        let Rl := fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (reSampR f (fsLWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q)))
        compFitsW w (aEnc ℓ Pt) A Rl.init (.cons () .nil) ∧
        (∀ rem t st, (slotQueryFit ℓ n_red t ∧ natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t) → Reach idA idB (rem + 1) st →
          compFitsW w (aEnc ℓ Pt) A Rl.handle (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
        (∀ rem st b, Reach idA idB rem st → compFitsW w (aEnc ℓ Pt) A Rl.finish (.cons st (.cons b .nil))) ∧
        compQFit A (lWireQ ℓ w n_red hw0 C encT) Rl.init (.cons () .nil) ∧
        (∀ rem t st, (slotQueryFit ℓ n_red t ∧ natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t) → Reach idA idB (rem + 1) st →
          compQFit A (lWireQ ℓ w n_red hw0 C encT) Rl.handle (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
        (∀ rem st b, Reach idA idB rem st → compQFit A (lWireQ ℓ w n_red hw0 C encT) Rl.finish (.cons st (.cons b .nil))) ∧
        Reach idA idB (fsQ q) ([], (false, false)) ∧
        (∀ rem t st, rem < fsQ q → (slotQueryFit ℓ n_red t ∧ natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t) → Reach idA idB (rem + 1) st →
          ∀ v ∈ gsupp I_pad A (wireEval Rl.handle (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))),
            (match t with | .inl _ => (match v.1 with | .inl o => ∀ ct, o = some ct → (BitCodec.encode (wireSaltCtOfV (Pt := Pt) (ℓ := ℓ) ct)).length ≤ 48 * ℓ + 2 ^ 23 - 1 | .inr _ => False) | .inr _ => (match v.1 with | .inl _ => False | .inr _ => True)) ∧
            2 * (5 + (slotRTSer (ℓ := ℓ) (Pt := Pt) w).time v.1 + 5) ≤ fsOtherTS ℓ q ∧ Reach idA idB rem v.2) := by
  intro hw0 I_R f I_pad A
  have hex : ∀ p : IdentityKey × IdentityKey,
      let Rl := fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (reSampR f (fsLWireRedAtomic (Pt := Pt) C ℓ encT (idsOf p.1 p.2) (fsQ q)))
      ∃ Reach : ℕ → (LW_σ ℓ Pt).denote → Prop,
        compFitsW w (aEnc ℓ Pt) A Rl.init (.cons () .nil) ∧
        (∀ rem t st, (slotQueryFit ℓ n_red t ∧ natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t) → Reach (rem + 1) st →
          compFitsW w (aEnc ℓ Pt) A Rl.handle (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
        (∀ rem st b, Reach rem st → compFitsW w (aEnc ℓ Pt) A Rl.finish (.cons st (.cons b .nil))) ∧
        compQFit A (lWireQ ℓ w n_red hw0 C encT) Rl.init (.cons () .nil) ∧
        (∀ rem t st, (slotQueryFit ℓ n_red t ∧ natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t) → Reach (rem + 1) st →
          compQFit A (lWireQ ℓ w n_red hw0 C encT) Rl.handle (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
        (∀ rem st b, Reach rem st → compQFit A (lWireQ ℓ w n_red hw0 C encT) Rl.finish (.cons st (.cons b .nil))) ∧
        Reach (fsQ q) ([], (false, false)) ∧
        (∀ rem t st, rem < fsQ q → (slotQueryFit ℓ n_red t ∧ natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t) → Reach (rem + 1) st →
          ∀ v ∈ gsupp I_pad A (wireEval Rl.handle (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))),
            (match t with | .inl _ => (match v.1 with | .inl o => ∀ ct, o = some ct → (BitCodec.encode (wireSaltCtOfV (Pt := Pt) (ℓ := ℓ) ct)).length ≤ 48 * ℓ + 2 ^ 23 - 1 | .inr _ => False) | .inr _ => (match v.1 with | .inl _ => False | .inr _ => True)) ∧
            2 * (5 + (slotRTSer (ℓ := ℓ) (Pt := Pt) w).time v.1 + 5) ≤ fsOtherTS ℓ q ∧ Reach rem v.2) := fun ⟨idA, idB⟩ => by
    have h0 := lWire_step_qFit_runtime (Pt := Pt) (ℓ := ℓ) (w := w) (n := n_red) (qep := qep) (q := q) hWin hLaw hPtF C idA idB encT hℓ hq32 hW
    dsimp only at h0
    have hFsEq : (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q)).lWireRed =
        fsLWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q) := if_true_eq_local hℓ _ _
    rw [hFsEq] at h0
    obtain ⟨Reach, _, _, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h0
    have hInit0 : (fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (reSampR f (fsLWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q)))).init =
        .ret (.pair .unit (.pair .nil (.pair (.bool false) (.bool false)))) := rfl
    have h7' : Reach (fsQ q) ([], (false, false)) :=
      h7 ((), ([], (false, false))) (by rw [hInit0]; exact mem_gsupp_ret_self _ _)
    exact ⟨Reach, h1, h2, h3, h4, h5, h6, h7', fun rem t st hrem hq hR v hv => by
      obtain ⟨hA, hB, hC⟩ := h8 rem t st hrem hq hR v hv; refine ⟨?_, hB, hC⟩
      rcases t with _ | _ <;> rcases hv1 : v.1 with _ | _ <;> (rw [hv1] at hA; exact hA)⟩
  choose R hR using hex
  exact ⟨fun idA idB => R (idA, idB), fun idA idB => hR (idA, idB)⟩

end LWireAtomicRtIrred

private noncomputable def lWireRtReach {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) : IdentityKey → IdentityKey → ℕ → (LW_σ ℓ Pt).denote → Prop :=
  Classical.choose (lWire_atomic_rt hWin hLaw hPtF hℓ hq32 hW C encT)

private def lWireDynReach {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    (xIn : (IdentityKey × IdentityKey) × Unit) (k : ℕ)
    (s : (fsLiftRest1 ℓ Pt C encT (WireG ℓ) (LW_I_R ℓ w Pt (pos_of_ramWordWindow hWin))
      (reSampR (fsSampFn ℓ Pt w (pos_of_ramWordWindow hWin))
        (elimDynRed (pureOpLiftFs ℓ Pt C encT) (fsLWireRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q))))).σ.denote) : Prop :=
  let s' := lWireR0_sigma_eq (q := q) (pos_of_ramWordWindow hWin) C encT ▸ s
  s'.2 = xIn.1 ∧ lWireReach q k s'.1 ∧ lWireRtReach hWin hLaw hPtF hℓ hq32 hW C encT xIn.1.1 xIn.1.2 k s'.1

private theorem lWireRed_dyn_exactX {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin; let I_R := LW_I_R ℓ w Pt hw0
    let A := fsWirePadA ℓ Pt C encT w hw0 n_red
    let E := fsEMF0 ℓ Pt C encT w
    let EC := LW_EC ℓ w n_red Pt C encT hw0
    let R₀ := fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (reSampR (fsSampFn ℓ Pt w hw0) (elimDynRed (pureOpLiftFs ℓ Pt C encT) (fsLWireRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q))))
    let Reach := lWireDynReach hWin hLaw hPtF hℓ hq32 hW C encT
    (∀ xIn, exactX A E EC R₀.init (.cons xIn .nil) ≤ fsSlotActualXI q) ∧
    (∀ xIn k t s, k < fsQ q → sessSlotQPred ℓ n_red t → Reach xIn (k + 1) s →
      exactX A E EC R₀.handle (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ≤ fsSlotActualXS ℓ n_red q) ∧
    (∀ xIn k s b, k ≤ fsQ q → Reach xIn k s →
      exactX A E EC R₀.finish (.cons s (.cons b .nil)) ≤ fsSlotActualXF) := by
  intro hw0 I_R A E EC R₀ Reach
  let f := fsSampFn ℓ Pt w hw0; let L := pureOpLiftFs ℓ Pt C encT; let emb := pureOpEmbFs ℓ Pt C encT
  let X₀ := fsLWireRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q)
  let I_op := LW_I_op ℓ w Pt C encT hw0; let restL := LW_RestL ℓ Pt; let σ₀ := LW_σ ℓ Pt
  let A_add : AnsPred (Iface.addRest I_op restL) := A; let EC_add : ExtCodeC _ (Iface.addRest I_op restL) := EC
  let A₀ : AnsPred I_op := fun g x y => A_add (.inl g) x y; let EC₀ := unpadEC I_op restL EC_add
  have hFinA0 : GsuppFiniteAll I_op A₀ :=
    Computational.Proofs.WordRAM.Compile.GsuppFiniteA.gsupp_finite_of_ansFinite A₀ fun g x => by
      rcases g with o | ⟨_, hs⟩ | g₀
      · exact (Computational.Proofs.WordRAM.Session.FsSim1Inst.fsCovPrimAns_finite o).subset fun _ h => h
      · exact nomatch hs
      · exact (Computational.Proofs.WordRAM.Session.FsSim1Inst.finite_of_layEnc_le hLaw (I_R.cod g₀) (wireOtccaCod_adm g₀) (fsWireAnsCap ℓ n_red g₀)).subset fun _ h => h
  have hInst := fun idA idB => fsLWireRedAtomicExt_inst_eq (Pt := Pt) (qR := fsQ q) hℓ C encT idA idB
  have hMaxLIds := maxLIdsC_fsLWireRedAtomicExt_bounds (Pt := Pt) (ℓ := ℓ) (qR := fsQ q) C encT
  obtain ⟨hR0_I, hR0_S, hR0_F⟩ := elimDynRed_fsLiftRest1_eqs (W := WireG ℓ) C encT f X₀
  have hTight := fun idA idB => lWire_static_handle_tight_x (n_red := n_red) (qep := qep) (q := q) hWin hPtF hℓ hW C idA idB encT
  have hIpad_ex : ∀ {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) (Iface.addRest I_op restL) Γ t) (ρ : Env Γ),
      exactX (I := fsPadIface ℓ Pt C encT (WireG ℓ) I_R) A E EC c ρ =
          exactX (I := Iface.addRest I_op restL) A_add E EC_add c ρ := fun _ _ => rfl
  let rIn0 : Ty (atomicSig ℓ Pt) := mapTy
    (lWireMacroBundleExt (Pt := Pt) ℓ C encT).baseTy .unit
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨idA, idB⟩, ⟨⟩⟩; rw [hR0_I]
    refine (exactX_dynInitWrap_le (rIn := rIn0) A E EC _ idA idB ()).trans ?_
    erw [hIpad_ex, exactX_inlR_eq I_op restL A_add E EC_add]
    have htr := exactX_liftC_elimDynComp_le emb I_R _ _ _ (fun _ => rfl) A₀ hFinA0 E EC₀ idA idB
      (reSampC f X₀.init) (.cons () .nil)
    have hEq := congr_instDynRed_reSampC_init_sigma L f idA idB (σ₀ := σ₀) rfl rfl (hInst idA idB)
      (fun _ _ c => exactX A₀ E EC₀ (LW_Lift C encT hw0 c) (.cons () .nil))
    rw [maxLIdsC_reSampC_eq_local, hMaxLIds.1, Nat.mul_zero, Nat.add_zero, hEq] at htr
    exact htr.trans (le_of_eq_of_le (exactX_inlR_eq I_op restL A_add E EC_add _ _).symm
      ((hTight idA idB).1.le.trans (Nat.zero_le _)))
  · rintro ⟨⟨idA, idB⟩, ⟨⟩⟩ k t ⟨st, ids⟩ _ hQt ⟨hidsEq, hR_lw, _⟩
    dsimp only [lWireR0_sigma_eq] at hidsEq; subst hidsEq
    let qv := (slotOtccaCodec ℓ Pt).qenc t; rw [hR0_S]
    refine (exactX_dynHandleWrap_le A E EC _ st qv idA idB).trans ?_
    erw [hIpad_ex, exactX_inlR_eq I_op restL A_add E EC_add]
    have htr := exactX_liftC_elimDynComp_le emb I_R _ _ _ (fun _ => rfl) A₀ hFinA0 E EC₀ idA idB
      (reSampC f X₀.handle) (.cons (t := X₀.σ) st (.cons qv .nil))
    let cHdl : Comp (atomicFsOps ℓ Pt C encT) I_op [σ₀, (slotOtccaCodec ℓ Pt).Q]
        (.prod (slotOtccaCodec ℓ Pt).R σ₀) :=
      LW_Lift C encT hw0 (reSampC f (fsLWireRedAtomic (Pt := Pt) C ℓ encT
        (idsOf idA idB) (fsQ q)).handle)
    have hEq := congr_instDynRed_reSampC_handle_sigma L f idA idB (σ₀ := σ₀) rfl rfl (hInst idA idB)
      (fun σ hσ c => exactX A₀ E EC₀ (LW_Lift C encT hw0 c)
        (.cons (hσ.symm ▸ (st : σ₀.denote)) (.cons qv .nil)))
    have hX := exactX_inlR_eq I_op restL A_add E EC_add cHdl (.cons (t := σ₀) st (.cons qv .nil))
    have hmul : lIdsRhsExtra L E idA idB * maxLIdsC (reSampC f X₀.handle) ≤ 4 * 2 ^ 18 := by
      rw [maxLIdsC_reSampC_eq_local]
      have h1 := lIdsRhsExtra_fsEMF0_le (ℓ := ℓ) hWin.1 C encT idA idB; have h2 := hMaxLIds.2.1
      exact (Nat.mul_le_mul h1 h2).trans (by clear * -; bound_solve)
    exact (htr.trans (Nat.add_le_add (le_of_eq_of_le (hEq.trans hX.symm)
      ((hTight idA idB).2.2.1 k t st hQt hR_lw).2) hmul)).trans
      (by dsimp only [fsSlotActualXS]; omega)
  · rintro ⟨⟨idA, idB⟩, ⟨⟩⟩ k ⟨st, ids⟩ b _ ⟨hidsEq, _, _⟩
    dsimp only [lWireR0_sigma_eq] at hidsEq; subst hidsEq; rw [hR0_F]
    refine (exactX_dynFinishWrap_le A E EC _ st b idA idB).trans ?_
    erw [hIpad_ex, exactX_inlR_eq I_op restL A_add E EC_add]
    have htr := exactX_liftC_elimDynComp_le emb I_R _ _ _ (fun _ => rfl) A₀ hFinA0 E EC₀ idA idB
      (reSampC f X₀.finish) (.cons (t := X₀.σ) st (.cons b .nil))
    let cFin : Comp (atomicFsOps ℓ Pt C encT) I_op [σ₀, .bool] .bool :=
      LW_Lift C encT hw0 (reSampC f (fsLWireRedAtomic (Pt := Pt) C ℓ encT
        (idsOf idA idB) (fsQ q)).finish)
    have hEq := congr_instDynRed_reSampC_finish_sigma L f idA idB (σ₀ := σ₀) rfl rfl (hInst idA idB)
      (fun σ hσ c => exactX A₀ E EC₀ (LW_Lift C encT hw0 c)
        (.cons (hσ.symm ▸ (st : σ₀.denote)) (.cons b .nil)))
    have hX := exactX_inlR_eq I_op restL A_add E EC_add cFin (.cons (t := σ₀) st (.cons b .nil))
    rw [maxLIdsC_reSampC_eq_local, hMaxLIds.2.2, Nat.mul_zero, Nat.add_zero] at htr
    exact (htr.trans (le_of_eq_of_le (hEq.trans hX.symm) ((hTight idA idB).2.1 st b))).trans
      (by dsimp only [fsSlotActualXF]; clear * -; bound_solve)

private theorem lWire_init_gsupp_st {ℓ w n_red q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (v : Unit × (LW_σ ℓ Pt).denote)
    (h : v ∈ gsupp (LW_I_op ℓ w Pt C encT hw0) (fun g q a => fsWirePadA ℓ Pt C encT w hw0 n_red (.inl g) q a)
      (wireEval (LW_Lift C encT hw0 (reSampC (fsSampFn ℓ Pt w hw0) (fsLWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q)).init)) (.cons () .nil))) :
    v.2 = ([], (false, false)) := by
  have h0 : LW_Lift C encT hw0 (reSampC (fsSampFn ℓ Pt w hw0) (fsLWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q)).init) =
      .ret (.pair .unit (.pair .nil (.pair (.bool false) (.bool false)))) := rfl
  rw [h0] at h
  exact congrArg Prod.snd (mem_gsupp_pure (I := LW_I_op ℓ w Pt C encT hw0) (A := fun g q a => fsWirePadA ℓ Pt C encT w hw0 n_red (.inl g) q a) h)

private theorem gsupp_fsLiftRest1_handle_of_op {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) {rIn : Ty (atomicSig ℓ Pt)}
    (R_st : CostedReduction (atomicFsOps ℓ Pt C encT) (wireOtccaTargetIface ℓ Pt) (SlotG Pt ℓ) (slotOtccaCodec ℓ Pt) rIn .unit .bool .bool)
    (hσ : R_st.σ = LW_σ ℓ Pt) (st : (LW_σ ℓ Pt).denote) (qv : (slotOtccaCodec ℓ Pt).Q.denote) (v : (slotOtccaCodec ℓ Pt).R.denote × (LW_σ ℓ Pt).denote) :
    let f := fsSampFn ℓ Pt w hw0; let I_R := LW_I_R ℓ w Pt hw0; let I_op := LW_I_op ℓ w Pt C encT hw0
    let A := fsWirePadA ℓ Pt C encT w hw0 n_red
    ((v.1, hσ.symm ▸ v.2) : ((slotOtccaCodec ℓ Pt).R.prod R_st.σ).denote) ∈ gsupp I_op (fun g q a => A (.inl g) q a)
      (wireEval (LW_Lift C encT hw0 (reSampC f R_st.handle)) (.cons (hσ.symm ▸ st) (.cons qv .nil))) →
    ((v.1, hσ.symm ▸ v.2) : ((slotOtccaCodec ℓ Pt).R.prod R_st.σ).denote) ∈ gsupp (LW_I_pad ℓ w Pt C encT hw0) A
      (wireEval (fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (Cd := slotOtccaCodec ℓ Pt) (reSampR f R_st)).handle (.cons (hσ.symm ▸ st) (.cons qv .nil))) := fun h =>
  (gsupp_inlR_eq (LW_I_op ℓ w Pt C encT hw0) (LW_RestL ℓ Pt) (fsWirePadA ℓ Pt C encT w hw0 n_red) (LW_Lift C encT hw0 (reSampC (fsSampFn ℓ Pt w hw0) R_st.handle)) (.cons (hσ.symm ▸ st) (.cons qv .nil))).symm ▸ h

section LWireDynWireIrred
attribute [local irreducible] wireEval gsupp

set_option linter.constructorNameAsVariable false in
private theorem lWireRed_dyn_reach_post {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin; let I_R := LW_I_R ℓ w Pt hw0; let I_pad := LW_I_pad ℓ w Pt C encT hw0
    let A := fsWirePadA ℓ Pt C encT w hw0 n_red
    let R₀ := fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (reSampR (fsSampFn ℓ Pt w hw0) (elimDynRed (pureOpLiftFs ℓ Pt C encT) (fsLWireRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q))))
    let Reach := lWireDynReach hWin hLaw hPtF hℓ hq32 hW C encT
    let PostStep : (SlotG Pt ℓ).Domain → List Bool → Prop := fun t outBits =>
      outBits.length ≤ sessSlotAnsCap ℓ t ∧
      BitCodec.encode (⟨t, (gameOf (SlotG Pt ℓ)).decR t outBits⟩ : Σ q', (SlotG Pt ℓ).Range q') = BitCodec.encode t ++ outBits
    (∀ xIn k t s, k < fsQ q → sessSlotQPred ℓ n_red t → Reach xIn (k + 1) s →
      ∀ v ∈ gsupp I_pad A (wireEval R₀.handle (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))),
        2 * (5 + (slotRTSer (ℓ := ℓ) (Pt := Pt) w).time v.1 + 5) ≤ fsOtherTS ℓ q ∧
        PostStep t ((slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1) ∧ Reach xIn k v.2) ∧
    (∀ xIn v, v ∈ gsupp I_pad A (wireEval R₀.init (.cons xIn .nil)) → Reach xIn (fsQ q) v.2) := by
  intro hw0 I_R I_pad A R₀ Reach PostStep
  let f := fsSampFn ℓ Pt w hw0; let L := pureOpLiftFs ℓ Pt C encT; let emb := pureOpEmbFs ℓ Pt C encT
  let X₀ := fsLWireRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q)
  let I_op := LW_I_op ℓ w Pt C encT hw0; let restL := LW_RestL ℓ Pt; let σ₀ := LW_σ ℓ Pt
  let A_add : AnsPred (Iface.addRest I_op restL) := A; let A₀ : AnsPred I_op := fun g x y => A_add (.inl g) x y
  have hInst := fun idA idB => fsLWireRedAtomicExt_inst_eq (Pt := Pt) (qR := fsQ q) hℓ C encT idA idB
  obtain ⟨hR0_I, hR0_S, _⟩ := elimDynRed_fsLiftRest1_eqs (W := WireG ℓ) C encT f X₀
  have hTight := fun idA idB => lWire_static_handle_tight_x (n_red := n_red) (qep := qep) (q := q)
    hWin hPtF hℓ hW C idA idB encT
  have hRtSpec := Classical.choose_spec (lWire_atomic_rt hWin hLaw hPtF hℓ hq32 hW C encT)
  have hTr : ∀ {Γ t} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (wireOtccaTargetIface ℓ Pt) Γ t)
      (idA idB : IdentityKey) (ρ_st : Env Γ) (x : t.denote),
      x ∈ gsupp I_pad A (wireEval (Comp.inlR I_op restL (LW_Lift C encT hw0
        (elimDynComp L (reSampC f c)))) (appendEnv ρ_st (.cons (idA, idB) .nil))) →
      x ∈ gsupp I_op A₀ (wireEval (LW_Lift C encT hw0
        (instDynComp L idA idB (reSampC f c))) ρ_st) := fun c idA idB ρ_st x hx => by
    have hx' : x ∈ gsupp (I := Iface.addRest I_op restL) A_add
        (wireEval (Comp.inlR I_op restL (LW_Lift C encT hw0 (elimDynComp L (reSampC f c))))
          (appendEnv ρ_st (.cons (idA, idB) .nil))) := hx
    rw [gsupp_inlR_eq I_op restL A_add,
      wireEval_liftC_elimDynComp_eq emb I_R _ _ _ (fun _ => rfl) idA idB (reSampC f c) ρ_st] at hx'
    exact hx'
  let rIn0 : Ty (atomicSig ℓ Pt) := mapTy
    (lWireMacroBundleExt (Pt := Pt) ℓ C encT).baseTy .unit
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨idA, idB⟩, ⟨⟩⟩ k t ⟨st, ids⟩ hk hQt ⟨hidsEq, hR_lw, hR_rt⟩ v hv
    dsimp only [lWireR0_sigma_eq] at hidsEq; subst hidsEq
    let qv := (slotOtccaCodec ℓ Pt).qenc t; rw [hR0_S] at hv
    obtain ⟨v0, hv0, rfl⟩ := mem_gsupp_dynHandleWrap A _ st qv idA idB hv
    have hv0_op := hTr X₀.handle idA idB (.cons (t := X₀.σ) st (.cons qv .nil)) v0 hv0
    have hEq := congr_instDynRed_reSampC_handle_sigma L f idA idB (σ₀ := σ₀) rfl rfl (hInst idA idB)
      (fun σ hσ c => ((v0.1, hσ.symm ▸ (v0.2 : σ₀.denote)) : ((slotOtccaCodec ℓ Pt).R.prod σ).denote) ∈
        gsupp I_op A₀ (wireEval (LW_Lift C encT hw0 c)
          (.cons (hσ.symm ▸ (st : σ₀.denote)) (.cons qv .nil))))
    have hv0_rl := gsupp_fsLiftRest1_handle_of_op (n_red := n_red) hw0 C encT
      (fsLWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q)) rfl (st : σ₀.denote) qv
      (v0.1, (v0.2 : σ₀.denote)) (hEq.mp hv0_op)
    have hQin : slotQueryFit ℓ n_red t ∧
        natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t :=
      ⟨hQt.1, natFieldsFit_slot_of_natFit60 hWin.1 t hQt.2.1⟩
    obtain ⟨hResp, htSer, hR_rt'⟩ := (hRtSpec idA idB).2.2.2.2.2.2.2 k t st hk hQin hR_rt _ hv0_rl
    have hR_lw' := ((hTight idA idB).2.2.1 k t st hQt hR_lw).1 _ hv0_rl
    have hSlotOK : SlotRespOK ℓ t v0.1 := by
      rcases t with _ | _ <;> rcases hvo : v0.1 with o | o <;> rw [hvo] at hResp
      · dsimp only [SlotRespOK, FsCodeDefs.fsSlotAnsCap]
        rcases o with _ | ct
        · rw [Option.map_none, encode_option_none_len]; clear * -; bound_solve
        · rw [Option.map_some, encode_option_some_len]; have := hResp ct rfl; omega
      · exact False.elim hResp
      · exact False.elim hResp
      · trivial
    exact ⟨htSer, postStep_of_slotRespOK_shared hLaw t v0.1 hSlotOK, ⟨rfl, hR_lw', hR_rt'⟩⟩
  · rintro ⟨⟨idA, idB⟩, ⟨⟩⟩ v hv; rw [hR0_I] at hv
    obtain ⟨v0, hv0, rfl⟩ := mem_gsupp_dynInitWrap (rIn := rIn0) A _ idA idB () hv
    have hv0_op := hTr X₀.init idA idB (.cons (t := rIn0) () .nil) v0 hv0
    have hEq := congr_instDynRed_reSampC_init_sigma L f idA idB (σ₀ := σ₀) rfl rfl (hInst idA idB)
      (fun σ hσ c => ((v0.1, hσ.symm ▸ (v0.2 : σ₀.denote)) : (Ty.unit.prod σ).denote) ∈
        gsupp I_op A₀ (wireEval (LW_Lift C encT hw0 c) (.cons () .nil)))
    have hv0_st : (v0.2 : σ₀.denote) = ([], (false, false)) :=
      lWire_init_gsupp_st (n_red := n_red) hw0 C idA idB encT
        (v0.1, (v0.2 : σ₀.denote)) (hEq.mp hv0_op)
    dsimp only [Reach, lWireDynReach]
    change (idA, idB) = (idA, idB) ∧ lWireReach q (fsQ q) (v0.2 : σ₀.denote) ∧
      lWireRtReach hWin hLaw hPtF hℓ hq32 hW C encT idA idB (fsQ q) (v0.2 : σ₀.denote)
    rw [hv0_st]
    exact ⟨rfl, ⟨by change 0 + fsQ q ≤ fsQ q; clear * -; bound_solve, fun _ h => by cases h⟩,
      (hRtSpec idA idB).2.2.2.2.2.2.1⟩

private theorem lWireRed_dyn_fitsW_finish {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin; let I_R := LW_I_R ℓ w Pt hw0
    let A := fsWirePadA ℓ Pt C encT w hw0 n_red
    let R₀ := fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (reSampR (fsSampFn ℓ Pt w hw0)
      (elimDynRed (pureOpLiftFs ℓ Pt C encT)
        (fsLWireRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q))))
    let Reach := lWireDynReach hWin hLaw hPtF hℓ hq32 hW C encT
    ∀ xIn k s b, k ≤ fsQ q → Reach xIn k s →
      compFitsW w (aEnc ℓ Pt) A R₀.finish (.cons s (.cons b .nil)) := by
  intro hw0 I_R A R₀ Reach xIn k s b _ ⟨hidsEq, hR_lw, hR_rt⟩
  let f := fsSampFn ℓ Pt w hw0; let L := pureOpLiftFs ℓ Pt C encT; let emb := pureOpEmbFs ℓ Pt C encT
  let X₀ := fsLWireRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q)
  let I_op := LW_I_op ℓ w Pt C encT hw0; let restL := LW_RestL ℓ Pt; let σ₀ := LW_σ ℓ Pt
  let A_add : AnsPred (Iface.addRest I_op restL) := A
  let A₀ : AnsPred I_op := fun g x y => A_add (.inl g) x y
  have hInst := fun idA idB => fsLWireRedAtomicExt_inst_eq (Pt := Pt) (qR := fsQ q) hℓ C encT idA idB
  obtain ⟨_, _, hR0_F⟩ := elimDynRed_fsLiftRest1_eqs (W := WireG ℓ) C encT f X₀
  have hRtSpec := Classical.choose_spec (lWire_atomic_rt hWin hLaw hPtF hℓ hq32 hW C encT)
  have hIpad_fit : ∀ {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) (Iface.addRest I_op restL) Γ t)
      (ρ : Env Γ), compFitsW (I := fsPadIface ℓ Pt C encT (WireG ℓ) I_R) w (aEnc ℓ Pt) A c ρ =
        compFitsW (I := Iface.addRest I_op restL) w (aEnc ℓ Pt) A_add c ρ := fun _ _ => rfl
  rcases xIn with ⟨⟨idA, idB⟩, ⟨⟩⟩; rcases s with ⟨st, ids⟩
  dsimp only [lWireR0_sigma_eq] at hidsEq hR_lw; subst hidsEq; rw [hR0_F]
  have hStFit : ValFitsW w (aEnc ℓ Pt) σ₀ st :=
    ⟨valFitsW_wireSaltList hWin.1 hq32 st.1 (by have := hR_lw.1; omega) hR_lw.2, trivial, trivial⟩
  refine compFitsW_dynFinishWrap hWin.1 A _ st b idA idB hStFit trivial ?_
  erw [hIpad_fit, compFitsW_inlR_iff I_op restL w (aEnc ℓ Pt) A_add]
  have hEq := congr_instDynRed_reSampC_finish_sigma L f idA idB (σ₀ := σ₀) rfl rfl (hInst idA idB)
    (fun σ hσ c => compFitsW w (aEnc ℓ Pt) A₀ (LW_Lift C encT hw0 c)
      (.cons (hσ.symm ▸ (st : σ₀.denote)) (.cons b .nil)))
  exact compFitsW_liftC_elimDynComp emb hWin I_R _ _ _ (fun _ => rfl) A₀ idA idB
    (reSampC f X₀.finish) (.cons (t := X₀.σ) st (.cons b .nil))
    (hEq.symm.mp ((compFitsW_inlR_iff I_op restL w (aEnc ℓ Pt) A_add _ _).1
      ((hRtSpec idA idB).2.2.1 k st b hR_rt)))

private theorem lWireRed_dyn_fitsW {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin; let I_R := LW_I_R ℓ w Pt hw0
    let A := fsWirePadA ℓ Pt C encT w hw0 n_red
    let R₀ := fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (reSampR (fsSampFn ℓ Pt w hw0)
      (elimDynRed (pureOpLiftFs ℓ Pt C encT)
        (fsLWireRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q))))
    let Reach := lWireDynReach hWin hLaw hPtF hℓ hq32 hW C encT
    (∀ xIn, ValFitsW w (aEnc ℓ Pt) (dynInTy .unit) xIn →
      compFitsW w (aEnc ℓ Pt) A R₀.init (.cons xIn .nil)) ∧
    (∀ xIn k t s, k < fsQ q → sessSlotQPred ℓ n_red t → Reach xIn (k + 1) s →
      compFitsW w (aEnc ℓ Pt) A R₀.handle (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
    (∀ xIn k s b, k ≤ fsQ q → Reach xIn k s →
      compFitsW w (aEnc ℓ Pt) A R₀.finish (.cons s (.cons b .nil))) := by
  intro hw0 I_R A R₀ Reach
  let f := fsSampFn ℓ Pt w hw0; let L := pureOpLiftFs ℓ Pt C encT; let emb := pureOpEmbFs ℓ Pt C encT
  let X₀ := fsLWireRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q)
  let I_op := LW_I_op ℓ w Pt C encT hw0; let restL := LW_RestL ℓ Pt; let σ₀ := LW_σ ℓ Pt
  let A_add : AnsPred (Iface.addRest I_op restL) := A
  let A₀ : AnsPred I_op := fun g x y => A_add (.inl g) x y
  have hInst := fun idA idB => fsLWireRedAtomicExt_inst_eq (Pt := Pt) (qR := fsQ q) hℓ C encT idA idB
  obtain ⟨hR0_I, hR0_S, _⟩ := elimDynRed_fsLiftRest1_eqs (W := WireG ℓ) C encT f X₀
  have hRtSpec := Classical.choose_spec (lWire_atomic_rt hWin hLaw hPtF hℓ hq32 hW C encT)
  have hIpad_fit : ∀ {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) (Iface.addRest I_op restL) Γ t)
      (ρ : Env Γ), compFitsW (I := fsPadIface ℓ Pt C encT (WireG ℓ) I_R) w (aEnc ℓ Pt) A c ρ =
        compFitsW (I := Iface.addRest I_op restL) w (aEnc ℓ Pt) A_add c ρ := fun _ _ => rfl
  have hValSt0 : ∀ k (st : σ₀.denote), lWireReach q k st → ValFitsW w (aEnc ℓ Pt) σ₀ st :=
    fun _ st hRst =>
      ⟨valFitsW_wireSaltList hWin.1 hq32 st.1 (by have := hRst.1; omega) hRst.2, trivial, trivial⟩
  let rIn0 : Ty (atomicSig ℓ Pt) := mapTy
    (lWireMacroBundleExt (Pt := Pt) ℓ C encT).baseTy .unit
  refine ⟨?_, ?_, lWireRed_dyn_fitsW_finish hWin hLaw hPtF hℓ hq32 hW C encT⟩
  · rintro ⟨⟨idA, idB⟩, ⟨⟩⟩ _; rw [hR0_I]
    refine compFitsW_dynInitWrap (rIn := rIn0) hWin.1 A _ idA idB () trivial ?_
    erw [hIpad_fit, compFitsW_inlR_iff I_op restL w (aEnc ℓ Pt) A_add]
    have hEq := congr_instDynRed_reSampC_init_sigma L f idA idB (σ₀ := σ₀) rfl rfl (hInst idA idB)
      (fun _ _ c => compFitsW w (aEnc ℓ Pt) A₀ (LW_Lift C encT hw0 c) (.cons () .nil))
    exact compFitsW_liftC_elimDynComp emb hWin I_R _ _ _ (fun _ => rfl) A₀ idA idB
      (reSampC f X₀.init) (.cons () .nil)
      (hEq.symm.mp ((compFitsW_inlR_iff I_op restL w (aEnc ℓ Pt) A_add _ _).1 (hRtSpec idA idB).1))
  · rintro ⟨⟨idA, idB⟩, ⟨⟩⟩ k t ⟨st, ids⟩ _ hQt ⟨hidsEq, hR_lw, hR_rt⟩
    dsimp only [lWireR0_sigma_eq] at hidsEq; subst hidsEq
    let qv := (slotOtccaCodec ℓ Pt).qenc t
    have hQin : slotQueryFit ℓ n_red t ∧
        natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t :=
      ⟨hQt.1, natFieldsFit_slot_of_natFit60 hWin.1 t hQt.2.1⟩
    rw [hR0_S]
    refine compFitsW_dynHandleWrap hWin.1 A _ st qv idA idB (hValSt0 (k + 1) st hR_lw)
      (valFitsW_slotQenc hWin hℓ hW t hQin.1 hQin.2) ?_
    erw [hIpad_fit, compFitsW_inlR_iff I_op restL w (aEnc ℓ Pt) A_add]
    have hEq := congr_instDynRed_reSampC_handle_sigma L f idA idB (σ₀ := σ₀) rfl rfl (hInst idA idB)
      (fun σ hσ c => compFitsW w (aEnc ℓ Pt) A₀ (LW_Lift C encT hw0 c)
        (.cons (hσ.symm ▸ (st : σ₀.denote)) (.cons qv .nil)))
    exact compFitsW_liftC_elimDynComp emb hWin I_R _ _ _ (fun _ => rfl) A₀ idA idB
      (reSampC f X₀.handle) (.cons (t := X₀.σ) st (.cons qv .nil))
      (hEq.symm.mp ((compFitsW_inlR_iff I_op restL w (aEnc ℓ Pt) A_add _ _).1
        ((hRtSpec idA idB).2.1 k t st hQin hR_rt)))

end LWireDynWireIrred

private theorem lWireRed_dyn_qFit {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin; let I_R := LW_I_R ℓ w Pt hw0
    let A := fsWirePadA ℓ Pt C encT w hw0 n_red; let Q_domWire := lwQDomWire ℓ w n_red hw0 C encT
    let R₀ := fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (reSampR (fsSampFn ℓ Pt w hw0)
      (elimDynRed (pureOpLiftFs ℓ Pt C encT)
        (fsLWireRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q))))
    let Reach := lWireDynReach hWin hLaw hPtF hℓ hq32 hW C encT
    (∀ xIn, compQFit A Q_domWire R₀.init (.cons xIn .nil)) ∧
    (∀ xIn k t s, k < fsQ q → sessSlotQPred ℓ n_red t → Reach xIn (k + 1) s →
      compQFit A Q_domWire R₀.handle (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
    (∀ xIn k s b, k ≤ fsQ q → Reach xIn k s →
      compQFit A Q_domWire R₀.finish (.cons s (.cons b .nil))) := by
  intro hw0 I_R A Q_domWire R₀ Reach
  let f := fsSampFn ℓ Pt w hw0; let L := pureOpLiftFs ℓ Pt C encT; let emb := pureOpEmbFs ℓ Pt C encT
  let X₀ := fsLWireRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q)
  let I_op := LW_I_op ℓ w Pt C encT hw0; let restL := LW_RestL ℓ Pt; let σ₀ := LW_σ ℓ Pt
  let A_add : AnsPred (Iface.addRest I_op restL) := A
  let Q_domAdd : ∀ g : (Iface.addRest I_op restL).Tag,
    ((Iface.addRest I_op restL).dom g).denote → Prop := Q_domWire
  let A₀ : AnsPred I_op := fun g x y => A_add (.inl g) x y
  have hInst := fun idA idB => fsLWireRedAtomicExt_inst_eq (Pt := Pt) (qR := fsQ q) hℓ C encT idA idB
  obtain ⟨hR0_I, hR0_S, hR0_F⟩ := elimDynRed_fsLiftRest1_eqs (W := WireG ℓ) C encT f X₀
  have hRtSpec := Classical.choose_spec (lWire_atomic_rt hWin hLaw hPtF hℓ hq32 hW C encT)
  have hIpad_qf : ∀ {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) (Iface.addRest I_op restL) Γ t)
      (ρ : Env Γ), compQFit (I := fsPadIface ℓ Pt C encT (WireG ℓ) I_R) A Q_domWire c ρ =
        compQFit (I := Iface.addRest I_op restL) A_add Q_domAdd c ρ := fun _ _ => rfl
  let rIn0 : Ty (atomicSig ℓ Pt) := mapTy
    (lWireMacroBundleExt (Pt := Pt) ℓ C encT).baseTy .unit
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨idA, idB⟩, ⟨⟩⟩; rw [hR0_I]
    refine compQFit_dynInitWrap (rIn := rIn0) A _ idA idB () ?_
    erw [hIpad_qf, compQFit_inlR_iff I_op restL A_add Q_domAdd,
      compQFit_liftC_elimDynComp_iff emb I_R _ _ _ (fun _ => rfl) A₀
        (fun g x => Q_domAdd (.inl g) x) idA idB (reSampC f X₀.init) (.cons () .nil)]
    have hEq := congr_instDynRed_reSampC_init_sigma L f idA idB (σ₀ := σ₀) rfl rfl (hInst idA idB)
      (fun _ _ c => compQFit A₀ (fun g x => Q_domAdd (.inl g) x)
        (LW_Lift C encT hw0 c) (.cons () .nil))
    exact hEq.symm.mp ((compQFit_inlR_iff I_op restL A_add Q_domAdd _ _).1
      (compQFit_mono A (lWireQ_imp_qDomWire hw0 C encT) _ _ (hRtSpec idA idB).2.2.2.1))
  · rintro ⟨⟨idA, idB⟩, ⟨⟩⟩ k t ⟨st, ids⟩ _ hQt ⟨hidsEq, _, hR_rt⟩
    dsimp only [lWireR0_sigma_eq] at hidsEq; subst hidsEq
    let qv := (slotOtccaCodec ℓ Pt).qenc t
    have hQin : slotQueryFit ℓ n_red t ∧
        natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t :=
      ⟨hQt.1, natFieldsFit_slot_of_natFit60 hWin.1 t hQt.2.1⟩
    rw [hR0_S]
    refine compQFit_dynHandleWrap A _ st qv idA idB ?_
    erw [hIpad_qf, compQFit_inlR_iff I_op restL A_add Q_domAdd,
      compQFit_liftC_elimDynComp_iff emb I_R _ _ _ (fun _ => rfl) A₀
        (fun g x => Q_domAdd (.inl g) x) idA idB (reSampC f X₀.handle)
        (.cons (t := X₀.σ) st (.cons qv .nil))]
    have hEq := congr_instDynRed_reSampC_handle_sigma L f idA idB (σ₀ := σ₀) rfl rfl (hInst idA idB)
      (fun σ hσ c => compQFit A₀ (fun g x => Q_domAdd (.inl g) x) (LW_Lift C encT hw0 c)
        (.cons (hσ.symm ▸ (st : σ₀.denote)) (.cons qv .nil)))
    exact hEq.symm.mp ((compQFit_inlR_iff I_op restL A_add Q_domAdd _ _).1
      (compQFit_mono A (lWireQ_imp_qDomWire hw0 C encT) _ _
        ((hRtSpec idA idB).2.2.2.2.1 k t st hQin hR_rt)))
  · rintro ⟨⟨idA, idB⟩, ⟨⟩⟩ k ⟨st, ids⟩ b _ ⟨hidsEq, _, hR_rt⟩
    dsimp only [lWireR0_sigma_eq] at hidsEq; subst hidsEq; rw [hR0_F]
    refine compQFit_dynFinishWrap A _ st b idA idB ?_
    erw [hIpad_qf, compQFit_inlR_iff I_op restL A_add Q_domAdd,
      compQFit_liftC_elimDynComp_iff emb I_R _ _ _ (fun _ => rfl) A₀
        (fun g x => Q_domAdd (.inl g) x) idA idB (reSampC f X₀.finish)
        (.cons (t := X₀.σ) st (.cons b .nil))]
    have hEq := congr_instDynRed_reSampC_finish_sigma L f idA idB (σ₀ := σ₀) rfl rfl (hInst idA idB)
      (fun σ hσ c => compQFit A₀ (fun g x => Q_domAdd (.inl g) x) (LW_Lift C encT hw0 c)
        (.cons (hσ.symm ▸ (st : σ₀.denote)) (.cons b .nil)))
    exact hEq.symm.mp ((compQFit_inlR_iff I_op restL A_add Q_domAdd _ _).1
      (compQFit_mono A (lWireQ_imp_qDomWire hw0 C encT) _ _
        ((hRtSpec idA idB).2.2.2.2.2.1 k st b hR_rt)))

section LWireBundleIrred
attribute [local irreducible] wireEval exactX compFitsW compQFit gsupp

private theorem lWireRed_dyn_runtime_bundle {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := wireOtccaSurjR ℓ Pt w hw0; let I_R := LW_I_R ℓ w Pt hw0
    let _ := padDomCodec ℓ Pt C encT (WireG ℓ) I_R hI; let _ := padPairCodec ℓ Pt C encT (WireG ℓ) I_R hI
    let I_pad := LW_I_pad ℓ w Pt C encT hw0; let A := fsWirePadA ℓ Pt C encT w hw0 n_red
    let E := fsEMF0 ℓ Pt C encT w; let EC := LW_EC ℓ w n_red Pt C encT hw0
    let R := fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (reSampR (fsSampFn ℓ Pt w hw0) (dynFsLWireRed (Pt := Pt) ℓ C encT (fsQ q)))
    let Q_domWire := lwQDomWire ℓ w n_red hw0 C encT
    let PostStep : (SlotG Pt ℓ).Domain → List Bool → Prop := fun t outBits =>
      outBits.length ≤ sessSlotAnsCap ℓ t ∧
      BitCodec.encode (⟨t, (gameOf (SlotG Pt ℓ)).decR t outBits⟩ : Σ q', (SlotG Pt ℓ).Range q') = BitCodec.encode t ++ outBits
    ∃ Reach : ((IdentityKey × IdentityKey) × Unit) → ℕ → R.σ.denote → Prop,
      (∀ xIn, exactX A E EC R.init (.cons xIn .nil) ≤ fsSlotActualXI q) ∧
      (∀ xIn k t s, k < fsQ q → sessSlotQPred ℓ n_red t → Reach xIn (k + 1) s →
        exactX A E EC R.handle (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ≤ fsSlotActualXS ℓ n_red q) ∧
      (∀ xIn k s b, k ≤ fsQ q → Reach xIn k s →
        exactX A E EC R.finish (.cons s (.cons b .nil)) ≤ fsSlotActualXF) ∧
      (∀ xIn k t s, k < fsQ q → sessSlotQPred ℓ n_red t → Reach xIn (k + 1) s →
        ∀ v ∈ gsupp I_pad A (wireEval R.handle (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))),
          2 * (5 + (slotRTSer (ℓ := ℓ) (Pt := Pt) w).time v.1 + 5) ≤ fsOtherTS ℓ q ∧
          PostStep t ((slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1) ∧ Reach xIn k v.2) ∧
      (∀ xIn v, v ∈ gsupp I_pad A (wireEval R.init (.cons xIn .nil)) → Reach xIn (fsQ q) v.2) ∧
      (∀ xIn, ValFitsW w (aEnc ℓ Pt) (dynInTy .unit) xIn → compFitsW w (aEnc ℓ Pt) A R.init (.cons xIn .nil)) ∧
      (∀ xIn k t s, k < fsQ q → sessSlotQPred ℓ n_red t → Reach xIn (k + 1) s →
        compFitsW w (aEnc ℓ Pt) A R.handle (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
      (∀ xIn k s b, k ≤ fsQ q → Reach xIn k s → compFitsW w (aEnc ℓ Pt) A R.finish (.cons s (.cons b .nil))) ∧
      (∀ xIn, compQFit A Q_domWire R.init (.cons xIn .nil)) ∧
      (∀ xIn k t s, k < fsQ q → sessSlotQPred ℓ n_red t → Reach xIn (k + 1) s →
        compQFit A Q_domWire R.handle (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
      (∀ xIn k s b, k ≤ fsQ q → Reach xIn k s → compQFit A Q_domWire R.finish (.cons s (.cons b .nil))) := by
  intro hw0 hI I_R _ _ I_pad A E EC R Q_domWire PostStep
  let R₀ := fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (Cd := slotOtccaCodec ℓ Pt) (reSampR (fsSampFn ℓ Pt w hw0) (elimDynRed (pureOpLiftFs ℓ Pt C encT) (fsLWireRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q))))
  have hDyn : dynFsLWireRed (Pt := Pt) ℓ C encT (fsQ q) =
      elimDynRed (pureOpLiftFs ℓ Pt C encT) (fsLWireRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q)) :=
    congrArg (elimDynRed (pureOpLiftFs ℓ Pt C encT)) (if_true_eq_local hℓ _ _)
  have hR_eq : R = R₀ := by dsimp only [R, R₀]; rw [hDyn]
  suffices hGoal : ∀ (R' : CostedReduction (atomicFsOps ℓ Pt C encT) I_pad (SlotG Pt ℓ) (slotOtccaCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool),
      R' = R₀ → ∃ Reach : ((IdentityKey × IdentityKey) × Unit) → ℕ → R'.σ.denote → Prop,
        (∀ xIn, exactX A E EC R'.init (.cons xIn .nil) ≤ fsSlotActualXI q) ∧
        (∀ xIn k t s, k < fsQ q → sessSlotQPred ℓ n_red t → Reach xIn (k + 1) s →
          exactX A E EC R'.handle (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ≤ fsSlotActualXS ℓ n_red q) ∧
        (∀ xIn k s b, k ≤ fsQ q → Reach xIn k s → exactX A E EC R'.finish (.cons s (.cons b .nil)) ≤ fsSlotActualXF) ∧
        (∀ xIn k t s, k < fsQ q → sessSlotQPred ℓ n_red t → Reach xIn (k + 1) s →
          ∀ v ∈ gsupp I_pad A (wireEval R'.handle (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))),
            2 * (5 + (slotRTSer (ℓ := ℓ) (Pt := Pt) w).time v.1 + 5) ≤ fsOtherTS ℓ q ∧
                PostStep t ((slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1) ∧ Reach xIn k v.2) ∧
        (∀ xIn v, v ∈ gsupp I_pad A (wireEval R'.init (.cons xIn .nil)) → Reach xIn (fsQ q) v.2) ∧
        (∀ xIn, ValFitsW w (aEnc ℓ Pt) (dynInTy .unit) xIn → compFitsW w (aEnc ℓ Pt) A R'.init (.cons xIn .nil)) ∧
        (∀ xIn k t s, k < fsQ q → sessSlotQPred ℓ n_red t → Reach xIn (k + 1) s → compFitsW w (aEnc ℓ Pt) A R'.handle (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
        (∀ xIn k s b, k ≤ fsQ q → Reach xIn k s → compFitsW w (aEnc ℓ Pt) A R'.finish (.cons s (.cons b .nil))) ∧
        (∀ xIn, compQFit A Q_domWire R'.init (.cons xIn .nil)) ∧
        (∀ xIn k t s, k < fsQ q → sessSlotQPred ℓ n_red t → Reach xIn (k + 1) s → compQFit A Q_domWire R'.handle (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
        (∀ xIn k s b, k ≤ fsQ q → Reach xIn k s → compQFit A Q_domWire R'.finish (.cons s (.cons b .nil))) from hGoal R hR_eq
  rintro _ rfl
  obtain ⟨hXI, hXS, hXF⟩ := lWireRed_dyn_exactX hWin hLaw hPtF hℓ hq32 hW C encT
  obtain ⟨hPost, hInitR⟩ := lWireRed_dyn_reach_post hWin hLaw hPtF hℓ hq32 hW C encT
  obtain ⟨hFI, hFS, hFF⟩ := lWireRed_dyn_fitsW hWin hLaw hPtF hℓ hq32 hW C encT
  obtain ⟨hQI, hQS, hQF⟩ := lWireRed_dyn_qFit hWin hLaw hPtF hℓ hq32 hW C encT
  exact ⟨lWireDynReach hWin hLaw hPtF hℓ hq32 hW C encT, hXI, hXS, hXF, hPost, hInitR, hFI, hFS, hFF, hQI, hQS, hQF⟩

/-- **Unconditional `bPrim`-parametric `SessAdv1Spec` for `(dynFsCompiledReds …).lWireRed`**
(`0` `Fits w (qep + 1)` binders), matching `SessionRedsPhaseSpecs.lWireRed` verbatim. -/
private theorem dynFsCompiledReds_lWireRed_sessAdv1Spec_bPrim {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbPrim : ∀ pq, bPrim pq ≤ sessAllPrimCap ℓ pq.1)
    (hNE : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim) :
    SessAdv1Spec ℓ Pt (SlotG Pt ℓ) (WireG ℓ)
      (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
      (wireAnsBudget ℓ) (sessQueryMaxWire ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimeSlot ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red)
      primImpl (dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).lWireRed
      (sessSlotQPred ℓ n_red) (fun _ => True) (fun _ _ => True) bPrim := by
  let hw0 := pos_of_ramWordWindow hWin
  obtain ⟨hPtLe, hPtEq⟩ := ptBitsOf_spec hPtF
  have hw64 : 64 ≤ w := hWin.1; have hw192 : w ≤ 192 := hWin.2
  let C_max := 2 ^ 27 + 2 ^ 14 * fsQ q
  have hC_max : C_max ≤ 2 ^ 28 + 2 ^ 20 * fsQ q := by dsimp only [C_max]; omega
  let B := Hmax (fsHB ℓ n_red) (fsSlotTightDelta ℓ n_red q C_max) (fsQ q) + fsOtherTS ℓ q
  obtain ⟨hBFits, hBBank⟩ := fsSlotTight_bank_and_fits hWin hℓ hW hC_max
  have hcapP := fits_fsPrimAnsCap hWin hℓ hW; have hcapW := fits_fsWireAnsCap hWin hℓ hW
  have hStatic := (dynFsCompiledReds_static C encT w hw0 n_red qep q hWin hℓ hW hPtLe).2.2.2.2.2.2.1
  let hI := wireOtccaSurjR ℓ Pt w hw0; let I_R := LW_I_R ℓ w Pt hw0
  let _ := padDomCodec ℓ Pt C encT (WireG ℓ) I_R hI; let _ := padPairCodec ℓ Pt C encT (WireG ℓ) I_R hI
  let I_pad := LW_I_pad ℓ w Pt C encT hw0; let e := WireIso.ofSurj (fsPadSurj ℓ Pt C encT (WireG ℓ) I_R hI)
  let A := fsWirePadA ℓ Pt C encT w hw0 n_red; let E := fsEMF0 ℓ Pt C encT w
  let sc := fsAdvSampCode ℓ Pt C encT (WireG ℓ) (J := I_R) w hw0; let qc := wireOtccaQC ℓ Pt C encT w hw0 n_red
  let EC := LW_EC ℓ w n_red Pt C encT hw0; let f := fsSampFn ℓ Pt w hw0
  let R : CostedReduction (atomicFsOps ℓ Pt C encT) I_pad (SlotG Pt ℓ) (slotOtccaCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool :=
    fsLiftRest1 ℓ Pt C encT (WireG ℓ) I_R (reSampR f (dynFsLWireRed (Pt := Pt) ℓ C encT (fsQ q)))
  have hFinA : GsuppFiniteAll I_pad A := gsuppFiniteAll_of_padA hLaw (fun _ _ _ h => h)
    (fun g₀ => ⟨wireOtccaCod_adm g₀, fsWireAnsCap ℓ n_red g₀, fun _ _ h => h⟩) (fun _ _ _ h => h)
  obtain ⟨⟨hcI, hcS, hcF⟩, hLI, hLS, hLF⟩ := lWireRed_dyn_cost_and_layout (Pt := Pt) (n_red := n_red) (q := q) hWin hℓ C encT
  have hXI := compXB_exactX A E EC hFinA R.init
  have hXS := compXB_exactX A E EC hFinA R.handle
  have hXF := compXB_exactX A E EC hFinA R.finish
  let ansG_cap : (WireG ℓ).Domain → ℕ := fun wq => match wq with | .inl _ => fsWireAnsCap ℓ n_red .enc | .inr _ => fsWireAnsCap ℓ n_red .dec
  have hbPrim0 : ∀ pq, bPrim pq ≤ Computational.Proofs.WordRAM.Session.SessionAllPrimCap.sessAllPrimCap ℓ pq.1 :=
    fun pq => (sessAllPrimCap_eq_local ℓ pq.1).symm ▸ hbPrim pq
  have hGenHT := dynLWireRed_genHT (n := n_red) (q := q) C encT hw0 hWin.1 hWin.2 hLaw hPtEq hcapP hcapW
    (ShortAnsAt (wireSpec I_pad) (ansBudgetSum bPrim ansG_cap ∘ e.toQ))
    (fun o x r hr => shortAnsAt_fsPad_prim wireG_sigma_split hI hbPrim0 o x r hr)
    (fun g₀ x r hr => by
      have hpad := shortAnsAt_fsPad_game_pad wireG_sigma_split hI g₀ (fsWireAnsCap ℓ n_red g₀) x r (by cases g₀ <;> exact le_rfl) hr
      change (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((wireOtccaTargetIface ℓ Pt).cod g₀) _) r).length ≤ fsWireAnsCap ℓ n_red g₀
      rwa [wireOtcca_ans_layEnc g₀ x r])
  let P_out := ShortAnsAt (wireSpec I_pad) (ansBudgetSum bPrim (wireAnsBudget ℓ) ∘ e.toQ)
  let Q_domWire := lwQDomWire ℓ w n_red hw0 C encT
  let qBufStrong := stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) (WireG ℓ) (sessQueryMaxWire ℓ n_red) (qPredStrongWire ℓ n_red)
  have hExpr0 : ∀ {Γ' t'} (ex : Expr (atomicFsOps ℓ Pt C encT) Γ' t'), ExprOps fsOpB0 ex →
      Computational.Proofs.WordRAM.Compile.ExprCompile.GenOK w RAMMacros.none (aEnc ℓ Pt) 35
        (compileExpr w E ex) (exprLen E ex) (exprReq E ex) (exprExtra E ex) ex := fun ex hex => by
    rw [← sEnc_eq_aEnc]; exact compileExpr_sumInl_okOn (compEMF ℓ Pt w) (compEMF_extOKOn_opB ℓ Pt w 35 hWin.1 (by omega) RAMMacros.none) (by decide) (by omega) ex hex
  have hscOK : SampCodeOK (O := atomicFsOps ℓ Pt C encT) w RAMMacros.none (aEnc ℓ Pt) A 35 sc := by
    rw [← sEnc_eq_aEnc]; exact fsAdvSampCode_ok35 ℓ Pt C encT (WireG ℓ) hWin.1 A rfl
  have hqcCan := wireOtccaQC_canonAt (n := n_red) C encT hw0 hWin.1 hWin.2 hLaw hPtEq hcapP hcapW P_out Q_domWire qBufStrong
    (fun g x hL _ hQ => stageQBufOKWhere_of_fsPad (WireG ℓ) hI (qPredStrongWire ℓ n_red) g x hL (by rcases g with ((_ | _ | _) | _) <;> exact hQ.2))
  have hLoopCan := concreteLoopCanonOK (O := atomicFsOps ℓ Pt C encT) (P := P_out) (Q := Q_domWire) (qBufOK := qBufStrong) (w := w) (enc := aEnc ℓ Pt) (A := A) sc qc (le_refl 35)
  have hSafe := dynFsLWireRedR_safeAt_isLeft (Pt := Pt) ℓ C encT hw0 (fsQ q) A
  have hO0 := dynFsLWireRedR_ops0 (Pt := Pt) (ℓ := ℓ) C encT hw0 (fsQ q)
  have hCanI := asmCompileComp_canonOn_at E sc qc concreteCompMapCfmCode (fun g x => g.isLeft = true ∧ lWireAd66 (C := C) (encT := encT) g x) hExpr0 hscOK hqcCan hLoopCan (by decide) hSafe.1 hXI hO0.1
  have hCanS := asmCompileComp_canonOn_at E sc qc concreteCompMapCfmCode (fun g x => g.isLeft = true ∧ lWireAd66 (C := C) (encT := encT) g x) hExpr0 hscOK hqcCan hLoopCan (by decide) hSafe.2.1 hXS hO0.2.1
  have hCanF := asmCompileComp_canonOn_at E sc qc concreteCompMapCfmCode (fun g x => g.isLeft = true ∧ lWireAd66 (C := C) (encT := encT) g x) hExpr0 hscOK hqcCan hLoopCan (by decide) hSafe.2.2 hXF hO0.2.2
  let PostStep : (SlotG Pt ℓ).Domain → List Bool → Prop := fun t outBits =>
    outBits.length ≤ sessSlotAnsCap ℓ t ∧ BitCodec.encode (⟨t, (gameOf (SlotG Pt ℓ)).decR t outBits⟩ : Σ q', (SlotG Pt ℓ).Range q') = BitCodec.encode t ++ outBits
  obtain ⟨Reach, hXI_le, hXS_le, hXF_le, hRtime, hInitReach, hFitsI, hFitsS, hFitsF, hQOutI, hQOutS, hQOutF⟩ :=
    lWireRed_dyn_runtime_bundle (Pt := Pt) (n_red := n_red) (qep := qep) (q := q) hWin hLaw hPtF hℓ hq32 hW C encT
  have hQok : ∀ t, sessSlotQPred ℓ n_red t →
      InOK w (fsHB ℓ n_red) (BitCodec.encode t) ∧
        ValFitsW w (aEnc ℓ Pt) (slotOtccaCodec ℓ Pt).Q ((slotOtccaCodec ℓ Pt).qenc t) ∧
      66 * (BitCodec.encode t).length + w + 4120 ≤ fsOtherTD ℓ n_red := fun t ht =>
    ⟨inOK_fsHB_of_slot_le hWin hℓ hW (sessSlotQPred_encode_le ht),
     valFitsW_slotQenc hWin hℓ hW t ht.1 (natFieldsFit_slot_of_natFit60 hWin.1 t ht.2.1),
     by have hlen := sessSlotQPred_encode_le ht; dsimp only [sessQueryMaxSlot, fsOtherTD] at hlen ⊢; omega⟩
  have hQLeft_all := redQueriesIn_liftRestRed_isLeft (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ)) (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl I_R) (LW_RestL ℓ Pt) (reSampR f (dynFsLWireRed (Pt := Pt) ℓ C encT (fsQ q)))
  have hQSmall_all := (fsLiftRest1_reSampR_small_and_ops f (dynFsLWireRed (Pt := Pt) ℓ C encT (fsQ q)) (dynFsLWireRed_fsPreSmall C encT)).1
  obtain ⟨hNoPrimI, hNoPrimF, hQPI, hQGI, hQPS, hQGS, hQPF, hQGF⟩ := lWireRed_queries_bounds (Pt := Pt) (q := q) hℓ hw0 C encT
  let Q_init : PhaseQSpec := ⟨0, 0, 512, 0⟩
  let Q_step : PhaseQSpec := ⟨2, 1, 512, fsSlotActualXS ℓ n_red q / 1536⟩
  let Q_fin : PhaseQSpec := ⟨0, 0, 512, 0⟩
  obtain ⟨⟨_, hTK, htI, htS, htF⟩, Inv, hPhases0⟩ :=
    dynFsSlot1_phases_closed (C_max := C_max) (B := B) (n := n_red) (q := q) (WireG ℓ) hWin hLaw (lawful_wireG_domain ℓ) hPtF C encT hI le_rfl hBFits hBBank
      A E qc R bPrim (wireAnsBudget ℓ) ansG_cap (sessQueryMaxWire ℓ n_red) (qPredStrongWire ℓ n_red) (fun _ => True) PostStep
      (shortAnsNonemptyAt_sum_default (WireG ℓ) hNE wireG_sigma_split fun gq => by
        have hpos : 1 ≤ wireAnsBudget ℓ gq := by dsimp only [wireAnsBudget]; omega
        have hl : ((OracleRangeCodec.codec (G := WireG ℓ) gq).encode default).length = 1 := by rcases gq with _ | _ <;> rfl
        omega)
      (fun _ _ => trivial) (fun wq hq => by cases wq <;> exact wireAnsBudget_le_cap_of_strong _ hq)
      (mul_1536_wtStageExtra_le_wireOtccaQC_XQ C encT hWin.1 hw0 hbPrim0)
      ⟨hQSmall_all.init, hQSmall_all.handle, hQSmall_all.finish⟩ ⟨hQLeft_all.init, hQLeft_all.handle, hQLeft_all.finish⟩
      hcI hcS hcF sc hLI hLS hLF (Reach := Reach) (Q_ok := sessSlotQPred ℓ n_red) hQok
      _ (compXBSum_of_compXB hXI) hXI_le _ (compXBSum_of_compXB hXS) hXS_le _ (compXBSum_of_compXB hXF) hXF_le
      (hGenHT.init hXI) (hGenHT.handle hXS) (hGenHT.finish hXF)
      (genCanonC_of_q_eq (by rintro ((_ | _ | _) | _) _ <;> rfl) hCanI)
      (genCanonC_of_q_eq (by rintro ((_ | _ | _) | _) _ <;> rfl) hCanS)
      (genCanonC_of_q_eq (by rintro ((_ | _ | _) | _) _ <;> rfl) hCanF)
      (fun g x y hQ hSA => shortAnsAt_to_fsWirePadA C encT hw0 hbPrim0
        (fun g' x' => g'.isLeft = true ∧ match g', x' with
          | .inl (.inr (.inr g₀)), x₀ => qPredStrongWire ℓ n_red (hI.toQ g₀ x₀) ∧
              (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ sessQueryMaxWire ℓ n_red
          | _, _ => True)
        (fun g₀ _ hQ₀ => by cases g₀ <;> exact wireAnsBudget_le_cap_of_strong _ hQ₀.2.1) g x y hQ.1 (by rcases g with ((_ | _ | _) | _) <;> exact hQ) hSA)
      hRtime hInitReach hFitsI hFitsS hFitsF
      (fun xIn => compQFit_of_q_eq (by rintro ((_ | _ | _) | _) _ <;> rfl) (hQOutI xIn))
      (fun xIn k t s hk hQt hR => compQFit_of_q_eq (by rintro ((_ | _ | _) | _) _ <;> rfl) (hQOutS xIn k t s hk hQt hR))
      (fun xIn k s b hk hR => compQFit_of_q_eq (by rintro ((_ | _ | _) | _) _ <;> rfl) (hQOutF xIn k s b hk hR))
      Q_init Q_step Q_fin
      ⟨rfl, Or.inr (queriesIn_of_eq (by rintro ((_ | _ | _) | _) <;> rfl) hNoPrimI),
        le_of_eq_of_le ((queries_congr_wQ (by rintro ((_ | _ | _) | _) <;> rfl) (fun _ => 0) R.init).trans hQPI) (Nat.zero_le _),
        le_of_eq_of_le ((queries_congr_wQ (by rintro ((_ | _ | _) | _) <;> rfl) (fun _ => 0) R.init).trans hQGI) (Nat.zero_le _)⟩
      ⟨rfl, Or.inl le_rfl, le_of_eq_of_le (queries_congr_wQ (by rintro ((_ | _ | _) | _) <;> rfl) (fun _ => 0) R.handle) hQPS,
        le_of_eq_of_le (queries_congr_wQ (by rintro ((_ | _ | _) | _) <;> rfl) (fun _ => 0) R.handle) hQGS⟩
      ⟨rfl, Or.inr (queriesIn_of_eq (by rintro ((_ | _ | _) | _) <;> rfl) hNoPrimF),
        le_of_eq_of_le ((queries_congr_wQ (by rintro ((_ | _ | _) | _) <;> rfl) (fun _ => 0) R.finish).trans hQPF) (Nat.zero_le _),
        le_of_eq_of_le ((queries_congr_wQ (by rintro ((_ | _ | _) | _) <;> rfl) (fun _ => 0) R.finish).trans hQGF) (Nat.zero_le _)⟩
  let Tlwire := Computational.Proofs.WordRAM.Compile.CompileSim.compileRedB 35 w E
    (asmExtCodeC sc qc concreteCompMapCfmCode) R
    (nativeRC E (asmExtCodeC sc qc concreteCompMapCfmCode) R
      (dynFsSlotCC ℓ Pt w hw0 n_red q) (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst
      (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q))
  have hTlwire_eq : Tlwire = (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).lWireRed := rfl
  have hLWInitP : Tlwire.initP = (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).lWireRed.initP := rfl
  have hLWHdlP : Tlwire.handleP = (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).lWireRed.handleP := rfl
  have hLWFinP : Tlwire.finishP = (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).lWireRed.finishP := rfl
  dsimp only [Tlwire] at hTlwire_eq hLWInitP hLWHdlP hLWFinP
  rw [hTlwire_eq] at hTK htI htS htF
  rw [hLWInitP, hLWHdlP, hLWFinP] at hPhases0
  let rcTight := nativeRC E EC R (dynFsSlotCC ℓ Pt w hw0 n_red q) (fsFB ℓ n_red)
    (fsHB ℓ n_red) fsDst (fsSlotActualXI q) (fsSlotActualXS ℓ n_red q) fsSlotActualXF
  have hTimeSum : (rcTight.init.tPre + (35 * R.init.cost + rcTight.init.xMax) +
        rcTight.init.tSuf + 1) +
      fsQ q * (rcTight.step.tPre + (35 * R.handle.cost + rcTight.step.xMax) +
        rcTight.step.tSuf + 1) +
      (rcTight.fin.tPre + (35 * R.finish.cost + rcTight.fin.xMax) +
        rcTight.fin.tSuf + 1) ≤
      sessPhaseTimeSlot ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red := by
    have hEq : ∀ R_any : CostedReduction (atomicFsOps ℓ Pt C encT) I_pad (SlotG Pt ℓ)
          (slotOtccaCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool,
        let rc := nativeRC E EC R_any (dynFsSlotCC ℓ Pt w hw0 n_red q) (fsFB ℓ n_red)
          (fsHB ℓ n_red) fsDst (fsSlotActualXI q) (fsSlotActualXS ℓ n_red q) fsSlotActualXF
        let pcI := SpkExtCode.initPCN (dynFsSlotCC ℓ Pt w hw0 n_red q) (fsFB ℓ n_red) (fsHB ℓ n_red)
          fsDst (compReq E EC R_any.init) (fsSlotActualXI q) (compLen E EC R_any.init)
          (dynInTy .unit) .unit
        let pcS := SpkExtCode.handlePCN (dynFsSlotCC ℓ Pt w hw0 n_red q) (fsFB ℓ n_red)
          fsDst (compReq E EC R_any.handle) (fsSlotActualXS ℓ n_red q) (compLen E EC R_any.handle)
          (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).R
        let pcF := SpkExtCode.finishPCN (dynFsSlotCC ℓ Pt w hw0 n_red q) (fsFB ℓ n_red)
          fsDst (compReq E EC R_any.finish) fsSlotActualXF (compLen E EC R_any.finish) .bool .bool
        ((rc.init.tPre + (35 * R_any.init.cost + rc.init.xMax) + rc.init.tSuf + 1) +
          fsQ q * (rc.step.tPre + (35 * R_any.handle.cost + rc.step.xMax) + rc.step.tSuf + 1) +
          (rc.fin.tPre + (35 * R_any.finish.cost + rc.fin.xMax) + rc.fin.tSuf + 1)) =
        ((pcI.tPre + (35 * R_any.init.cost + pcI.xMax) + pcI.tSuf + 1) +
          fsQ q * (pcS.tPre + (35 * R_any.handle.cost + pcS.xMax) + pcS.tSuf + 1) +
          (pcF.tPre + (35 * R_any.finish.cost + pcF.xMax) + pcF.tSuf + 1)) := fun _ => rfl
    dsimp only [rcTight]; rw [hEq R]
    exact fsSlot_total_time_le_shared (Pt := Pt) (n_red := n_red) (qep := qep) (q := q)
      hWin hℓ (hcI.trans hC_max) (hcS.trans hC_max) (hcF.trans hC_max)
  exact sessAdv1Spec_of_phases_closed (SlotG Pt ℓ) (WireG ℓ) primImpl
    (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).lWireRed (sessSlotQPred ℓ n_red) (fun _ => True)
    bPrim _ _ _ Q_init Q_step Q_fin Inv _ rfl
    (by change 6 ≤ numRegs; decide) (by change numRegs ≤ 256; decide)
    hStatic.1 hStatic.2 hTK htI htS htF hTimeSum
    (by clear * -; dsimp only [Q_init, Q_step, Q_fin]; omega)
    (by clear * -; dsimp only [Q_init, Q_step, Q_fin, ratchetFsAdapterBudgetN]; omega)
    (by clear * -; dsimp only [Q_init]; omega) (by clear * -; dsimp only [Q_step]; omega)
    (by clear * -; dsimp only [Q_fin]; omega) (by clear * -; dsimp only [Q_init]; omega)
    (by clear * -; dsimp only [Q_step]; omega) (by clear * -; dsimp only [Q_fin]; omega)
    (by have hExtra := fsSlot_wPrimExtra_sum_le (n_red := n_red) (qep := qep) (q := q) hℓ
        clear * - hExtra; dsimp only [Q_init, Q_step, Q_fin]; omega)
    (fun x => let ⟨hPI, hPS, hPF⟩ := hPhases0 x; ⟨hPI, fun f s h g hp _ => hPS f s h g hp, hPF⟩)

end LWireBundleIrred

/-- **Unconditional `SessAdv1Spec` for `(dynSessionRAMRedsTight …).fs.lWireRed`**
polymorphic over explicit `(hop2PrgParams, hop2PrfParams, xSFig8)`. -/
theorem dynSessionRAMRedsTight_lWireRed_sessAdv1Spec {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ) :
    SessAdv1Spec ℓ Pt (SlotG Pt ℓ) (WireG ℓ)
      (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
      (wireAnsBudget ℓ) (sessQueryMaxWire ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimeSlot ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red)
      primImpl
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w
        (pos_of_ramWordWindow hWin) n_red qep q hop2PrgParams hop2PrfParams xSFig8).fs.lWireRed
      (sessSlotQPred ℓ n_red) (fun _ => True) (fun _ _ => True)
      (fun pq => sessAllPrimCap ℓ pq.1) := by
  obtain ⟨k, hk, hEq⟩ := hPtF
  exact dynFsCompiledReds_lWireRed_sessAdv1Spec_bPrim hWin hLaw ⟨k, hk, hEq⟩ hℓ hq32 hW
    C encT primImpl (fun pq => sessAllPrimCap ℓ pq.1) (fun _ => le_rfl)
    (shortAnsNonemptyAt_sessAllPrimCap (fun p => (hEq p).trans_le hk))

end LWireRedCloser

end Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1PubWire
