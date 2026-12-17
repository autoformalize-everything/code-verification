/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DslMaps  -- proof-setup: allow-public-import dslMaps appears in public theorem signatures
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import dynFsCompiledReds and wrapFsRAMReds appear in public theorem signatures
public import Computational.Proofs.WordRAM.Session.DynSessionBounded  -- proof-setup: allow-public-import dynFsMapsAt appears in public theorem signatures
public import Computational.Proofs.WordRAM.Session.FsCodeDefs  -- proof-setup: allow-public-import fsWF_pub and fsWF_slot appear in public theorem signatures
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Tier1Tight
import Computational.Proofs.ReductionDsl.FsAtomicBounds
import Computational.Proofs.ReductionDsl.FsAtomicBoundsBase
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Session.AutoSessRestCongr
import Computational.Proofs.WordRAM.Session.DynSpkRegimeFsTransfer
import Computational.Proofs.WordRAM.Session.ElimDynTransferBase
import Computational.Proofs.WordRAM.Session.ElimDynTransferEval
import Computational.Proofs.WordRAM.Session.FsCongrDsl
import Computational.Proofs.WordRAM.Session.FsCongrInst
import Computational.Proofs.WordRAM.Session.FsQueryCaps
import Computational.Proofs.WordRAM.Session.FsSim2Base
import Computational.Proofs.WordRAM.Session.FsSim2Inst
import Computational.Proofs.WordRAM.Session.FsSim2Ops
import Computational.Proofs.WordRAM.Session.FsSimLSaltInst
import Computational.Proofs.WordRAM.Session.FsSimLWireBase
import Computational.Proofs.WordRAM.Session.FsSimLWireInst
import Computational.Proofs.WordRAM.Session.FsSimPubInst
import Computational.Proofs.WordRAM.Session.FsSimPubXQ
import Computational.Proofs.WordRAM.Session.FsSimPubXStep
import Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst
import Computational.Proofs.WordRAM.Session.FsSimSlotWireInst
import Computational.Proofs.WordRAM.Session.FsSliceInst
import Computational.Proofs.WordRAM.Session.FsWireSurj
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LiftCompilePad
import Computational.Proofs.WordRAM.Session.LiftCompileSess2
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.NatFieldsFit
import Computational.Proofs.WordRAM.Session.OuterDFCongrW
import Computational.Proofs.WordRAM.Session.PrependConstIds
import Computational.Proofs.WordRAM.Session.SessPresQueryFitProofs
import Computational.Proofs.WordRAM.Session.SessTargetQueryCharFs
import Computational.Proofs.WordRAM.Session.SpkLeakUSim
import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import Computational.Proofs.WordRAM.Session.WireBijIso

/-!
# Dynamic FS Congruence & Agreement (`Session/DynSpkRegimeFsCongr`)

Consolidated dynamic-ID forward-secrecy (`#30–#38`) simulation, congruence, and
agreement proof for `dynFsCompiledReds`:
- `§1` Shared 1-stage & 2-stage dynamic RAM simulation, regime-parameterized
  2-stage congruence (`dynRam2CongrOK_core`), and `prependConstIds*` bridges.
- `§2` Concrete 1-stage dynamic FS proofs (`pubRed`, `slotSaltRed`, `lSaltRed`,
  `slotWireRed`, `lWireRed`).
- `§3` Concrete 2-stage coin & adv dynamic FS proofs (`prgRedZero`, `prgRedAuth`,
  `multiRed`, `multiRedAuth`) and public `dynFs_congr_and_agree`.
-/

open OracleComp OracleSpec
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_unit_length)
open Computational.Proofs.ReductionDsl.FsAtomicBounds (fsCostedRedsInst_bounds)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst fsLSaltRedAtomic
  fsLWireRedAtomic fsPubRedAtomic fsSlotSaltRedAtomic fsSlotWireRedAtomic hybBaseTy
  multiMacroBundle prgZeroMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle castHandle compWkTop1
  compilePureComp compilePureExpr compilePureRed compilePureTwoStageRed mapPureCtx)
open Computational.Proofs.ReductionDsl.FsAtomicOps (clampedProtoSignalCodec exprWkTop1)
open Computational.Proofs.ReductionDsl.MacroLift (guardTwoStageRed_pos)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQTbl RestQ TEmbed
  inlRed2_eval1 inlRed2_eval2 liftC liftRed liftRed2 simulateQ_liftRed_eval withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (coinEmb coinWireBij fsCov padRestC padRestL)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_prod_len)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR ExtRC compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq
  compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn queriesIn_true)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase phaseOK_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries RedGenOK1 compQFit
  compileRedB phaseOKG_coup phaseOKG_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (TargetAnswersInSInvQ compileRed2B)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.Compiled (coup_restrict_map)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCode asmExtCodeC
  asmExtRC concreteCompMapCfmCode concreteCompMapCfmCode_R concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW gsupp
  numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (redQueriesIn_inlRed)
open Computational.Proofs.WordRAM.Compile.Phase (InvN LayoutOK)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR reSampR2
  totalCost_reSampR totalCost_reSampR2 totalQueries_reSampR totalQueries_reSampR2)
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif eval_reSampR)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA implA)
open Computational.Proofs.WordRAM.Compile.Transducer (phaseOK_coup)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampR_deq)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (capChalS capQ_eq_self run_simulateQ_capQ)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer (capChal simulateQ_capQ)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl fsaeadPubCod_adm
  wireOtccaCod_adm)
open Computational.Proofs.WordRAM.Native.SessLay (adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf_spec sLayPt sLayPt_layEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc tyFlat)
open Computational.Proofs.WordRAM.Session.AutoSessRestCongr (allGameQueries_and
  answersInSInvQ_fsCapChalS answersInSInvQ_fsCapChal_coin
  evalRAMPhase_transport_bridge)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps fsDslMaps)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey dynExtOps dynInTy
  elimDynRed elimDynRed2 instDynComp instDynRed instDynRed2 noLIdsC prependIdsRed pureOpLiftFs)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynFsPubRed valFitsW_idsT)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynFsLSaltRed dynFsLSaltRedExt
  dynFsLSaltRedExt_inst_fs dynFsLSaltRedR_ops dynFsLWireRed dynFsLWireRedExt
  dynFsLWireRedExt_inst_fs dynFsMultiRed dynFsMultiRedAuth dynFsMultiRedAuthExt_inst_fs
  dynFsMultiRedAuthR_ops dynFsMultiRedExt_inst_fs dynFsMultiRedR_ops dynFsPrgRedAuth
  dynFsPrgRedAuthExt_inst_fs dynFsPrgRedAuthR_ops dynFsPrgRedZero dynFsPrgRedZeroExt_inst_fs
  dynFsPrgRedZeroR_ops dynFsSlotSaltRed dynFsSlotSaltRedExt dynFsSlotSaltRedExt_inst_fs
  dynFsSlotWireRed dynFsSlotWireRedExt dynFsSlotWireRedExt_inst_fs dynFsSlotWireRedR_ops
  fsLSaltRedAtomicExt fsLWireRedAtomicExt fsSlotSaltRedAtomicExt fsSlotWireRedAtomicExt
  lWireMacroBundleExt swOpMacroExt)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFsCompileCodeInst
  dynFsCompiledReds dynFsPubCC dynFsSlotCC dynLWireRed_gen_session dynPubRed_gen_session
  dynSlotSaltRed_gen_session wrapFsRAMReds wrap_dynFsCompiledReds_toMaps_eq)
open Computational.Proofs.WordRAM.Session.DynSessionBounded (dynFsMapsAt
  wrapFsRAMReds_toMaps_eq_record)
open Computational.Proofs.WordRAM.Session.DynSpkRegimeFsTransfer
  (compReq_elimDynPhases_fs_le_gen comp_renameM_eval_eq costedRed_eval_of_phase_map
  dUnitE desInit_dynOneStage elimDynFinish1_transfer elimDynFinish2_transfer
  elimDynHandlePre_transfer elimDynHandle_transfer elimDynInit_transfer elimDynRed_finish
  elimDynRed_handle elimDynRed_init elimDynResume_transfer fsTblAdv_pure_false
  fsTblCoin_pure_false hybMultiExt_noLIds hybPrgZeroExt_noLIds lWire_handle_cDepth
  liftC_advCls_reSampC_queryBound liftC_advCls_zero_queryBound
  liftC_coinCls_reSampC_queryBound liftC_coinCls_zero_queryBound liftPadC
  liftPadC_elimDyn1_eval liftPadC_elimDyn2_eval
  noLIdsE_swOpMacroExt_of_noIdsOf phase_step_adv_support phase_step_coin_support
  reSampR2_guard_chDone_zero serInit_dynOneStage slotAndLSalt_noLIds slotSalt_encDecArm_nodes
  swNoIdsOf targetAnswersInSInvQ_fsAdv2 toUnitInRed twoStageRed_run_of_phase_map
  twoStage_run_tGuard_eq tyDflt)
open Computational.Proofs.WordRAM.Session.ElimDynTransfer (lIdsRhsExtra)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (cDepth cDepth_inlR
  cDepth_renameM compReq_asm_le_cDepth eDepth reSampC_elimDynComp reSampC_instDynComp
  reSampC_renameM)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (PureOpEmb
  cDepth_liftC_elimDynComp_le maxLIdsC maxLIdsC_eq_zero_of_noLIds maxLIdsE
  maxLIdsE_eq_zero_of_noLIds pureOpEmbFs)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK)
open Computational.Proofs.WordRAM.Session.FsAssembly (FsAdv1Code FsAdv2Code fsCovAdv
  fsCovCoin fsLiftRest1 fsLiftRest2 fsPadIface fsPadSurj fsTblAdv fsTblCoin)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsCoinQC fsCompileCodeInst fsDst fsFB fsHB
  fsOtherTD fsOtherTS fsOtherXMax fsPubAnsCap fsPubCC fsPubTD fsPubTS fsPubXMax
  fsRatchet2StageRC fsWF_pub fsWF_slot fsWireAnsCap fsaeadPubQC saltPrfQC slotOtccaQC wireOtccaQC)
open Computational.Proofs.WordRAM.Session.FsCongrDsl (lSaltRed_dslRedWFit lWireRed_dslRedWFit
  multiRedAuth_dsl2StepWF multiRed_dsl2StepWF prgRedAuth_dsl2CoinStepWF
  prgRedZero_dsl2CoinStepWF pubRed_dslRedWFit slotSaltRed_dslRedWFit slotWireRed_dslRedWFit)
open Computational.Proofs.WordRAM.Session.FsCongrInst (Dsl2CoinStepWF Dsl2StepWF
  RamAdv1CongrAt RamAdv2CongrAt RamCoin2CongrAt fsWF_pub_default fsWF_slot_default
  ramAdv1CongrOK_advEqW ramAdv2CongrOK_advEqW ramCoin2CongrOK_prgEq sharedWF_fs_default)
open Computational.Proofs.WordRAM.Session.FsExtCode (fsAdvSampCode fsAdvSampCode_R
  fsAdvSampCode_ok35 fsCoinSampCode fsCoinSampCode_ok35 fsEMF fsEMF0 fsEMF0_extR
  fsEMF0_opTableOKSize fsOpB multiRedAuthR_ops multiRedR_ops prgRedAuthR_ops prgRedZeroR_ops)
open Computational.Proofs.WordRAM.Session.FsIterSum (CompXBSum NatCodecHolesRBSum
  RedGenOK1Sum RedGenOKSum sumInl_gen2_of_asmOn_ops_sum sumInl_gen_of_asmOn_ops_sum)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (TSerI fsPubQL_adm fsPubRTSer
  phaseDesAssoc6Code phaseDesAssoc6Code_length phaseDesAssoc6Len phaseDesCode
  phaseDesCode_length phaseDesLen slotQ_adm slotRTSer)
open Computational.Proofs.WordRAM.Session.FsQueryCaps (fsTblAdv_advCls0_false
  fsTblAdv_one_le_cost fsTblCoin_one_le_cost liftRed2_advCls_queryBound
  liftRed2_coinCls_queryBound liftRed_advCls_queryBound)
open Computational.Proofs.WordRAM.Session.FsReSamp (FsCoin2CodeR coinOnlyBaseIfaceR
  evalTwoStage1_reSampR2 evalTwoStage1_reSampR2_coin fsCoinBijR fsCoinPadIfaceR fsLiftCoin2R
  fsSampFn fsaeadPubTargetIfaceR fsaeadPubWireSurjR saltPrfTargetIfaceR saltPrfWireSurjR
  slotOtccaTargetIfaceR slotOtccaWireSurjR wireOtccaSurjR wireOtccaTargetIfaceR)
open Computational.Proofs.WordRAM.Session.FsSim1Inst (compQFit_of_queriesIn desFin_oneStage
  desStep_pub fsClass_unpack fsCovPrimAns_dflt fsCovPrimAns_simAdv fsDelta
  gsuppFiniteAll_of_padA hmax_fs_fits pubHandle_nodes serFin_oneStage slotClass_unpack)
open Computational.Proofs.WordRAM.Session.FsSim2Base (PubQIn RatchetSizeOK RatchetTagMatch
  allGameQueries_pubQIn allTargetQueries_fsLiftCoin2R_isLeft
  allTargetQueries_fsLiftRest2_isLeft compQFit_inlR_isLeft compXB_le_dynX_of_fsOpB
  fsCoinPadA_coinDflt fsCoinPadA_simCoin fsQ_lt_pow31 fsSiteD fsSlotPadA_advDflt
  fsSlotPadA_chal fsSlotPadA_simAdv gsuppFiniteAll_fsSlotPadA liftE_of_qFree
  multiRedAuth_phase_costs multiRedAuth_phase_req multiRed_phase_costs multiRed_phase_req
  prgRedAuth_phase_costs prgRedAuth_phase_req prgRedZero_phase_costs prgRedZero_phase_req
  redHoles2NYBT_fsRatchet_dyn)
open Computational.Proofs.WordRAM.Session.FsSim2Inst (HOps0 HSig0 HybHsOK HybPrePost
  HybReach1 HybReach2 HybReachP HybSlotOK HybStT adv2_phases_ok coin2_lift_phases
  coinSampleIdeal_ok coinSampleIdeal_sum hybChDoneC_ok hybCompOK hybFinishAuthC_ok
  hybFinishC_ok hybGsupp hybHandlePostC_ok hybHandlePreC_compXBSum hybHandlePreC_ok
  hybResumeC_ok hyb_reachOK2QYT mkHybMacroBundle prgInit_ok prgQueryM prgQueryOps prgSampL
  prgSampOps slotQueryM slotSampL valFitsW_qenc_of_pubQIn)
open Computational.Proofs.WordRAM.Session.FsSim2Ops (coinLiftKit inlR_renameM slotLiftKit
  valFitsW_bv256)
open Computational.Proofs.WordRAM.Session.FsSimBase (coinDomCodecR coinPairCodecR
  flatDesConst fsCoinPadA fsCoinQC_ok fsCovPrimAns fsEMF0_extOKOn_false fsEMF_extOKOn_false
  fsPubPadA fsPure_extOK35 fsSaltPadA fsSlotPadA fsWirePadA fsaeadPub_ans_layEnc padDomCodec
  padPairCodec redQueriesIn2_liftRestRed2_isLeft redQueriesIn_liftRestRed_isLeft
  saltPrfQC_ok slotOtccaQC_ok wireOtcca_ans_layEnc)
open Computational.Proofs.WordRAM.Session.FsSimLSaltInst (LSaltReach lSalt_finish_nodes
  lSalt_finish_ok lSalt_hChal lSalt_handle_nodes lSalt_hdflt lSalt_init_nodes lSalt_init_ok
  lSalt_phase_costs lSalt_step_ok saltE saltEC saltEC_extRC7 saltPadA_gsuppFinite saltPadI)
open Computational.Proofs.WordRAM.Session.FsSimLWireBase (encode_ids_len lWireQ lWireReach
  lWire_finish_cost lWire_finish_nodes lWire_handle_cost lWire_init_cost lWire_init_nodes
  wireGameFit_dec_len wireGameFit_enc_len)
open Computational.Proofs.WordRAM.Session.FsSimLWireInst (lWire_finish_ok lWire_hdflt
  lWire_init_ok lWire_step_ok)
open Computational.Proofs.WordRAM.Session.FsSimPubInst (pub_fitsStep pub_serStep)
open Computational.Proofs.WordRAM.Session.FsSimPubXStep (advDflt_congr_heq pubHandle_cost
  pub_xStep)
open Computational.Proofs.WordRAM.Session.FsSimSlotBase (SlotRespOK desStep_slot
  exactX_le_dynX_slot fsEMF_extR7 layoutOK_of_compReq_le serStep_slot_of_respOK slotE slotEC
  slotEC_extRC7 slotPadA_gsuppFinite slotSiteD slotToHybridHopIndex_le valFitsW_slotQenc)
open Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst (slotPadA_hChal slotPadA_hdflt
  slotSaltNInit slotSaltRL0 slotSaltReach slotSalt_arith_side slotSalt_finish_cost
  slotSalt_finish_nodes slotSalt_hFinEq slotSalt_hHandleEq slotSalt_hInitEq
  slotSalt_handle_cost slotSalt_init_cost slotSalt_init_nodes)
open Computational.Proofs.WordRAM.Session.FsSimSlotStep (SlotSaltReach SlotWireReach
  saltSlotOK_mono sessOK_of_eq slotLiftC_caseSum_qFree slotLiftC_slotSaltInitC_ok
  slotSaltRed_dynX_le_fsOtherXMax slotSaltRed_handle_sessOK)
open Computational.Proofs.WordRAM.Session.FsSimSlotWireInst (SessOKSum sessOKSum_of_cm_eq
  slotQIn slotWireHandlePost slotWireHandlePre slotWireRL0 slotWireReach
  slotWireRed_handle_okSum_at slotWire_arith_side slotWire_decArm_nodes slotWire_encArm_nodes
  slotWire_finish_cost slotWire_finish_nodes slotWire_hFinEq slotWire_hHandleEq
  slotWire_hInitEq slotWire_handle_cost slotWire_init_cost slotWire_init_nodes)
open Computational.Proofs.WordRAM.Session.FsSimW (AllTargetQueries ReachOK2QYT RedHoles2NYBT
  RedHolesRBG compileRedB_eval_eqR_stateful_q_gen multiRedAuthR_handlePost_zero
  multiRedR_handlePost_zero prgRedAuthR_handlePost_zero prgRedZeroR_handlePost_zero)
open Computational.Proofs.WordRAM.Session.FsSliceInst (fits_fsPrimAnsCap fits_fsSlotAnsCap)
open Computational.Proofs.WordRAM.Session.FsWireSurj (coinOnlyBaseIface_fwdU
  fsaeadPubTargetIface_fwdU fsaeadPubWireBij saltPrfTargetIface_fwdU
  slotOtccaTargetIface_fwdU wireOtccaSurj wireOtccaTargetIface_fwdU)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT wireBridgeT_toQueryImpl)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (compileJ_eval_wire liftRestRed_eval)
open Computational.Proofs.WordRAM.Session.LiftCompilePad (ansOK_fsTbl_simAdv
  ansOK_fsTbl_simCoin coin_bridgeCompat padWireSurj pad_bridgeCompat)
open Computational.Proofs.WordRAM.Session.LiftCompileSess2 (simulateQ_liftRestRed2_run)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsQueryFit sessQueryMaxPub
  sessQueryMaxSlot sessSendMaxSlot sessionClassesAbs sharedWF_fs)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq AdvEqW FsAgreeW FsCongrW ImplWFit
  PrgEq WFits advCoin advEqW_true_iff wireGameFit)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.PrependConstIds (encode_idKeyPair_length)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB nativeRC)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (allGameQueries_true)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (liftC_renameM_eq)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireIso.ofSurj WireSurj)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.FSAEAD.Costed (fsStateSampleSort)
open _root_.CryptoGames.FSAEAD.Thm5 (isLookaheadHop slotToHybridHopIndex)
open _root_.CryptoGames.FSAEAD.Thm5.Costed (multiRedAuthProg multiRedProg prgRedAuthProg
  prgRedZeroProg stTy)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoGames.OTCCA.Costed (idealSamplers otccaIface)
open _root_.CryptoGames.PRG.Costed (prgIface)
open _root_.CryptoGames.Ratchet.LibsignalInst (lAeadR lChainPRG lIdeal lWire)
open _root_.CryptoGames.Ratchet.LibsignalInst.Costed (eqSaltE lWireDecC lWireEncC lWireRedProg
  orE saltOfE)
open _root_.CryptoVerification.E2E (Bytes fsRatchetCostBudgetN idsOf ratchetFsAdapterBudgetN
  v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_fs)
open _root_.CryptoVerification.E2E.RAM (Fig8DFG Fig8G FsG FsPubG SaltPrfG SessPrimArgs SlotG
  WireG advCls advDflt advWire advWire2 coinCls coinDflt coinWire2 fsQ gameOf runAdv runAdv2
  runCoin2 sessionRAMTimeMax sessionWireMin)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession (evalTwoStage1 fsSlotCount)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec GameWireCodec LawfulBitCodec OracleRangeCodec RAMMacros
  RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow TwoStageRAMTransducer capDec evalRAMPhase
  stepFuel unifBridge)
open _root_.ReductionDsl (B BV256 Comp CostedReduction Env Expr GameCodec Iface OTCCATag Ops
  Sig TwoStageCostedReduction Ty Var atomicFsOps atomicPureOps atomicSig coinOnlyBaseIface
  fsaeadPubCodec fsaeadRatchetCodec saltPrfTargetIface slotOtccaCodec
  slotOtccaTargetIface unifSamplers wireOtccaTargetIface wireSaltCtOfV wireSignalHdrOfV)
open _root_.SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.DynSpkRegimeFsCongr

/-! ## §0. Compact Local Abbreviations & Small Helper Lemmas -/

private abbrev dId : IdentityKey × IdentityKey := (defaultIdKey, defaultIdKey)

private abbrev hwOf {w : ℕ} (h : RAMWordWindow w) := pos_of_ramWordWindow h

private abbrev SlotCd (ℓ : ℕ) (Pt : Type) := slotOtccaCodec ℓ Pt

private abbrev RatchCd (ℓ : ℕ) (Pt : Type) := fsaeadRatchetCodec ℓ Pt

private abbrev fsBud (q qep : ℕ) := ratchetFsAdapterBudgetN (fsQ q) (qep + 1)

private abbrev ratchBud (q qep : ℕ) := fsRatchetCostBudgetN (fsQ q) (qep + 1)

private abbrev cPSC := clampedProtoSignalCodec

private abbrev OpLift {ℓ : ℕ} {Pt : Type} (P : SessPrimArgs ℓ Pt) :=
  pureOpLiftFs ℓ Pt P.C P.encT

private abbrev FsOps (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey) :=
  atomicFsOps ℓ Pt C encT

private abbrev FsE (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (C : Crypto) (encT : Pt → PublicKey) :=
  fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)

private abbrev AdvPadI {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (P : SessPrimArgs ℓ Pt)
    {ιW : Type} (W : OracleSpec ιW) (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (f : SampFn I) := fsPadIface ℓ Pt P.C P.encT W (reSampI I f)

private abbrev AdvLift1 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (P : SessPrimArgs ℓ Pt)
    {ιW κ : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (f : SampFn I) {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (FsOps ℓ Pt P.C P.encT) I G Cd rIn .unit .bool .bool) :
    CostedReduction (FsOps ℓ Pt P.C P.encT) (AdvPadI P W I f) G Cd rIn .unit .bool .bool :=
  fsLiftRest1 ℓ Pt P.C P.encT W (reSampI I f) (reSampR f R)

private abbrev AdvLift2 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (P : SessPrimArgs ℓ Pt)
    {ιW κ : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (f : SampFn I) {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn : Ty (atomicSig ℓ Pt)}
    (R : TwoStageCostedReduction (FsOps ℓ Pt P.C P.encT) I G Cd
      rIn .unit .bool .unit .unit .bool) :
    TwoStageCostedReduction (FsOps ℓ Pt P.C P.encT) (AdvPadI P W I f) G Cd
      rIn .unit .bool .unit .unit .bool :=
  fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f R)

private abbrev CoinLift2 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (P : SessPrimArgs ℓ Pt)
    (hw : 0 < w) {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn : Ty (atomicSig ℓ Pt)}
    (R : TwoStageCostedReduction (FsOps ℓ Pt P.C P.encT) (coinOnlyBaseIface ℓ Pt) G Cd
      rIn .unit .bool .unit .unit .bool) :
    TwoStageCostedReduction (FsOps ℓ Pt P.C P.encT) (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw) G Cd
      rIn .unit .bool .unit .unit .bool :=
  fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) R)

private abbrev LiftPadI {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (f : SampFn I) (Emb : TEmbed T T')
    (tbl : OpQTbl (FsOps ℓ Pt C encT) T') (Rt : RestQ (atomicSig ℓ Pt) T') :=
  Iface.addRest (withOpQ (reSampI I f) Emb tbl (noStbl (reSampI I f))) Rt

private abbrev LiftPadR2 {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι ι' κ : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (f : SampFn I) (Emb : TEmbed T T')
    (tbl : OpQTbl (FsOps ℓ Pt C encT) T') (Rt : RestQ (atomicSig ℓ Pt) T')
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn : Ty (atomicSig ℓ Pt)}
    (R : TwoStageCostedReduction (FsOps ℓ Pt C encT) I G Cd
      rIn .unit .bool .unit .unit .bool) :=
  LiftCompileJ.liftRestRed2 (reSampI I f) Emb tbl (noStbl (reSampI I f)) Rt (reSampR2 f R)

private abbrev AdvPadC {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (C : Crypto) (encT : Pt → PublicKey)
    {ιW : Type} (W : OracleSpec ιW) {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (f : SampFn I)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (FsOps ℓ Pt C encT) I Γ t) :=
  liftPadC I f (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W)
    (padRestL ℓ Pt W fsCov) c

private abbrev Fs2NoLIds {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (R : TwoStageCostedReduction (dynExtOps O) I G Cd rIn aIn aOut ch rIn2 out) : Prop :=
  noLIdsC R.init = true ∧ noLIdsC R.handlePre = true ∧ noLIdsC R.chDone = true ∧
  noLIdsC R.resume = true ∧ noLIdsC R.handlePost = true ∧ noLIdsC R.finish = true

private abbrev Fs2Req0 {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
    {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) : Prop :=
  compReq E EC R.init ≤ 2 ^ 14 ∧ compReq E EC R.handlePre ≤ 2 ^ 14 ∧
  compReq E EC R.chDone ≤ 2 ^ 14 ∧ compReq E EC R.resume ≤ 2 ^ 14 ∧
  compReq E EC R.handlePost ≤ 2 ^ 14 ∧ compReq E EC R.finish ≤ 2 ^ 14

private abbrev Fs2Cost0 {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
    {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S} (q : ℕ)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) : Prop :=
  R.init.cost ≤ 5 * (500 + fsQ q) ∧ R.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) ∧
  R.chDone.cost ≤ 50 ∧ R.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) ∧
  R.handlePost.cost ≤ 100 ∧ R.finish.cost ≤ 500

private abbrev TwoStagePreMatch {ι ιG : Type} {sp : OracleSpec ι} {G : OracleSpec ιG} {σ : Type}
    [BitCodec sp.Domain] [BitCodec (Σ q : sp.Domain, sp.Range q)]
    (chal : QueryImpl (unifSpec + sp) (StateT σ ProbComp)) {r : ℕ}
    (w qF fuel' : ℕ) (g : GameWireCodec G) (WF_in : ∀ t : G.Domain, G.Range t → Prop)
    (LInv1 LInv2 : ℕ → RAMSnapshot r → σ → Prop)
    (resumeP : RAMProgram r) (tRes : ℕ) (t : G.Domain)
    (p : (List Bool × RAMSnapshot r) × σ) : Prop :=
  match p.1.1 with
  | true :: _ => ∀ r' ∈ support ((simulateQ chal (evalRAMPhase (spec := sp) w RAMMacros.none
        resumeP tRes p.1.2 [])).run p.2), WF_in t (g.decR t r'.1.1) ∧ LInv2 qF r'.1.2 r'.2
  | false :: respBits => WF_in t (g.decR t respBits) ∧ LInv1 fuel' p.1.2 p.2
  | [] => WF_in t (g.decR t []) ∧ LInv1 fuel' p.1.2 p.2

private abbrev Coin2Holes {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (P : SessPrimArgs ℓ Pt)
    {κ : Type} {G : OracleSpec κ} (g : GameWireCodec G) {Cd : GameCodec (atomicSig ℓ Pt) G}
    (hw : 0 < w) (cd : FsCoin2CodeR ℓ Pt P.C P.encT w hw)
    (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
    (A : AnsPred (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw)) (Q_in : G.Domain → Prop)
    (RD : TwoStageCostedReduction (FsOps ℓ Pt P.C P.encT) (coinOnlyBaseIface ℓ Pt) G Cd
      (dynInTy (.prod BV256 BV256)) .unit .bool .unit .unit .bool)
    (Inv1 Inv2 : ℕ → RAMSnapshot numRegs → (CoinLift2 P hw RD).σ.denote → Prop)
    (InvP : G.Domain → RAMSnapshot numRegs → (CoinLift2 P hw RD).π.denote →
      (CoinLift2 P hw RD).σ.denote → Prop)
    (Reach1 Reach2 : ℕ → (CoinLift2 P hw RD).σ.denote → Prop)
    (ReachP : G.Domain → (CoinLift2 P hw RD).π.denote → (CoinLift2 P hw RD).σ.denote → Prop)
    (qF : ℕ) (idA idB : IdentityKey) (rc : BitVec 256 × BitVec 256) : Prop :=
  let Jc := fsCoinPadIfaceR ℓ Pt P.C P.encT w hw
  @RedHoles2NYBT _ _ _ _ Jc _ G Cd (dynInTy (.prod BV256 BV256)) .unit .bool .unit .unit .bool
    (fsCoinBijR ℓ Pt P.C P.encT w hw).domCodec (fsCoinBijR ℓ Pt P.C P.encT w hw).pairCodec
    cd.B w RAMMacros.none enc A Q_in (fun _ => True) cd.E cd.EC (CoinLift2 P hw RD) cd.rc
    ((coinWire2 ℓ Pt g (dId, rc) ()).withBridges (wireBridgeT Jc) (wireBridgeT Jc))
    Inv1 Inv2 InvP Reach1 Reach2 ReachP qF qF ((idA, idB), rc)

private abbrev mkHybExt2 {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {rIn : Ty (atomicSig ℓ Pt)}
    (rInit : Comp (dynExtOps (FsOps ℓ Pt C encT)) I [rIn] (.prod .unit (HybStT ℓ Pt)))
    (rPre : Comp (dynExtOps (FsOps ℓ Pt C encT)) I [HybStT ℓ Pt, (RatchCd ℓ Pt).Q]
      (.sum (.prod (RatchCd ℓ Pt).R (HybStT ℓ Pt))
        (.prod .unit (.prod .unit (HybStT ℓ Pt)))))
    (rCD : Comp (dynExtOps (FsOps ℓ Pt C encT)) I [HybStT ℓ Pt, .bool] .unit)
    (rRes : Comp (dynExtOps (FsOps ℓ Pt C encT)) I [HybStT ℓ Pt, .unit, .unit]
      (.prod (RatchCd ℓ Pt).R (HybStT ℓ Pt)))
    (rPost : Comp (dynExtOps (FsOps ℓ Pt C encT)) I [HybStT ℓ Pt, (RatchCd ℓ Pt).Q]
      (.prod (RatchCd ℓ Pt).R (HybStT ℓ Pt)))
    (rFin : Comp (dynExtOps (FsOps ℓ Pt C encT)) I [HybStT ℓ Pt, .bool, .unit] .bool) :
    TwoStageCostedReduction (dynExtOps (FsOps ℓ Pt C encT)) I (FsPubG Pt ℓ)
      (RatchCd ℓ Pt) rIn .unit .bool .unit .unit .bool :=
  ⟨HybStT ℓ Pt, .unit, rInit, rPre, rCD, rRes, rPost, rFin⟩

section ReSampHelpers
variable {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
  {G : OracleSpec κ} {Cd : GameCodec S G}

private theorem reSampR_totalQueries_le (f : SampFn I) {rIn aIn aOut out : Ty S}
    (R : CostedReduction O I G Cd rIn aIn aOut out) {wtQ : I.Tag → ℕ} {wtS : I.smp.Samp → ℕ}
    {q k : ℕ} (h : R.totalQueries wtQ wtS q ≤ k) : (reSampR f R).totalQueries wtQ wtS q ≤ k := by
  rwa [totalQueries_reSampR]

private theorem reSampR_totalCost_le (f : SampFn I) {rIn aIn aOut out : Ty S}
    (R : CostedReduction O I G Cd rIn aIn aOut out) {q k : ℕ} (h : R.totalCost q ≤ k) :
    (reSampR f R).totalCost q ≤ k := by rwa [totalCost_reSampR]

private theorem reSampR2_totalQueries_le (f : SampFn I) {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    {wtQ : I.Tag → ℕ} {wtS : I.smp.Samp → ℕ} {q k : ℕ} (h : R.totalQueries wtQ wtS q ≤ k) :
    (reSampR2 f R).totalQueries wtQ wtS q ≤ k := by rwa [totalQueries_reSampR2]

private theorem reSampR2_totalCost_le (f : SampFn I) {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) {q k : ℕ}
    (h : R.totalCost q ≤ k) : (reSampR2 f R).totalCost q ≤ k := by rwa [totalCost_reSampR2]

private theorem bind_eval1_eq_evalTwoStage1 {rIn aIn : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn aIn .bool .unit .unit .bool)
    (qF : ℕ) (Adv : aIn.denote → OracleComp (unifSpec + G) Bool) (x : rIn.denote) :
    (R.eval1 Adv x qF false >>= fun o => R.eval2 o.2 () qF false) =
      evalTwoStage1 R qF false Adv x := rfl

private theorem twoStage_phases_eq_of_eq {rIn aIn aOut ch rIn2 out σ π : Ty S}
    {i₁ i₂ pre₁ pre₂ cd₁ cd₂ res₁ res₂ post₁ post₂ fin₁ fin₂}
    (h : (⟨σ, π, i₁, pre₁, cd₁, res₁, post₁, fin₁⟩ :
        TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) =
      ⟨σ, π, i₂, pre₂, cd₂, res₂, post₂, fin₂⟩) :
    i₁ = i₂ ∧ pre₁ = pre₂ ∧ cd₁ = cd₂ ∧ res₁ = res₂ ∧ post₁ = post₂ ∧ fin₁ = fin₂ := by
  cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end ReSampHelpers

private theorem liftRestRed2_advCls_bound {ℓ : ℕ} {Pt ιW κ : Type} {W : OracleSpec ιW}
    {C : Crypto} {encT : Pt → PublicKey} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn : Ty (atomicSig ℓ Pt)}
    {R : TwoStageCostedReduction (FsOps ℓ Pt C encT) I G Cd
      rIn .unit .bool .unit .unit .bool}
    {qF qOut cc : ℕ} {x : rIn.denote} (X : OracleComp (unifSpec + G) Bool)
    (hY : ∀ j : Fin 2, IsQueryBoundP (evalTwoStage1
      (liftRed2 I (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl I) R)
      qF false (fun _ => X) x) (fun i => advCls ℓ Pt ιW j i = true) (![qOut, cc] j)) :
    ∀ j : Fin 2, IsQueryBoundP
      ((fsLiftRest2 ℓ Pt C encT W I R).eval1 (fun _ => X) x qF false >>= fun o =>
        (fsLiftRest2 ℓ Pt C encT W I R).eval2 o.2 () qF false)
      (fun i => advCls ℓ Pt ιW j i = true) (![qOut, cc] j) := fun j => by
  let RM := liftRed2 I (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl I) R
  have hEv : ((fsLiftRest2 ℓ Pt C encT W I R).eval1 (fun _ => X) x qF false >>= fun o =>
      (fsLiftRest2 ℓ Pt C encT W I R).eval2 o.2 () qF false) =
      evalTwoStage1 RM qF false (fun _ => X) x :=
    (congrArg₂ Bind.bind (inlRed2_eval1 (Rt := padRestL ℓ Pt W fsCov) RM (fun _ => X) x qF false)
      (funext fun o => inlRed2_eval2 (Rt := padRestL ℓ Pt W fsCov) RM o.2 () qF false)).trans
      (bind_eval1_eq_evalTwoStage1 _ qF _ _)
  rw [hEv]; exact hY j

/-! ## §1. Shared Dynamic Simulation, Congruence, & `prependConstIds` Bridges -/

section SharedDynamicBridges

/-- Shared 4-phase (init/handlePre/resume/handlePost) evaluation map between lifted dynamic
and static 2-stage reductions. -/
private structure PhaseMap2Core {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G} {rInD rInS : Ty S}
    (RD : TwoStageCostedReduction O I G Cd rInD .unit .bool .unit .unit .bool)
    (RS : TwoStageCostedReduction O I G Cd rInS .unit .bool .unit .unit .bool)
    (xD : rInD.denote) (xS : rInS.denote) : Type where
  hπ : RD.π = RS.π
  proj : RS.σ.denote → RD.σ.denote
  hInit : RD.init.eval (.cons xD .nil) = (fun p => (p.1, proj p.2)) <$> RS.init.eval (.cons xS .nil)
  hPre : ∀ s qv, RD.handlePre.eval (.cons (proj s) (.cons qv .nil)) =
    (fun o : (Cd.R.denote × RS.σ.denote) ⊕ (Unit × RS.π.denote × RS.σ.denote) =>
      match o with
      | .inl (r, s') => .inl (r, proj s')
      | .inr (c, pv, s') => .inr (c, hπ ▸ pv, proj s')) <$>
      RS.handlePre.eval (.cons s (.cons qv .nil))
  hRes : ∀ s (pv : RS.π.denote) y,
    RD.resume.eval (.cons (proj s) (.cons (hπ ▸ pv) (.cons y .nil))) =
      (fun p => (p.1, proj p.2)) <$> RS.resume.eval (.cons s (.cons pv (.cons y .nil)))
  hPost : ∀ s qv, RD.handlePost.eval (.cons (proj s) (.cons qv .nil)) =
    (fun p => (p.1, proj p.2)) <$> RS.handlePost.eval (.cons s (.cons qv .nil))

private theorem twoStage_init_pre_res_cost_le {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S}
    (RS : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) {qF cc : ℕ}
    (hcc : RS.totalCost qF ≤ cc) :
    RS.init.cost + (qF * RS.handlePre.cost + RS.resume.cost) ≤ cc := by
  have hm1 : RS.handlePre.cost ≤ max I.uCost (max RS.handlePre.cost RS.handlePost.cost + Cd.codecCost) :=
    ((le_max_left _ _).trans (Nat.le_add_right _ _)).trans (le_max_right _ _)
  have hmul := Nat.mul_le_mul_left qF hm1
  have hm2 : RS.resume.cost ≤ max RS.chDone.cost RS.resume.cost := le_max_right _ _
  dsimp only [TwoStageCostedReduction.totalCost] at hcc; omega

private theorem implWFit_advCoin_inv {ιW σ : Type} {W : OracleSpec ιW}
    {WFit : ∀ t : W.Domain, W.Range t → Prop}
    {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit WFit impl Inv) (u : unifSpec.Domain) {s : σ} (hs : Inv s)
    {q : unifSpec.Range u × σ} (hq : q ∈ support ((simulateQ impl (advCoin W u)).run s)) :
    Inv q.2 := by
  change q ∈ support ((simulateQ impl (liftM ((unifSpec + W).query (.inl u)))).run s) at hq
  rw [simulateQ_spec_query] at hq; exact hFit.coin_inv u s hs q hq

section ElimDyn2EvalCtx
variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] {C : Crypto} {encT : Pt → PublicKey}
  {ι ι' κ : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  (I_src : Iface (atomicSig ℓ Pt) T) (f : SampFn I_src) (Emb : TEmbed T T')
  (tbl : OpQTbl (FsOps ℓ Pt C encT) T')
  (hTbl : ∀ p, (tbl ((pureOpEmbFs ℓ Pt C encT).toOp p)).isSome = false)
  (Rt : RestQ (atomicSig ℓ Pt) T') {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
  {rIn : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey) (x : rIn.denote)
  (R_ext : TwoStageCostedReduction (dynExtOps (FsOps ℓ Pt C encT)) I_src G Cd
    rIn .unit .bool .unit .unit .bool)
include hTbl

private def phaseMap2Core_of_elimDyn :
    PhaseMap2Core
      (LiftPadR2 I_src f Emb tbl Rt (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))
      (LiftPadR2 I_src f Emb tbl Rt (instDynRed2 (pureOpLiftFs ℓ Pt C encT) idA idB R_ext))
      ((idA, idB), x) x :=
  let emb := pureOpEmbFs ℓ Pt C encT
  let h1 := liftPadC_elimDyn1_eval emb I_src f Emb tbl hTbl Rt idA idB
    R_ext.init R_ext.handlePost R_ext.chDone
  let h2 := liftPadC_elimDyn2_eval emb I_src f Emb tbl hTbl Rt idA idB
    R_ext.handlePre R_ext.resume R_ext.finish
  { hπ := rfl, proj := fun s => (s, (idA, idB)), hInit := h1.1 x
    hPre := fun s qv => (h2.1 s qv).trans
      (congrArg (· <$> _) (funext fun o => by rcases o with ⟨_, _⟩ | ⟨_, _, _⟩ <;> rfl))
    hRes := h2.2.1, hPost := h1.2.1 }

private theorem elimDynRed2_run_eq (qF : ℕ) (Adv : Unit → OracleComp (unifSpec + G) Bool) :
    let RD := LiftPadR2 I_src f Emb tbl Rt (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext)
    let RS := LiftPadR2 I_src f Emb tbl Rt (instDynRed2 (pureOpLiftFs ℓ Pt C encT) idA idB R_ext)
    (RD.eval1 Adv ((idA, idB), x) qF false >>= fun o => RD.eval2 o.2 () qF false) =
      (RS.eval1 Adv x qF false >>= fun o => RS.eval2 o.2 () qF false) := by
  let emb := pureOpEmbFs ℓ Pt C encT
  let h1 := liftPadC_elimDyn1_eval emb I_src f Emb tbl hTbl Rt idA idB
    R_ext.init R_ext.handlePost R_ext.chDone
  let h2 := liftPadC_elimDyn2_eval emb I_src f Emb tbl hTbl Rt idA idB
    R_ext.handlePre R_ext.resume R_ext.finish
  exact twoStageRed_run_of_phase_map
    (LiftPadR2 I_src f Emb tbl Rt (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))
    (LiftPadR2 I_src f Emb tbl Rt (instDynRed2 (pureOpLiftFs ℓ Pt C encT) idA idB R_ext))
    rfl (fun s => (s, (idA, idB))) ((idA, idB), x) x
    (h1.1 x) (fun s qv => (h2.1 s qv).trans
      (congrArg (· <$> _) (funext fun o => by rcases o with ⟨_, _⟩ | ⟨_, _, _⟩ <;> rfl)))
    h1.2.2 h2.2.1 h1.2.1 h2.2.2 Adv () qF qF false

end ElimDyn2EvalCtx

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]

private structure DynFsAdv1SimW (P : SessPrimArgs ℓ Pt) {ιW κ : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
    (WFit : ∀ t : W.Domain, W.Range t → Prop)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    {G : OracleSpec κ} (g : GameWireCodec G) {Cd : GameCodec (atomicSig ℓ Pt) G}
    (K_in : OracleComp (unifSpec + G) Bool → Prop)
    (idA idB : IdentityKey) (w qF qOut cc : ℕ)
    (cd : FsAdv1Code ℓ Pt P.C P.encT W I)
    (RD : CostedReduction (FsOps ℓ Pt P.C P.encT) I G Cd (dynInTy .unit) .unit .bool .bool)
    (RS : CostedReduction (FsOps ℓ Pt P.C P.encT) I G Cd .unit .unit .bool .bool) : Prop where
  hB : 28 ≤ cd.B
  hwB : 23 * w + 30 ≤ 128 * cd.B
  eval_eq : ∀ Adv,
    (fsLiftRest1 ℓ Pt P.C P.encT W I RD).eval Adv ((idA, idB), ()) =
      (fsLiftRest1 ℓ Pt P.C P.encT W I RS).eval Adv ()
  sim : let J := fsPadIface ℓ Pt P.C P.encT W I
    let RDL := fsLiftRest1 ℓ Pt P.C P.encT W I RD
    ∃ (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
      (A : AnsPred J) (Q_in : G.Domain → Prop)
      (Q : ∀ g' : J.Tag, (J.dom g').denote → Prop)
      (InvN : ℕ → RAMSnapshot numRegs → RD.σ.denote → Prop)
      (Reach : ℕ → RD.σ.denote → Prop),
    @RedHolesRBG _ _ _ _ J _ G Cd (dynInTy .unit) .unit .bool .bool
      (fsPadSurj ℓ Pt P.C P.encT W I hI).domCodec (fsPadSurj ℓ Pt P.C P.encT W I hI).pairCodec
      cd.B w RAMMacros.none enc A Q_in cd.E cd.EC RDL cd.rc
      ((advWire ℓ Pt W g (dId, ()) ()).withBridge (wireBridgeT J))
      InvN Reach ((idA, idB), ()) qF ∧
    compQFit A Q RDL.init (.cons ((idA, idB), ()) .nil) ∧
    (∀ n t s, n < qF → Q_in t → Reach (n + 1) s →
      compQFit A Q RDL.handle (.cons s (.cons (Cd.qenc t) .nil))) ∧
    (∀ n s b, n ≤ qF → Reach n s → compQFit A Q RDL.finish (.cons s (.cons b .nil))) ∧
    (∀ g' x', Q g' x' → A g' x' (J.dec g' x' (advDflt ℓ Pt W (J.enc g' x')))) ∧
    (∀ o x', Q (.inl (.inl o)) x' → ∀ u ∈ support (P.simAdv W (J.enc (.inl (.inl o)) x')),
      A (.inl (.inl o)) x' (J.dec (.inl (.inl o)) x' u)) ∧
    (∀ r x', Q (.inr r) x' → ∀ u ∈ support (P.simAdv W (J.enc (.inr r) x')),
      A (.inr r) x' (J.dec (.inr r) x' u)) ∧
    (∀ g₀ x', Q (.inl (.inr (.inr g₀))) x' → ∀ y : W.Range (hI.toQ g₀ x'),
      WFit (hI.toQ g₀ x') y → A (.inl (.inr (.inr g₀))) x' (hI.ansBack g₀ x' y)) ∧
    (∀ X, K_in X → IsQueryBoundP X (fun q => q.isRight = true) qF ∧ AllGameQueries Q_in X ∧
      ∀ j, IsQueryBoundP
        ((liftRed I (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt P.C P.encT W)
            (noStbl I) RS).eval (fun _ => X) ())
        (fun i => advCls ℓ Pt ιW j i = true) (![qOut, cc] j))

section AdvBridgeCtx
variable {P : SessPrimArgs ℓ Pt} {ιW κ : Type} {W : OracleSpec ιW}
  [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
  {WFit : ∀ t : W.Domain, W.Range t → Prop} {G : OracleSpec κ} {g : GameWireCodec G}
  {Cd : GameCodec (atomicSig ℓ Pt) G} {idA idB : IdentityKey} {w qF qOut cc : ℕ}

private theorem DynFsAdv1SimW.advEqW
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {f : SampFn I}
    (hf : ∀ s x, f s x =ᵈ I.smp.samp s x) (hI : WireSurj W (reSampI I f))
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (hCoin : I.fwdU = advCoin W) {K_in : OracleComp (unifSpec + G) Bool → Prop}
    {cd : FsAdv1Code ℓ Pt P.C P.encT W (reSampI I f)}
    {RD : CostedReduction (FsOps ℓ Pt P.C P.encT) I G Cd (dynInTy .unit) .unit .bool .bool}
    {RS : CostedReduction (FsOps ℓ Pt P.C P.encT) I G Cd .unit .unit .bool .bool}
    (hs : DynFsAdv1SimW P WFit hI g K_in idA idB w qF qOut cc cd (reSampR f RD) (reSampR f RS))
    {X : OracleComp (unifSpec + G) Bool} (hX : K_in X) :
    AdvEqW WFit
      (runAdv P W g (dId, ()) () w qF qOut cc
        (cd.compile ℓ Pt P.C P.encT w (reSampR f RD)) (fun _ => X) ((idA, idB), ()))
      (RS.eval (fun _ => X) ()) := by
  let J := AdvPadI P W I f
  let _ := (padWireSurj ℓ Pt W (fsCovAdv ℓ Pt P.C P.encT W) (reSampI I f) hI).domCodec
  let _ := (padWireSurj ℓ Pt W (fsCovAdv ℓ Pt P.C P.encT W) (reSampI I f) hI).pairCodec
  let dU : (IdentityKey × IdentityKey) × Unit := (dId, ())
  let xU : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote := ((idA, idB), ())
  obtain ⟨hB, hwB, hEvalEq, enc, A, Q_in, Q, InvN, Reach, hh, hQi, hQs, hQf,
    hdflt, hPrimInl, hPrimRest, hChal, hK⟩ := hs
  obtain ⟨hQ, hG, hY⟩ := hK X hX
  let RD_lift := AdvLift1 P f RD; let RS_lift := AdvLift1 P f RS
  have hEvalEq' : RD_lift.eval (fun _ => X) xU = RS_lift.eval (fun _ => X) () := hEvalEq _
  have hXwire := compileJ_eval_wire (J := J) (B := cd.B) (w := w) (M := RAMMacros.none)
    (E := cd.E) (EC := cd.EC) RD_lift cd.rc
    (WireIso.ofSurj (padWireSurj ℓ Pt W (fsCovAdv ℓ Pt P.C P.encT W) (reSampI I f) hI))
    (advWire ℓ Pt W g dU ()) (pad_bridgeCompat hI hIU) (fun _ => X) xU qF
  have hRS_eval1 : RS_lift.eval (fun _ => X) () =
      (liftRed (reSampI I f) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt P.C P.encT W)
        (noStbl (reSampI I f)) (reSampR f RS)).eval (fun _ => X) () :=
    liftRestRed_eval (I := reSampI I f) (Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (tbl := fsTblAdv ℓ Pt P.C P.encT W) (stbl := noStbl (reSampI I f))
      (Rt := padRestL ℓ Pt W fsCov) (reSampR f RS) (fun _ => X) ()
  have hcap_dsl := capQ_eq_self (advCls ℓ Pt ιW) ![qOut, cc] (advDflt ℓ Pt W)
    (RD_lift.eval (fun _ => X) xU) fun j => by rw [hEvalEq', hRS_eval1]; exact hY j
  have hsim_dsl : simulateQ (P.simAdv W) (RD_lift.eval (fun _ => X) xU) =
      (reSampR f RS).eval (fun _ => X) () := by
    rw [hEvalEq']
    exact (congrArg (simulateQ (P.simAdv W)) hRS_eval1).trans
      (simulateQ_liftRed_eval (ansOK_fsTbl_simAdv P W (reSampI I f)) (reSampR f RS) _ ())
  have hdeq : AdvEqW WFit ((reSampR f RS).eval (fun _ => X) ()) (RS.eval (fun _ => X) ()) :=
    AdvEq.toAdvEqW (by unfold AdvEq; rw [← hCoin]; exact eval_reSampR f hf RS _ ())
  intro σ impl Inv hc hFit s₀ hs₀
  have hqz : ∀ {Γ t} (c : Comp (FsOps ℓ Pt P.C P.encT) J Γ t),
      c.queries (fun _ => 0) (fun _ => 0) = 0 := fun c => by induction c <;> simp [Comp.queries, *]
  have hCore := compileRedB_eval_eqR_stateful_q_gen RD_lift cd.rc _ InvN Reach xU qF 0 Q
    (fun _ => 0) (fun _ => 0) hh hB hwB (wireBridgeT_toQueryImpl J) hQi hQs hQf
    (by dsimp only [CostedReduction.totalQueries]; rw [hqz, hqz, hqz]; simp)
    (fun _ => X) (fun _ => hQ)
    (fun _ => hG) (capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W))
    (fun _ bs => Inv bs.2)
    (answersInSInvQ_fsCapChalS P hI hIU hdflt hPrimInl hPrimRest hChal hFit)
    (![qOut, cc], s₀) hs₀
  have hstep : (simulateQ impl (runAdv P W g dU () w qF qOut cc
        (compileRedB cd.B w cd.E cd.EC RD_lift cd.rc) (fun _ => X) xU)).run s₀ =
      (simulateQ impl ((reSampR f RS).eval (fun _ => X) ())).run s₀ := by
    unfold runAdv; rw [← QueryImpl.simulateQ_compose, run_simulateQ_capQ, hXwire]
    exact (congrArg ((fun p => (p.1, p.2.2)) <$> ·) hCore).trans
      (by rw [← run_simulateQ_capQ, hcap_dsl, QueryImpl.simulateQ_compose, hsim_dsl])
  change (simulateQ impl (runAdv P W g dU () w qF qOut cc
    (compileRedB cd.B w cd.E cd.EC RD_lift cd.rc) (fun _ => X) xU)).run s₀ =ᵈ _
  rw [hstep]; exact hdeq σ impl Inv hc hFit s₀ hs₀

private theorem dynFsAdv2_advEqW
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {f : SampFn I}
    (hf : ∀ s x, f s x =ᵈ I.smp.samp s x) (hI : WireSurj W (reSampI I f))
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (hCoin : I.fwdU = advCoin W) {cd : FsAdv2Code ℓ Pt P.C P.encT W (reSampI I f)}
    {RD : TwoStageCostedReduction (FsOps ℓ Pt P.C P.encT) I G Cd
      (dynInTy .unit) .unit .bool .unit .unit .bool}
    {RS : TwoStageCostedReduction (FsOps ℓ Pt P.C P.encT) I G Cd
      .unit .unit .bool .unit .unit .bool}
    (hB : 28 ≤ cd.B) (hwB : 23 * w + 30 ≤ 128 * cd.B)
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (AdvPadI P W I f)} {Q_in : G.Domain → Prop}
    {Inv1 Inv2 : ℕ → RAMSnapshot numRegs → (AdvLift2 P f RD).σ.denote → Prop}
    {InvP : G.Domain → RAMSnapshot numRegs → (AdvLift2 P f RD).π.denote →
      (AdvLift2 P f RD).σ.denote → Prop}
    {Reach1 Reach2 : ℕ → (AdvLift2 P f RD).σ.denote → Prop}
    {ReachP : G.Domain → (AdvLift2 P f RD).π.denote → (AdvLift2 P f RD).σ.denote → Prop}
    (hh : @RedHoles2NYBT _ _ _ _ (AdvPadI P W I f) _ G Cd
      (dynInTy .unit) .unit .bool .unit .unit .bool
      (fsPadSurj ℓ Pt P.C P.encT W (reSampI I f) hI).domCodec
      (fsPadSurj ℓ Pt P.C P.encT W (reSampI I f) hI).pairCodec
      cd.B w RAMMacros.none enc A Q_in (fun _ => True) cd.E cd.EC (AdvLift2 P f RD) cd.rc
      ((advWire2 ℓ Pt W g (dId, ()) ()).withBridges
        (wireBridgeT (AdvPadI P W I f)) (wireBridgeT (AdvPadI P W I f)))
      Inv1 Inv2 InvP Reach1 Reach2 ReachP qF qF ((idA, idB), ()))
    (hdflt : ∀ g' x', g'.isLeft = true →
      A g' x' ((AdvPadI P W I f).dec g' x' (advDflt ℓ Pt W ((AdvPadI P W I f).enc g' x'))))
    (hPrimInl : ∀ o x', ∀ u ∈ support (P.simAdv W ((AdvPadI P W I f).enc (.inl (.inl o)) x')),
      A (.inl (.inl o)) x' ((AdvPadI P W I f).dec (.inl (.inl o)) x' u))
    (hChal : ∀ g₀ x', ∀ y : W.Range (hI.toQ g₀ x'), WFit (hI.toQ g₀ x') y →
      A (.inl (.inr (.inr g₀))) x' (hI.ansBack g₀ x' y))
    {X : OracleComp (unifSpec + G) Bool} (hG : AllGameQueries Q_in X)
    (hRunEq : ((AdvLift2 P f RD).eval1 (fun _ => X) ((idA, idB), ()) qF false >>= fun o =>
        (AdvLift2 P f RD).eval2 o.2 () qF false) =
      ((AdvLift2 P f RS).eval1 (fun _ => X) () qF false >>= fun o =>
        (AdvLift2 P f RS).eval2 o.2 () qF false))
    (hChDone0 : ∀ wt', (liftC (reSampI I f) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (fsTblAdv ℓ Pt P.C P.encT W) (noStbl (reSampI I f)) (reSampC f RS.chDone)).queries
        wt' (fun _ => 0) = 0)
    (hPost0 : ∀ wt', (liftC (reSampI I f) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (fsTblAdv ℓ Pt P.C P.encT W) (noStbl (reSampI I f)) (reSampC f RS.handlePost)).queries
        wt' (fun _ => 0) = 0)
    (hqOut : RS.totalQueries (fun _ => 1) (fun _ => 0) qF ≤ qOut)
    (hcc : RS.totalCost qF ≤ cc) :
    AdvEqW WFit
      (runAdv2 P W g (dId, ()) () w qF qOut cc
        (cd.compile ℓ Pt P.C P.encT w (reSampR2 f RD)) (fun _ => X) ((idA, idB), ()))
      (evalTwoStage1 RS qF false (fun _ => X) ()) := by
  let J := AdvPadI P W I f
  let QT : (unifSpec + (sessPrimSpec ℓ Pt + W)).Domain → Prop :=
    fun i => ∀ g' x', J.enc g' x' = i → g'.isLeft = true
  let _ := (padWireSurj ℓ Pt W (fsCovAdv ℓ Pt P.C P.encT W) (reSampI I f) hI).domCodec
  let _ := (padWireSurj ℓ Pt W (fsCovAdv ℓ Pt P.C P.encT W) (reSampI I f) hI).pairCodec
  let dU : (IdentityKey × IdentityKey) × Unit := (dId, ())
  let xU : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote := ((idA, idB), ())
  let RD_lift := AdvLift2 P f RD
  have hQTD : AllTargetQueries QT (RD_lift.eval1 (fun _ => X) xU qF false >>= fun o =>
      RD_lift.eval2 o.2 () qF false) := by
    rw [hRunEq]
    exact allTargetQueries_fsLiftRest2_isLeft (I := reSampI I f)
      (show ∀ u, (reSampI I f).fwdU u = _ from hIU) (reSampR2 f RS) X qF
  have hY := liftRestRed2_advCls_bound X (liftRed2_advCls_queryBound
    (I := reSampI I f) _ (fsTblAdv_one_le_cost P.C P.encT W)
    (fsTblAdv_advCls0_false P.C P.encT W)
    (show ∀ u, (reSampI I f).fwdU u = _ from hIU) (reSampR2 f RS) hChDone0 hPost0
    (reSampR2_totalQueries_le f RS hqOut) (reSampR2_totalCost_le f RS hcc) (fun _ => X) ())
  have hPrim' : ∀ g' x', QT (J.enc g' x') → (∃ pq, J.enc g' x' = .inr (.inl pq)) →
      ∀ u ∈ support (P.simAdv W (J.enc g' x')), A g' x' (J.dec g' x' u) :=
    fun g' x' hq hpq u hu => by
      have hLeft := hq g' x' rfl
      rcases g' with (o | (⟨_, hs⟩ | g₀)) | r
      · exact hPrimInl o x' u hu
      · exact nomatch hs
      · obtain ⟨pq, heq⟩ := hpq
        have he : J.enc (.inl (.inr (.inr g₀))) x' = .inr (.inr (hI.toQ g₀ x')) := by
          change (TEmbed.mid (sessPrimSpec ℓ Pt) W).emb ((reSampI I f).enc g₀ x') = _
          rw [hI.enc_eq g₀ x']; rfl
        rw [he] at heq; cases heq
      · exact Bool.noConfusion hLeft
  let hIso := WireIso.ofSurj (padWireSurj ℓ Pt W (fsCovAdv ℓ Pt P.C P.encT W) (reSampI I f) hI)
  have hCompat : ∀ q, simulateQ (advWire2 ℓ Pt W g dU ()).bridge₁.toQueryImpl (hIso.impl q) =
      (wireBridgeT J).toQueryImpl q := fun q => by
    dsimp only [advWire2, hIso]
    rw [pad_bridgeCompat (c := fsCovAdv ℓ Pt P.C P.encT W) hI hIU q, wireBridgeT_toQueryImpl]
  have hcap_dsl := capQ_eq_self (advCls ℓ Pt ιW) ![qOut, cc] (advDflt ℓ Pt W)
    (RD_lift.eval1 (fun _ => X) xU qF false >>= fun o => RD_lift.eval2 o.2 () qF false)
    fun j => by rw [hRunEq]; exact hY j
  have hsim_dsl : simulateQ (P.simAdv W) (RD_lift.eval1 (fun _ => X) xU qF false >>=
        fun o => RD_lift.eval2 o.2 () qF false) =
      evalTwoStage1 (reSampR2 f RS) qF false (fun _ => X) () := by
    rw [hRunEq]
    exact (simulateQ_liftRestRed2_run (ansOK_fsTbl_simAdv P W (reSampI I f))
      (reSampR2 f RS) (fun _ => X) () qF qF () false).trans
      (bind_eval1_eq_evalTwoStage1 _ qF _ _)
  have hdeq : AdvEqW WFit (evalTwoStage1 (reSampR2 f RS) qF false (fun _ => X) ())
      (evalTwoStage1 RS qF false (fun _ => X) ()) :=
    AdvEq.toAdvEqW (by
      unfold AdvEq; rw [← hCoin]; exact evalTwoStage1_reSampR2 f hf RS qF false _ ())
  intro σ impl Inv hc hFit s₀ hs₀
  have hCore := twoStage_run_tGuard_eq RD_lift cd.rc (advWire2 ℓ Pt W g dU ()) hIso
    hCompat rfl rfl hh hB hwB hG hQTD
    (capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W)) (fun _ bs => Inv bs.2)
    (targetAnswersInSInvQ_fsAdv2 P hI (fun g' x' hq => hdflt g' x' (hq g' x' rfl))
      hPrim' (fun g₀ x' _ y hwf => hChal g₀ x' y hwf) hFit)
    (s₀ := (![qOut, cc], s₀)) hs₀
  have hstep : (simulateQ impl (runAdv2 P W g dU () w qF qOut cc
        (compileRed2B cd.B w cd.E cd.EC RD_lift cd.rc) (fun _ => X) xU)).run s₀ =
      (simulateQ impl (evalTwoStage1 (reSampR2 f RS) qF false (fun _ => X) ())).run s₀ := by
    unfold runAdv2; rw [← QueryImpl.simulateQ_compose, run_simulateQ_capQ]
    exact (congrArg ((fun p => (p.1, p.2.2)) <$> ·) hCore).trans
      (by rw [← run_simulateQ_capQ, hcap_dsl, QueryImpl.simulateQ_compose, hsim_dsl])
  change (simulateQ impl (runAdv2 P W g dU () w qF qOut cc
    (compileRed2B cd.B w cd.E cd.EC RD_lift cd.rc) (fun _ => X) xU)).run s₀ =ᵈ _
  rw [hstep]; exact hdeq σ impl Inv hc hFit s₀ hs₀

private theorem dynFsCoin2_prgEq {P : SessPrimArgs ℓ Pt} {κ : Type} {G : OracleSpec κ}
    {g : GameWireCodec G} {Cd : GameCodec (atomicSig ℓ Pt) G} {idA idB : IdentityKey}
    {w : ℕ} {hw : 0 < w} {qF cc : ℕ} {cd : FsCoin2CodeR ℓ Pt P.C P.encT w hw}
    {RD : TwoStageCostedReduction (FsOps ℓ Pt P.C P.encT) (coinOnlyBaseIface ℓ Pt) G Cd
      (dynInTy (.prod BV256 BV256)) .unit .bool .unit .unit .bool}
    {RS : TwoStageCostedReduction (FsOps ℓ Pt P.C P.encT) (coinOnlyBaseIface ℓ Pt) G Cd
      (.prod BV256 BV256) .unit .bool .unit .unit .bool}
    (hB : 28 ≤ cd.B) (hwB : 23 * w + 30 ≤ 128 * cd.B)
    (hRunEq : ∀ Adv rc,
      ((CoinLift2 P hw RD).eval1 Adv ((idA, idB), rc) qF false >>= fun o =>
        (CoinLift2 P hw RD).eval2 o.2 () qF false) =
      ((CoinLift2 P hw RS).eval1 Adv rc qF false >>= fun o =>
        (CoinLift2 P hw RS).eval2 o.2 () qF false))
    {Q_in : G.Domain → Prop} {X : OracleComp (unifSpec + G) Bool} (hG : AllGameQueries Q_in X)
    (hSim : ∀ rc : BitVec 256 × BitVec 256,
      let Jc := fsCoinPadIfaceR ℓ Pt P.C P.encT w hw
      ∃ (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
        (A : AnsPred Jc) (QT : (unifSpec + sessPrimSpec ℓ Pt).Domain → Prop),
        ∃ Inv1 Inv2 InvP Reach1 Reach2 ReachP,
        Coin2Holes P g hw cd enc A Q_in RD Inv1 Inv2 InvP Reach1 Reach2 ReachP qF idA idB rc ∧
        (∀ g' x', QT (Jc.enc g' x') → A g' x' (Jc.dec g' x' (coinDflt ℓ Pt (Jc.enc g' x')))) ∧
        (∀ g' x', QT (Jc.enc g' x') → ∀ u ∈ support (P.simCoin (Jc.enc g' x')),
          A g' x' (Jc.dec g' x' u)) ∧
        AllTargetQueries QT ((CoinLift2 P hw RS).eval1 (fun _ => X) rc qF false >>= fun o =>
          (CoinLift2 P hw RS).eval2 o.2 () qF false) ∧
        ∀ j, IsQueryBoundP (evalTwoStage1
            (liftRed2 (coinOnlyBaseIfaceR ℓ Pt w hw) (coinEmb (sessPrimSpec ℓ Pt))
              (fsTblCoin ℓ Pt P.C P.encT) (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw))
              (reSampR2 (fsSampFn ℓ Pt w hw) RS)) qF false (fun _ => X) rc)
          (fun i => coinCls ℓ Pt j i = true) (![cc] j)) :
    PrgEq
      (fun rc => runCoin2 P g (dId, rc) () w qF cc
        (cd.compile ℓ Pt P.C P.encT (reSampR2 (fsSampFn ℓ Pt w hw) RD))
        (fun _ => X) ((idA, idB), rc))
      (fun rc => evalTwoStage1 RS qF false (fun _ => X) rc) := by
  intro rc; let Jc := fsCoinPadIfaceR ℓ Pt P.C P.encT w hw
  let _ := (coinWireBij ℓ Pt (fsCovCoin ℓ Pt P.C P.encT) (coinOnlyBaseIfaceR ℓ Pt w hw)).domCodec
  let _ := (coinWireBij ℓ Pt (fsCovCoin ℓ Pt P.C P.encT) (coinOnlyBaseIfaceR ℓ Pt w hw)).pairCodec
  let dRC : (IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256) := (dId, rc)
  let xRC : (dynInTy (ℓ := ℓ) (Pt := Pt) (.prod BV256 BV256)).denote := ((idA, idB), rc)
  obtain ⟨enc, A, QT, Inv1, Inv2, InvP, Reach1, Reach2, ReachP, hh, hdflt, himpl, hQT, hY⟩ :=
    hSim rc
  let RD_lift := CoinLift2 P hw RD; let RS_lift := CoinLift2 P hw RS
  have hRunEq' := hRunEq (fun _ => X) rc
  let hIso := WireIso.ofBij (coinWireBij ℓ Pt (fsCovCoin ℓ Pt P.C P.encT)
    (coinOnlyBaseIfaceR ℓ Pt w hw))
  have hCompat : ∀ q, simulateQ (coinWire2 ℓ Pt g dRC ()).bridge₁.toQueryImpl (hIso.impl q) =
      (wireBridgeT Jc).toQueryImpl q := fun q => by
    dsimp only [coinWire2, hIso]
    rw [coin_bridgeCompat (c := fsCovCoin ℓ Pt P.C P.encT)
      (I := coinOnlyBaseIfaceR ℓ Pt w hw) (coinOnlyBaseIface_fwdU ℓ Pt) q,
      wireBridgeT_toQueryImpl]
  let RS_mid := liftRed2 (coinOnlyBaseIfaceR ℓ Pt w hw) (coinEmb (sessPrimSpec ℓ Pt))
    (fsTblCoin ℓ Pt P.C P.encT) (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw))
    (reSampR2 (fsSampFn ℓ Pt w hw) RS)
  have hRS_eval : (RS_lift.eval1 (fun _ => X) rc qF false >>= fun o =>
        RS_lift.eval2 o.2 () qF false) = evalTwoStage1 RS_mid qF false (fun _ => X) rc :=
    (congrArg₂ Bind.bind (inlRed2_eval1 (Rt := padRestC ℓ Pt fsCov) RS_mid _ rc qF false)
      (funext fun o => inlRed2_eval2 (Rt := padRestC ℓ Pt fsCov) RS_mid o.2 () qF false)).trans
      (bind_eval1_eq_evalTwoStage1 _ qF _ _)
  have hcap_dsl := capQ_eq_self (coinCls ℓ Pt) ![cc] (coinDflt ℓ Pt)
    (RD_lift.eval1 (fun _ => X) xRC qF false >>= fun o => RD_lift.eval2 o.2 () qF false)
    fun j => by rw [hRunEq', hRS_eval]; exact hY j
  have hsim_coin : simulateQ P.simCoin (RD_lift.eval1 (fun _ => X) xRC qF false >>=
        fun o => RD_lift.eval2 o.2 () qF false) =
      evalTwoStage1 (reSampR2 (fsSampFn ℓ Pt w hw) RS) qF false (fun _ => X) rc := by
    rw [hRunEq']
    exact (simulateQ_liftRestRed2_run (ansOK_fsTbl_simCoin P (coinOnlyBaseIfaceR ℓ Pt w hw))
      (reSampR2 (fsSampFn ℓ Pt w hw) RS) _ rc qF qF () false).trans
      (bind_eval1_eq_evalTwoStage1 _ qF _ _)
  have hTargAns : TargetAnswersInSInvQ (capChal (coinCls ℓ Pt) (coinDflt ℓ Pt) P.simCoin) QT
      (fun _ => 0) (Computational.Proofs.WordRAM.Session.FsSimW.encAnsPred Jc A)
      (fun _ (_ : Fin 1 → ℕ) => True) := by
    intro _ i b _ hqi _ p hp
    change p ∈ support (if ∃ j, coinCls ℓ Pt j i = true ∧ b j = 0 then pure (coinDflt ℓ Pt i, b)
      else (fun u => (u, capDec (coinCls ℓ Pt) i b)) <$> P.simCoin i) at hp
    split_ifs at hp with hblk
    · simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp
      exact ⟨fun g' x' he => by subst he; exact hdflt g' x' hqi, trivial⟩
    · rw [support_map] at hp; obtain ⟨u, hu, rfl⟩ := hp
      exact ⟨fun g' x' he => by subst he; exact himpl g' x' hqi u hu, trivial⟩
  have hCore := twoStage_run_tGuard_eq RD_lift cd.rc (coinWire2 ℓ Pt g dRC ()) hIso hCompat
    rfl rfl hh hB hwB hG (hRunEq'.symm ▸ hQT) (capChal (coinCls ℓ Pt) (coinDflt ℓ Pt) P.simCoin)
    (fun _ _ => True) hTargAns (s₀ := ![cc]) trivial
  have hrun_eq : runCoin2 P g dRC () w qF cc (compileRed2B cd.B w cd.E cd.EC RD_lift cd.rc)
        (fun _ => X) xRC =
      evalTwoStage1 (reSampR2 (fsSampFn ℓ Pt w hw) RS) qF false (fun _ => X) rc := by
    unfold runCoin2; rw [simulateQ_capQ, StateT.run'_eq]
    exact (congrArg (Prod.fst <$> ·) hCore).trans
      (by rw [← StateT.run'_eq, ← simulateQ_capQ, hcap_dsl, hsim_coin])
  change runCoin2 P g dRC () w qF cc (compileRed2B cd.B w cd.E cd.EC RD_lift cd.rc)
    (fun _ => X) xRC =ᵈ _
  rw [hrun_eq]
  exact evalTwoStage1_reSampR2_coin (fsSampFn ℓ Pt w hw) (atomicSampR_deq w hw)
    (coinOnlyBaseIface_fwdU ℓ Pt) RS qF false _ rc

end AdvBridgeCtx

private def DynRamAdv1CongrOK {ιG ιW : Type} (P : SessPrimArgs ℓ Pt) (W : OracleSpec ιW)
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
    (WFit : ∀ t : W.Domain, W.Range t → Prop)
    {G : OracleSpec ιG} (WF_in : ∀ t : G.Domain, G.Range t → Prop) (Q_in : G.Domain → Prop)
    (g : GameWireCodec G) (idA idB : IdentityKey) (w qF qOut cc : ℕ)
    (R_ram : MainSecurity.OracleRAMTransducer) : Prop :=
  ∀ {σ : Type} (impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)) (Inv : σ → Prop),
    CoinUnif (advCoin W) impl → ImplWFit WFit impl Inv →
    let chal := capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W) ∘ₛ
      (unifBridge (sessPrimSpec ℓ Pt + W)).toQueryImpl
    ∃ LInv : ℕ → RAMSnapshot R_ram.r → (Fin 2 → ℕ) × σ → Prop,
      (∀ fuel snap b s u q, LInv fuel snap (b, s) →
        q ∈ support ((simulateQ impl (advCoin W u)).run s) → LInv fuel snap (b, q.2)) ∧
      (∀ s₀, Inv s₀ → ∀ p ∈ support ((simulateQ chal (evalRAMPhase
            (spec := sessPrimSpec ℓ Pt + W) w RAMMacros.none R_ram.initP R_ram.tInit
            (RAMSnapshot.empty R_ram.r) (BitCodec.encode ((idA, idB), ())))).run (![qOut, cc], s₀)),
          LInv qF p.1.2 p.2) ∧
      (∀ fuel', fuel' < qF → ∀ t, Q_in t → ∀ snap bs, LInv (fuel' + 1) snap bs →
        ∀ p ∈ support ((simulateQ chal (evalRAMPhase (spec := sessPrimSpec ℓ Pt + W) w
            RAMMacros.none R_ram.handleP (stepFuel w R_ram.tStep R_ram.tStepK g t)
            snap (g.encQ t))).run bs),
          WF_in t (g.decR t p.1.1) ∧ LInv fuel' p.1.2 p.2)

private def DynRamAdv2CongrOK {ιG ιW : Type} (P : SessPrimArgs ℓ Pt) (W : OracleSpec ιW)
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
    (WFit : ∀ t : W.Domain, W.Range t → Prop)
    {G : OracleSpec ιG} (WF_in : ∀ t : G.Domain, G.Range t → Prop) (Q_in : G.Domain → Prop)
    (g : GameWireCodec G) (idA idB : IdentityKey) (w qF qOut cc : ℕ)
    (R_ram : TwoStageRAMTransducer) : Prop :=
  ∀ {σ : Type} (impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)) (Inv : σ → Prop),
    CoinUnif (advCoin W) impl → ImplWFit WFit impl Inv →
    let chal := capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W) ∘ₛ
      (unifBridge (sessPrimSpec ℓ Pt + W)).toQueryImpl
    ∃ LInv1 LInv2 : ℕ → RAMSnapshot R_ram.r → (Fin 2 → ℕ) × σ → Prop,
      (∀ fuel snap b s u q, LInv1 fuel snap (b, s) →
        q ∈ support ((simulateQ impl (advCoin W u)).run s) → LInv1 fuel snap (b, q.2)) ∧
      (∀ fuel snap b s u q, LInv2 fuel snap (b, s) →
        q ∈ support ((simulateQ impl (advCoin W u)).run s) → LInv2 fuel snap (b, q.2)) ∧
      (∀ s₀, Inv s₀ → ∀ p ∈ support ((simulateQ chal (evalRAMPhase
            (spec := sessPrimSpec ℓ Pt + W) w RAMMacros.none R_ram.initP R_ram.tInit
            (RAMSnapshot.empty R_ram.r) (BitCodec.encode ((idA, idB), ())))).run (![qOut, cc], s₀)),
          LInv1 qF p.1.2 p.2) ∧
      (∀ fuel', fuel' < qF → ∀ t, Q_in t → ∀ snap bs, LInv1 (fuel' + 1) snap bs →
        ∀ p ∈ support ((simulateQ chal (evalRAMPhase (spec := sessPrimSpec ℓ Pt + W) w
            RAMMacros.none R_ram.handlePreP (stepFuel w R_ram.tPre R_ram.tPreK g t)
            snap (g.encQ t))).run bs),
          TwoStagePreMatch chal w qF fuel' g WF_in LInv1 LInv2 R_ram.resumeP R_ram.tRes t p) ∧
      (∀ fuel', fuel' < qF → ∀ t, Q_in t → ∀ snap bs, LInv2 (fuel' + 1) snap bs →
        ∀ p ∈ support ((simulateQ chal (evalRAMPhase (spec := sessPrimSpec ℓ Pt + W) w
            RAMMacros.none R_ram.handlePostP (stepFuel w R_ram.tPost R_ram.tPostK g t)
            snap (g.encQ t))).run bs),
          WF_in t (g.decR t p.1.1) ∧ LInv2 fuel' p.1.2 p.2)

private def DynRamCoin2CongrOK {ιG : Type} (P : SessPrimArgs ℓ Pt)
    {G : OracleSpec ιG} (WF_in : ∀ t : G.Domain, G.Range t → Prop) (Q_in : G.Domain → Prop)
    (g : GameWireCodec G) (idA idB : IdentityKey) (rc : BitVec 256 × BitVec 256)
    (w qF cc : ℕ) (R_ram : TwoStageRAMTransducer) : Prop :=
  let chal := capChal (coinCls ℓ Pt) (coinDflt ℓ Pt) P.simCoin ∘ₛ
    (unifBridge (sessPrimSpec ℓ Pt)).toQueryImpl
  ∃ LInv1 LInv2 : ℕ → RAMSnapshot R_ram.r → (Fin 1 → ℕ) → Prop,
    (∀ p ∈ support ((simulateQ chal (evalRAMPhase (spec := sessPrimSpec ℓ Pt) w RAMMacros.none
          R_ram.initP R_ram.tInit (RAMSnapshot.empty R_ram.r)
          (BitCodec.encode ((idA, idB), rc)))).run ![cc]), LInv1 qF p.1.2 p.2) ∧
    (∀ fuel', fuel' < qF → ∀ t, Q_in t → ∀ snap b, LInv1 (fuel' + 1) snap b →
      ∀ p ∈ support ((simulateQ chal (evalRAMPhase (spec := sessPrimSpec ℓ Pt) w RAMMacros.none
          R_ram.handlePreP (stepFuel w R_ram.tPre R_ram.tPreK g t) snap (g.encQ t))).run b),
        TwoStagePreMatch chal w qF fuel' g WF_in LInv1 LInv2 R_ram.resumeP R_ram.tRes t p) ∧
    (∀ fuel', fuel' < qF → ∀ t, Q_in t → ∀ snap b, LInv2 (fuel' + 1) snap b →
      ∀ p ∈ support ((simulateQ chal (evalRAMPhase (spec := sessPrimSpec ℓ Pt) w RAMMacros.none
          R_ram.handlePostP (stepFuel w R_ram.tPost R_ram.tPostK g t) snap (g.encQ t))).run b),
        WF_in t (g.decR t p.1.1) ∧ LInv2 fuel' p.1.2 p.2)

private theorem support_evalRAMPhase_of_map_data {ι : Type} {sp : OracleSpec ι} {σ : Type}
    (chal : QueryImpl (unifSpec + sp) (StateT σ ProbComp)) {r : ℕ}
    {m₁ m₂ : OracleComp (unifSpec + sp) (List Bool × RAMSnapshot r)}
    (hmap : ((fun res => (res.1, res.2.data)) <$> m₁) = ((fun res => (res.1, res.2.data)) <$> m₂))
    {s : σ} {p : (List Bool × RAMSnapshot r) × σ} (hp : p ∈ support ((simulateQ chal m₁).run s)) :
    ∃ p₀ ∈ support ((simulateQ chal m₂).run s),
      p₀.1.1 = p.1.1 ∧ p₀.1.2.data = p.1.2.data ∧ p₀.2 = p.2 := by
  have hm : ((p.1.1, p.1.2.data), p.2) ∈
      support ((simulateQ chal ((fun res => (res.1, res.2.data)) <$> m₁)).run s) := by
    rw [simulateQ_map, StateT.run_map, support_map, Set.mem_image]; exact ⟨p, hp, rfl⟩
  rw [hmap, simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hm
  obtain ⟨p₀, hp₀, heq⟩ := hm; simp only [Prod.mk.injEq] at heq
  exact ⟨p₀, hp₀, heq.1.1, heq.1.2, heq.2⟩

private theorem prependBits_init_transfer {ι : Type} {sp : OracleSpec ι} {σ α : Type}
    [BitCodec α] [BitCodec sp.Domain] [BitCodec (Σ q : sp.Domain, sp.Range q)]
    (chal : QueryImpl (unifSpec + sp) (StateT σ ProbComp)) {r w : ℕ} (hr : 6 ≤ r) (hw : 64 ≤ w)
    (idA idB : IdentityKey) (x : α) (hxLen : (BitCodec.encode x).length ≤ 512)
    (initP : RAMProgram r) (tInit : ℕ) {L : RAMSnapshot r → σ → Prop} {s : σ}
    (hInit : ∀ p₀ ∈ support ((simulateQ chal (evalRAMPhase (spec := sp) w RAMMacros.none
        initP tInit (RAMSnapshot.empty r) (BitCodec.encode ((idA, idB), x)))).run s), L p₀.1.2 p₀.2)
    {p : (List Bool × RAMSnapshot r) × σ}
    (hp : p ∈ support ((simulateQ chal (evalRAMPhase (spec := sp) w RAMMacros.none
        (PrependConstIds.prependBitsPrelude hr w (BitCodec.encode (idA, idB))
            PrependConstIds.prependMaxXWords ++
          PrependConstIds.shiftPC (PrependConstIds.prependBitsPrelude hr w
            (BitCodec.encode (idA, idB)) PrependConstIds.prependMaxXWords).length initP)
        ((PrependConstIds.prependBitsPrelude hr w (BitCodec.encode (idA, idB))
            PrependConstIds.prependMaxXWords).length + tInit)
        (RAMSnapshot.empty r) (BitCodec.encode x))).run s)) :
    ∃ snap₀ : RAMSnapshot r, p.1.2.data = snap₀.data ∧ L snap₀ p.2 := by
  have hw0 : 0 < w := by omega
  have hData := PrependConstIds.evalRAMPhase_prependBitsPrelude_data_eq (spec := sp) hr hw
    RAMMacros.none (BitCodec.encode (idA, idB)) (BitCodec.encode x)
    PrependConstIds.prependMaxXWords initP tInit
    (by simp only [MainSecurity.wordsFor, Nat.ne_of_gt hw0, ↓reduceIte,
          PrependConstIds.prependMaxXWords]
        exact (Nat.div_le_div_right (by omega :
            (BitCodec.encode x).length + w - 1 ≤ 64 * w + (w - 1))).trans
          (by rw [Nat.add_comm _ (w - 1), Nat.add_mul_div_right _ _ hw0,
                Nat.div_eq_of_lt (by omega), Nat.zero_add]))
    (by rw [encode_idKeyPair_length]
        exact lt_of_lt_of_le (by omega : 512 + (BitCodec.encode x).length < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide) hw))
    (by rw [encode_idKeyPair_length]; have hqW : 512 / w ≤ 8 := Nat.div_le_of_le_mul (by omega)
        unfold MainSecurity.Fits PrependConstIds.prependMaxXWords
        exact lt_of_lt_of_le (by omega : 2 + 512 / w + 64 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide) hw))
  obtain ⟨p₀, hp₀, _, hd₀, hbs₀⟩ := support_evalRAMPhase_of_map_data chal hData hp
  exact ⟨p₀.1.2, hd₀.symm, hbs₀ ▸ hInit p₀ hp₀⟩

private theorem prependBits_step_transfer {ι ιG : Type} {sp : OracleSpec ι} {G : OracleSpec ιG}
    {σ : Type} [BitCodec sp.Domain] [BitCodec (Σ q : sp.Domain, sp.Range q)]
    (chal : QueryImpl (unifSpec + sp) (StateT σ ProbComp)) {r w : ℕ} {g : GameWireCodec G}
    {WF_in : ∀ t : G.Domain, G.Range t → Prop} {L : RAMSnapshot r → σ → Prop}
    (prog : RAMProgram r) (fuel : ℕ) (t : G.Domain) {snap snap₀ : RAMSnapshot r} {s : σ}
    (hd : snap.data = snap₀.data)
    (hStep : ∀ p₀ ∈ support ((simulateQ chal (evalRAMPhase (spec := sp) w RAMMacros.none
        prog fuel snap₀ (g.encQ t))).run s), WF_in t (g.decR t p₀.1.1) ∧ L p₀.1.2 p₀.2)
    {p : (List Bool × RAMSnapshot r) × σ}
    (hp : p ∈ support ((simulateQ chal (evalRAMPhase (spec := sp) w RAMMacros.none
        prog fuel snap (g.encQ t))).run s)) :
    WF_in t (g.decR t p.1.1) ∧ ∃ snap₁, p.1.2.data = snap₁.data ∧ L snap₁ p.2 := by
  obtain ⟨p₀, hp₀, hout, hd₀, hbs₀⟩ := support_evalRAMPhase_of_map_data chal
    (PrependConstIds.evalRAMPhase_data_congr (spec := sp) w RAMMacros.none prog fuel hd (g.encQ t))
    hp
  obtain ⟨hwf, hL'⟩ := hStep p₀ hp₀; exact ⟨hout ▸ hwf, p₀.1.2, hd₀.symm, hbs₀ ▸ hL'⟩

private theorem prependBits_twoStage_pre_transfer {ι ιG : Type} {sp : OracleSpec ι}
    {G : OracleSpec ιG} {σ : Type} [BitCodec sp.Domain] [BitCodec (Σ q : sp.Domain, sp.Range q)]
    (chal : QueryImpl (unifSpec + sp) (StateT σ ProbComp)) {r w qF : ℕ} {g : GameWireCodec G}
    {WF_in : ∀ t : G.Domain, G.Range t → Prop}
    {LInv1 LInv2 : ℕ → RAMSnapshot r → σ → Prop}
    (handlePreP resumeP : RAMProgram r) (tPre : ℕ) (tPreK : List ℕ) (tRes fuel' : ℕ) (t : G.Domain)
    {snap snap₀ : RAMSnapshot r} {s : σ} (hd : snap.data = snap₀.data)
    (hPre : ∀ p₀ ∈ support ((simulateQ chal (evalRAMPhase (spec := sp) w RAMMacros.none
        handlePreP (stepFuel w tPre tPreK g t) snap₀ (g.encQ t))).run s),
      TwoStagePreMatch chal w qF fuel' g WF_in LInv1 LInv2 resumeP tRes t p₀)
    {p : (List Bool × RAMSnapshot r) × σ}
    (hp : p ∈ support ((simulateQ chal (evalRAMPhase (spec := sp) w RAMMacros.none
        handlePreP (stepFuel w tPre tPreK g t) snap (g.encQ t))).run s)) :
    TwoStagePreMatch chal w qF fuel' g WF_in
      (fun fuel snap s => ∃ snap₁, snap.data = snap₁.data ∧ LInv1 fuel snap₁ s)
      (fun fuel snap s => ∃ snap₁, snap.data = snap₁.data ∧ LInv2 fuel snap₁ s)
      resumeP tRes t p := by
  obtain ⟨p₀, hp₀, hout, hd₀, hbs₀⟩ := support_evalRAMPhase_of_map_data chal
    (PrependConstIds.evalRAMPhase_data_congr (spec := sp) w RAMMacros.none handlePreP
      (stepFuel w tPre tPreK g t) hd (g.encQ t)) hp
  have hp0' := hPre p₀ hp₀; dsimp only [TwoStagePreMatch] at hp0' ⊢; rw [hout] at hp0'
  rcases hbits : p.1.1 with _ | ⟨_ | _, tl⟩ <;> rw [hbits] at hp0'
  · exact ⟨hp0'.1, p₀.1.2, hd₀.symm, hbs₀ ▸ hp0'.2⟩
  · exact ⟨hp0'.1, p₀.1.2, hd₀.symm, hbs₀ ▸ hp0'.2⟩
  · intro r' hr'
    obtain ⟨r₀, hr₀, hrout, hdr₀, hrbs₀⟩ := support_evalRAMPhase_of_map_data chal
      (PrependConstIds.evalRAMPhase_data_congr (spec := sp) w RAMMacros.none resumeP tRes
        hd₀.symm []) hr'
    obtain ⟨hwf, hL2⟩ := hp0' r₀ (hbs₀ ▸ hr₀)
    exact ⟨hrout ▸ hwf, r₀.1.2, hdr₀.symm, hrbs₀ ▸ hL2⟩

private theorem prependConstIds2_eq_of_hr (w : ℕ) (bs : List Bool) (R_ram : TwoStageRAMTransducer)
    (hr : 6 ≤ R_ram.r) :
    PrependConstIds.prependConstIds2 w bs R_ram =
      let pre := PrependConstIds.prependBitsPrelude hr w bs PrependConstIds.prependMaxXWords
      { r := R_ram.r, initP := pre ++ PrependConstIds.shiftPC pre.length R_ram.initP,
        handlePreP := R_ram.handlePreP, chDoneP := R_ram.chDoneP, resumeP := R_ram.resumeP,
        handlePostP := R_ram.handlePostP, finishP := R_ram.finishP,
        tInit := pre.length + R_ram.tInit, tPre := R_ram.tPre, tCD := R_ram.tCD,
        tRes := R_ram.tRes, tPost := R_ram.tPost, tFin := R_ram.tFin,
        tPreK := R_ram.tPreK, tPostK := R_ram.tPostK } := by
  simp [PrependConstIds.prependConstIds2, hr]

section AdvCongrCtx
variable {ιG ιW : Type} {P : SessPrimArgs ℓ Pt} {W : OracleSpec ιW}
  [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
  {WFit : ∀ t : W.Domain, W.Range t → Prop} {G : OracleSpec ιG}
  {WF_in : ∀ t : G.Domain, G.Range t → Prop} {g : GameWireCodec G}
  {idA idB : IdentityKey} {w qF qOut cc : ℕ}

private theorem ramAdv1CongrOK_of_dyn {Q_in : G.Domain → Prop}
    {R_ram : MainSecurity.OracleRAMTransducer} (hw : 64 ≤ w) (hr : 6 ≤ R_ram.r)
    (hDyn : DynRamAdv1CongrOK P W WFit WF_in Q_in g idA idB w qF qOut cc R_ram) :
    FsCongrInst.RamAdv1CongrOK P W WFit WF_in Q_in g w qF qOut cc
      (PrependConstIds.prependConstIds w (BitCodec.encode (idA, idB)) R_ram) := by
  intro σ impl Inv hc hFit; obtain ⟨LInv, hCoin, hInit, hStep⟩ := hDyn impl Inv hc hFit
  have hPreEq : PrependConstIds.prependConstIds w (BitCodec.encode (idA, idB)) R_ram =
      let pre := PrependConstIds.prependBitsPrelude hr w (BitCodec.encode (idA, idB))
        PrependConstIds.prependMaxXWords
      { r := R_ram.r, initP := pre ++ PrependConstIds.shiftPC pre.length R_ram.initP,
        handleP := R_ram.handleP, finishP := R_ram.finishP, tInit := pre.length + R_ram.tInit,
        tStep := R_ram.tStep, tFin := R_ram.tFin, tStepK := R_ram.tStepK } := by
    simp [PrependConstIds.prependConstIds, hr]
  rw [hPreEq]
  exact ⟨fun fuel snap bs => ∃ s₀ : RAMSnapshot R_ram.r, snap.data = s₀.data ∧ LInv fuel s₀ bs,
    fun f _ b s u q ⟨s₀, hd, hL⟩ hq => ⟨s₀, hd, hCoin f s₀ b s u q hL hq⟩,
    fun s₀ hs₀ _ hp => prependBits_init_transfer _ hr hw idA idB () (by simp [encode_unit_length])
      R_ram.initP R_ram.tInit (hInit s₀ hs₀) hp,
    fun f hlt t ht _ bs ⟨_, hd, hL⟩ _ hp =>
      prependBits_step_transfer _ R_ram.handleP _ t hd (hStep f hlt t ht _ bs hL) hp⟩

private theorem ramAdv2CongrOK_of_dyn {Q_in : G.Domain → Prop}
    {R_ram : TwoStageRAMTransducer} (hw : 64 ≤ w) (hr : 6 ≤ R_ram.r)
    (hDyn : DynRamAdv2CongrOK P W WFit WF_in Q_in g idA idB w qF qOut cc R_ram) :
    FsCongrInst.RamAdv2CongrOK P W WFit WF_in Q_in g w qF qOut cc
      (PrependConstIds.prependConstIds2 w (BitCodec.encode (idA, idB)) R_ram) := by
  intro σ impl Inv hc hFit
  obtain ⟨LInv1, LInv2, hCoin1, hCoin2, hInit, hPre, hPost⟩ := hDyn impl Inv hc hFit
  rw [prependConstIds2_eq_of_hr w (BitCodec.encode (idA, idB)) R_ram hr]
  exact ⟨fun fuel snap bs => ∃ s₀ : RAMSnapshot R_ram.r, snap.data = s₀.data ∧ LInv1 fuel s₀ bs,
    fun fuel snap bs => ∃ s₀ : RAMSnapshot R_ram.r, snap.data = s₀.data ∧ LInv2 fuel s₀ bs,
    fun f _ b s u q ⟨s₀, hd, hL⟩ hq => ⟨s₀, hd, hCoin1 f s₀ b s u q hL hq⟩,
    fun f _ b s u q ⟨s₀, hd, hL⟩ hq => ⟨s₀, hd, hCoin2 f s₀ b s u q hL hq⟩,
    fun s₀ hs₀ _ hp => prependBits_init_transfer _ hr hw idA idB () (by simp [encode_unit_length])
      R_ram.initP R_ram.tInit (hInit s₀ hs₀) hp,
    fun f hlt t ht _ bs ⟨_, hd, hL⟩ _ hp => prependBits_twoStage_pre_transfer _
      R_ram.handlePreP R_ram.resumeP R_ram.tPre R_ram.tPreK R_ram.tRes f t hd (hPre f hlt t ht _ bs hL) hp,
    fun f hlt t ht _ bs ⟨_, hd, hL⟩ _ hp =>
      prependBits_step_transfer _ R_ram.handlePostP _ t hd (hPost f hlt t ht _ bs hL) hp⟩

end AdvCongrCtx

private theorem ramCoin2CongrOK_of_dyn {ιG : Type} {P : SessPrimArgs ℓ Pt}
    {G : OracleSpec ιG} {WF_in : ∀ t : G.Domain, G.Range t → Prop} {Q_in : G.Domain → Prop}
    {g : GameWireCodec G} {idA idB : IdentityKey} {rc : BitVec 256 × BitVec 256}
    {w qF cc : ℕ} {R_ram : TwoStageRAMTransducer} (hw : 64 ≤ w) (hr : 6 ≤ R_ram.r)
    (hDyn : DynRamCoin2CongrOK P WF_in Q_in g idA idB rc w qF cc R_ram) :
    FsCongrInst.RamCoin2CongrOK P WF_in Q_in g rc w qF cc
      (PrependConstIds.prependConstIds2 w (BitCodec.encode (idA, idB)) R_ram) := by
  obtain ⟨LInv1, LInv2, hInit, hPre, hPost⟩ := hDyn
  rw [prependConstIds2_eq_of_hr w (BitCodec.encode (idA, idB)) R_ram hr]
  have hRcLen : (BitCodec.encode rc).length ≤ 512 := by
    rw [encode_prod_len, encode_bitVec_length, encode_bitVec_length]
  exact ⟨fun fuel snap b => ∃ s₀ : RAMSnapshot R_ram.r, snap.data = s₀.data ∧ LInv1 fuel s₀ b,
    fun fuel snap b => ∃ s₀ : RAMSnapshot R_ram.r, snap.data = s₀.data ∧ LInv2 fuel s₀ b,
    fun _ hp => prependBits_init_transfer _ hr hw idA idB rc hRcLen R_ram.initP R_ram.tInit hInit hp,
    fun f hlt t ht _ b ⟨_, hd, hL⟩ _ hp => prependBits_twoStage_pre_transfer _
      R_ram.handlePreP R_ram.resumeP R_ram.tPre R_ram.tPreK R_ram.tRes f t hd (hPre f hlt t ht _ b hL) hp,
    fun f hlt t ht _ b ⟨_, hd, hL⟩ _ hp =>
      prependBits_step_transfer _ R_ram.handlePostP _ t hd (hPost f hlt t ht _ b hL) hp⟩

private theorem dynRamAdv1CongrOK_of_sim {P : SessPrimArgs ℓ Pt} {ιW κ : Type}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    [∀ t, Inhabited (W t)] {WFit : ∀ t : W.Domain, W.Range t → Prop}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {f : SampFn I}
    (hf : ∀ s x, f s x =ᵈ I.smp.samp s x) (hI : WireSurj W (reSampI I f))
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (hCoin : I.fwdU = advCoin W) {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    {WF_in : ∀ t : G.Domain, G.Range t → Prop} {Q_dsl : G.Domain → Prop}
    {g : GameWireCodec G} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {K_in : OracleComp (unifSpec + G) Bool → Prop} {idA idB : IdentityKey}
    {w qF qOut cc : ℕ} {cd : FsAdv1Code ℓ Pt P.C P.encT W (reSampI I f)}
    {RD : CostedReduction (FsOps ℓ Pt P.C P.encT) I G Cd (dynInTy .unit) .unit .bool .bool}
    {RS : CostedReduction (FsOps ℓ Pt P.C P.encT) I G Cd .unit .unit .bool .bool}
    (proj : RS.σ.denote → RD.σ.denote)
    (hInitEv : (AdvLift1 P f RD).init.eval (.cons ((idA, idB), ()) .nil) =
      (fun p => (p.1, proj p.2)) <$> (AdvLift1 P f RS).init.eval (.cons () .nil))
    (hHandleEv : ∀ s qv, (AdvLift1 P f RD).handle.eval (.cons (proj s) (.cons qv .nil)) =
      (fun p => (p.1, proj p.2)) <$> (AdvLift1 P f RS).handle.eval (.cons s (.cons qv .nil)))
    (hSim : DynFsAdv1SimW P WFit hI g K_in idA idB w qF qOut cc cd (reSampR f RD) (reSampR f RS))
    (hKDsl : ∀ X, K_in X → AllGameQueries Q_dsl X)
    (hFitR : OuterDFCongrW.DslRedWFit WFit WF_in Q_dsl qF RS)
    (hqOut : RS.totalQueries (fun _ => 1) (fun _ => 0) qF ≤ qOut)
    (hcc : RS.totalCost qF ≤ cc) :
    ∃ Q_ram : G.Domain → Prop, (∀ X, K_in X → AllGameQueries Q_ram X) ∧
      DynRamAdv1CongrOK P W WFit WF_in Q_ram g idA idB w qF qOut cc
        (cd.compile ℓ Pt P.C P.encT w (reSampR f RD)) := by
  let J := AdvPadI P W I f
  let _ := (padWireSurj ℓ Pt W (fsCovAdv ℓ Pt P.C P.encT W) (reSampI I f) hI).domCodec
  let _ := (padWireSurj ℓ Pt W (fsCovAdv ℓ Pt P.C P.encT W) (reSampI I f) hI).pairCodec
  obtain ⟨hB, hwB, _, enc, A, Q_in, Q, InvN, Reach, hh, hQi, hQs, _, hdflt, hPrimInl, hPrimRest,
    hChal, hK⟩ := hSim
  refine ⟨fun t => Q_in t ∧ Q_dsl t,
    fun X hX => allGameQueries_and (hK X hX).2.1 (hKDsl X hX), ?_⟩
  intro σ impl Inv hcW hFit
  obtain ⟨InvR, hInvRCoin, hInvRInit, hInvRStep⟩ := hFitR.step_fit hFit
  let RD_lift := AdvLift1 P f RD
  let xU : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote := ((idA, idB), ())
  let e := WireIso.ofSurj (padWireSurj ℓ Pt W (fsCovAdv ℓ Pt P.C P.encT W) (reSampI I f) hI)
  let chal₀ := capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W)
  have hPhaseEq := fun {r : ℕ} prog fuel snap bs_in => evalRAMPhase_transport_bridge (J := J) e
    (pad_bridgeCompat (c := fsCovAdv ℓ Pt P.C P.encT W) hI
      (show ∀ u, (reSampI I f).fwdU u = _ from hIU)) chal₀ (w := w) (r := r) prog fuel snap bs_in
  have hAnsChal := answersInSInvQ_fsCapChalS P hI hIU hdflt hPrimInl hPrimRest hChal hFit
  let h0 := RS.handle.queries (fun _ => 1) (fun _ => 0); let h1 := RS.handle.cost
  let i0 := RS.init.queries (fun _ => 1) (fun _ => 0); let i1 := RS.init.cost
  have hiqOut : i0 + qF * h0 ≤ qOut := by
    dsimp only [CostedReduction.totalQueries, i0, h0] at hqOut ⊢; omega
  have hicc : i1 + qF * h1 ≤ cc := by
    have hm := Nat.mul_le_mul_left qF ((le_max_right I.uCost (h1 + Cd.codecCost)).trans'
      (Nat.le_add_right h1 Cd.codecCost))
    dsimp only [CostedReduction.totalCost, i1, h1] at hcc hm ⊢; omega
  obtain ⟨XI, gI, bXI⟩ := hh.gInit hB hwB; obtain ⟨XS, gS, bXS⟩ := hh.gStep hB hwB
  let LInv : ℕ → RAMSnapshot numRegs → (Fin 2 → ℕ) × σ → Prop := fun fuel snap bs =>
    Inv bs.2 ∧ fuel * h0 ≤ bs.1 0 ∧ fuel * h1 ≤ bs.1 1 ∧
      ∃ sR : RS.σ.denote, InvN fuel snap (proj sR) ∧ Reach fuel (proj sR) ∧ InvR fuel sR bs.2
  refine ⟨LInv, ?_, ?_, ?_⟩
  · intro fuel _ _ s u q ⟨hInvS, hb0, hb1, sR, hInvN, hRch, hInvR⟩ hq
    exact ⟨implWFit_advCoin_inv hFit u hInvS hq, hb0, hb1, sR, hInvN, hRch,
      hInvRCoin fuel u sR s q hInvR hInvS hq⟩
  · intro s₀ hs₀ p hp
    change p ∈ support ((simulateQ (chal₀ ∘ₛ (unifBridge (sessPrimSpec ℓ Pt + W)).toQueryImpl)
      (evalRAMPhase (spec := sessPrimSpec ℓ Pt + W) w RAMMacros.none
        (compileRedB cd.B w cd.E cd.EC RD_lift cd.rc).initP
        (compileRedB cd.B w cd.E cd.EC RD_lift cd.rc).tInit (RAMSnapshot.empty _)
        ((advWire ℓ Pt W g (dId, ()) ()).cIn.encode xU))).run
      (![qOut, cc], s₀)) at hp
    rw [hPhaseEq] at hp
    obtain ⟨q₀, hgsupp, hSimInit, hRemInit, _, hInvN0⟩ := phase_step_adv_support (P := P) hf hCoin
      hcW A Q hAnsChal RD_lift.init (.cons xU .nil) RS.init (.cons () .nil)
      (fun q => (q.1, proj q.2)) hInitEv id
      (phaseOK_coup w RAMMacros.none enc A _ _ _ _ _ _ _ _
        (phaseOK_of_genOKC gI cd.rc.init hh.reqInit _ _ _ bXI _ _ hh.dsInit hh.fitsInit)
        (implA J A) (answersIn_implA A))
      hQi ![i0, i1]
      (liftC_advCls_reSampC_queryBound f (fsTblAdv ℓ Pt P.C P.encT W)
        (fsTblAdv_one_le_cost P.C P.encT W) (fsTblAdv_advCls0_false P.C P.encT W) hIU RS.init _)
      (fun j => by fin_cases j <;> simp <;> omega) hs₀ hp
    rw [id_map] at hgsupp
    obtain ⟨hInvR0, hInvS0⟩ := hInvRInit s₀ hs₀ (q₀, p.2.2) hSimInit
    have hb0' := hRemInit 0; have hb1' := hRemInit 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hb0' hb1'
    exact ⟨hInvS0, by omega, by omega, q₀.2, hInvN0, hh.reachInit _ hgsupp, hInvR0⟩
  · intro fuel' hlt t ⟨ht_in, ht_dsl⟩ snap bs ⟨hInvS, hb0, hb1, sR, hInvN, hRch, hInvR⟩ p hp
    dsimp only [FsAdv1Code.compile] at snap p hp ⊢
    change p ∈ support ((simulateQ (chal₀ ∘ₛ (unifBridge (sessPrimSpec ℓ Pt + W)).toQueryImpl)
      (evalRAMPhase (spec := sessPrimSpec ℓ Pt + W) w RAMMacros.none
        (compileRedB cd.B w cd.E cd.EC RD_lift cd.rc).handleP
        (compileRedB cd.B w cd.E cd.EC RD_lift cd.rc).tStep snap (g.encQ t))).run bs) at hp
    rw [hPhaseEq] at hp
    let ρD : Env [RD.σ, Cd.Q] := .cons (proj sR) (.cons (Cd.qenc t) .nil)
    let ρS : Env [RS.σ, Cd.Q] := .cons sR (.cons (Cd.qenc t) .nil)
    have hm0 : (fuel' + 1) * h0 = fuel' * h0 + h0 := Nat.succ_mul fuel' h0
    have hm1 : (fuel' + 1) * h1 = fuel' * h1 + h1 := Nat.succ_mul fuel' h1
    obtain ⟨⟨ans, sR'⟩, hgsupp, hSimH, hRemH, hDecEq, hInvN'⟩ := phase_step_adv_support (P := P) hf
      hCoin hcW A Q hAnsChal RD_lift.handle ρD RS.handle ρS (fun q => (q.1, proj q.2))
      (hHandleEv sR (Cd.qenc t)) id
      (phaseOKG_coup w RAMMacros.none enc A _ _ _ _ _ _ _ _
        (phaseOKG_of_genOKC gS cd.rc.step hh.reqStep _ _ _
          (bXS fuel' t snap (proj sR) hlt ht_in hInvN hRch) _ _
          (hh.dsStep fuel' t snap (proj sR) hlt ht_in hInvN hRch)
          (hh.fitsStep fuel' t snap (proj sR) hlt ht_in hInvN hRch))
        (implA J A) (answersIn_implA A))
      (hQs fuel' t (proj sR) hlt ht_in hRch) ![h0, h1]
      (liftC_advCls_reSampC_queryBound f (fsTblAdv ℓ Pt P.C P.encT W)
        (fsTblAdv_one_le_cost P.C P.encT W) (fsTblAdv_advCls0_false P.C P.encT W) hIU RS.handle ρS)
      (fun j => by fin_cases j <;> simp <;> omega) hInvS hp
    rw [id_map] at hgsupp
    have hImplSupp : ((Cd.rdec t ans, sR'), p.2.2) ∈
        support ((simulateQ impl ((RS.impl (.inr t)).run sR)).run bs.2) := by
      change _ ∈ support ((simulateQ impl (RS.handle.eval ρS >>=
        fun q => pure (Cd.rdec t q.1, q.2))).run bs.2)
      rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff]
      exact ⟨((ans, sR'), p.2.2), hSimH, by rw [simulateQ_pure, StateT.run_pure, support_pure]; rfl⟩
    obtain ⟨hWF_ans, hInvR', hInvS'⟩ := hInvRStep fuel' hlt t ht_dsl sR bs.2 hInvR hInvS _ hImplSupp
    have hb0' := hRemH 0; have hb1' := hRemH 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hb0' hb1'
    exact ⟨(show g.decR t p.1.1 = Cd.rdec t ans from hDecEq) ▸ hWF_ans,
      hInvS', by omega, by omega, sR', hInvN',
      hh.reachStep fuel' (proj sR) hlt hRch t ht_in _ hgsupp, hInvR'⟩

omit [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
/-- Unified 2-stage dynamic RAM congruence core, parameterized over the challenge regime
(1-counter `Coin2` vs 2-counter+state `Adv2`). -/
private theorem dynRam2CongrOK_core {ιS ιI κ : Type} {sp : OracleSpec ιS}
    [BitCodec sp.Domain] [BitCodec (Σ q : sp.Domain, sp.Range q)]
    {J : Iface (atomicSig ℓ Pt) (unifSpec + sp)}
    [BitCodec (wireSpec J).Domain] [BitCodec (Σ q : (wireSpec J).Domain, (wireSpec J).Range q)]
    {T_src : OracleSpec ιI} {I_src : Iface (atomicSig ℓ Pt) T_src}
    {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    {WF_in : ∀ t : G.Domain, G.Range t → Prop} {Q_in Q_dsl : G.Domain → Prop}
    {g : GameWireCodec G} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {C : Crypto} {encT : Pt → PublicKey} {rInD rInS : Ty (atomicSig ℓ Pt)}
    {B w qF : ℕ} {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred J} {Q : ∀ g' : J.Tag, (J.dom g').denote → Prop}
    {E : ExtCode (FsOps ℓ Pt C encT)} {EC : ExtCodeC (FsOps ℓ Pt C encT) J}
    (RD_lift : TwoStageCostedReduction (FsOps ℓ Pt C encT) J G Cd
      rInD .unit .bool .unit .unit .bool)
    (RS : TwoStageCostedReduction (FsOps ℓ Pt C encT) I_src G Cd
      rInS .unit .bool .unit .unit .bool)
    (rc2 : Computational.Proofs.WordRAM.Compile.CompileRed2.RedCode2)
    (ws : MainSecurity.TwoStageWireSpec G sp sp (unifSpec + sp)
      rInD.denote Unit Unit Unit Bool Bool)
    {xD : rInD.denote}
    (hπ : RD_lift.π = RS.π) (proj : RS.σ.denote → RD_lift.σ.denote)
    {Inv1 Inv2 : ℕ → RAMSnapshot numRegs → RD_lift.σ.denote → Prop}
    {InvP : G.Domain → RAMSnapshot numRegs → RD_lift.π.denote → RD_lift.σ.denote → Prop}
    {Reach1 Reach2 : ℕ → RD_lift.σ.denote → Prop}
    {ReachP : G.Domain → RD_lift.π.denote → RD_lift.σ.denote → Prop}
    (hB : 28 ≤ B) (hwB : 23 * w + 30 ≤ 128 * B)
    (hh : RedHoles2NYBT B w RAMMacros.none enc A Q_in (fun _ => True) E EC RD_lift rc2
      (ws.withBridges (wireBridgeT J) (wireBridgeT J)) Inv1 Inv2 InvP Reach1 Reach2 ReachP qF qF xD)
    (hQpre : ∀ n t s, Q_in t → n < qF → Reach1 (n + 1) s →
      compQFit A Q RD_lift.handlePre (.cons s (.cons (Cd.qenc t) .nil)))
    (hQres : ∀ t pv s y, Q_in t → ReachP t pv s →
      compQFit A Q RD_lift.resume (.cons s (.cons pv (.cons y .nil))))
    (hQpost : ∀ n t s, Q_in t → n < qF → Reach2 (n + 1) s →
      compQFit A Q RD_lift.handlePost (.cons s (.cons (Cd.qenc t) .nil)))
    (xDBits : List Bool) (hws_in1 : ws.cIn₁.encode xD = xDBits)
    (hws_in2 : ws.cIn₂.encode () = []) (hws_encQ : ∀ t, ws.game.encQ t = g.encQ t)
    (hws_decR : ∀ t bs, ws.game.decR t bs = g.decR t bs)
    {BSt : Type} (chal₀ : QueryImpl (unifSpec + sp) (StateT BSt ProbComp))
    (hPhaseEq : ∀ {r : ℕ} (prog : RAMProgram r) fuel snap bs,
      simulateQ (chal₀ ∘ₛ (unifBridge sp).toQueryImpl)
          (evalRAMPhase (spec := sp) w RAMMacros.none prog fuel snap bs) =
        simulateQ (chal₀ ∘ₛ Compile.Interface.wireBridge J)
          (evalRAMPhase (spec := wireSpec J) w RAMMacros.none prog fuel snap bs))
    (InitB : BSt → Prop) (Bud1 : ℕ → BSt → Prop) (Bud2 : BSt → Prop)
    (SInv1 SInv2 : ℕ → RS.σ.denote → BSt → Prop)
    (hStepInit : ∀ {α γ} {Rel : α → γ → Prop} {X} (m : (Ty.unit.prod RD_lift.σ).denote → γ),
      Coup Rel (simulateQ (liftImpl (implA J A)) X)
        (simulateQ (liftImpl (implA J A)) (m <$> wireEval RD_lift.init (.cons xD .nil))) →
      ∀ bs, InitB bs → ∀ p ∈ support ((simulateQ (chal₀ ∘ₛ Compile.Interface.wireBridge J) X).run bs),
        ∃ q₀ : Unit × RS.σ.denote, m (q₀.1, proj q₀.2) ∈ gsupp J A
            (m <$> wireEval RD_lift.init (.cons xD .nil)) ∧
          Bud1 qF p.2 ∧ SInv1 qF q₀.2 p.2 ∧ Rel p.1 (m (q₀.1, proj q₀.2)))
    (hStepPre : ∀ {α γ} {Rel : α → γ → Prop} {X} (fuel' : ℕ), fuel' < qF → ∀ (t : G.Domain),
        Q_dsl t → ∀ (sR : RS.σ.denote) (bs : BSt)
        (m : ((Cd.R.prod RD_lift.σ).sum (.prod .unit (.prod RD_lift.π RD_lift.σ))).denote → γ),
      Coup Rel (simulateQ (liftImpl (implA J A)) X)
        (simulateQ (liftImpl (implA J A))
          (m <$> wireEval RD_lift.handlePre (.cons (proj sR) (.cons (Cd.qenc t) .nil)))) →
      compQFit A Q RD_lift.handlePre (.cons (proj sR) (.cons (Cd.qenc t) .nil)) →
      Bud1 (fuel' + 1) bs → SInv1 (fuel' + 1) sR bs →
      ∀ p ∈ support ((simulateQ (chal₀ ∘ₛ Compile.Interface.wireBridge J) X).run bs),
        ∃ oPreS : (Cd.R.denote × RS.σ.denote) ⊕ (Unit × RS.π.denote × RS.σ.denote),
          m (match oPreS with
            | .inl (r, s') => .inl (r, proj s')
            | .inr (c, pv, s') => .inr (c, hπ ▸ pv, proj s')) ∈ gsupp J A
            (m <$> wireEval RD_lift.handlePre (.cons (proj sR) (.cons (Cd.qenc t) .nil))) ∧
          Rel p.1 (m (match oPreS with
            | .inl (r, s') => .inl (r, proj s')
            | .inr (c, pv, s') => .inr (c, hπ ▸ pv, proj s'))) ∧
          match oPreS with
          | .inl (ans, sR') => WF_in t (Cd.rdec t ans) ∧ Bud1 fuel' p.2 ∧ SInv1 fuel' sR' p.2
          | .inr (_, pv, sR₁) =>
            ∀ {α' γ'} {Rel' : α' → γ' → Prop} {X'} (m' : (Cd.R.prod RD_lift.σ).denote → γ'),
              Coup Rel' (simulateQ (liftImpl (implA J A)) X')
                (simulateQ (liftImpl (implA J A))
                  (m' <$> wireEval RD_lift.resume
                    (.cons (proj sR₁) (.cons (hπ ▸ pv) (.cons () .nil))))) →
              compQFit A Q RD_lift.resume (.cons (proj sR₁) (.cons (hπ ▸ pv) (.cons () .nil))) →
              ∀ r ∈ support ((simulateQ (chal₀ ∘ₛ Compile.Interface.wireBridge J) X').run p.2),
                ∃ qR : Cd.R.denote × RS.σ.denote,
                  WF_in t (Cd.rdec t qR.1) ∧ Bud2 r.2 ∧ SInv2 qF qR.2 r.2 ∧
                  Rel' r.1 (m' (qR.1, proj qR.2)))
    (hStepPost : ∀ {α γ} {Rel : α → γ → Prop} {X} (fuel' : ℕ), fuel' < qF → ∀ (t : G.Domain),
        Q_dsl t → ∀ (sR : RS.σ.denote) (bs : BSt) (m : (Cd.R.prod RD_lift.σ).denote → γ),
      Coup Rel (simulateQ (liftImpl (implA J A)) X)
        (simulateQ (liftImpl (implA J A))
          (m <$> wireEval RD_lift.handlePost (.cons (proj sR) (.cons (Cd.qenc t) .nil)))) →
      compQFit A Q RD_lift.handlePost (.cons (proj sR) (.cons (Cd.qenc t) .nil)) →
      Bud2 bs → SInv2 (fuel' + 1) sR bs →
      ∀ p ∈ support ((simulateQ (chal₀ ∘ₛ Compile.Interface.wireBridge J) X).run bs),
        ∃ qO : Cd.R.denote × RS.σ.denote,
          WF_in t (Cd.rdec t qO.1) ∧ Bud2 p.2 ∧ SInv2 fuel' qO.2 p.2 ∧
          Rel p.1 (m (qO.1, proj qO.2))) :
    let Rram := compileRed2B B w E EC RD_lift rc2
    let chal := chal₀ ∘ₛ (unifBridge sp).toQueryImpl
    let LInv1 : ℕ → RAMSnapshot Rram.r → BSt → Prop := fun fuel snap bs =>
      Bud1 fuel bs ∧ ∃ sR : RS.σ.denote, Inv1 fuel snap (proj sR) ∧ Reach1 fuel (proj sR) ∧
        SInv1 fuel sR bs
    let LInv2 : ℕ → RAMSnapshot Rram.r → BSt → Prop := fun fuel snap bs =>
      Bud2 bs ∧ ∃ sR : RS.σ.denote, Inv2 fuel snap (proj sR) ∧ Reach2 fuel (proj sR) ∧
        SInv2 fuel sR bs
    (∀ bs, InitB bs → ∀ p ∈ support ((simulateQ chal (evalRAMPhase (spec := sp) w RAMMacros.none
        Rram.initP Rram.tInit (RAMSnapshot.empty _) xDBits)).run bs),
      LInv1 qF p.1.2 p.2) ∧
    (∀ fuel', fuel' < qF → ∀ t, Q_in t ∧ Q_dsl t → ∀ snap bs, LInv1 (fuel' + 1) snap bs →
      ∀ p ∈ support ((simulateQ chal (evalRAMPhase (spec := sp) w RAMMacros.none
          Rram.handlePreP (stepFuel w Rram.tPre Rram.tPreK g t) snap (g.encQ t))).run bs),
        TwoStagePreMatch chal w qF fuel' g WF_in LInv1 LInv2 Rram.resumeP Rram.tRes t p) ∧
    (∀ fuel', fuel' < qF → ∀ t, Q_in t ∧ Q_dsl t → ∀ snap bs, LInv2 (fuel' + 1) snap bs →
      ∀ p ∈ support ((simulateQ chal (evalRAMPhase (spec := sp) w RAMMacros.none
          Rram.handlePostP (stepFuel w Rram.tPost Rram.tPostK g t) snap (g.encQ t))).run bs),
        WF_in t (g.decR t p.1.1) ∧ LInv2 fuel' p.1.2 p.2) := by
  intro Rram chal LInv1 LInv2
  obtain ⟨XI, gI, bXI⟩ := hh.gInit hB hwB; obtain ⟨XP, gP, bXP⟩ := hh.gPre hB hwB
  obtain ⟨XR, gR, bXR⟩ := hh.gRes hB hwB; obtain ⟨XO, gO, bXO⟩ := hh.gPost hB hwB
  refine ⟨?_, ?_, ?_⟩
  · intro bs hbs p hp
    dsimp only [chal] at hp; rw [← hws_in1, hPhaseEq] at hp
    obtain ⟨q₀, hgsupp, hB1, hS1, _, hI1⟩ := hStepInit id
      (phaseOK_coup w RAMMacros.none enc A _ _ _ _ _ _ _ _
        (phaseOK_of_genOKC gI rc2.init hh.reqInit _ _ _ bXI _ _ hh.dsInit hh.fitsInit)
        (implA J A) (answersIn_implA A)) bs hbs p hp
    rw [id_map] at hgsupp; exact ⟨hB1, q₀.2, hI1, hh.reach.rInit _ hgsupp, hS1⟩
  · intro fuel' hlt t ⟨ht_in, ht_dsl⟩ snap bs ⟨hB1, sR, hI1, hR1, hS1⟩ p hp
    dsimp only [chal] at hp
    rw [show stepFuel w Rram.tPre Rram.tPreK g t = Rram.tPre from rfl, ← hws_encQ t] at hp
    replace hp := (congrArg (fun m => p ∈ support (m.run bs))
      (hPhaseEq Rram.handlePreP Rram.tPre snap (ws.game.encQ t))).mp hp
    obtain ⟨oPreS, hgsuppP, hPreRel, hPost⟩ := hStepPre fuel' hlt t ht_dsl sR bs id
      (phaseOKG_coup w RAMMacros.none enc A _ _ _ _ _ _ _ _
        (phaseOKG_of_genOKC gP rc2.pre hh.reqPre _ _ _
          (bXP fuel' t snap (proj sR) ht_in hlt hI1 hR1) _ _
          (hh.dsPre fuel' t snap (proj sR) ht_in hlt hI1 hR1)
          (hh.fitsPre fuel' t snap (proj sR) ht_in hlt hI1 hR1))
        (implA J A) (answersIn_implA A))
      (hQpre fuel' t (proj sR) ht_in hlt hR1) hB1 hS1 p hp
    rw [id_map] at hgsuppP
    have hRchPre := hh.reach.rPre fuel' (proj sR) hlt hR1 t ht_in _ hgsuppP
    rcases oPreS with ⟨ans, sR'⟩ | ⟨_, pv, sR₁⟩
    · obtain ⟨resp, hp_eq, hDecEq, hI1'⟩ := hPreRel
      dsimp only [TwoStagePreMatch]; rw [hp_eq]; dsimp only
      rw [← hws_decR t resp, show ws.game.decR t resp = Cd.rdec t ans from hDecEq]
      exact ⟨hPost.1, hPost.2.1, sR', hI1', hRchPre, hPost.2.2⟩
    · obtain ⟨_, hp_eq, _, hIP⟩ := hPreRel
      dsimp only [TwoStagePreMatch]; rw [hp_eq]; dsimp only
      intro r hr
      dsimp only [chal] at hr; rw [← hws_in2, hPhaseEq] at hr
      let mR : (Cd.R.prod RD_lift.σ).denote → G.Range t × RD_lift.σ.denote :=
        fun q => (Cd.rdec t q.1, q.2)
      obtain ⟨⟨ansR, sR₂⟩, hWF_res, hB2, hS2, ⟨hDecEqR, hI2_0⟩, hR2_0⟩ := hPost mR
        (coup_restrict_map (implA J A) A (answersIn_implA A) _ (wireEval RD_lift.resume _) mR
          (fun q => Reach2 qF q.2)
          (fun v hv => hh.reach.rRes t (hπ ▸ pv) (proj sR₁) ht_in hRchPre () trivial v hv)
          (phaseOKG_coup w RAMMacros.none enc A _ _ _ _ _ _ _ _
            (phaseOKG_of_genOKC gR rc2.res hh.reqRes _ _ _
              (bXR t p.1.2 (hπ ▸ pv) (proj sR₁) () ht_in trivial hIP hRchPre) _ _
              (hh.dsRes p.1.2 (hπ ▸ pv) (proj sR₁) t () ht_in trivial hIP hRchPre)
              (hh.fitsRes t p.1.2 (hπ ▸ pv) (proj sR₁) () ht_in trivial hIP hRchPre))
            (implA J A) (answersIn_implA A)))
        (hQres t (hπ ▸ pv) (proj sR₁) () ht_in hRchPre) r hr
      rw [← hws_decR t r.1.1, show ws.game.decR t r.1.1 = Cd.rdec t ansR from hDecEqR]
      exact ⟨hWF_res, hB2, sR₂, hI2_0, hR2_0, hS2⟩
  · intro fuel' hlt t ⟨ht_in, ht_dsl⟩ snap bs ⟨hB2, sR, hI2, hR2, hS2⟩ p hp
    dsimp only [chal] at hp
    rw [show stepFuel w Rram.tPost Rram.tPostK g t = Rram.tPost from rfl, ← hws_encQ t] at hp
    replace hp := (congrArg (fun m => p ∈ support (m.run bs))
      (hPhaseEq Rram.handlePostP Rram.tPost snap (ws.game.encQ t))).mp hp
    let mO : (Cd.R.prod RD_lift.σ).denote → G.Range t × RD_lift.σ.denote :=
      fun q => (Cd.rdec t q.1, q.2)
    obtain ⟨⟨ansO, sR'⟩, hWF_post, hB2', hS2', ⟨hDecEqO, hI2'⟩, hR2'⟩ :=
      hStepPost fuel' hlt t ht_dsl sR bs mO
        (coup_restrict_map (implA J A) A (answersIn_implA A) _ (wireEval RD_lift.handlePost _) mO
          (fun q => Reach2 fuel' q.2)
          (fun v hv => hh.reach.rPost fuel' (proj sR) hlt hR2 t ht_in v hv)
          (phaseOKG_coup w RAMMacros.none enc A _ _ _ _ _ _ _ _
            (phaseOKG_of_genOKC gO rc2.post hh.reqPost _ _ _
              (bXO fuel' t snap (proj sR) ht_in hlt hI2 hR2) _ _
              (hh.dsPost fuel' t snap (proj sR) ht_in hlt hI2 hR2)
              (hh.fitsPost fuel' t snap (proj sR) ht_in hlt hI2 hR2))
            (implA J A) (answersIn_implA A)))
        (hQpost fuel' t (proj sR) ht_in hlt hR2) hB2 hS2 p hp
    rw [← hws_decR t p.1.1, show ws.game.decR t p.1.1 = Cd.rdec t ansO from hDecEqO]
    exact ⟨hWF_post, hB2', sR', hI2', hR2', hS2'⟩

private theorem dynRamCoin2CongrOK_of_phaseHoles {P : SessPrimArgs ℓ Pt} {κ : Type}
    {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    {WF_in : ∀ t : G.Domain, G.Range t → Prop} {Q_in Q_dsl : G.Domain → Prop}
    {g : GameWireCodec G} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {K_in : OracleComp (unifSpec + G) Bool → Prop} {idA idB : IdentityKey}
    {w : ℕ} {hw : 0 < w} {qF cc : ℕ} {cd : FsCoin2CodeR ℓ Pt P.C P.encT w hw}
    {RD : TwoStageCostedReduction (FsOps ℓ Pt P.C P.encT) (coinOnlyBaseIface ℓ Pt) G Cd
      (dynInTy (.prod BV256 BV256)) .unit .bool .unit .unit .bool}
    {RS : TwoStageCostedReduction (FsOps ℓ Pt P.C P.encT) (coinOnlyBaseIface ℓ Pt) G Cd
      (.prod BV256 BV256) .unit .bool .unit .unit .bool}
    (hPM : ∀ rc, PhaseMap2Core (CoinLift2 P hw RD) (CoinLift2 P hw RS) ((idA, idB), rc) rc)
    (hB : 28 ≤ cd.B) (hwB : 23 * w + 30 ≤ 128 * cd.B)
    (hSim : ∀ rc : BitVec 256 × BitVec 256,
      let Jc := fsCoinPadIfaceR ℓ Pt P.C P.encT w hw
      ∃ (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
        (A : AnsPred Jc) (Q : ∀ g' : Jc.Tag, (Jc.dom g').denote → Prop),
        ∃ Inv1 Inv2 InvP Reach1 Reach2 ReachP,
        Coin2Holes P g hw cd enc A Q_in RD Inv1 Inv2 InvP Reach1 Reach2 ReachP qF idA idB rc ∧
        compQFit A Q (CoinLift2 P hw RD).init (.cons ((idA, idB), rc) .nil) ∧
        (∀ n t s, Q_in t → n < qF → Reach1 (n + 1) s →
          compQFit A Q (CoinLift2 P hw RD).handlePre (.cons s (.cons (Cd.qenc t) .nil))) ∧
        (∀ t pv s y, Q_in t → ReachP t pv s →
          compQFit A Q (CoinLift2 P hw RD).resume (.cons s (.cons pv (.cons y .nil)))) ∧
        (∀ n t s, Q_in t → n < qF → Reach2 (n + 1) s →
          compQFit A Q (CoinLift2 P hw RD).handlePost (.cons s (.cons (Cd.qenc t) .nil))) ∧
        (∀ g' x', Q g' x' → A g' x' (Jc.dec g' x' (coinDflt ℓ Pt (Jc.enc g' x')))) ∧
        (∀ g' x', Q g' x' → ∀ u ∈ support (P.simCoin (Jc.enc g' x')), A g' x' (Jc.dec g' x' u)))
    (hKIn : ∀ X, K_in X → AllGameQueries Q_in X)
    (hKDsl : ∀ X, K_in X → AllGameQueries Q_dsl X)
    (hStepR : ∀ rc : BitVec 256 × BitVec 256, Dsl2CoinStepWF WF_in Q_dsl qF rc RS)
    (hPost0 : ∀ wt', (liftC (coinOnlyBaseIfaceR ℓ Pt w hw) (coinEmb (sessPrimSpec ℓ Pt))
      (fsTblCoin ℓ Pt P.C P.encT) (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw))
      (reSampC (fsSampFn ℓ Pt w hw) RS.handlePost)).queries wt' (fun _ => 0) = 0)
    (hcc : RS.totalCost qF ≤ cc) :
    ∃ Q_ram : G.Domain → Prop, (∀ X, K_in X → AllGameQueries Q_ram X) ∧
      ∀ rc : BitVec 256 × BitVec 256, DynRamCoin2CongrOK P WF_in Q_ram g idA idB rc w qF cc
        (cd.compile ℓ Pt P.C P.encT (reSampR2 (fsSampFn ℓ Pt w hw) RD)) := by
  let Jc := fsCoinPadIfaceR ℓ Pt P.C P.encT w hw
  let _ := (fsCoinBijR ℓ Pt P.C P.encT w hw).domCodec
  let _ := (fsCoinBijR ℓ Pt P.C P.encT w hw).pairCodec
  refine ⟨fun t => Q_in t ∧ Q_dsl t,
    fun X hX => allGameQueries_and (hKIn X hX) (hKDsl X hX), fun rc => ?_⟩
  obtain ⟨enc, A, Q, Inv1, Inv2, InvP, Reach1, Reach2, ReachP, hh, hQi, hQpre, hQres, hQpost,
    hdflt, himpl⟩ := hSim rc
  obtain ⟨SInv1, SInv2, hSInit, hSPre, hSPost⟩ := (hStepR rc).step_fit
  let pm := hPM rc; let f := fsSampFn ℓ Pt w hw; have hIU := coinOnlyBaseIface_fwdU ℓ Pt
  let chal₀ := capChal (coinCls ℓ Pt) (coinDflt ℓ Pt) P.simCoin
  have hAnsChal := answersInSInvQ_fsCapChal_coin P hdflt himpl
  let pre1 := RS.handlePre.cost; let res1 := RS.resume.cost; let i1 := RS.init.cost
  have hicc : i1 + (qF * pre1 + res1) ≤ cc := twoStage_init_pre_res_cost_le RS hcc
  have hQB := fun {Γ t} (c : Comp _ _ Γ t) ρ => liftC_coinCls_reSampC_queryBound f Empty.elim
    (fsTblCoin ℓ Pt P.C P.encT) (fsTblCoin_one_le_cost P.C P.encT) hIU c ρ
  have hCore := dynRam2CongrOK_core (WF_in := WF_in) (Q_in := Q_in) (Q_dsl := Q_dsl) (g := g)
    (CoinLift2 P hw RD) RS cd.rc (coinWire2 ℓ Pt g (dId, rc) ())
    pm.hπ pm.proj hB hwB hh hQpre hQres hQpost (BitCodec.encode ((idA, idB), rc)) rfl rfl
    (fun _ => rfl) (fun _ _ => rfl) chal₀
    (fun {r} prog fuel snap bs => evalRAMPhase_transport_bridge (J := Jc)
      (WireIso.ofBij (fsCoinBijR ℓ Pt P.C P.encT w hw))
      (coin_bridgeCompat (c := fsCovCoin ℓ Pt P.C P.encT) (I := coinOnlyBaseIfaceR ℓ Pt w hw) hIU)
      chal₀ (w := w) (r := r) prog fuel snap bs)
    (fun b => b = ![cc]) (fun fuel b => fuel * pre1 + res1 ≤ b 0) (fun _ => True)
    (fun fuel sR _ => SInv1 fuel sR) (fun fuel sR _ => SInv2 fuel sR)
    (fun m hC b hb p hp => by
      subst hb
      obtain ⟨q₀, hgs, hSimI, hRem, hRel⟩ := phase_step_coin_support (P := P) A Q hAnsChal _ _
        RS.init _ (fun q => (q.1, pm.proj q.2)) pm.hInit m hC hQi ![i1] (hQB RS.init _)
        (fun j => by fin_cases j; simp; omega) hp
      have hb0 := hRem 0; simp only [Matrix.cons_val_zero] at hb0
      exact ⟨q₀, hgs, by omega, hSInit q₀ hSimI, hRel⟩)
    (fun fuel' hlt t ht sR b m hC hQp hb0 hS1 p hp => by
      have hpm : (fuel' + 1) * pre1 = fuel' * pre1 + pre1 := Nat.succ_mul fuel' pre1
      obtain ⟨oPreS, hgs, hSimP, hRem, hRel⟩ := phase_step_coin_support (P := P) A Q hAnsChal _ _
        RS.handlePre _ _ (pm.hPre sR (Cd.qenc t)) m hC hQp ![pre1] (hQB RS.handlePre _)
        (fun j => by fin_cases j; change pre1 ≤ b 0; omega) hp
      have hStepOut := hSPre fuel' hlt t ht sR hS1 oPreS hSimP
      have hb0P := hRem 0; simp only [Matrix.cons_val_zero] at hb0P
      rcases oPreS with ⟨ans, sR'⟩ | ⟨c, pv, sR₁⟩
      · exact ⟨.inl (ans, sR'), hgs, hRel, hStepOut.1, by omega, hStepOut.2⟩
      · refine ⟨.inr (c, pv, sR₁), hgs, hRel, fun m' hC' hQr r hr => ?_⟩
        obtain ⟨qR, -, hSimR, _, hRelR⟩ := phase_step_coin_support (P := P) A Q hAnsChal _ _
          RS.resume _ (fun q => (q.1, pm.proj q.2)) (pm.hRes sR₁ pv ()) m' hC' hQr ![res1]
          (hQB RS.resume _) (fun j => by fin_cases j; change res1 ≤ p.2 0; omega) hr
        obtain ⟨hWF_r, hS2⟩ := hStepOut qR hSimR
        exact ⟨qR, hWF_r, trivial, hS2, hRelR⟩)
    (fun fuel' hlt t ht sR b m hC hQo _ hS2 p hp => by
      obtain ⟨qO, -, hSimO, _, hRelO⟩ := phase_step_coin_support (P := P) A Q hAnsChal _ _
        RS.handlePost _ (fun q => (q.1, pm.proj q.2)) (pm.hPost sR (Cd.qenc t)) m hC hQo ![0]
        (liftC_coinCls_zero_queryBound (I := coinOnlyBaseIfaceR ℓ Pt w hw)
          (fsTblCoin ℓ Pt P.C P.encT) hIU (reSampC f RS.handlePost) _ (hPost0 (fun _ => 1)))
        (fun j => by fin_cases j; simp) hp
      obtain ⟨hWF_o, hS2'⟩ := hSPost fuel' hlt t ht sR hS2 qO hSimO
      exact ⟨qO, hWF_o, trivial, hS2', hRelO⟩)
  dsimp only [FsCoin2CodeR.compile]
  exact ⟨fun fuel snap bs => fuel * pre1 + res1 ≤ bs 0 ∧
      ∃ sR, Inv1 fuel snap (pm.proj sR) ∧ Reach1 fuel (pm.proj sR) ∧ SInv1 fuel sR,
    fun fuel snap bs => True ∧
      ∃ sR, Inv2 fuel snap (pm.proj sR) ∧ Reach2 fuel (pm.proj sR) ∧ SInv2 fuel sR,
    hCore.1 ![cc] rfl, hCore.2.1, hCore.2.2⟩

private theorem dynRamAdv2CongrOK_of_phaseHoles {P : SessPrimArgs ℓ Pt} {ιW κ : Type}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    [∀ t, Inhabited (W t)] {WFit : ∀ t : W.Domain, W.Range t → Prop}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {f : SampFn I}
    (hf : ∀ s x, f s x =ᵈ I.smp.samp s x) (hI : WireSurj W (reSampI I f))
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (hCoin : I.fwdU = advCoin W) {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    {WF_in : ∀ t : G.Domain, G.Range t → Prop} {Q_in Q_dsl : G.Domain → Prop}
    {g : GameWireCodec G} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {K_in : OracleComp (unifSpec + G) Bool → Prop} {idA idB : IdentityKey}
    {w qF qOut cc : ℕ} {cd : FsAdv2Code ℓ Pt P.C P.encT W (reSampI I f)}
    {RD : TwoStageCostedReduction (FsOps ℓ Pt P.C P.encT) I G Cd
      (dynInTy .unit) .unit .bool .unit .unit .bool}
    {RS : TwoStageCostedReduction (FsOps ℓ Pt P.C P.encT) I G Cd
      .unit .unit .bool .unit .unit .bool}
    (pm : PhaseMap2Core (AdvLift2 P f RD) (AdvLift2 P f RS) ((idA, idB), ()) ())
    (hB : 28 ≤ cd.B) (hwB : 23 * w + 30 ≤ 128 * cd.B)
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (AdvPadI P W I f)}
    {Q : ∀ g' : (AdvPadI P W I f).Tag, ((AdvPadI P W I f).dom g').denote → Prop}
    {Inv1 Inv2 : ℕ → RAMSnapshot numRegs → (AdvLift2 P f RD).σ.denote → Prop}
    {InvP : G.Domain → RAMSnapshot numRegs → (AdvLift2 P f RD).π.denote →
      (AdvLift2 P f RD).σ.denote → Prop}
    {Reach1 Reach2 : ℕ → (AdvLift2 P f RD).σ.denote → Prop}
    {ReachP : G.Domain → (AdvLift2 P f RD).π.denote → (AdvLift2 P f RD).σ.denote → Prop}
    (hh : @RedHoles2NYBT _ _ _ _ (AdvPadI P W I f) _ G Cd
      (dynInTy .unit) .unit .bool .unit .unit .bool
      (fsPadSurj ℓ Pt P.C P.encT W (reSampI I f) hI).domCodec
      (fsPadSurj ℓ Pt P.C P.encT W (reSampI I f) hI).pairCodec
      cd.B w RAMMacros.none enc A Q_in (fun _ => True) cd.E cd.EC (AdvLift2 P f RD) cd.rc
      ((advWire2 ℓ Pt W g (dId, ()) ()).withBridges
        (wireBridgeT (AdvPadI P W I f)) (wireBridgeT (AdvPadI P W I f)))
      Inv1 Inv2 InvP Reach1 Reach2 ReachP qF qF ((idA, idB), ()))
    (hQi : compQFit A Q (AdvLift2 P f RD).init (.cons ((idA, idB), ()) .nil))
    (hQpre : ∀ n t s, Q_in t → n < qF → Reach1 (n + 1) s →
      compQFit A Q (AdvLift2 P f RD).handlePre (.cons s (.cons (Cd.qenc t) .nil)))
    (hQres : ∀ t pv s y, Q_in t → ReachP t pv s →
      compQFit A Q (AdvLift2 P f RD).resume (.cons s (.cons pv (.cons y .nil))))
    (hQpost : ∀ n t s, Q_in t → n < qF → Reach2 (n + 1) s →
      compQFit A Q (AdvLift2 P f RD).handlePost (.cons s (.cons (Cd.qenc t) .nil)))
    (hdflt : ∀ g' x', Q g' x' →
      A g' x' ((AdvPadI P W I f).dec g' x' (advDflt ℓ Pt W ((AdvPadI P W I f).enc g' x'))))
    (hPrimInl : ∀ o x', Q (.inl (.inl o)) x' →
      ∀ u ∈ support (P.simAdv W ((AdvPadI P W I f).enc (.inl (.inl o)) x')),
        A (.inl (.inl o)) x' ((AdvPadI P W I f).dec (.inl (.inl o)) x' u))
    (hPrimRest : ∀ r x', Q (.inr r) x' →
      ∀ u ∈ support (P.simAdv W ((AdvPadI P W I f).enc (.inr r) x')),
        A (.inr r) x' ((AdvPadI P W I f).dec (.inr r) x' u))
    (hChal : ∀ g₀ x', Q (.inl (.inr (.inr g₀))) x' → ∀ y : W.Range (hI.toQ g₀ x'),
      WFit (hI.toQ g₀ x') y → A (.inl (.inr (.inr g₀))) x' (hI.ansBack g₀ x' y))
    (hKIn : ∀ X, K_in X → AllGameQueries Q_in X)
    (hKDsl : ∀ X, K_in X → AllGameQueries Q_dsl X)
    (hStepR : Dsl2StepWF WFit WF_in Q_dsl qF () RS)
    (hPost0 : ∀ wt', (liftC (reSampI I f) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (fsTblAdv ℓ Pt P.C P.encT W) (noStbl (reSampI I f)) (reSampC f RS.handlePost)).queries
        wt' (fun _ => 0) = 0)
    (hqOut : RS.totalQueries (fun _ => 1) (fun _ => 0) qF ≤ qOut)
    (hcc : RS.totalCost qF ≤ cc) :
    ∃ Q_ram : G.Domain → Prop, (∀ X, K_in X → AllGameQueries Q_ram X) ∧
      DynRamAdv2CongrOK P W WFit WF_in Q_ram g idA idB w qF qOut cc
        (cd.compile ℓ Pt P.C P.encT w (reSampR2 f RD)) := by
  let J := AdvPadI P W I f
  let _ := (padWireSurj ℓ Pt W (fsCovAdv ℓ Pt P.C P.encT W) (reSampI I f) hI).domCodec
  let _ := (padWireSurj ℓ Pt W (fsCovAdv ℓ Pt P.C P.encT W) (reSampI I f) hI).pairCodec
  refine ⟨fun t => Q_in t ∧ Q_dsl t,
    fun X hX => allGameQueries_and (hKIn X hX) (hKDsl X hX), fun {σ} impl Inv hcW hFit => ?_⟩
  obtain ⟨SInv1, SInv2, hSInit, _, _, hSPre, hSPost⟩ := hStepR.step_fit hFit
  let chal₀ := capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W)
  have hAnsChal := answersInSInvQ_fsCapChalS P hI hIU hdflt hPrimInl hPrimRest hChal hFit
  let pre0 := RS.handlePre.queries (fun _ => 1) (fun _ => 0); let pre1 := RS.handlePre.cost
  let res0 := RS.resume.queries (fun _ => 1) (fun _ => 0); let res1 := RS.resume.cost
  let i0 := RS.init.queries (fun _ => 1) (fun _ => 0); let i1 := RS.init.cost
  have hiqOut : i0 + (qF * pre0 + res0) ≤ qOut := by
    have hm1 := Nat.mul_le_mul_left qF (le_max_left pre0 (RS.handlePost.queries (fun _ => 1) (fun _ => 0)))
    have hm2 : res0 ≤ max (RS.chDone.queries (fun _ => 1) (fun _ => 0)) res0 := le_max_right _ _
    dsimp only [TwoStageCostedReduction.totalQueries, i0, pre0, res0] at hqOut hm1 hm2 ⊢; omega
  have hicc : i1 + (qF * pre1 + res1) ≤ cc := twoStage_init_pre_res_cost_le RS hcc
  have hQB := fun {Γ t} (c : Comp _ _ Γ t) ρ => liftC_advCls_reSampC_queryBound f
    (fsTblAdv ℓ Pt P.C P.encT W) (fsTblAdv_one_le_cost P.C P.encT W)
    (fsTblAdv_advCls0_false P.C P.encT W) hIU c ρ
  have hCore := dynRam2CongrOK_core (WF_in := WF_in) (Q_in := Q_in) (Q_dsl := Q_dsl) (g := g)
    (AdvLift2 P f RD) RS cd.rc (advWire2 ℓ Pt W g (dId, ()) ())
    pm.hπ pm.proj hB hwB hh hQpre hQres hQpost (BitCodec.encode ((idA, idB), ())) rfl rfl
    (fun _ => rfl) (fun _ _ => rfl) chal₀
    (fun {r} prog fuel snap bs => evalRAMPhase_transport_bridge (J := J)
      (WireIso.ofSurj (padWireSurj ℓ Pt W (fsCovAdv ℓ Pt P.C P.encT W) (reSampI I f) hI))
      (pad_bridgeCompat (c := fsCovAdv ℓ Pt P.C P.encT W) hI
        (show ∀ u, (reSampI I f).fwdU u = _ from hIU)) chal₀ (w := w) (r := r) prog fuel snap bs)
    (fun bs : (Fin 2 → ℕ) × σ => bs.1 = ![qOut, cc] ∧ Inv bs.2)
    (fun fuel (bs : (Fin 2 → ℕ) × σ) =>
      Inv bs.2 ∧ fuel * pre0 + res0 ≤ bs.1 0 ∧ fuel * pre1 + res1 ≤ bs.1 1)
    (fun (bs : (Fin 2 → ℕ) × σ) => Inv bs.2)
    (fun fuel sR _ => SInv1 fuel sR) (fun fuel sR _ => SInv2 fuel sR)
    (fun m hC bs ⟨hbEq, hs₀⟩ p hp => by
      obtain ⟨q₀, hgs, hSimI, hRem, hRel⟩ := phase_step_adv_support (P := P) hf hCoin hcW A Q
        hAnsChal _ _ RS.init _ (fun q => (q.1, pm.proj q.2)) pm.hInit m hC hQi ![i0, i1]
        (hQB RS.init _) (fun j => by rw [hbEq]; fin_cases j <;> simp <;> omega) hs₀ hp
      obtain ⟨hS1, hInv1⟩ := hSInit bs.2 hs₀ (q₀, p.2.2) hSimI
      have hb0 := hRem 0; have hb1 := hRem 1
      rw [hbEq] at hb0 hb1; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hb0 hb1
      exact ⟨q₀, hgs, ⟨hInv1, by omega, by omega⟩, hS1, hRel⟩)
    (fun fuel' hlt t ht sR bs m hC hQp ⟨hInvS, hb0, hb1⟩ hS1 p hp => by
      have h0m : (fuel' + 1) * pre0 = fuel' * pre0 + pre0 := Nat.succ_mul fuel' pre0
      have h1m : (fuel' + 1) * pre1 = fuel' * pre1 + pre1 := Nat.succ_mul fuel' pre1
      obtain ⟨oPreS, hgs, hSimP, hRem, hRel⟩ := phase_step_adv_support (P := P) hf hCoin hcW A Q
        hAnsChal _ _ RS.handlePre _ _ (pm.hPre sR (Cd.qenc t)) m hC hQp ![pre0, pre1]
        (hQB RS.handlePre _) (fun j => by fin_cases j <;> simp <;> omega) hInvS hp
      obtain ⟨hInvP2, hStepOut⟩ := hSPre fuel' hlt t ht sR bs.2 hS1 hInvS (oPreS, p.2.2) hSimP
      have hb0P := hRem 0; have hb1P := hRem 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hb0P hb1P
      rcases oPreS with ⟨ans, sR'⟩ | ⟨c, pv, sR₁⟩
      · exact ⟨.inl (ans, sR'), hgs, hRel, hStepOut.1, ⟨hInvP2, by omega, by omega⟩, hStepOut.2⟩
      · refine ⟨.inr (c, pv, sR₁), hgs, hRel, fun m' hC' hQr r hr => ?_⟩
        obtain ⟨qR, -, hSimR, _, hRelR⟩ := phase_step_adv_support (P := P) hf hCoin hcW A Q
          hAnsChal _ _ RS.resume _ (fun q => (q.1, pm.proj q.2)) (pm.hRes sR₁ pv ()) m' hC' hQr
          ![res0, res1] (hQB RS.resume _) (fun j => by fin_cases j <;> simp <;> omega) hInvP2 hr
        obtain ⟨hWF_r, hS2, hInvR2⟩ := hStepOut (qR, r.2.2) hSimR
        exact ⟨qR, hWF_r, hInvR2, hS2, hRelR⟩)
    (fun fuel' hlt t ht sR bs m hC hQo hInvS hS2 p hp => by
      obtain ⟨qO, -, hSimO, _, hRelO⟩ := phase_step_adv_support (P := P) hf hCoin hcW A Q
        hAnsChal _ _ RS.handlePost _ (fun q => (q.1, pm.proj q.2)) (pm.hPost sR (Cd.qenc t)) m
        hC hQo ![0, 0] (liftC_advCls_zero_queryBound (I := reSampI I f) (fsTblAdv ℓ Pt P.C P.encT W)
          hIU (reSampC f RS.handlePost) _ (hPost0 (fun _ => 1)))
        (fun j => by fin_cases j; simp; simp) hInvS hp
      obtain ⟨hWF_o, hS2', hInvO2⟩ := hSPost fuel' hlt t ht sR bs.2 hS2 hInvS (qO, p.2.2) hSimO
      exact ⟨qO, hWF_o, hInvO2, hS2', hRelO⟩)
  dsimp only [FsAdv2Code.compile]
  refine ⟨fun fuel snap bs =>
      (Inv bs.2 ∧ fuel * pre0 + res0 ≤ bs.1 0 ∧ fuel * pre1 + res1 ≤ bs.1 1) ∧
        ∃ sR, Inv1 fuel snap (pm.proj sR) ∧ Reach1 fuel (pm.proj sR) ∧ SInv1 fuel sR,
    fun fuel snap bs => Inv bs.2 ∧
      ∃ sR, Inv2 fuel snap (pm.proj sR) ∧ Reach2 fuel (pm.proj sR) ∧ SInv2 fuel sR,
    fun _ _ _ s u q ⟨⟨hInvS, hb0, hb1⟩, sR, hI1, hR1, hS1⟩ hq =>
      ⟨⟨implWFit_advCoin_inv hFit u hInvS hq, hb0, hb1⟩, sR, hI1, hR1, hS1⟩,
    fun _ _ _ s u q ⟨hInvS, sR, hI2, hR2, hS2⟩ hq =>
      ⟨implWFit_advCoin_inv hFit u hInvS hq, sR, hI2, hR2, hS2⟩,
    fun s₀ hs₀ => hCore.1 (![qOut, cc], s₀) ⟨rfl, hs₀⟩, hCore.2.1, hCore.2.2⟩

omit [SampleableType Pt] in
attribute [local irreducible] gsupp wireEval Comp.eval in
private theorem dynFs2_simRC_gen {w n : ℕ} (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I_src : Iface (atomicSig ℓ Pt) T) (f : SampFn I_src) (Emb : TEmbed T T')
    (tbl : OpQTbl (FsOps ℓ Pt C encT) T')
    (hTblPure : ∀ p, (tbl ((pureOpEmbFs ℓ Pt C encT).toOp p)).isSome = false)
    (Rt : RestQ (atomicSig ℓ Pt) T')
    (sc : SampCode (LiftPadI I_src f Emb tbl Rt)) (qc : QueryCode (LiftPadI I_src f Emb tbl Rt))
    [BitCodec (Σ g : (LiftPadI I_src f Emb tbl Rt).Tag,
      ((LiftPadI I_src f Emb tbl Rt).dom g).denote)]
    [BitCodec (Σ qy : (Σ g : (LiftPadI I_src f Emb tbl Rt).Tag,
      ((LiftPadI I_src f Emb tbl Rt).dom g).denote),
      (wireSpec (LiftPadI I_src f Emb tbl Rt)).Range qy)]
    (A : AnsPred (LiftPadI I_src f Emb tbl Rt)) (hFin : GsuppFiniteAll _ A)
    (rIn : Ty (atomicSig ℓ Pt)) [BitCodec (dynInTy rIn).denote]
    (hrIn : (dynInTy rIn).NoTbl) (haIn : adm ℓ Pt (dynInTy rIn) = true)
    (hfIn : tyFlat (dynInTy rIn) = true) (hDesIn : flatDesConst (dynInTy rIn) ≤ 2048)
    (xIn : rIn.denote) (hxInFit : ValFitsW w (aEnc ℓ Pt) rIn xIn)
    (hxInLen : (BitCodec.encode (((idA, idB), xIn) : (dynInTy rIn).denote)).length ≤ 1024)
    (hxInEnc : BitCodec.encode (((idA, idB), xIn) : (dynInTy rIn).denote) =
      layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (dynInTy rIn) (adm_noTbl (dynInTy rIn) haIn))
        ((idA, idB), xIn))
    (rInit_ext : Comp (dynExtOps (FsOps ℓ Pt C encT)) I_src [rIn] (.prod .unit (HybStT ℓ Pt)))
    (rPre_ext : Comp (dynExtOps (FsOps ℓ Pt C encT)) I_src [HybStT ℓ Pt, (RatchCd ℓ Pt).Q]
      (.sum (.prod (RatchCd ℓ Pt).R (HybStT ℓ Pt)) (.prod .unit (.prod .unit (HybStT ℓ Pt)))))
    (rCD_ext : Comp (dynExtOps (FsOps ℓ Pt C encT)) I_src [HybStT ℓ Pt, .bool] .unit)
    (rRes_ext : Comp (dynExtOps (FsOps ℓ Pt C encT)) I_src [HybStT ℓ Pt, .unit, .unit]
      (.prod (RatchCd ℓ Pt).R (HybStT ℓ Pt)))
    (rPost_ext : Comp (dynExtOps (FsOps ℓ Pt C encT)) I_src
      [HybStT ℓ Pt, (RatchCd ℓ Pt).Q] (.prod (RatchCd ℓ Pt).R (HybStT ℓ Pt)))
    (rFin_ext : Comp (dynExtOps (FsOps ℓ Pt C encT)) I_src [HybStT ℓ Pt, .bool, .unit] .bool)
    (hNo : Fs2NoLIds (mkHybExt2 rInit_ext rPre_ext rCD_ext rRes_ext rPost_ext rFin_ext))
    (ws : MainSecurity.TwoStageWireSpec (FsPubG Pt ℓ)
      (wireSpec (LiftPadI I_src f Emb tbl Rt)) (wireSpec (LiftPadI I_src f Emb tbl Rt))
      T' (dynInTy rIn).denote Unit Unit Unit Bool Bool)
    (hws : ws.cIn₁.encode ((idA, idB), xIn) = BitCodec.encode (((idA, idB), xIn) : (dynInTy rIn).denote) ∧
      (∀ bs, bs = [] → ws.cAIn.decodeOut bs = ()) ∧ (∀ b, ws.cAOut.encode b = [b]) ∧
      (∀ bs, bs = [] → ws.cCh.decodeOut bs = ()) ∧ (∀ y : Unit, ws.cIn₂.encode y = []) ∧
      (∀ b, ws.cOut.decodeOut [b] = b) ∧ (∀ t, ws.game.encQ t = BitCodec.encode t) ∧
      (∀ t bs, ws.game.decR t bs = (gameOf (FsPubG Pt ℓ)).decR t bs))
    (hGen : RedGenOKSum 35 w RAMMacros.none (aEnc ℓ Pt) A (FsE ℓ w Pt C encT)
      (asmExtCodeC sc qc concreteCompMapCfmCode)
      (LiftPadR2 I_src f Emb tbl Rt (elimDynRed2 (pureOpLiftFs ℓ Pt C encT)
        (mkHybExt2 rInit_ext rPre_ext rCD_ext rRes_ext rPost_ext rFin_ext))))
    (hOps0 : ∀ iA iB, Red2Ops (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (LiftPadR2 I_src f Emb tbl Rt (instDynRed2 (pureOpLiftFs ℓ Pt C encT) iA iB
        (mkHybExt2 rInit_ext rPre_ext rCD_ext rRes_ext rPost_ext rFin_ext))))
    (hReq0 : Fs2Req0 (FsE ℓ w Pt C encT) (asmExtCodeC sc qc concreteCompMapCfmCode)
      (LiftPadR2 I_src f Emb tbl Rt (instDynRed2 (pureOpLiftFs ℓ Pt C encT) idA idB
        (mkHybExt2 rInit_ext rPre_ext rCD_ext rRes_ext rPost_ext rFin_ext))))
    (hCost0 : Fs2Cost0 q (LiftPadR2 I_src f Emb tbl Rt (instDynRed2 (pureOpLiftFs ℓ Pt C encT) idA idB
      (mkHybExt2 rInit_ext rPre_ext rCD_ext rRes_ext rPost_ext rFin_ext))))
    {QInit : Env [rIn] → (Unit × (HybStT ℓ Pt).denote) → Prop} {BPre : ℕ}
    (hPh0 :
      let RL0 := LiftPadR2 I_src f Emb tbl Rt (instDynRed2 (pureOpLiftFs ℓ Pt C encT) idA idB
        (mkHybExt2 rInit_ext rPre_ext rCD_ext rRes_ext rPost_ext rFin_ext))
      let sd := fsSiteD (w := w) (asmExtCodeC sc qc concreteCompMapCfmCode)
      SessOK w (aEnc ℓ Pt) A sd (fun ρ => ρ = .cons xIn .nil) RL0.init QInit (fsOtherXMax ℓ n q) ∧
      (∀ k t (s : (HybStT ℓ Pt).denote), PubQIn Pt ℓ w n t → k < fsQ q →
        HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s →
        SessOK w (aEnc ℓ Pt) A sd
          (fun ρ => ρ = .cons s (.cons ((RatchCd ℓ Pt).qenc t) .nil)) RL0.handlePre
          (fun _ y => HybPrePost maxForwardJumps (fsQ q) k t y) BPre) ∧
      (∀ (s : (HybStT ℓ Pt).denote) b, SessOK w (aEnc ℓ Pt) A sd
        (fun ρ => ρ = .cons s (.cons b .nil)) RL0.chDone (fun _ _ => True) (fsOtherXMax ℓ n q)) ∧
      (∀ t (pv : Unit) (s : (HybStT ℓ Pt).denote) y, PubQIn Pt ℓ w n t →
        HybReachP ℓ w maxForwardJumps (fsQ q) Pt t pv s →
        SessOK w (aEnc ℓ Pt) A sd (fun ρ => ρ = .cons s (.cons pv (.cons y .nil))) RL0.resume
          (fun _ v => RatchetTagMatch t v.1 ∧ RatchetSizeOK ℓ (fsQ q) v.1) (fsOtherXMax ℓ n q)) ∧
      (∀ k t (s : (HybStT ℓ Pt).denote), PubQIn Pt ℓ w n t → k < fsQ q →
        HybReach2 ℓ w Pt (k + 1) s →
        SessOK w (aEnc ℓ Pt) A sd
          (fun ρ => ρ = .cons s (.cons ((RatchCd ℓ Pt).qenc t) .nil))
          RL0.handlePost (fun _ v => v.1 = .inl none) (fsOtherXMax ℓ n q)) ∧
      (∀ (s : (HybStT ℓ Pt).denote) b y, SessOK w (aEnc ℓ Pt) A sd
        (fun ρ => ρ = .cons s (.cons b (.cons y .nil))) RL0.finish
        (fun _ _ => True) (fsOtherXMax ℓ n q)))
    (hxPre : ∀ iA iB,
      let RL0 := LiftPadR2 I_src f Emb tbl Rt (instDynRed2 (pureOpLiftFs ℓ Pt C encT) iA iB
        (mkHybExt2 rInit_ext rPre_ext rCD_ext rRes_ext rPost_ext rFin_ext))
      ∃ XP, CompXBSum A (FsE ℓ w Pt C encT) (asmExtCodeC sc qc concreteCompMapCfmCode)
          RL0.handlePre XP ∧
        (iA = idA → iB = idB → ∀ k t (s : (HybStT ℓ Pt).denote), PubQIn Pt ℓ w n t → k < fsQ q →
          HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s →
          XP (.cons s (.cons ((RatchCd ℓ Pt).qenc t) .nil)) ≤ fsOtherXMax ℓ n q))
    (hReach0 : ReachOK2QYT
      (LiftPadR2 I_src f Emb tbl Rt (instDynRed2 (pureOpLiftFs ℓ Pt C encT) idA idB
        (mkHybExt2 rInit_ext rPre_ext rCD_ext rRes_ext rPost_ext rFin_ext)))
      A (PubQIn Pt ℓ w n) (fun _ : Unit => True) (HybReach1 ℓ w maxForwardJumps (fsQ q) Pt)
      (HybReach2 ℓ w Pt) (HybReachP ℓ w maxForwardJumps (fsQ q) Pt) (fsQ q) (fsQ q) xIn) :
    let hw0 := hwOf hWin; let E := FsE ℓ w Pt C encT
    let EC := asmExtCodeC sc qc concreteCompMapCfmCode
    let RL_dyn := LiftPadR2 I_src f Emb tbl Rt (elimDynRed2 (pureOpLiftFs ℓ Pt C encT)
      (mkHybExt2 rInit_ext rPre_ext rCD_ext rRes_ext rPost_ext rFin_ext))
    ∃ Inv1 Inv2 InvP Reach1D Reach2D ReachPD,
      RedHoles2NYBT 35 w RAMMacros.none (aEnc ℓ Pt) A (PubQIn Pt ℓ w n) (fun _ => True)
        E EC RL_dyn (fsRatchet2StageRC (dynInTy rIn) hrIn w hw0 n q E EC RL_dyn) ws
        Inv1 Inv2 InvP Reach1D Reach2D ReachPD (fsQ q) (fsQ q) ((idA, idB), xIn) := by
  intro hw0 E EC RL_dyn
  have hw64 : 64 ≤ w := hWin.1; let J := LiftPadI I_src f Emb tbl Rt
  let Q : ∀ g' : J.Tag, (J.dom g').denote → Prop := fun g' _ => g'.isLeft = true
  let emb := pureOpEmbFs ℓ Pt C encT; let sDflt := tyDflt encT (HybStT ℓ Pt) rfl
  let RL0_at := fun iA iB => LiftPadR2 I_src f Emb tbl Rt
    (instDynRed2 (pureOpLiftFs ℓ Pt C encT) iA iB
      (mkHybExt2 rInit_ext rPre_ext rCD_ext rRes_ext rPost_ext rFin_ext))
  obtain ⟨hInitOK, hPreOK, hCDOK, hResOK, hPostOK, hFinOK⟩ := hPh0
  have hTrI := elimDynInit_transfer emb hWin I_src f Emb tbl hTblPure Rt A Q hFin E EC idA idB rInit_ext xIn
  have hTrPre := fun s qv => elimDynHandlePre_transfer emb hWin I_src f Emb tbl hTblPure Rt A Q hFin E EC idA idB rPre_ext s qv
  have hTrCD := fun s b => elimDynFinish1_transfer emb hWin I_src f Emb tbl hTblPure Rt A Q hFin E EC idA idB rCD_ext s b
  have hTrRes := fun s pv y => elimDynResume_transfer emb hWin I_src f Emb tbl hTblPure Rt A Q hFin E EC idA idB rRes_ext s pv y
  have hTrPost := fun s qv => elimDynHandle_transfer emb hWin I_src f Emb tbl hTblPure Rt A Q hFin E EC idA idB rPost_ext s qv
  have hTrFin := fun s b y => elimDynFinish2_transfer emb hWin I_src f Emb tbl hTblPure Rt A Q hFin E EC idA idB rFin_ext s b y
  have hReqPh := compReq_elimDynPhases_fs_le_gen hw64 C encT true I_src f Emb tbl hTblPure Rt sc qc idA idB
  have hle : ∀ {a b : ℕ}, a ≤ b + 32 → b ≤ 2 ^ 14 → a ≤ 2 ^ 14 + 64 := fun h1 h2 => by omega
  have hReqD := And.intro (hle (hReqPh.1 rInit_ext hNo.1) hReq0.1)
    (And.intro (hle (hReqPh.2.2.2.1 rPre_ext hNo.2.1) hReq0.2.1)
    (And.intro (hle (hReqPh.2.2.1 rCD_ext hNo.2.2.1) hReq0.2.2.1)
    (And.intro (hle (hReqPh.2.2.2.2.1 rRes_ext hNo.2.2.2.1) hReq0.2.2.2.1)
    (And.intro (hle (hReqPh.2.1 rPost_ext hNo.2.2.2.2.1) hReq0.2.2.2.2.1)
      (hle (hReqPh.2.2.2.2.2 rFin_ext hNo.2.2.2.2.2) hReq0.2.2.2.2.2)))))
  have qDflt := tyDflt encT (RatchCd ℓ Pt).Q rfl
  have cNo : ∀ {Γ t} {c : Comp (dynExtOps (FsOps ℓ Pt C encT)) I_src Γ t} {a b k : ℕ},
      noLIdsC c = true → a ≤ b + 12 * maxLIdsC c + 32 → b ≤ k → a ≤ k + 100 := fun hn h1 h2 => by
    rw [maxLIdsC_eq_zero_of_noLIds _ hn] at h1; omega
  have hCostD : RL_dyn.init.cost ≤ 5 * (500 + fsQ q) + 100 ∧
      RL_dyn.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) + 100 ∧ RL_dyn.chDone.cost ≤ 150 ∧
      RL_dyn.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) + 100 ∧ RL_dyn.handlePost.cost ≤ 200 ∧
      RL_dyn.finish.cost ≤ 600 :=
    ⟨cNo hNo.1 hTrI.cost hCost0.1, cNo hNo.2.1 (hTrPre sDflt qDflt).cost hCost0.2.1,
     cNo hNo.2.2.1 (hTrCD sDflt false).cost hCost0.2.2.1,
     cNo hNo.2.2.2.1 (hTrRes sDflt () ()).cost hCost0.2.2.2.1,
     cNo hNo.2.2.2.2.1 (hTrPost sDflt qDflt).cost hCost0.2.2.2.2.1,
     cNo hNo.2.2.2.2.2 (hTrFin sDflt false ()).cost hCost0.2.2.2.2.2⟩
  let Reach1D : ℕ → RL_dyn.σ.denote → Prop :=
    fun k sd => HybReach1 ℓ w maxForwardJumps (fsQ q) Pt k sd.1 ∧ sd.2 = (idA, idB)
  let Reach2D : ℕ → RL_dyn.σ.denote → Prop := fun k sd => HybReach2 ℓ w Pt k sd.1 ∧ sd.2 = (idA, idB)
  let ReachPD : (FsPubG Pt ℓ).Domain → RL_dyn.π.denote → RL_dyn.σ.denote → Prop :=
    fun t pv sd => HybReachP ℓ w maxForwardJumps (fsQ q) Pt t pv sd.1 ∧ sd.2 = (idA, idB)
  have hReachD : ReachOK2QYT RL_dyn A (PubQIn Pt ℓ w n) (fun _ : Unit => True)
      Reach1D Reach2D ReachPD (fsQ q) (fsQ q) ((idA, idB), xIn) :=
    { rInit := fun v hv => by
        rcases hTrI.gsupp ▸ hv with ⟨⟨_, _⟩, hm0, rfl⟩; exact ⟨hReach0.rInit _ hm0, rfl⟩
      rPre := fun k sd hk hsd t ht v hv => by
        rcases sd with ⟨s, ids⟩; rcases hsd with ⟨hs, rfl⟩
        rcases (hTrPre s _).gsupp ▸ hv with ⟨o0, hm0, rfl⟩
        have hp0 := hReach0.rPre k s hk hs t ht o0 hm0
        rcases o0 with ⟨_, _⟩ | ⟨_, _, _⟩ <;> exact ⟨hp0, rfl⟩
      rCD := fun k sd hk hsd => ⟨hReach0.rCD k sd.1 hk hsd.1, hsd.2⟩
      rRes := fun t pv sd ht hsd y hy v hv => by
        rcases sd with ⟨s, ids⟩; rcases hsd with ⟨hs, rfl⟩
        rcases (hTrRes s pv y).gsupp ▸ hv with ⟨⟨_, _⟩, hm0, rfl⟩
        exact ⟨hReach0.rRes t pv s ht hs y hy _ hm0, rfl⟩
      rPost := fun k sd hk hsd t ht v hv => by
        rcases sd with ⟨s, ids⟩; rcases hsd with ⟨hs, rfl⟩
        rcases (hTrPost s _).gsupp ▸ hv with ⟨⟨_, _⟩, hm0, rfl⟩
        exact ⟨hReach0.rPost k s hk hs t ht _ hm0, rfl⟩ }
  have hxbI := fun iA iB => compXB_le_dynX_of_fsOpB hw64 A hFin EC (RL0_at iA iB).init (hOps0 iA iB).1
  have hxbCD := fun iA iB => compXB_le_dynX_of_fsOpB hw64 A hFin EC (RL0_at iA iB).chDone (hOps0
    iA iB).2.2.1
  have hxbRes := fun iA iB => compXB_le_dynX_of_fsOpB hw64 A hFin EC (RL0_at iA iB).resume (hOps0
    iA iB).2.2.2.1
  have hxbPost := fun iA iB => compXB_le_dynX_of_fsOpB hw64 A hFin EC (RL0_at iA
    iB).handlePost (hOps0 iA iB).2.2.2.2.1
  have hxbFin := fun iA iB => compXB_le_dynX_of_fsOpB hw64 A hFin EC (RL0_at iA iB).finish (hOps0
    iA iB).2.2.2.2.2
  have hQFit := fun {t} (ht : PubQIn Pt ℓ w n t) => valFitsW_qenc_of_pubQIn hWin hℓ hW ht
  obtain ⟨Inv1, Inv2, InvP, hh⟩ := redHoles2NYBT_fsRatchet_dyn (J := J) hPtF (dynInTy rIn) hrIn
    haIn hfIn hDesIn w hWin n qep q hℓ hW EC RL_dyn ws ((idA, idB), xIn)
    hws.1 hws.2.1 hws.2.2.1 hws.2.2.2.1 hws.2.2.2.2.1 hws.2.2.2.2.2.1 hws.2.2.2.2.2.2.1
    hws.2.2.2.2.2.2.2 ⟨valFitsW_idsT (by omega) idA idB, hxInFit⟩ hxInLen hxInEnc
    Reach1D Reach2D ReachPD hGen hReqD hCostD
    ⟨_, hTrI.xbSum hNo.1 _ (fun iA iB => CompXBSum.of_compXB (hxbI iA iB).choose_spec.1),
      ((hxbI idA idB).choose_spec.2 _).trans (hInitOK.dyn (.cons xIn .nil) rfl ⟨hxInFit, trivial⟩)⟩
    ⟨_, (hTrPre sDflt qDflt).xbSum hNo.2.1 _ (fun iA iB => (hxPre iA iB).choose_spec.1),
      by rintro k t ⟨s, _⟩ ht hk ⟨hs, rfl⟩; exact (hxPre idA idB).choose_spec.2 rfl rfl k t s ht hk hs⟩
    ⟨_, (hTrCD sDflt false).xbSum hNo.2.2.1 _ (fun iA iB => CompXBSum.of_compXB (hxbCD iA
      iB).choose_spec.1),
      by rintro k ⟨s, _⟩ b _ ⟨hs, rfl⟩
         exact ((hxbCD idA idB).choose_spec.2 _).trans ((hCDOK s b).dyn _ rfl ⟨hs.1, trivial, trivial⟩)⟩
    ⟨_, (hTrRes sDflt () ()).xbSum hNo.2.2.2.1 _ (fun iA iB => CompXBSum.of_compXB (hxbRes iA
      iB).choose_spec.1),
      by rintro t pv ⟨s, _⟩ y ht ⟨hs, rfl⟩
         exact ((hxbRes idA idB).choose_spec.2 _).trans ((hResOK t pv s y ht hs).dyn _ rfl ⟨hs.2.1,
           trivial, trivial, trivial⟩)⟩
    ⟨_, (hTrPost sDflt qDflt).xbSum hNo.2.2.2.2.1 _ (fun iA iB => CompXBSum.of_compXB (hxbPost iA
      iB).choose_spec.1),
      by rintro k t ⟨s, _⟩ ht hk ⟨hs, rfl⟩
         exact ((hxbPost idA idB).choose_spec.2 _).trans ((hPostOK k t s ht hk hs).dyn _ rfl ⟨hs,
           hQFit ht, trivial⟩)⟩
    ⟨_, (hTrFin sDflt false ()).xbSum hNo.2.2.2.2.2 _ (fun iA iB => CompXBSum.of_compXB (hxbFin iA
      iB).choose_spec.1),
      by rintro k ⟨s, _⟩ b y _ ⟨hs, rfl⟩
         exact ((hxbFin idA idB).choose_spec.2 _).trans ((hFinOK s b y).dyn _ rfl ⟨hs, trivial,
           trivial, trivial⟩)⟩
    ⟨hTrI.fits ⟨hxInFit, trivial⟩ (hInitOK.fits (.cons xIn .nil) rfl ⟨hxInFit, trivial⟩),
      by rintro k t ⟨s, _⟩ ht hk ⟨hs, rfl⟩
         exact (hTrPre s _).fits ⟨hs.1, hQFit ht, trivial⟩ ((hPreOK k t s ht hk hs).fits _ rfl
           ⟨hs.1, hQFit ht, trivial⟩),
      by rintro k ⟨s, _⟩ b _ ⟨hs, rfl⟩
         exact (hTrCD s b).fits ⟨hs.1, trivial, trivial⟩ ((hCDOK s b).fits _ rfl ⟨hs.1, trivial, trivial⟩),
      by rintro t pv ⟨s, _⟩ y ht ⟨hs, rfl⟩
         exact (hTrRes s pv y).fits ⟨hs.2.1, trivial, trivial, trivial⟩
           ((hResOK t pv s y ht hs).fits _ rfl ⟨hs.2.1, trivial, trivial, trivial⟩),
      by rintro k t ⟨s, _⟩ ht hk ⟨hs, rfl⟩
         exact (hTrPost s _).fits ⟨hs, hQFit ht, trivial⟩ ((hPostOK k t s ht hk hs).fits _ rfl ⟨hs,
           hQFit ht, trivial⟩),
      by rintro k ⟨s, _⟩ b y _ ⟨hs, rfl⟩
         exact (hTrFin s b y).fits ⟨hs, trivial, trivial, trivial⟩ ((hFinOK s b y).fits _ rfl ⟨hs,
           trivial, trivial, trivial⟩)⟩
    (by rintro k t ⟨s, _⟩ r0 s' ht hk ⟨hs, rfl⟩ hv
        rcases (hTrPre s _).gsupp ▸ hv with ⟨⟨r1, s1⟩ | ⟨_, _, _⟩, hm0, hEq⟩
        · cases hEq; exact ((hPreOK k t s ht hk hs).post _ rfl ⟨hs.1, hQFit ht, trivial⟩ _ hm0).1
        · cases hEq)
    (by rintro t pv ⟨s, _⟩ y v ht ⟨hs, rfl⟩ hv
        rcases (hTrRes s pv y).gsupp ▸ hv with ⟨⟨r1, s1⟩, hm0, rfl⟩
        exact (hResOK t pv s y ht hs).post _ rfl ⟨hs.2.1, trivial, trivial, trivial⟩ _ hm0)
    (by rintro k t ⟨s, _⟩ v ht hk ⟨hs, rfl⟩ hv
        rcases (hTrPost s _).gsupp ▸ hv with ⟨⟨r1, s1⟩, hm0, rfl⟩
        exact (hPostOK k t s ht hk hs).post _ rfl ⟨hs, hQFit ht, trivial⟩ _ hm0)
    hReachD
  exact ⟨Inv1, Inv2, InvP, Reach1D, Reach2D, ReachPD, hh⟩

end SharedDynamicBridges

/-! ## §2. Concrete 1-Stage Dynamic FS Simulations (`#30–#34`) -/

section ConcreteDynFsOneStage

private def SlotLenOK {Pt : Type} [BitCodec Pt] (ℓ : ℕ) (t : (SlotG Pt ℓ).Domain)
    (r : (SlotCd ℓ Pt).R.denote) : Prop :=
  match t with
  | .inl _ => match r with
    | .inl o => ∀ ct, o = some ct →
        (BitCodec.encode (wireSaltCtOfV (Pt := Pt) (ℓ := ℓ) ct)).length ≤ 48 * ℓ + 2 ^ 24
    | .inr _ => False
  | .inr _ => match r with | .inl _ => False | .inr _ => True

private theorem fsLiftRest1_prependIdsRed_init_eval {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ιW κ : Type} (W : OracleSpec ιW)
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (f : SampFn I)
    (R : CostedReduction (FsOps ℓ Pt C encT) I G Cd .unit .unit .bool .bool)
    (idA idB : IdentityKey) :
    (fsLiftRest1 ℓ Pt C encT W (reSampI I f) (reSampR f (prependIdsRed R))).init.eval
        (.cons (t := dynInTy .unit) ((idA, idB), ()) .nil) =
      (fsLiftRest1 ℓ Pt C encT W (reSampI I f) (reSampR f R)).init.eval (.cons () .nil) := by
  let RL0 := fsLiftRest1 ℓ Pt C encT W (reSampI I f) (reSampR f R)
  have hInitEq : (fsLiftRest1 ℓ Pt C encT W (reSampI I f) (reSampR f (prependIdsRed R))).init =
      Comp.bind (.ret (.snd .v0)) (RL0.init.renameM (fun ⦃_⦄ v =>
        match v with | .zero => .zero | .succ a => nomatch a)) := by
    change Comp.inlR _ _ (liftC _ _ _ _ (reSampC _ (.bind (.ret (.snd .v0)) (R.init.renameM _)))) = _
    simp only [reSampC, liftC, Computational.Proofs.ReductionDsl.OpQuery.liftE,
      Computational.Proofs.ReductionDsl.OpQuery.guardQ,
      Computational.Proofs.ReductionDsl.OpQuery.qFree, Expr.v0, ↓reduceIte, Comp.inlR]
    rw [reSampC_renameM, liftC_renameM_eq, ← inlR_renameM]
    congr 1; congr 1; funext _ v; cases v with | zero => rfl | succ a => exact nomatch a
  rw [hInitEq]; simp only [Comp.eval, Expr.eval, Expr.v0, Env.get, pure_bind]
  exact comp_renameM_eval_eq _ RL0.init (fun ⦃_⦄ v => by
    cases v with | zero => rfl | succ v' => exact nomatch v')

private theorem liftPadC_instDynRed_heq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto}
    {encT : Pt → PublicKey} {ιW κ : Type} (W : OracleSpec ιW) {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (f : SampFn I)
    {rIn aIn : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (R_ext : CostedReduction (dynExtOps (FsOps ℓ Pt C encT)) I G Cd rIn aIn .bool .bool)
    {R_stat : CostedReduction (FsOps ℓ Pt C encT) I G Cd rIn aIn .bool .bool}
    (hInst : instDynRed (pureOpLiftFs ℓ Pt C encT) idA idB R_ext = R_stat) :
    let RL0 := fsLiftRest1 ℓ Pt C encT W (reSampI I f) (reSampR f R_stat)
    HEq (AdvPadC C encT W f (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB R_ext.init)) RL0.init ∧
    HEq (AdvPadC C encT W f (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB R_ext.handle)) RL0.handle ∧
    HEq (AdvPadC C encT W f (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB
      R_ext.finish)) RL0.finish := by
  subst hInst; exact ⟨HEq.rfl, HEq.rfl, HEq.rfl⟩

private theorem fsOther_delta_of_cost_le {ℓ n q c : ℕ} (hc : c ≤ 2 ^ 14 * fsQ q + 2 ^ 28) :
    fsOtherTD ℓ n + (35 * c + fsOtherXMax ℓ n q) ≤ fsDelta ℓ n q := by
  unfold fsOtherTD fsOtherXMax fsDelta; generalize fsQ q = a at hc ⊢; omega

private theorem fsPub_delta_of_cost_le {ℓ n q c : ℕ} (hc : c ≤ 40 * ℓ + 2 ^ 18) :
    fsPubTD ℓ n + (35 * c + fsPubXMax ℓ n q) ≤ fsDelta ℓ n q := by
  unfold fsPubTD fsPubXMax fsDelta; generalize fsQ q = a at *; omega

private theorem cDepth_liftPadC_elimDynHandle_le {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : DynIdBase.PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L) {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface (atomicSig ℓ Pt) T) (f : SampFn I)
    (Emb : TEmbed T T') (tbl : OpQTbl O T') (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false)
    (Rt : RestQ (atomicSig ℓ Pt) T') (idA idB : IdentityKey) {σ tQ tR : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I [σ, tQ] (.prod tR σ)) :
    cDepth (liftPadC I f Emb tbl Rt (elimDynRed_handle L c)) ≤
      4 * cDepth (liftPadC I f Emb tbl Rt (instDynComp L idA idB c)) + 16 := by
  dsimp only [elimDynRed_handle, liftPadC, reSampC, liftC]
  rw [cDepth_inlR, cDepth_inlR, liftE_of_qFree _ _ _ rfl, liftE_of_qFree _ _ _ rfl,
    liftE_of_qFree _ _ _ rfl, liftE_of_qFree _ _ _ rfl, reSampC_renameM, reSampC_elimDynComp,
    liftC_renameM_eq]
  have h1 := cDepth_liftC_elimDynComp_le emb (reSampI I f) Emb tbl (noStbl (reSampI I f)) hTbl
    idA idB (reSampC f c)
  rw [← reSampC_instDynComp] at h1
  dsimp only [cDepth, Expr.v0, Expr.v2, Expr.v3, eDepth]; rw [cDepth_renameM]; omega

private theorem maxLIdsE_liftStaticE_local {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t) :
    maxLIdsE (DynIdBase.liftStaticE e) = 0 := by induction e <;> simp [DynIdBase.liftStaticE, maxLIdsE, *]

private theorem maxLIdsC_liftStaticC_local {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t) :
    maxLIdsC (DynIdBase.liftStaticC c) = 0 := by
  induction c <;> simp [DynIdBase.liftStaticC, maxLIdsC, maxLIdsE_liftStaticE_local, *]

private theorem maxLIdsE_renameM_local {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t), maxLIdsE (e.renameM ξ) = maxLIdsE e := by
  intro Γ Δ ξ t e; induction e generalizing Δ with
  | op o _ ih => rcases o with o | (isB | odd) <;> simp [Expr.renameM, maxLIdsE, ih]
  | _ => simp [Expr.renameM, maxLIdsE, *]

private theorem maxLIdsC_renameM_local {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      maxLIdsC (c.renameM ξ) = maxLIdsC c := by
  intro Γ Δ ξ t c; induction c generalizing Δ <;> simp [Comp.renameM, maxLIdsC, maxLIdsE_renameM_local, *]

private def srcMaxOpE {S : Sig} {O : Ops S} (w : O.Op → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 0
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => srcMaxOpE w a
  | _, _, .op o a => srcMaxOpE w a + w o
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .letE a b => srcMaxOpE w a + srcMaxOpE w b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b =>
      srcMaxOpE w c + max (srcMaxOpE w a) (srcMaxOpE w b)
  | _, _, .tset c a b => srcMaxOpE w c + srcMaxOpE w a + srcMaxOpE w b
  | _, _, .findB k l p | _, _, .anyB k l p | _, _, .mapB k l p => srcMaxOpE w l + k * srcMaxOpE w p
  | _, _, .foldrB k l z f => srcMaxOpE w l + srcMaxOpE w z + k * srcMaxOpE w f

private def srcMaxOpC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (w : O.Op → ℕ) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => srcMaxOpE w e
  | _, _, .bind c k => srcMaxOpC w c + srcMaxOpC w k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      srcMaxOpE w b + max (srcMaxOpC w c) (srcMaxOpC w d)
  | _, _, .iter n e body | _, _, .findM n e body | _, _, .anyM n e body
  | _, _, .mapM n e body => srcMaxOpE w e + n * srcMaxOpC w body
  | _, _, .consumeFirstM k l p mk => srcMaxOpE w l + k * (srcMaxOpC w p + srcMaxOpE w mk)
  | _, _, .foldM k l z f => srcMaxOpE w l + srcMaxOpE w z + k * srcMaxOpC w f

private theorem maxLIdsE_compilePureExpr_le {S₁ : Sig} {ℓ : ℕ} {Pt : Type} {O₁ : Ops S₁}
    {O₂ : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T}
    {I₂ : Iface (atomicSig ℓ Pt) T} (M : PureMacroBundle O₁ (dynExtOps O₂) I₁ I₂) (w : O₁.Op → ℕ)
    (hw : ∀ o, maxLIdsE (M.opMacro o) ≤ w o) {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t) :
    maxLIdsE (compilePureExpr M e) ≤ srcMaxOpE w e := by
  induction e with
  | op o _ ih =>
    dsimp only [compilePureExpr, exprWkTop1, maxLIdsE, srcMaxOpE]
    rw [maxLIdsE_renameM_local]; exact Nat.add_le_add ih (hw o)
  | _ => dsimp only [compilePureExpr, maxLIdsE, srcMaxOpE]; gcongr

private theorem maxLIdsC_compilePureComp_le {S₁ : Sig} {ℓ : ℕ} {Pt : Type} {O₁ : Ops S₁}
    {O₂ : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T}
    {I₂ : Iface (atomicSig ℓ Pt) T} (M : PureMacroBundle O₁ (dynExtOps O₂) I₁ I₂) (w : O₁.Op → ℕ)
    (hw : ∀ o, maxLIdsE (M.opMacro o) ≤ w o) (hs : ∀ s, maxLIdsC (M.sampMacro s) = 0)
    (hq : ∀ g, maxLIdsC (M.queryMacro g) = 0) {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) :
    maxLIdsC (compilePureComp M c) ≤ srcMaxOpC w c := by
  have hE := fun {Γ'} {t'} (e : Expr O₁ Γ' t') => maxLIdsE_compilePureExpr_le M w hw e
  induction c with
  | ret e => exact hE e
  | sample s e =>
    dsimp only [compilePureComp, compWkTop1, maxLIdsC, srcMaxOpC]
    rw [maxLIdsC_renameM_local, hs s, Nat.add_zero]; exact hE e
  | query g e =>
    dsimp only [compilePureComp, compWkTop1, maxLIdsC, srcMaxOpC]
    rw [maxLIdsC_renameM_local, hq g, Nat.add_zero]; exact hE e
  | _ => dsimp only [compilePureComp, maxLIdsC, srcMaxOpC]; gcongr <;> apply hE

private def swIdsOfW :
    (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
      (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
        Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.WireOp)) → ℕ
  | .inr (.inr .idsOf) => 1 | _ => 0

private theorem maxLIdsC_fsLWire_handle_le {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (ℓ : ℕ) (C : Crypto) (encT : Pt → PublicKey) (qR : ℕ) :
    maxLIdsC (fsLWireRedAtomicExt (Pt := Pt) ℓ C encT qR).handle ≤ 2 := by
  have hOp : ∀ o, maxLIdsE (swOpMacroExt (Pt := Pt) ℓ C encT o) ≤ swIdsOfW o := fun o => by
    by_cases h : swNoIdsOf o = true
    · rw [maxLIdsE_eq_zero_of_noLIds _ (noLIdsE_swOpMacroExt_of_noIdsOf C encT o h)]; exact Nat.zero_le _
    · rcases o with (_ | _ | _ | _ | _ | _ | _) | ((_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _))
      all_goals first | exact absurd rfl h | exact le_rfl
  dsimp only [fsLWireRedAtomicExt, compilePureRed, castHandle]
  refine (maxLIdsC_compilePureComp_le (lWireMacroBundleExt (Pt := Pt) ℓ C encT) swIdsOfW
    hOp (fun _ => maxLIdsC_liftStaticC_local _) (fun _ => maxLIdsC_liftStaticC_local _) _).trans ?_
  dsimp only [lWireRedProg, lWireEncC, lWireDecC, CryptoGames.Ratchet.LibsignalInst.Costed.wireSlotE,
    CryptoGames.Ratchet.LibsignalInst.Costed.queryWireEncC,
    CryptoGames.Ratchet.LibsignalInst.Costed.queryWireDecC, saltOfE, eqSaltE,
    CryptoGames.Ratchet.LibsignalInst.Costed.idsOfE, CryptoGames.Ratchet.LibsignalInst.Costed.hdrOfE,
    CryptoGames.Ratchet.LibsignalInst.Costed.eqHdrE, CryptoGames.Ratchet.LibsignalInst.Costed.fitPlainE,
    orE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7,
    srcMaxOpC, srcMaxOpE, swIdsOfW]
  simp only [Nat.add_zero, Nat.zero_add, Nat.mul_zero]; omega

private theorem slot_handle_compReq_of_caseSum {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] {ℓ w n : ℕ} (hw64 : 64 ≤ w) (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey) {σ : Ty (atomicSig ℓ Pt)}
    {h : Comp (FsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0))
      [σ, (SlotCd ℓ Pt).Q] (.prod (SlotCd ℓ Pt).R σ)}
    {encArm : Comp (FsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0))
      (ReductionDsl.slotAdT.prod ReductionDsl.PlainT :: [σ, (SlotCd ℓ Pt).Q])
      (.prod (SlotCd ℓ Pt).R σ)}
    {decArm : Comp (FsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0))
      (ReductionDsl.slotAdT.prod ReductionDsl.wireSaltCtT :: [σ, (SlotCd ℓ Pt).Q])
      (.prod (SlotCd ℓ Pt).R σ)}
    {nE nD : ℕ} (hE : compNodes encArm ≤ nE) (hD : compNodes decArm ≤ nD)
    (hCase : h = .caseSum (.var (.succ .zero)) encArm decArm)
    (hb : 7 * nE + 3 ≤ 25000 ∧ 7 * nD + 3 ≤ 25000) :
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    compReq (slotE ℓ Pt C encT w) (slotEC ℓ Pt C encT w hw0 n) h ≤ 25000 := by
  intro _ _; let E0 := slotE ℓ Pt C encT w; let EC0 := slotEC ℓ Pt C encT w hw0 n
  have hExtR := fsEMF_extR7 (Pt := Pt) (ℓ := ℓ) hw64 C encT
  have hExtRC := slotEC_extRC7 (Pt := Pt) (ℓ := ℓ) (n := n) hw0 C encT
  rw [hCase]
  have h1E := (compReq_le_nodes E0 EC0 (by decide : 4 ≤ 7) hExtR hExtRC encArm).trans
    (Nat.mul_le_mul_left 7 hE)
  have h1D := (compReq_le_nodes E0 EC0 (by decide : 4 ≤ 7) hExtR hExtRC decArm).trans
    (Nat.mul_le_mul_left 7 hD)
  change max 4 (max (1 + 1) (max (compReq E0 EC0 encArm + 3) (compReq E0 EC0 decArm + 3))) ≤ 25000
  clear * - h1E h1D hb; omega

private theorem elimDynRed_liftPad_phases {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ιW κ : Type} (W : OracleSpec ιW) {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {I_src : Iface (atomicSig ℓ Pt) (unifSpec + W)} (f : SampFn I_src)
    (R : CostedReduction (dynExtOps (FsOps ℓ Pt C encT)) I_src G Cd .unit .unit .bool .bool) :
    let RL := fsLiftRest1 ℓ Pt C encT W (reSampI I_src f)
      (reSampR f (elimDynRed (pureOpLiftFs ℓ Pt C encT) R))
    RL.init = AdvPadC C encT W f (elimDynRed_init (pureOpLiftFs ℓ Pt C encT) R.init) ∧
    RL.handle = AdvPadC C encT W f (elimDynRed_handle (pureOpLiftFs ℓ Pt C encT) R.handle) ∧
    RL.finish = AdvPadC C encT W f (elimDynRed_finish (pureOpLiftFs ℓ Pt C encT) R.finish) :=
  ⟨rfl, rfl, rfl⟩

private theorem lay_of_elim_nodes {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ₁ Γ₂ : List (Ty S)} {t₁ t₂ : Ty S} {ℓ n k : ℕ}
    (E : ExtCode O) (EC : ExtCodeC O I) (hExtR : ExtR 7 E) (hExtRC : ExtRC 7 EC)
    {cDyn cDyn0 : Comp O I Γ₁ t₁} {cStat0 cStat : Comp O I Γ₂ t₂}
    (hDyn : cDyn = cDyn0) (hReq : compReq E EC cDyn0 ≤ compReq E EC cStat0 + 32)
    (hEq : cStat0 = cStat) (hNd : compNodes cStat ≤ k) (hk : 7 * k + 32 ≤ 32764) :
    LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq E EC cDyn) := by
  subst hDyn; subst hEq
  exact layoutOK_of_compReq_le <| (hReq.trans (Nat.add_le_add_right
    ((compReq_le_nodes E EC (by decide : 4 ≤ 7) hExtR hExtRC cStat0).trans
      (Nat.mul_le_mul_left 7 hNd)) 32)).trans hk

private theorem compFitsW_of_eq_ret_var1 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {σ : Ty (atomicSig ℓ Pt)} (A : AnsPred I) {c : Comp O I [σ, .bool] .bool}
    (hc : c = .ret (.var (.succ .zero))) (s : σ.denote) (b : Bool) :
    compFitsW w (aEnc ℓ Pt) A c (.cons s (.cons b .nil)) := by subst hc; trivial

private theorem exactX_bind_ret_zero_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S)} {t u : Ty S} (e₁ : Expr O Γ t) (e₂ : Expr O (t :: Γ) u)
    (h₁ : ∀ ρ, exprExtra E e₁ ρ = 0) (h₂ : ∀ ρ, exprExtra E e₂ ρ = 0) (ρ : Env Γ) :
    exactX A E EC (.bind (.ret e₁) (.ret e₂)) ρ = 0 := by
  dsimp only [exactX]; rw [h₁ ρ, Nat.zero_add]
  have hsub : ((fun x => exprExtra E e₂ (.cons x ρ)) '' gsupp I A (wireEval (.ret e₁) ρ)) = {0} := by
    ext v; simp only [Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨x, _, hv⟩ => by rw [← hv, h₂],
      fun hv => ⟨e₁.eval ρ, by simp [wireEval, gsupp], by rw [hv, h₂]⟩⟩
  rw [hsub, csSup_singleton]

private theorem redQueriesIn_isLeft {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto}
    {encT : Pt → PublicKey} {ιW κ : Type} {W : OracleSpec ιW}
    {I_R : Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (FsOps ℓ Pt C encT) I_R G Cd rIn aIn .bool .bool) :
    RedQueriesIn (fun g' : (fsPadIface ℓ Pt C encT W I_R).Tag => g'.isLeft = true)
      (fsLiftRest1 ℓ Pt C encT W I_R R) :=
  redQueriesIn_inlRed _ _ _
    ⟨QueriesIn.mono (fun _ _ => rfl) _ (queriesIn_true _),
     QueriesIn.mono (fun _ _ => rfl) _ (queriesIn_true _),
     QueriesIn.mono (fun _ _ => rfl) _ (queriesIn_true _)⟩

private theorem compFitsW_bind_ret_pair_unit_false {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (A : AnsPred I) (ρ : Env [dynInTy .unit]) :
    compFitsW w (aEnc ℓ Pt) A (.bind (.ret (.snd .v0)) (.ret (.pair .unit (.bool false))) :
      Comp O I [dynInTy .unit] (.prod .unit .bool)) ρ :=
  ⟨trivial, fun _ h => by cases mem_gsupp_pure h; exact ⟨trivial, trivial, trivial⟩⟩

private theorem lIdsRhsExtra_fsEMF0_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (hw64 : 64 ≤ w) (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) :
    lIdsRhsExtra (pureOpLiftFs ℓ Pt C encT) (fsEMF0 ℓ Pt C encT w) idA idB ≤ 2 ^ 18 := by
  have hOK := fsEMF0_opTableOKSize ℓ Pt C encT w hw64
  have hLen : ∀ k : IdentityKey, k.serialize.length = 33 := fun k => by
    simp [IdentityKey.serialize, PublicKey.serialize, k.publicKey.bytes.toList_length]
  have hSer : ∀ k : IdentityKey, (fsEMF0 ℓ Pt C encT w).opX (.inl .idKeySerialize) k ≤ 52326 :=
    fun k => by
      refine (hOK (.inl .idKeySerialize) (Computational.Proofs.WordRAM.Compile.CompMFTable.compMFOpB_covers
        ℓ Pt w hw64 .idKeySerialize rfl) k).trans ?_
      have hw_div : 274 / w ≤ 5 := Nat.div_le_of_le_mul (by omega)
      simp only [atomicFsOps, ReductionDsl.Ops.sum, Sum.elim_inl, compSz, atomicPureOps,
        ReductionDsl.AtomicPureOp.cost, ReductionDsl.Ops.ioW, ReductionDsl.Ty.io, atomicSig,
        ReductionDsl.AtomicSort.io, ReductionDsl.AtomicPureOp.eval, hLen k]; omega
  have hCat : ∀ k1 k2 : IdentityKey,
      (fsEMF0 ℓ Pt C encT w).opX (.inl (.bytesCat 33 33)) (k1.serialize, k2.serialize) ≤ 110160 :=
    fun k1 k2 => by
      refine (hOK (.inl (.bytesCat 33 33)) (Computational.Proofs.WordRAM.Compile.CompMFTable.compMFOpB_covers
        ℓ Pt w hw64 (.bytesCat 33 33) rfl) (k1.serialize, k2.serialize)).trans ?_
      have hcost : (atomicFsOps ℓ Pt C encT).cost (.inl (.bytesCat 33 33)) = 66 := rfl
      have hcat_len : (k1.serialize ++ k2.serialize).length = 66 := by
        rw [List.length_append, hLen, hLen]
      rw [hcost]; simp only [compSz, ReductionDsl.Ops.ioW, ReductionDsl.Ty.io, atomicSig,
        ReductionDsl.AtomicSort.io, ReductionDsl.AtomicPureOp.eval, hLen k1, hLen k2, hcat_len]; omega
  dsimp only [lIdsRhsExtra, pureOpLiftFs, exprExtra, Expr.eval, Env.get]
  have hA := hSer idA; have hB := hSer idB; have hC0 := hCat idA idB; have hC1 := hCat idB idA
  exact max_le ((Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (le_refl 0) hA)
      (Nat.add_le_add (le_refl 0) hB)) hC0).trans (by decide))
    ((Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (le_refl 0) hB)
      (Nat.add_le_add (le_refl 0) hA)) hC1).trans (by decide))

attribute [local irreducible] gsupp wireEval

variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ w n : ℕ}

private theorem slot1_costs_le {cI cH cF mI mH mF kI kH kF bI bH bF q : ℕ}
    (hI : cI ≤ kI) (hH : cH ≤ kH) (hF : cF ≤ kF) (hmI : mI ≤ bI) (hmH : mH ≤ bH) (hmF : mF ≤ bF)
    (hb : kI + 12 * bI + 32 ≤ 2 ^ 14 * fsQ q + 2 ^ 28 ∧
      kH + 12 * bH + 32 ≤ 2 ^ 14 * fsQ q + 2 ^ 28 ∧
      kF + 12 * bF + 32 ≤ 2 ^ 14 * fsQ q + 2 ^ 28) :
    cI + 12 * mI + 32 ≤ 2 ^ 14 * fsQ q + 2 ^ 28 ∧
    cH + 12 * mH + 32 ≤ 2 ^ 14 * fsQ q + 2 ^ 28 ∧
    cF + 12 * mF + 32 ≤ 2 ^ 14 * fsQ q + 2 ^ 28 := by
  exact ⟨by omega, by omega, by omega⟩

section CompXBSumRedEq
variable {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
  {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
  {R₁ R₂ : CostedReduction O I G Cd rIn aIn aOut out}

private theorem compXBSum_red_init_of_eq (h : R₁ = R₂) {X : Env [rIn] → ℕ}
    (hX : CompXBSum A E EC R₁.init X) : CompXBSum A E EC R₂.init X := by subst h; exact hX

private theorem compXBSum_red_handle_of_eq (h : R₁ = R₂) {X : Env [R₁.σ, Cd.Q] → ℕ}
    (hX : CompXBSum A E EC R₁.handle X) :
    ∃ X' : Env [R₂.σ, Cd.Q] → ℕ, CompXBSum A E EC R₂.handle X' ∧
      ∀ s qv, X' (.cons s (.cons qv .nil)) =
        X (.cons (cast (congrArg Ty.denote (congrArg CostedReduction.σ h.symm)) s) (.cons qv .nil)) := by
  subst h; exact ⟨X, hX, fun _ _ => rfl⟩

private theorem compXBSum_red_finish_of_eq (h : R₁ = R₂) {X : Env [R₁.σ, aOut] → ℕ}
    (hX : CompXBSum A E EC R₁.finish X) :
    ∃ X' : Env [R₂.σ, aOut] → ℕ, CompXBSum A E EC R₂.finish X' ∧
      ∀ s b, X' (.cons s (.cons b .nil)) =
        X (.cons (cast (congrArg Ty.denote (congrArg CostedReduction.σ h.symm)) s) (.cons b .nil)) := by
  subst h; exact ⟨X, hX, fun _ _ => rfl⟩

end CompXBSumRedEq

section Slot1StageCtx
variable (hWin : RAMWordWindow w) (hPtL : LawfulBitCodec Pt)
  (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
  (P : SessPrimArgs ℓ Pt) (idA idB : IdentityKey) (qep q : ℕ)
  (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
include hWin hPtL hPtF P idA idB qep q hℓ hW

private theorem dynPubRed_rbg (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) :
    let hw0 := hwOf hWin; let hI := fsaeadPubWireSurjR ℓ Pt w hw0
    let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0; let C := P.C; let encT := P.encT
    let I_pad := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) I_R
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
    let A := fsPubPadA ℓ Pt C encT w hw0 n q
    let Q_in : (FsG Pt ℓ).Domain → Prop := fun t =>
      fsQueryFit ℓ n t ∧ natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc t
    let E_pub := FsE ℓ w Pt C encT
    let EC_pub := asmExtCodeC (fsAdvSampCode ℓ Pt C encT (FsPubG Pt ℓ) w hw0)
      (fsaeadPubQC ℓ Pt C encT w hw0 n q) concreteCompMapCfmCode
    let RL_dyn : CostedReduction (FsOps ℓ Pt C encT) I_pad (FsG Pt ℓ) (fsaeadPubCodec ℓ Pt)
        (dynInTy .unit) .unit .bool .bool :=
      fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R (reSampR (fsSampFn ℓ Pt w hw0)
        (dynFsPubRed (Pt := Pt) ℓ C encT))
    RedHolesRBG 35 w RAMMacros.none (aEnc ℓ Pt) A Q_in E_pub EC_pub RL_dyn
      (nativeRC E_pub EC_pub RL_dyn (dynFsPubCC ℓ Pt w hw0 n q) (fsFB ℓ n) (fsHB ℓ n) fsDst
        (fsPubXMax ℓ n q) (fsPubXMax ℓ n q) (fsPubXMax ℓ n q))
      ((advWire ℓ Pt (FsPubG Pt ℓ) (gameOf (FsG Pt ℓ)) (dId, ()) ()).withBridge
        (wireBridgeT I_pad))
      (fun m snap s => InvN w (aEnc ℓ Pt) (fsHB ℓ n) (fsDelta ℓ n q) (fsQ q) RL_dyn.σ m snap s)
      (fun _ _ => True) ((idA, idB), ()) (fsQ q) := by
  intro hw0 hI I_R C encT I_pad _ _ A Q_in E_pub EC_pub RL_dyn
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtF; have hw64 : 64 ≤ w := hWin.1
  have hwB : 23 * w + 30 ≤ 128 * 35 := by have := hWin.2; omega
  let RL0 := fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R
    (reSampR (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT))
  let cH := RL0.handle; have hcH : cH = RL0.handle := rfl
  let RD : CostedReduction (FsOps ℓ Pt C encT) I_pad (FsG Pt ℓ) (fsaeadPubCodec ℓ Pt)
      (dynInTy .unit) .unit .bool .bool :=
    ⟨.bool, .bind (.ret (.snd .v0)) (.ret (.pair .unit (.bool false))), cH, .ret (.var (.succ .zero))⟩
  have hEq : RL_dyn = RD := by
    dsimp only [RL_dyn, RD, cH, RL0]
    rw [show dynFsPubRed (Pt := Pt) ℓ C encT = prependIdsRed (fsPubRedAtomic (Pt := Pt) C ℓ encT) by
      simp only [dynFsPubRed, hℓ, ↓reduceIte]]
    rfl
  rw [hEq]
  have hGen' : RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) A E_pub EC_pub RD :=
    hEq ▸ dynPubRed_gen_session (qep := qep) hWin hPtL hPtF C encT hℓ hq32 hW
  have hFin : GsuppFiniteAll I_pad A := gsuppFiniteAll_of_padA hPtL (fun _ _ _ h => h)
    (fun g₀ => ⟨fsaeadPubCod_adm g₀, fsPubAnsCap ℓ q g₀, fun _ _ h => h.1⟩) (fun _ _ _ h => h)
  have hXI := compXB_exactX A E_pub EC_pub hFin RD.init
  have hXS := compXB_exactX A E_pub EC_pub hFin RD.handle
  have hXF := compXB_exactX A E_pub EC_pub hFin RD.finish
  have hExtR : ExtR 7 E_pub := fsEMF_extR7 (Pt := Pt) (ℓ := ℓ) hw64 C encT
  have hExtRC : ExtRC 7 EC_pub := asmExtRC _ _ _ (by decide)
    (fsAdvSampCode_R ℓ Pt C encT (FsPubG Pt ℓ) hw0 (by decide))
    ⟨by rintro ((_ | ⟨_, hs⟩ | _) | _) <;> first | exact nomatch hs | exact (by decide : 1 + 2 ≤ 7)⟩
    (concreteCompMapCfmCode_R le_rfl)
  let cI0 : Comp (FsOps ℓ Pt C encT) I_pad [dynInTy .unit] (.prod .unit .bool) :=
    .bind (.ret (.snd .v0)) (.ret (.pair .unit (.bool false)))
  let cF0 : Comp (FsOps ℓ Pt C encT) I_pad [.bool, .bool] .bool := .ret (.var (.succ .zero))
  have hQAdm := adm_noTbl _ (fsPubQL_adm (ℓ := ℓ) (Pt := Pt))
  let qDes := phaseDesAssoc6Code (ℓ := ℓ) (Pt := Pt) w hw0 _ _ _ _ _ _ hQAdm
  let qDesLen := phaseDesAssoc6Len (ℓ := ℓ) (Pt := Pt) w hw0 _ _ _ _ _ _ hQAdm
  let hqD := phaseDesAssoc6Code_length (ℓ := ℓ) (Pt := Pt) w hw0 _ _ _ _ _ _ hQAdm
  let rSer : TSerI w (aEnc ℓ Pt) regQ (SlotCd ℓ Pt).R [] ⊕
      TSerI w (aEnc ℓ Pt) regQ (fsaeadPubCodec ℓ Pt).R [] := .inr (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w [])
  have hTD16 : 2 ^ 16 ≤ fsPubTD ℓ n := by unfold fsPubTD; omega
  have hTD17 : 2 ^ 17 ≤ fsPubTD ℓ n := by unfold fsPubTD; omega
  have hTS10 : 2 ^ 10 ≤ fsPubTS ℓ n q := by unfold fsPubTS; omega
  let cd0 := fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q
  have hStepCodeEq : compilePhase w E_pub EC_pub (nativeRC E_pub EC_pub RD (dynFsPubCC ℓ Pt w hw0 n q)
        (fsFB ℓ n) (fsHB ℓ n) fsDst (fsPubXMax ℓ n q) (fsPubXMax ℓ n q) (fsPubXMax ℓ n
          q)).step RD.handle =
      compilePhase w cd0.pubRed.E cd0.pubRed.EC (nativeRC cd0.pubRed.E cd0.pubRed.EC RL0
        (fsPubCC ℓ Pt w hw0 n q) (fsFB ℓ n) (fsHB ℓ n) fsDst (fsPubXMax ℓ n q) (fsPubXMax ℓ n q)
        (fsPubXMax ℓ n q)).step RL0.handle := by dsimp only [RD, nativeRC]; rw [hcH]; rfl
  have mkLay : ∀ {Γ t} (c : Comp (FsOps ℓ Pt C encT) I_pad Γ t) {k : ℕ},
      compNodes c ≤ k → 7 * k ≤ 32764 → LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq E_pub EC_pub c) :=
    fun {_ _} c {_} hN hk => layoutOK_of_compReq_le <|
      ((compReq_le_nodes E_pub EC_pub (by decide : 4 ≤ 7) hExtR hExtRC c).trans
        (Nat.mul_le_mul_left 7 hN)).trans hk
  exact RedHolesRBG.ofRB (NatCodecHolesRB.toRB
    { hw0 := hw0, extOK := fsEMF_extOKOn_false ℓ Pt C encT (atomicSignalMsgParseTbl ℓ Pt w) (by decide)
      gen := fun _ _ => hGen'
      xInit := ⟨_, hXI, (exactX_bind_ret_zero_local A E_pub EC_pub
        (.snd .v0 : Expr _ [dynInTy .unit] .unit) (.pair .unit (.bool false))
        (fun _ => rfl) (fun _ => rfl) _).le.trans (Nat.zero_le _)⟩
      xStep := ⟨_, hXS, fun _ t _ ended _ ⟨hqf, hNat⟩ _ _ => by
        dsimp only [RD]; rw [hcH]; exact pub_xStep hw0 hWin.2 C idA idB encT ended t hqf hWin hℓ hW hNat⟩
      xFin := ⟨_, hXF, fun _ _ s b _ _ _ =>
        (rfl : exactX A E_pub EC_pub cF0 (.cons s (.cons b .nil)) = 0).le.trans (Nat.zero_le _)⟩
      layInit := mkLay cI0 (Nat.le_of_ble_eq_true (rfl : Nat.ble (compNodes cI0) 30 = true)) (by decide)
      layStep := by
        dsimp only [RD]; rw [hcH]
        exact mkLay RL0.handle (pubHandle_nodes (Pt := Pt) (ℓ := ℓ) hw0 C encT) (by decide)
      layFin := mkLay cF0 (Nat.le_of_ble_eq_true (rfl : Nat.ble (compNodes cF0) 20 = true)) (by decide)
      width := hmax_fs_fits hWin hℓ hW (le_rfl : fsPubTS ℓ n q ≤ _)
      ΔInit := fsPub_delta_of_cost_le ((Nat.le_of_ble_eq_true (rfl : Nat.ble cI0.cost 30 =
        true)).trans (by omega))
      ΔStep := by dsimp only [RD]; rw [hcH]; exact fsPub_delta_of_cost_le ((pubHandle_cost hw0 C
        encT).trans (by omega))
      ΔFin := fsPub_delta_of_cost_le ((Nat.le_of_ble_eq_true (rfl : Nat.ble cF0.cost 20 =
        true)).trans (by omega))
      desInit := desInit_dynOneStage hI (gameOf (FsG Pt ℓ)) hWin E_pub EC_pub RD qDes qDesLen hqD
        rSer (fsPubTD ℓ n) (fsPubTS ℓ n q) (fsPubXMax ℓ n q) hPtEq hℓ hW hTD17 idA idB
      desStep := desStep_pub hWin hPtEq hℓ hW E_pub EC_pub (toUnitInRed (dUnitE C encT) RD)
      desFin := desFin_oneStage hI (gameOf (FsG Pt ℓ)) hWin hPtEq hℓ hW E_pub EC_pub
        (toUnitInRed (dUnitE C encT) RD) qDes qDesLen hqD rSer (fsPubTD ℓ n) (fsPubTS ℓ n q)
        (fsPubXMax ℓ n q) hTD16
      serInit := serInit_dynOneStage hI (gameOf (FsG Pt ℓ)) hWin E_pub EC_pub RD qDes qDesLen hqD
        rSer (fsPubTD ℓ n) (fsPubTS ℓ n q) (fsPubXMax ℓ n q) hTS10 (hGen'.init hXI).1
      serStep := fun m t s hm hQ _ => by
        obtain ⟨P_out, Out, hP, hSer0, hDec0⟩ := pub_serStep (qep := qep) (Δ := fsDelta ℓ n q)
          hWin hPtL hPtF C idA idB encT hℓ hq32 hW m t s hm hQ trivial
        refine ⟨P_out, Out, by dsimp only [RD]; rw [hcH]; exact hP, ?_,
          by dsimp only [RD]; rw [hcH]; exact hDec0⟩
        rw [hStepCodeEq]; dsimp only [RD]; rw [hcH]; exact hSer0
      serFin := fun _ _ _ _ _ =>
        let ⟨P_out, Out, hP, hSer, hDec⟩ := serFin_oneStage hI (gameOf (FsG Pt ℓ)) hWin A E_pub EC_pub
          (toUnitInRed (dUnitE C encT) RD) qDes qDesLen hqD rSer (fsPubTD ℓ n) (fsPubTS ℓ n q)
          (fsPubXMax ℓ n q) hTS10 (hGen'.finish hXF).1
        ⟨P_out, Out, fun v _ => hP v, hSer, fun bs v _ hO => hDec bs v hO⟩
      fitsInit := compFitsW_bind_ret_pair_unit_false A _
      fitsStep := fun m t snap s hm hQ hInv _ => by
        dsimp only [RD]; rw [hcH]
        exact pub_fitsStep (qep := qep) (Δ := fsDelta ℓ n q) hWin C encT hℓ hW m t snap s hm hQ hInv trivial
      fitsFin := fun _ _ s b _ _ _ => compFitsW_of_eq_ret_var1 A rfl s b
      reachInit := fun _ _ => trivial, reachStep := fun _ _ _ _ _ _ _ _ => trivial } (by decide) hwB)

private theorem dynPubRed_simW (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) :
    let hw0 := hwOf hWin; let cd := dynFsCompileCodeInst ℓ Pt P.C P.encT w hw0 n q
    let R0 := fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT (idsOf idA idB) (fsQ q)
    DynFsAdv1SimW P (fsWF_pub Pt ℓ w q) (fsaeadPubWireSurjR ℓ Pt w hw0) (gameOf (FsG Pt ℓ))
      (sessionClassesAbs Pt ℓ w n q).fs idA idB w (fsQ q) (fsQ q)
      (fsBud q qep) cd.pubRed
      (reSampR (fsSampFn ℓ Pt w hw0) (dynFsPubRed (Pt := Pt) ℓ P.C P.encT))
      (reSampR (fsSampFn ℓ Pt w hw0) R0.pubRed) := by
  intro hw0 cd R0; let C := P.C; let encT := P.encT
  have hwB : 23 * w + 30 ≤ 128 * 35 := by have := hWin.2; omega
  let hI := fsaeadPubWireSurjR ℓ Pt w hw0; let I_R := fsaeadPubTargetIfaceR ℓ Pt w hw0
  let I_pad := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) I_R
  let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
  let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) I_R hI
  let A := fsPubPadA ℓ Pt C encT w hw0 n q
  let Q_in : (FsG Pt ℓ).Domain → Prop := fun t =>
    fsQueryFit ℓ n t ∧ natFieldsFit w (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc t
  let Q : ∀ g' : I_pad.Tag, (I_pad.dom g').denote → Prop := fun g' _ => g'.isLeft = true
  let RL_dyn : CostedReduction (FsOps ℓ Pt C encT) I_pad (FsG Pt ℓ) (fsaeadPubCodec ℓ Pt)
      (dynInTy .unit) .unit .bool .bool :=
    fsLiftRest1 ℓ Pt C encT (FsPubG Pt ℓ) I_R (reSampR (fsSampFn ℓ Pt w hw0) (dynFsPubRed ℓ C encT))
  have hRD : dynFsPubRed (Pt := Pt) ℓ C encT = prependIdsRed (fsPubRedAtomic (Pt := Pt) C ℓ encT) := by
    simp only [dynFsPubRed, hℓ, ↓reduceIte]
  have hR0 : R0.pubRed = fsPubRedAtomic (Pt := Pt) C ℓ encT := by
    simp only [R0, C, encT, fsCostedRedsInst, hℓ, ↓reduceIte]
  have hAnsChal : ∀ g₀ x', True → ∀ y, fsWF_pub Pt ℓ w q (hI.toQ g₀ x') y →
      A (.inl (.inr (.inr g₀))) x' (hI.ansBack g₀ x' y) := fun g₀ x' _ y hWF => by
    have hcap := hWF.2.1
    have hofQ : ((fsaeadPubWireBij ℓ Pt).ofQ (hI.toQ g₀ x')).1 = g₀ :=
      congrArg Sigma.fst ((fsaeadPubWireBij ℓ Pt).ofQ_toQ g₀ x')
    rw [hofQ] at hcap
    have hlay := fsaeadPub_ans_layEnc g₀ x' ((fsaeadPubWireBij ℓ Pt).ansBack g₀ x' y)
    rw [(fsaeadPubWireBij ℓ Pt).fwd_back g₀ x' y] at hlay
    exact ⟨hlay.symm ▸ hcap, hWF.2.2 g₀ x' rfl, hWF.1 g₀ x' rfl⟩
  have hAnsDflt : ∀ g' x', g'.isLeft = true →
      A g' x' (I_pad.dec g' x' (advDflt ℓ Pt (FsPubG Pt ℓ) (I_pad.enc g' x'))) := by
    rintro ((o | ⟨_, hs⟩ | g₀) | _) x' _
    · exact fsCovPrimAns_dflt o x'
    · exact nomatch hs
    · rw [advDflt_congr_heq ℓ Pt (FsPubG Pt ℓ) ((fsPadSurj ℓ Pt C encT (FsPubG Pt ℓ) _ hI).enc_eq _ x')
        _ _ ((fsPadSurj ℓ Pt C encT (FsPubG Pt ℓ) _ hI).dec_heq _ x')]
      exact hAnsChal g₀ x' trivial default (fsWF_pub_default ℓ w q _)
    · exact Bool.noConfusion ‹_›
  have hQ_red := redQueriesIn_isLeft (W := FsPubG Pt ℓ)
    (reSampR (fsSampFn ℓ Pt w hw0) (dynFsPubRed (Pt := Pt) ℓ C encT))
  have hb := (fsCostedRedsInst_bounds (Pt := Pt) C protoSignalCodec ℓ encT
    (idsOf idA idB) (fsQ q) (qep + 1)).1
  have hInitEv := fsLiftRest1_prependIdsRed_init_eval (FsPubG Pt ℓ) (fsSampFn ℓ Pt w hw0)
    (fsPubRedAtomic (Pt := Pt) C ℓ encT) idA idB
  let RD_l := AdvLift1 P (fsSampFn ℓ Pt w hw0) (prependIdsRed (fsPubRedAtomic (Pt := Pt) C ℓ encT))
  let R0_l := AdvLift1 P (fsSampFn ℓ Pt w hw0) (fsPubRedAtomic (Pt := Pt) C ℓ encT)
  refine ⟨(by decide : 28 ≤ 35), hwB, fun Adv => by
      change (AdvLift1 P (fsSampFn ℓ Pt w hw0) (dynFsPubRed ℓ C encT)).eval Adv ((idA, idB), ()) =
        (AdvLift1 P (fsSampFn ℓ Pt w hw0) R0.pubRed).eval Adv ()
      rw [hRD, hR0]
      exact costedRed_eval_of_phase_map RD_l R0_l id ((idA, idB), ()) ()
        (by dsimp only [RD_l, R0_l, AdvLift1, C, encT] at hInitEv ⊢; erw [hInitEv]; exact (id_map _).symm)
        (fun _ _ => (id_map _).symm) (fun _ _ => rfl) Adv,
    ⟨aEnc ℓ Pt, A, Q_in, Q,
     fun m snap s => InvN w (aEnc ℓ Pt) (fsHB ℓ n) (fsDelta ℓ n q) (fsQ q) RL_dyn.σ m snap s,
     fun _ _ => True, dynPubRed_rbg hWin hPtL hPtF P idA idB qep q hℓ hW hq32,
     compQFit_of_queriesIn _ _ hQ_red.init, fun _ _ _ _ _ _ => compQFit_of_queriesIn _ _ hQ_red.handle,
     fun _ _ _ _ _ => compQFit_of_queriesIn _ _ hQ_red.finish, hAnsDflt,
     fun o x' _ u hu => fsCovPrimAns_simAdv hℓ P (FsPubG Pt ℓ) o x' u hu,
     fun _ _ h => Bool.noConfusion h, fun g₀ x' _ y hWF => hAnsChal g₀ x' trivial y hWF,
     fun X hX => ?_⟩⟩
  obtain ⟨hQ, hG⟩ := fsClass_unpack hX
  exact ⟨hQ, hG, liftRed_advCls_queryBound (I := I_R) _ (fsTblAdv_one_le_cost P.C P.encT _)
    (fsTblAdv_advCls0_false P.C P.encT _) (fsaeadPubTargetIface_fwdU ℓ Pt)
    (reSampR (fsSampFn ℓ Pt w hw0) R0.pubRed)
    (reSampR_totalQueries_le (fsSampFn ℓ Pt w hw0) R0.pubRed hb.2.2.1)
    (reSampR_totalCost_le (fsSampFn ℓ Pt w hw0) R0.pubRed hb.1) (fun _ => X) () (fun _ => hQ)⟩

private abbrev slotNativeCode {ιW : Type} {W : OracleSpec ιW}
    {I_src : Iface (atomicSig ℓ Pt) (unifSpec + W)} {f : SampFn I_src} (n : ℕ)
    (E0 : ExtCode (FsOps ℓ Pt P.C P.encT))
    (EC0 : ExtCodeC (FsOps ℓ Pt P.C P.encT) (AdvPadI P W I_src f))
    (RL : CostedReduction (FsOps ℓ Pt P.C P.encT) (AdvPadI P W I_src f)
      (SlotG Pt ℓ) (SlotCd ℓ Pt) (dynInTy .unit) .unit .bool .bool) :
    FsAdv1Code ℓ Pt P.C P.encT W (reSampI I_src f) :=
  { B := 35, E := E0, EC := EC0,
    rc := nativeRC E0 EC0 RL (dynFsSlotCC ℓ Pt w (hwOf hWin) n q)
      (fsFB ℓ n) (fsHB ℓ n) fsDst (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q) }

private theorem dynSlot1Stage_simW
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    [OracleRangeCodec W] [∀ t, Inhabited (W t)] (WF : ∀ t : W.Domain, W.Range t → Prop)
    (I_src : Iface (atomicSig ℓ Pt) (unifSpec + W)) (f : SampFn I_src)
    (hI : WireSurj W (reSampI I_src f))
    (hfwdU : ∀ u, I_src.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (A : AnsPred (AdvPadI P W I_src f)) (hFin : GsuppFiniteAll (AdvPadI P W I_src f) A)
    (Q : ∀ g' : (AdvPadI P W I_src f).Tag, ((AdvPadI P W I_src f).dom g').denote → Prop)
    (E0 : ExtCode (FsOps ℓ Pt P.C P.encT))
    (EC0 : ExtCodeC (FsOps ℓ Pt P.C P.encT) (AdvPadI P W I_src f))
    (hExtOK : ExtOKOn (fun _ : (FsOps ℓ Pt P.C P.encT).Op => False)
      w RAMMacros.none (aEnc ℓ Pt) 35 E0)
    (R_ext : CostedReduction (dynExtOps (FsOps ℓ Pt P.C P.encT)) I_src
      (SlotG Pt ℓ) (SlotCd ℓ Pt) .unit .unit .bool .bool)
    (R_stat : CostedReduction (FsOps ℓ Pt P.C P.encT) I_src
      (SlotG Pt ℓ) (SlotCd ℓ Pt) .unit .unit .bool .bool)
    (RL0 : CostedReduction (FsOps ℓ Pt P.C P.encT) (AdvPadI P W I_src f)
      (SlotG Pt ℓ) (SlotCd ℓ Pt) .unit .unit .bool .bool)
    (hInst : instDynRed (OpLift P) idA idB R_ext = R_stat)
    (hRL0 : RL0 = AdvLift1 P f R_stat)
    (sDflt : RL0.σ.denote) (Reach0 : ℕ → RL0.σ.denote → Prop)
    (hReach0_fit : ∀ k s, Reach0 k s → ValFitsW w (aEnc ℓ Pt) RL0.σ s)
    (hGenX :
      let _ := padDomCodec ℓ Pt P.C P.encT W (reSampI I_src f) hI
      let _ := padPairCodec ℓ Pt P.C P.encT W (reSampI I_src f) hI
      let RL_dyn := AdvLift1 P f (elimDynRed (OpLift P) R_ext)
      let xOff := lIdsRhsExtra (OpLift P) E0 idA idB
      (RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) A E0 EC0 RL_dyn ∧
        exactX A E0 EC0 RL0.init (.cons () .nil) + xOff * maxLIdsC R_ext.init ≤ fsOtherXMax ℓ n q ∧
        (∀ rem t s, rem < fsQ q → slotQIn (Pt := Pt) ℓ w n t → Reach0 (rem + 1) s →
          exactX A E0 EC0 RL0.handle (.cons s (.cons ((SlotCd ℓ Pt).qenc t) .nil)) +
            xOff * maxLIdsC R_ext.handle ≤ fsOtherXMax ℓ n q) ∧
        (∀ rem s b, rem ≤ fsQ q → Reach0 rem s →
          exactX A E0 EC0 RL0.finish (.cons s (.cons b .nil)) +
            xOff * maxLIdsC R_ext.finish ≤ fsOtherXMax ℓ n q)) ∨
      (RedGenOK1Sum 35 w RAMMacros.none (aEnc ℓ Pt) A E0 EC0 RL_dyn ∧
        ∃ (RL0_at : IdentityKey → IdentityKey → CostedReduction (FsOps ℓ Pt P.C P.encT)
            (AdvPadI P W I_src f) (SlotG Pt ℓ) (SlotCd ℓ Pt) .unit .unit .bool .bool)
          (_ : ∀ iA iB, RL0_at iA iB = AdvLift1 P f (instDynRed (OpLift P) iA iB R_ext))
          (hAtId : RL0_at idA idB = RL0),
          (exactX A E0 EC0 RL0.init (.cons () .nil) + xOff * maxLIdsC R_ext.init ≤ fsOtherXMax ℓ n q ∨
            (noLIdsC R_ext.init = true ∧
              ∃ XI : IdentityKey → IdentityKey → Env [.unit] → ℕ,
                (∀ iA iB, CompXBSum A E0 EC0 (RL0_at iA iB).init (XI iA iB)) ∧
                XI idA idB (.cons () .nil) ≤ fsOtherXMax ℓ n q)) ∧
          (noLIdsC R_ext.handle = true ∧
            ∃ XS : ∀ iA iB, Env [(RL0_at iA iB).σ, (SlotCd ℓ Pt).Q] → ℕ,
              (∀ iA iB, CompXBSum A E0 EC0 (RL0_at iA iB).handle (XS iA iB)) ∧
              ∀ rem t s, rem < fsQ q → slotQIn (Pt := Pt) ℓ w n t → Reach0 (rem + 1) s →
                XS idA idB (.cons (cast (congrArg Ty.denote (congrArg CostedReduction.σ hAtId.symm)) s)
                  (.cons ((SlotCd ℓ Pt).qenc t) .nil)) ≤ fsOtherXMax ℓ n q) ∧
          ((∀ rem s b, rem ≤ fsQ q → Reach0 rem s →
              exactX A E0 EC0 RL0.finish (.cons s (.cons b .nil)) +
                xOff * maxLIdsC R_ext.finish ≤ fsOtherXMax ℓ n q) ∨
            (noLIdsC R_ext.finish = true ∧
              ∃ XF : ∀ iA iB, Env [(RL0_at iA iB).σ, .bool] → ℕ,
                (∀ iA iB, CompXBSum A E0 EC0 (RL0_at iA iB).finish (XF iA iB)) ∧
                ∀ rem s b, rem ≤ fsQ q → Reach0 rem s →
                  XF idA idB (.cons (cast (congrArg Ty.denote (congrArg CostedReduction.σ hAtId.symm)) s)
                    (.cons b .nil)) ≤ fsOtherXMax ℓ n q))))
    (hLay :
      let RL_dyn := AdvLift1 P f (elimDynRed (OpLift P) R_ext)
      LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq E0 EC0 RL_dyn.init) ∧
      LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq E0 EC0 RL_dyn.handle) ∧
      LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq E0 EC0 RL_dyn.finish))
    (hCost :
      RL0.init.cost + 12 * maxLIdsC R_ext.init + 32 ≤ 2 ^ 14 * fsQ q + 2 ^ 28 ∧
      RL0.handle.cost + 12 * maxLIdsC R_ext.handle + 32 ≤ 2 ^ 14 * fsQ q + 2 ^ 28 ∧
      RL0.finish.cost + 12 * maxLIdsC R_ext.finish + 32 ≤ 2 ^ 14 * fsQ q + 2 ^ 28)
    (hFits :
      compFitsW w (aEnc ℓ Pt) A RL0.init (.cons () .nil) ∧
      (∀ rem t s, rem < fsQ q → slotQIn (Pt := Pt) ℓ w n t → Reach0 (rem + 1) s →
        compFitsW w (aEnc ℓ Pt) A RL0.handle (.cons s (.cons ((SlotCd ℓ Pt).qenc t) .nil))) ∧
      (∀ rem s b, rem ≤ fsQ q → Reach0 rem s →
        compFitsW w (aEnc ℓ Pt) A RL0.finish (.cons s (.cons b .nil))))
    (hReach :
      (∀ v ∈ gsupp (AdvPadI P W I_src f) A (wireEval RL0.init (.cons () .nil)), Reach0 (fsQ q) v.2) ∧
      (∀ rem s, rem < fsQ q → Reach0 (rem + 1) s → ∀ t, slotQIn (Pt := Pt) ℓ w n t →
        ∀ v ∈ gsupp (AdvPadI P W I_src f) A
          (wireEval RL0.handle (.cons s (.cons ((SlotCd ℓ Pt).qenc t) .nil))), Reach0 rem v.2))
    (hResp :
      (∀ rem t s, rem < fsQ q → slotQIn (Pt := Pt) ℓ w n t → Reach0 (rem + 1) s →
        ∀ v ∈ gsupp (AdvPadI P W I_src f) A
          (wireEval RL0.handle (.cons s (.cons ((SlotCd ℓ Pt).qenc t) .nil))), SlotRespOK ℓ t v.1) ∨
      (∀ rem t s, rem < fsQ q → slotQIn (Pt := Pt) ℓ w n t → Reach0 (rem + 1) s →
        ∀ v ∈ gsupp (AdvPadI P W I_src f) A
          (wireEval RL0.handle (.cons s (.cons ((SlotCd ℓ Pt).qenc t) .nil))), SlotLenOK ℓ t v.1))
    (hQFit :
      (∀ g x, Q g x ↔ g.isLeft = true) ∨
      (compQFit A Q RL0.init (.cons () .nil) ∧
       (∀ rem t s, rem < fsQ q → slotQIn (Pt := Pt) ℓ w n t → Reach0 (rem + 1) s →
         compQFit A Q RL0.handle (.cons s (.cons ((SlotCd ℓ Pt).qenc t) .nil))) ∧
       (∀ rem s b, rem ≤ fsQ q → Reach0 rem s →
         compQFit A Q RL0.finish (.cons s (.cons b .nil)))))
    (hdflt : ∀ g x', Q g x' → A g x' ((AdvPadI P W I_src f).dec g x'
      (advDflt ℓ Pt W ((AdvPadI P W I_src f).enc g x'))))
    (hPrim : ∀ o x' v, fsCovPrimAns ℓ Pt n o v → A (.inl (.inl o)) x' v)
    (hQ_r : ∀ g x, Q (.inr g) x → False)
    (hChal : ∀ (g₀ : (reSampI I_src f).Tag) x', Q (.inl (.inr (.inr g₀))) x' →
      ∀ y, WF (hI.toQ g₀ x') y → A (.inl (.inr (.inr g₀))) x' (hI.ansBack g₀ x' y))
    (hqOut : R_stat.totalQueries (fun _ => 1) (fun _ => 0) (fsQ q) ≤ fsQ q)
    (hcc : R_stat.totalCost (fsQ q) ≤ fsBud q qep) :
    let RL_dyn := AdvLift1 P f (elimDynRed (OpLift P) R_ext)
    DynFsAdv1SimW P WF hI (gameOf (SlotG Pt ℓ)) (sessionClassesAbs Pt ℓ w n q).slot
      idA idB w (fsQ q) (fsQ q) (fsBud q qep)
      (slotNativeCode hWin P q n E0 EC0 RL_dyn)
      (reSampR f (elimDynRed (OpLift P) R_ext)) (reSampR f R_stat) := by
  subst hInst; subst hRL0; rcases R_ext with ⟨σ, cI, cH, cF⟩; intro RL_dyn
  let hw0 := hwOf hWin
  let C := P.C; let encT := P.encT; let I_R := reSampI I_src f; let I_pad := AdvPadI P W I_src f
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtF
  have hwB : 23 * w + 30 ≤ 128 * 35 := by have := hWin.2; omega
  let _ := padDomCodec ℓ Pt C encT W I_R hI; let _ := padPairCodec ℓ Pt C encT W I_R hI
  let Q_in := slotQIn (Pt := Pt) ℓ w n; let emb := pureOpEmbFs ℓ Pt C encT
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W; let tbl := fsTblAdv ℓ Pt C encT W
  let Rt := padRestL ℓ Pt W fsCov
  let RL0 := AdvLift1 P f (instDynRed (pureOpLiftFs ℓ Pt C encT) idA idB ⟨σ, cI, cH, cF⟩)
  have hTrI := elimDynInit_transfer emb hWin I_src f Emb tbl (fsTblAdv_pure_false W) Rt
    A Q hFin E0 EC0 idA idB cI ()
  have hTrS := fun s qv => elimDynHandle_transfer emb hWin I_src f Emb tbl (fsTblAdv_pure_false W)
    Rt A Q hFin E0 EC0 idA idB cH s qv
  have hTrF := fun s b => elimDynFinish1_transfer emb hWin I_src f Emb tbl (fsTblAdv_pure_false W)
    Rt A Q hFin E0 EC0 idA idB cF s b
  have hEv1 := liftPadC_elimDyn1_eval emb I_src f Emb tbl (fsTblAdv_pure_false W) Rt idA idB cI cH cF
  have hEvalEq : ∀ Adv, RL_dyn.eval Adv ((idA, idB), ()) = RL0.eval Adv () := fun Adv =>
    costedRed_eval_of_phase_map RL_dyn RL0 (fun s => (s, (idA, idB))) ((idA, idB), ()) ()
      (hEv1.1 ()) hEv1.2.1 hEv1.2.2 Adv
  let ReachD : ℕ → RL_dyn.σ.denote → Prop := fun rem sd => Reach0 rem sd.1 ∧ sd.2 = (idA, idB)
  have hSumXB :
      (RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) A E0 EC0 RL_dyn ∧
        exactX A E0 EC0 RL_dyn.init (.cons ((idA, idB), ()) .nil) ≤ fsOtherXMax ℓ n q ∧
        (∀ rem t sd, rem < fsQ q → Q_in t → ReachD (rem + 1) sd →
          exactX A E0 EC0 RL_dyn.handle (.cons sd (.cons ((SlotCd ℓ Pt).qenc t) .nil)) ≤
            fsOtherXMax ℓ n q) ∧
        (∀ rem sd b, rem ≤ fsQ q → ReachD rem sd →
          exactX A E0 EC0 RL_dyn.finish (.cons sd (.cons b .nil)) ≤ fsOtherXMax ℓ n q)) ∨
      (RedGenOK1Sum 35 w RAMMacros.none (aEnc ℓ Pt) A E0 EC0 RL_dyn ∧
        (∃ XI, CompXBSum A E0 EC0 RL_dyn.init XI ∧ XI (.cons ((idA, idB), ()) .nil) ≤ fsOtherXMax ℓ n q) ∧
        (∃ XS, CompXBSum A E0 EC0 RL_dyn.handle XS ∧
          ∀ rem t sd, rem < fsQ q → Q_in t → ReachD (rem + 1) sd →
            XS (.cons sd (.cons ((SlotCd ℓ Pt).qenc t) .nil)) ≤ fsOtherXMax ℓ n q) ∧
        (∃ XF, CompXBSum A E0 EC0 RL_dyn.finish XF ∧
          ∀ rem sd b, rem ≤ fsQ q → ReachD rem sd →
            XF (.cons sd (.cons b .nil)) ≤ fsOtherXMax ℓ n q)) := by
    rcases hGenX with ⟨hG, hXI_le, hXS_le, hXF_le⟩ | ⟨hG, RL0_at, hRL0_at, hAtId, hI, hS, hF⟩
    · exact Or.inl ⟨hG, hTrI.exactX.trans hXI_le,
        by rintro rem t ⟨s, _⟩ hrem hQt ⟨hR, rfl⟩
           exact (hTrS s _).exactX.trans (hXS_le rem t s hrem hQt hR),
        by rintro rem ⟨s, _⟩ b hrem ⟨hR, rfl⟩
           exact (hTrF s b).exactX.trans (hXF_le rem s b hrem hR)⟩
    · refine Or.inr ⟨hG, ?_, ?_, ?_⟩
      · rcases hI with hI_ex | ⟨hNoI, XI, hXI, hXI_le⟩
        · exact ⟨_, CompXBSum.of_compXB (compXB_exactX A E0 EC0 hFin RL_dyn.init),
            hTrI.exactX.trans hI_ex⟩
        · exact ⟨_, hTrI.xbSum hNoI XI (fun iA iB => compXBSum_red_init_of_eq (hRL0_at iA iB) (hXI iA iB)),
            hXI_le⟩
      · obtain ⟨hNoS, XS, hXS, hXS_le⟩ := hS
        have hXS' := fun iA iB => compXBSum_red_handle_of_eq (hRL0_at iA iB) (hXS iA iB)
        refine ⟨_, (hTrS sDflt (tyDflt encT (SlotCd ℓ Pt).Q rfl)).xbSum hNoS
            (fun iA iB => (hXS' iA iB).choose) (fun iA iB => (hXS' iA iB).choose_spec.1), ?_⟩
        rintro rem t ⟨s, _⟩ hrem hQt ⟨hR, rfl⟩
        change (hXS' idA idB).choose (.cons s (.cons ((SlotCd ℓ Pt).qenc t) .nil)) ≤ _
        rw [(hXS' idA idB).choose_spec.2 s _]
        exact hXS_le rem t s hrem hQt hR
      · rcases hF with hF_ex | ⟨hNoF, XF, hXF, hXF_le⟩
        · exact ⟨_, CompXBSum.of_compXB (compXB_exactX A E0 EC0 hFin RL_dyn.finish),
            by rintro rem ⟨s, _⟩ b hrem ⟨hR, rfl⟩
               exact (hTrF s b).exactX.trans (hF_ex rem s b hrem hR)⟩
        · have hXF' := fun iA iB => compXBSum_red_finish_of_eq (hRL0_at iA iB) (hXF iA iB)
          refine ⟨_, (hTrF sDflt false).xbSum hNoF
              (fun iA iB => (hXF' iA iB).choose) (fun iA iB => (hXF' iA iB).choose_spec.1), ?_⟩
          rintro rem ⟨s, _⟩ b hrem ⟨hR, rfl⟩
          change (hXF' idA idB).choose (.cons s (.cons b .nil)) ≤ _
          rw [(hXF' idA idB).choose_spec.2 s b]
          exact hXF_le rem s b hrem hR
  have ⟨hlI, hlS, hlF⟩ :
      (∀ offs dst o, ((compileComp w E0 EC0 RL_dyn.init) offs dst o).length = compLen E0 EC0
        RL_dyn.init) ∧
      (∀ offs dst o, ((compileComp w E0 EC0 RL_dyn.handle) offs dst o).length = compLen E0 EC0
        RL_dyn.handle) ∧
      (∀ offs dst o, ((compileComp w E0 EC0 RL_dyn.finish) offs dst o).length = compLen E0 EC0
        RL_dyn.finish) := by
    rcases hSumXB with ⟨hG, _, _, _⟩ | ⟨hG, ⟨_, hXI, _⟩, ⟨_, hXS, _⟩, ⟨_, hXF, _⟩⟩
    · exact ⟨(hG.init (compXB_exactX A E0 EC0 hFin RL_dyn.init)).1,
        (hG.handle (compXB_exactX A E0 EC0 hFin RL_dyn.handle)).1,
        (hG.finish (compXB_exactX A E0 EC0 hFin RL_dyn.finish)).1⟩
    · exact ⟨(hG.init hXI).1, (hG.handle hXS).1, (hG.finish hXF).1⟩
  have hQAdm := adm_noTbl _ (slotQ_adm (ℓ := ℓ) (Pt := Pt))
  let qDes := phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw0 (SlotCd ℓ Pt).Q hQAdm
  let qDesLen := phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 (SlotCd ℓ Pt).Q hQAdm
  let hqD := phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw0 (SlotCd ℓ Pt).Q hQAdm
  let rSer : TSerI w (aEnc ℓ Pt) regQ (SlotCd ℓ Pt).R [] ⊕
      TSerI w (aEnc ℓ Pt) regQ (fsaeadPubCodec ℓ Pt).R [] := .inl (slotRTSer (ℓ := ℓ) (Pt := Pt) w)
  have hTD16 : 2 ^ 16 ≤ fsOtherTD ℓ n := by unfold fsOtherTD; omega
  have hTD17 : 2 ^ 17 ≤ fsOtherTD ℓ n := by unfold fsOtherTD; omega
  have hTS10 : 2 ^ 10 ≤ fsOtherTS ℓ q := by unfold fsOtherTS; omega
  let rcS := nativeRC E0 EC0 RL_dyn (dynFsSlotCC ℓ Pt w hw0 n q) (fsFB ℓ n) (fsHB ℓ n) fsDst
    (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q)
  let wsS := (advWire ℓ Pt W (gameOf (SlotG Pt ℓ))
    (dId, ()) ()).withBridge (wireBridgeT I_pad)
  have hdesI := desInit_dynOneStage hI (gameOf (SlotG Pt ℓ)) hWin E0 EC0 RL_dyn qDes qDesLen hqD
    rSer (fsOtherTD ℓ n) (fsOtherTS ℓ q) (fsOtherXMax ℓ n q) hPtEq hℓ hW hTD17 idA idB
  have hdesS := desStep_slot hI hWin hPtEq hℓ hW E0 EC0 (toUnitInRed (dUnitE C encT) RL_dyn)
  have hdesF := desFin_oneStage hI (gameOf (SlotG Pt ℓ)) hWin hPtEq hℓ hW E0 EC0
    (toUnitInRed (dUnitE C encT) RL_dyn) qDes qDesLen hqD rSer (fsOtherTD ℓ n) (fsOtherTS ℓ q)
    (fsOtherXMax ℓ n q) hTD16
  have hserI := serInit_dynOneStage (n := n) (q := q) hI (gameOf (SlotG Pt ℓ)) hWin E0 EC0 RL_dyn
    qDes qDesLen hqD rSer (fsOtherTD ℓ n) (fsOtherTS ℓ q) (fsOtherXMax ℓ n q) hTS10 hlI
  have hserS : ∀ (rem : ℕ) (t : (SlotG Pt ℓ).Domain) (sd : RL_dyn.σ.denote),
      rem < fsQ q → Q_in t → ReachD (rem + 1) sd →
      ∃ (P_out : (SlotCd ℓ Pt).R.denote → Prop) (Out : List Bool → (SlotCd ℓ Pt).R.denote → Prop),
        (∀ v ∈ gsupp I_pad A (wireEval RL_dyn.handle (.cons sd (.cons ((SlotCd ℓ Pt).qenc t)
          .nil))), P_out v.1) ∧
        Computational.Proofs.WordRAM.Session.SpkExtCode.SerNatOKP (spec := wireSpec
          I_pad) w RAMMacros.none
          (aEnc ℓ Pt) (compilePhase w E0 EC0 rcS.step RL_dyn.handle)
          ((dynFsSlotCC ℓ Pt w hw0 n q).desLen (SlotCd ℓ Pt).Q + 5 +
            compLen E0 EC0 RL_dyn.handle + 7 + 2)
          ((dynFsSlotCC ℓ Pt w hw0 n q).serLen (SlotCd ℓ Pt).R) (fsHB ℓ n)
          (Computational.Proofs.WordRAM.Compile.Phase.Hmax (fsHB ℓ n) (fsDelta ℓ n q) (fsQ q))
          (dynFsSlotCC ℓ Pt w hw0 n q).tS (SlotCd ℓ Pt).R P_out
          (fun c => Compile.Interface.Repr w (aEnc ℓ Pt) (fsHB ℓ n) (c.data.regs Compile.Interface.regHp)
            c.data.mem (SlotCd ℓ Pt).Q ((SlotCd ℓ Pt).qenc t) (c.data.mem (fsFB ℓ n + 1))) Out ∧
        ∀ bs v, v ∈ gsupp I_pad A (wireEval RL_dyn.handle (.cons sd (.cons ((SlotCd ℓ Pt).qenc t) .nil))) →
          Out bs v.1 → wsS.game.decR t bs = (SlotCd ℓ Pt).rdec t v.1 := by
    rintro rem t ⟨s, _⟩ hrem hQt ⟨hR, rfl⟩
    have hTrans : ∀ {P0 : (SlotCd ℓ Pt).R.denote → Prop},
        (∀ v ∈ gsupp I_pad A (wireEval RL0.handle (.cons s (.cons ((SlotCd ℓ Pt).qenc t) .nil))), P0 v.1) →
        ∀ v ∈ gsupp I_pad A (wireEval RL_dyn.handle (.cons (s, (idA,
          idB)) (.cons ((SlotCd ℓ Pt).qenc t) .nil))),
          P0 v.1 := fun hP v hv => by
      rcases (hTrS s ((SlotCd ℓ Pt).qenc t)).gsupp ▸ hv with ⟨⟨r0, s0⟩, hm0, rfl⟩
      exact hP (r0, s0) hm0
    rcases hResp with hRespOK | hLenOK
    · exact serStep_slot_of_respOK hI hWin hPtL A E0 EC0 (toUnitInRed (dUnitE C encT) RL_dyn) hlS
        t (s, (idA, idB)) (hTrans (hRespOK rem t s hrem hQt hR))
    · have hpost := hTrans (hLenOK rem t s hrem hQt hR)
      rcases t with ⟨a, m⟩ | ⟨a, c⟩
      · obtain ⟨hSer, hDec⟩ := FsSimLWireBase.serStep_slot_inl hI hWin hPtL E0 EC0
          (toUnitInRed (dUnitE C encT) RL_dyn) hlS a m (Δ := fsDelta ℓ n q) (n := n) (q := q)
        exact ⟨_, _, hpost, hSer, fun bs v hv hO => hDec bs v.1 (hpost v hv) hO⟩
      · obtain ⟨hSer, hDec⟩ := FsSimLWireBase.serStep_slot_inr hI hWin hPtL E0 EC0
          (toUnitInRed (dUnitE C encT) RL_dyn) hlS a c (Δ := fsDelta ℓ n q) (n := n) (q := q)
        exact ⟨_, _, hpost, hSer, fun bs v hv hO => hDec bs v.1 (hpost v hv) hO⟩
  have hserF0 := serFin_oneStage (n := n) (q := q) hI (gameOf (SlotG Pt ℓ)) hWin A E0 EC0
    (toUnitInRed (dUnitE C encT) RL_dyn) qDes qDesLen hqD rSer (fsOtherTD ℓ n) (fsOtherTS ℓ q)
    (fsOtherXMax ℓ n q) hTS10 hlF
  have hΔI := fsOther_delta_of_cost_le (ℓ := ℓ) (n := n) (q := q) (hTrI.cost.trans hCost.1)
  have hΔS := fsOther_delta_of_cost_le (ℓ := ℓ) (n := n) (q := q)
    ((hTrS sDflt (tyDflt encT (SlotCd ℓ Pt).Q rfl)).cost.trans hCost.2.1)
  have hΔF := fsOther_delta_of_cost_le (ℓ := ℓ) (n := n) (q := q) ((hTrF sDflt false).cost.trans hCost.2.2)
  have hFitsI' := hTrI.fits ⟨trivial, trivial⟩ hFits.1
  have hFitsS' : ∀ rem t (snap : RAMSnapshot numRegs) (sd : RL_dyn.σ.denote), rem < fsQ q → Q_in t →
      InvN w (aEnc ℓ Pt) (fsHB ℓ n) (fsDelta ℓ n q) (fsQ q) RL_dyn.σ (rem + 1) snap sd →
      ReachD (rem + 1) sd →
      compFitsW w (aEnc ℓ Pt) A RL_dyn.handle (.cons sd (.cons ((SlotCd ℓ Pt).qenc t) .nil)) := by
    rintro rem t _ ⟨s, _⟩ hrem hQt _ ⟨hR, rfl⟩
    exact (hTrS s ((SlotCd ℓ Pt).qenc t)).fits
      ⟨hReach0_fit _ _ hR, valFitsW_slotQenc hWin hℓ hW t hQt.1 hQt.2, trivial⟩
      (hFits.2.1 rem t s hrem hQt hR)
  have hFitsF' : ∀ rem (snap : RAMSnapshot numRegs) (sd : RL_dyn.σ.denote) (b : Bool), rem ≤ fsQ q →
      InvN w (aEnc ℓ Pt) (fsHB ℓ n) (fsDelta ℓ n q) (fsQ q) RL_dyn.σ rem snap sd → ReachD rem sd →
      compFitsW w (aEnc ℓ Pt) A RL_dyn.finish (.cons sd (.cons b .nil)) := by
    rintro rem _ ⟨s, _⟩ b hrem _ ⟨hR, rfl⟩
    exact (hTrF s b).fits ⟨hReach0_fit _ _ hR, trivial, trivial⟩ (hFits.2.2 rem s b hrem hR)
  have hReachI' : ∀ v ∈ gsupp I_pad A (wireEval RL_dyn.init (.cons ((idA, idB), ()) .nil)),
      ReachD (fsQ q) v.2 := fun v hv => by
    rcases hTrI.gsupp ▸ hv with ⟨⟨r0, s0⟩, hm0, rfl⟩; exact ⟨hReach.1 (r0, s0) hm0, rfl⟩
  have hReachS' : ∀ rem (sd : RL_dyn.σ.denote), rem < fsQ q → ReachD (rem + 1) sd →
      ∀ t, Q_in t →
        ∀ v ∈ gsupp I_pad A (wireEval RL_dyn.handle (.cons sd (.cons ((SlotCd ℓ Pt).qenc t) .nil))),
          ReachD rem v.2 := by
    rintro rem ⟨s, _⟩ hrem ⟨hR, rfl⟩ t hQt v hv
    rcases (hTrS s ((SlotCd ℓ Pt).qenc t)).gsupp ▸ hv with ⟨⟨r0, s0⟩, hm0, rfl⟩
    exact ⟨hReach.2 rem s hrem hR t hQt (r0, s0) hm0, rfl⟩
  have hW_fs := hmax_fs_fits (tS := fsOtherTS ℓ q) hWin hℓ hW
    (Nat.add_le_add_right (Nat.le_add_left _ (220 * n)) _)
  have hRBG : RedHolesRBG 35 w RAMMacros.none (aEnc ℓ Pt) A Q_in E0 EC0 RL_dyn rcS wsS
      (fun step snap sd => InvN w (aEnc ℓ Pt) (fsHB ℓ n) (fsDelta ℓ n q) (fsQ q) RL_dyn.σ step snap sd)
      ReachD ((idA, idB), ()) (fsQ q) := by
    rcases hSumXB with ⟨hG, hXI_le, hXS_le, hXF_le⟩ |
        ⟨hG, ⟨XI, hXI, hXI_le⟩, ⟨XS, hXS, hXS_le⟩, ⟨XF, hXF, hXF_le⟩⟩
    · exact RedHolesRBG.ofRB (NatCodecHolesRB.toRB
        { hw0 := hw0, extOK := hExtOK, gen := fun _ _ => hG
          xInit := ⟨_, compXB_exactX A E0 EC0 hFin RL_dyn.init, hXI_le⟩
          xStep := ⟨_, compXB_exactX A E0 EC0 hFin RL_dyn.handle,
            fun r t _ sd hr hq _ hR => hXS_le r t sd hr hq hR⟩
          xFin := ⟨_, compXB_exactX A E0 EC0 hFin RL_dyn.finish,
            fun r _ sd b hr _ hR => hXF_le r sd b hr hR⟩
          layInit := hLay.1, layStep := hLay.2.1, layFin := hLay.2.2, width := hW_fs
          ΔInit := hΔI, ΔStep := hΔS, ΔFin := hΔF, desInit := hdesI, desStep := hdesS
          desFin := hdesF, serInit := hserI, serStep := hserS
          serFin := fun _ _ _ _ _ => let ⟨P_out, Out, hP, hSer, hDec⟩ := hserF0
            ⟨P_out, Out, fun v _ => hP v, hSer, fun bs v _ hO => hDec bs v hO⟩
          fitsInit := hFitsI', fitsStep := hFitsS', fitsFin := hFitsF'
          reachInit := hReachI', reachStep := hReachS' } (by decide) hwB)
    · exact NatCodecHolesRBSum.toRBG
        { hw0 := hw0, extOK := hExtOK, gen := fun _ _ => hG, xInit := ⟨XI, hXI, hXI_le⟩
          xStep := ⟨XS, hXS, fun r t _ sd hr hq _ hR => hXS_le r t sd hr hq hR⟩
          xFin := ⟨XF, hXF, fun r _ sd b hr _ hR => hXF_le r sd b hr hR⟩
          layInit := hLay.1, layStep := hLay.2.1, layFin := hLay.2.2, width := hW_fs
          ΔInit := hΔI, ΔStep := hΔS, ΔFin := hΔF, desInit := hdesI, desStep := hdesS
          desFin := hdesF, serInit := hserI, serStep := hserS
          serFin := fun _ _ _ _ _ => let ⟨P_out, Out, hP, hSer, hDec⟩ := hserF0
            ⟨P_out, Out, fun v _ => hP v, hSer, fun bs v _ hO => hDec bs v hO⟩
          fitsInit := hFitsI', fitsStep := hFitsS', fitsFin := hFitsF'
          reachInit := hReachI', reachStep := hReachS' } (by decide) hwB
  have ⟨hQI', hQS', hQF'⟩ :
      compQFit A Q RL_dyn.init (.cons ((idA, idB), ()) .nil) ∧
      (∀ rem t sd, rem < fsQ q → Q_in t → ReachD (rem + 1) sd →
        compQFit A Q RL_dyn.handle (.cons sd (.cons ((SlotCd ℓ Pt).qenc t) .nil))) ∧
      (∀ rem sd b, rem ≤ fsQ q → ReachD rem sd →
        compQFit A Q RL_dyn.finish (.cons sd (.cons b .nil))) := by
    rcases hQFit with hIsoL | ⟨hI0, hS0, hF0⟩
    · have hQr := redQueriesIn_isLeft (W := W)
        (reSampR f (elimDynRed (pureOpLiftFs ℓ Pt C encT) ⟨σ, cI, cH, cF⟩))
      rw [show Q = fun g' _ => g'.isLeft = true from
        funext fun g' => funext fun x' => propext (hIsoL g' x')]
      exact ⟨compQFit_of_queriesIn _ _ hQr.init,
        fun _ _ _ _ _ _ => compQFit_of_queriesIn _ _ hQr.handle,
        fun _ _ _ _ _ => compQFit_of_queriesIn _ _ hQr.finish⟩
    · exact ⟨hTrI.qfit hI0,
        by rintro rem t ⟨s, _⟩ hrem hQt ⟨hR, rfl⟩; exact (hTrS s _).qfit (hS0 rem t s hrem hQt hR),
        by rintro rem ⟨s, _⟩ b hrem ⟨hR, rfl⟩; exact (hTrF s b).qfit (hF0 rem s b hrem hR)⟩
  refine ⟨(by decide : 28 ≤ 35), hwB, hEvalEq,
    ⟨aEnc ℓ Pt, A, Q_in, Q,
     fun step snap sd => InvN w (aEnc ℓ Pt) (fsHB ℓ n) (fsDelta ℓ n q) (fsQ q) RL_dyn.σ step snap sd,
     ReachD, hRBG, hQI', hQS', hQF', hdflt,
     fun o x' _ u hu => hPrim o x' _ (fsCovPrimAns_simAdv hℓ P W o x' u hu),
     fun r x' h _ _ => (hQ_r r x' h).elim, hChal, fun X hX => ?_⟩⟩
  obtain ⟨hQ, hG⟩ := slotClass_unpack hX
  exact ⟨hQ, hG, liftRed_advCls_queryBound (I := I_R) _ (fsTblAdv_one_le_cost P.C P.encT _)
    (fsTblAdv_advCls0_false P.C P.encT _) hfwdU
    (reSampR f (instDynRed (pureOpLiftFs ℓ Pt C encT) idA idB ⟨σ, cI, cH, cF⟩))
    (reSampR_totalQueries_le f _ hqOut) (reSampR_totalCost_le f _ hcc) (fun _ => X) () (fun _ => hQ)⟩

omit [SampleableType Pt] hPtL hPtF hℓ hW qep q in
private theorem slotTarget_lay
    (R_ext : CostedReduction (dynExtOps (FsOps ℓ Pt P.C P.encT)) (slotOtccaTargetIface ℓ Pt)
      (SlotG Pt ℓ) (SlotCd ℓ Pt) .unit .unit .bool .bool)
    {R_stat : CostedReduction (FsOps ℓ Pt P.C P.encT) (slotOtccaTargetIface ℓ Pt)
      (SlotG Pt ℓ) (SlotCd ℓ Pt) .unit .unit .bool .bool}
    (RL0 : CostedReduction (FsOps ℓ Pt P.C P.encT)
      (AdvPadI P (SlotG Pt ℓ) (slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w (hwOf hWin)))
      (SlotG Pt ℓ) (SlotCd ℓ Pt) .unit .unit .bool .bool)
    (hInst : instDynRed (OpLift P) idA idB R_ext = R_stat)
    (hRL0 : RL0 = AdvLift1 P (fsSampFn ℓ Pt w (hwOf hWin)) R_stat)
    (hNo : noLIdsC R_ext.init = true ∧ noLIdsC R_ext.handle = true ∧ noLIdsC R_ext.finish = true)
    {nI nE nD nF : ℕ} {encArm decArm}
    (hNI : compNodes RL0.init ≤ nI)
    (hCase : RL0.handle = .caseSum (.var (.succ .zero)) encArm decArm)
    (hNE : compNodes encArm ≤ nE) (hND : compNodes decArm ≤ nD)
    (hNF : compNodes RL0.finish ≤ nF)
    (hb : 7 * nI + 32 ≤ 32764 ∧ 7 * nE + 3 ≤ 25000 ∧ 7 * nD + 3 ≤ 25000 ∧ 7 * nF + 32 ≤ 32764) :
    let hw0 := hwOf hWin
    let E0 := slotE ℓ Pt P.C P.encT w; let EC0 := slotEC ℓ Pt P.C P.encT w hw0 n
    let RL := AdvLift1 P (fsSampFn ℓ Pt w hw0) (elimDynRed (OpLift P) R_ext)
    LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq E0 EC0 RL.init) ∧
    LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq E0 EC0 RL.handle) ∧
    LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq E0 EC0 RL.finish) := by
  subst hInst; subst hRL0
  intro hw0 E0 EC0 RL; let C := P.C; let encT := P.encT; have hw64 : 64 ≤ w := hWin.1
  let hI := slotOtccaWireSurjR ℓ Pt w hw0; let I_R := slotOtccaTargetIfaceR ℓ Pt w hw0
  let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) I_R hI
  let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) I_R hI
  have hReqPh := compReq_elimDynPhases_fs_le_gen hw64 C encT true (slotOtccaTargetIface ℓ Pt)
    (fsSampFn ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
    (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (fsTblAdv_pure_false (SlotG Pt ℓ))
    (padRestL ℓ Pt (SlotG Pt ℓ) fsCov) (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) w hw0)
    (slotOtccaQC ℓ Pt C encT w hw0 n) idA idB
  have hExtR := fsEMF_extR7 (Pt := Pt) (ℓ := ℓ) hw64 C encT
  have hExtRC := slotEC_extRC7 (Pt := Pt) (ℓ := ℓ) (n := n) hw0 C encT
  have hDynPh := elimDynRed_liftPad_phases (SlotG Pt ℓ) (fsSampFn ℓ Pt w hw0) R_ext
  refine ⟨by dsimp only [E0, slotE, EC0, slotEC]
             exact lay_of_elim_nodes _ _ hExtR hExtRC hDynPh.1 (hReqPh.1 R_ext.init hNo.1) rfl hNI hb.1,
    layoutOK_of_compReq_le <| by
      rw [hDynPh.2.1]; dsimp only [E0, slotE, EC0, slotEC]
      exact ((hReqPh.2.1 R_ext.handle hNo.2.1).trans (Nat.add_le_add_right
        (slot_handle_compReq_of_caseSum (n := n) hw64 hw0 C encT hNE hND hCase ⟨hb.2.1,
          hb.2.2.1⟩) 32)).trans
        (by decide),
    by dsimp only [E0, slotE, EC0, slotEC]
       exact lay_of_elim_nodes _ _ hExtR hExtRC hDynPh.2.2 (hReqPh.2.2.1 R_ext.finish
         hNo.2.2) rfl hNF hb.2.2.2⟩

private theorem dynSlotSaltRed_simW (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (j : ℕ) (hj : j < fsSlotCount (fsQ q)) :
    let hw0 := hwOf hWin; let m := slotToHybridHopIndex (fsQ q) j
    let cd := dynFsCompileCodeInst ℓ Pt P.C P.encT w hw0 n q
    let R0 := fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT (idsOf idA idB) (fsQ q)
    DynFsAdv1SimW P (fsWF_slot Pt ℓ w) (slotOtccaWireSurjR ℓ Pt w hw0) (gameOf (SlotG Pt ℓ))
      (sessionClassesAbs Pt ℓ w n q).slot idA idB w (fsQ q) (fsQ q)
      (fsBud q qep) (cd.slotSaltRed m)
      (reSampR (fsSampFn ℓ Pt w hw0) (dynFsSlotSaltRed (Pt := Pt) ℓ P.C P.encT (fsQ q) m))
      (reSampR (fsSampFn ℓ Pt w hw0) (R0.slotSaltRed m)) := by
  intro hw0 m cd R0; let C := P.C; let encT := P.encT; obtain ⟨hPtLe, hPtEq⟩ := ptBitsOf_spec hPtF
  have hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1) := slotToHybridHopIndex_le (fsQ q) j hj
  obtain ⟨hqR32, hk32, hN64, hxInitCap, _, _, _, _, _, _⟩ :=
    slotSalt_arith_side (ℓ := ℓ) (n := n) (q := q) (m := m) hq32 hm_le
  let hI := slotOtccaWireSurjR ℓ Pt w hw0; let I_R := slotOtccaTargetIfaceR ℓ Pt w hw0
  let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) I_R hI
  let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) I_R hI
  let A := fsSlotPadA ℓ Pt C encT w hw0 n; let E0 := slotE ℓ Pt C encT w
  let EC0 := slotEC ℓ Pt C encT w hw0 n; let R_ext := fsSlotSaltRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q) m
  let RL0 := slotSaltRL0 ℓ w hw0 C idA idB encT q m
  let RL_dyn := AdvLift1 P (fsSampFn ℓ Pt w hw0) (elimDynRed (pureOpLiftFs ℓ Pt C encT) R_ext)
  have hRExt_eq : dynFsSlotSaltRedExt (Pt := Pt) ℓ C encT (fsQ q) m = R_ext := by
    unfold dynFsSlotSaltRedExt; simp only [hℓ, hm_le, and_self, ↓reduceIte]; rfl
  have hRD_eq : dynFsSlotSaltRed (Pt := Pt) ℓ P.C P.encT (fsQ q) m =
      elimDynRed (pureOpLiftFs ℓ Pt C encT) R_ext := by
    dsimp only [dynFsSlotSaltRed, C, encT]; rw [hRExt_eq]
  have hcd_eq : cd.slotSaltRed m = slotNativeCode hWin P q n E0 EC0 RL_dyn := by
    dsimp only [cd, dynFsCompileCodeInst, slotNativeCode, E0, slotE, EC0, slotEC, RL_dyn, C, encT]
    rw [hRD_eq]
  have hGen0 := dynSlotSaltRed_gen_session (qep := qep) hWin hPtL hPtF C encT hℓ hW m
  rw [hRD_eq] at hGen0
  have hR0_eq : R0.slotSaltRed m = fsSlotSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q) m := by
    simp only [R0, C, encT, fsCostedRedsInst, hℓ, hm_le, and_self, ↓reduceIte]
  rw [hcd_eq, hRD_eq, hR0_eq]
  have hInst_eq : instDynRed (pureOpLiftFs ℓ Pt C encT) idA idB R_ext =
      fsSlotSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q) m :=
    (congrArg _ hRExt_eq.symm).trans ((dynFsSlotSaltRedExt_inst_fs ℓ C encT idA idB (fsQ q)
      m).trans hR0_eq)
  have hNo := (slotAndLSalt_noLIds (Pt := Pt) (ℓ := ℓ) C encT (fsQ q) m).1
  have hL0 := And.intro (maxLIdsC_eq_zero_of_noLIds R_ext.init hNo.1)
    (And.intro (maxLIdsC_eq_zero_of_noLIds R_ext.handle hNo.2.1)
      (maxLIdsC_eq_zero_of_noLIds R_ext.finish hNo.2.2))
  have hInitOK : SessOK w (aEnc ℓ Pt) A (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env [.unit] => ρ = .cons () .nil) RL0.init
      (fun _ y => SlotSaltReach (fsQ q) (fsQ q) y.2) (6 + slotSaltNInit (fsQ q) m * 6) :=
    sessOK_of_eq hw0 C encT (slotSalt_hInitEq hw0 C idA idB encT q m)
      (slotLiftC_slotSaltInitC_ok (Pt := Pt) (ℓ := ℓ) (n := n) hWin hw0 C encT (idsOf idA idB)
        (slotSaltNInit (fsQ q) m) (fsQ q) hN64 (Γ := [.unit]))
  have hStepOK : ∀ rem t (s : RL0.σ.denote), slotQIn (Pt := Pt) ℓ w n t →
      slotSaltReach w (fsQ q) (rem + 1) s →
      SessOK w (aEnc ℓ Pt) A (slotSiteD ℓ Pt C encT w hw0 n)
        (fun ρ : Env [RL0.σ, (SlotCd ℓ Pt).Q] =>
          ρ = .cons s (.cons ((SlotCd ℓ Pt).qenc t) .nil))
        RL0.handle (fun _ y => SlotSaltReach (fsQ q) rem y.2 ∧ SlotRespOK ℓ t y.1)
        (340 * sessQueryMaxSlot ℓ n + 40000 * ℓ + fsQ q * 2 ^ 16 + 2 ^ 30) := fun rem t s hQt hR =>
    sessOK_of_eq hw0 C encT (slotSalt_hHandleEq hw0 C idA idB encT q m)
      (slotSaltRed_handle_sessOK hWin hw0 hPtLe hPtEq hℓ hW C encT (idsOf idA idB)
        (m / 2) (fsQ q) rem hk32 hqR32 hR.1 t hQt.1 s hR.2.2)
  have hFinEq := slotSalt_hFinEq (Pt := Pt) (ℓ := ℓ) hw0 C idA idB encT q m
  have hb := (fsCostedRedsInst_bounds (Pt := Pt) C protoSignalCodec ℓ encT
    (idsOf idA idB) (fsQ q) (qep + 1)).2.2.2.1 j hj
  rw [hR0_eq] at hb
  obtain ⟨hArmE, hArmD⟩ := slotSalt_encDecArm_nodes (Pt := Pt) (ℓ := ℓ) hw0 C encT
    (idsOf idA idB) (fsQ q) (m / 2)
  refine dynSlot1Stage_simW hWin hPtL hPtF P idA idB qep q hℓ hW (fsWF_slot Pt ℓ w)
    (slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0) hI (slotOtccaTargetIface_fwdU ℓ Pt) A
    (slotPadA_gsuppFinite (Pt := Pt) (ℓ := ℓ) (n := n) hw0 hPtL C encT) (fun g' _ => g'.isLeft = true)
    E0 EC0 (fsEMF_extOKOn_false ℓ Pt C encT (atomicSignalMsgParseTbl ℓ Pt w) (by decide))
    R_ext (fsSlotSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q) m) RL0 hInst_eq rfl
    (tyDflt encT R_ext.σ rfl) (slotSaltReach w (fsQ q)) (fun _ _ h => h.2.1)
    (Or.inl ⟨hGen0,
      by rw [hL0.1, Nat.mul_zero, Nat.add_zero]
         exact (exactX_le_dynX_slot (n := n) hw0 C encT RL0.init _).trans
           ((hInitOK.dyn _ rfl ⟨trivial, trivial⟩).trans hxInitCap),
      fun rem t s _ hQt hR => by
        rw [hL0.2.1, Nat.mul_zero, Nat.add_zero]
        exact (exactX_le_dynX_slot (n := n) hw0 C encT RL0.handle _).trans
          (((hStepOK rem t s hQt hR).dyn _ rfl
            ⟨hR.2.1, valFitsW_slotQenc hWin hℓ hW t hQt.1 hQt.2, trivial⟩).trans
            (slotSaltRed_dynX_le_fsOtherXMax ℓ n q hℓ)),
      fun _ s b _ _ => by
        rw [hL0.2.2, Nat.mul_zero, Nat.add_zero]
        exact ((congrArg (fun c => exactX A E0 EC0 c (.cons s (.cons b .nil))) hFinEq).trans rfl).le.trans
          (Nat.zero_le _)⟩)
    (slotTarget_lay hWin P idA idB R_ext RL0 hInst_eq rfl hNo
      (slotSalt_init_nodes (ℓ := ℓ) hw0 C encT (idsOf idA idB) (fsQ q) m)
      ((slotSalt_hHandleEq hw0 C idA idB encT q m).trans
        (slotLiftC_caseSum_qFree (Pt := Pt) (ℓ := ℓ) hw0 C encT (.var (.succ .zero)) _ _ rfl))
      hArmE hArmD (slotSalt_finish_nodes (ℓ := ℓ) hw0 C encT (idsOf idA idB) (fsQ q) m) (by decide))
    (slot1_costs_le (slotSalt_init_cost hw0 hℓ C encT (idsOf idA idB) (fsQ q) m)
      (slotSalt_handle_cost hw0 hℓ C encT (idsOf idA idB) (fsQ q) m hm_le)
      (slotSalt_finish_cost (ℓ := ℓ) hw0 C encT (idsOf idA idB) (fsQ q) m)
      hL0.1.le hL0.2.1.le hL0.2.2.le (by generalize fsQ q = a; omega))
    ⟨hInitOK.fits _ rfl ⟨trivial, trivial⟩,
     fun rem t s _ hQt hR => (hStepOK rem t s hQt hR).fits _ rfl
       ⟨hR.2.1, valFitsW_slotQenc hWin hℓ hW t hQt.1 hQt.2, trivial⟩,
     fun _ s b _ _ => compFitsW_of_eq_ret_var1 A hFinEq s b⟩
    ⟨fun v hv => ⟨le_rfl, (hInitOK.valFitsW rfl ⟨trivial, trivial⟩ hv).2,
       hInitOK.post _ rfl ⟨trivial, trivial⟩ v hv⟩,
     fun rem s _ hR t hQt v hv =>
       let hEnv : EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons ((SlotCd ℓ Pt).qenc t) .nil)) :=
         ⟨hR.2.1, valFitsW_slotQenc hWin hℓ hW t hQt.1 hQt.2, trivial⟩
       ⟨Nat.le_of_succ_le hR.1, ((hStepOK rem t s hQt hR).valFitsW rfl hEnv hv).2,
        ((hStepOK rem t s hQt hR).post _ rfl hEnv v hv).1⟩⟩
    (Or.inl fun rem t s _ hQt hR v hv => ((hStepOK rem t s hQt hR).post _ rfl
      ⟨hR.2.1, valFitsW_slotQenc hWin hℓ hW t hQt.1 hQt.2, trivial⟩ v hv).2)
    (Or.inl fun _ _ => Iff.rfl) (slotPadA_hdflt (ℓ := ℓ) (n := n) hw0 C encT) (fun _ _ _ h => h)
    (fun _ _ h => Bool.noConfusion h)
    (fun g₀ x' _ y hWF => slotPadA_hChal (ℓ := ℓ) (n := n) hw0 C encT g₀ x' trivial y hWF) hb.2.2.1 hb.1

private theorem dynLSaltRed_simW :
    let hw0 := hwOf hWin; let cd := dynFsCompileCodeInst ℓ Pt P.C P.encT w hw0 n q
    let R0 := fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT (idsOf idA idB) (fsQ q)
    DynFsAdv1SimW P (fun _ _ => True) (saltPrfWireSurjR ℓ Pt w hw0) (gameOf (SlotG Pt ℓ))
      (sessionClassesAbs Pt ℓ w n q).slot idA idB w (fsQ q) (fsQ q)
      (fsBud q qep) cd.lSaltRed
      (reSampR (fsSampFn ℓ Pt w hw0) (dynFsLSaltRed (Pt := Pt) ℓ P.C P.encT))
      (reSampR (fsSampFn ℓ Pt w hw0) R0.lSaltRed) := by
  intro hw0 cd R0; let C := P.C; let encT := P.encT; have hw64 : 64 ≤ w := hWin.1
  let hI := saltPrfWireSurjR ℓ Pt w hw0
  let I_src := saltPrfTargetIface ℓ Pt; let I_R := saltPrfTargetIfaceR ℓ Pt w hw0
  let I_pad := saltPadI ℓ Pt C encT w hw0
  let _ := padDomCodec ℓ Pt C encT SaltPrfG I_R hI
  let _ := padPairCodec ℓ Pt C encT SaltPrfG I_R hI
  let A := fsSaltPadA ℓ Pt C encT w hw0 n
  let Q : ∀ g' : I_pad.Tag, (I_pad.dom g').denote → Prop := fun g' _ => g'.isLeft = true
  let E0 := saltE ℓ Pt C encT w; let EC0 := saltEC ℓ Pt C encT w hw0 n
  let R_ext := fsLSaltRedAtomicExt (Pt := Pt) ℓ C encT
  let RL_dyn := AdvLift1 P (fsSampFn ℓ Pt w hw0) (elimDynRed (pureOpLiftFs ℓ Pt C encT) R_ext)
  have hRExt_eq : dynFsLSaltRedExt (Pt := Pt) ℓ C encT = R_ext := by
    unfold dynFsLSaltRedExt; simp only [hℓ, ↓reduceIte]; rfl
  have hRD_eq : dynFsLSaltRed (Pt := Pt) ℓ P.C P.encT = elimDynRed (pureOpLiftFs ℓ Pt C encT) R_ext := by
    dsimp only [dynFsLSaltRed, C, encT]; rw [hRExt_eq]
  have hcd_eq : cd.lSaltRed = slotNativeCode hWin P q n E0 EC0 RL_dyn := by
    dsimp only [cd, dynFsCompileCodeInst, slotNativeCode, E0, saltE, EC0, saltEC, RL_dyn, C, encT, I_R]
    rw [hRD_eq]
  have hGen0 : RedGenOK1Sum 35 w RAMMacros.none (aEnc ℓ Pt) A E0 EC0 RL_dyn := by
    rw [show RL_dyn = fsLiftRest1 ℓ Pt C encT SaltPrfG I_R
        (reSampR (fsSampFn ℓ Pt w hw0) (dynFsLSaltRed (Pt := Pt) ℓ C encT)) from by
      dsimp only [RL_dyn, AdvLift1, I_R, C, encT]; rw [hRD_eq]]
    exact sumInl_gen_of_asmOn_ops_sum _ _ _ _ (fun g : Sum _ _ => g.isLeft = true) _
      (fsPure_extOK35 ℓ Pt w hWin.1)
      (by rw [← sEnc_eq_aEnc]; exact fsAdvSampCode_ok35 ℓ Pt C encT SaltPrfG hWin.1 _ rfl)
      (saltPrfQC_ok C encT hw0 hWin.1 hWin.2 hPtL (ptBitsOf_spec hPtF).2 (fits_fsPrimAnsCap hWin hℓ hW))
      (concreteCompMapCfmCode_ok (by have := hWin.1; omega)) (dynFsLSaltRedR_ops ℓ C encT hw0)
      (redQueriesIn_liftRestRed_isLeft _ _ _ _ _) (by have := hWin.1; omega) (by have := hWin.2; omega)
  have hR0_eq : ∀ iA iB,
      (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf iA iB) (fsQ q)).lSaltRed =
        fsLSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf iA iB) := fun _ _ => by
    simp only [fsCostedRedsInst, hℓ, ↓reduceIte]
  rw [hcd_eq, hRD_eq, show R0.lSaltRed = _ from hR0_eq idA idB]
  have hInst_eq : ∀ iA iB, instDynRed (pureOpLiftFs ℓ Pt C encT) iA iB R_ext =
      fsLSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf iA iB) := fun iA iB =>
    (congrArg _ hRExt_eq.symm).trans ((dynFsLSaltRedExt_inst_fs ℓ C encT iA iB (fsQ q)).trans
      (hR0_eq iA iB))
  have hNo := (slotAndLSalt_noLIds (Pt := Pt) (ℓ := ℓ) C encT (fsQ q) 0).2.2
  have hL0 := And.intro (maxLIdsC_eq_zero_of_noLIds R_ext.init hNo.1)
    (And.intro (maxLIdsC_eq_zero_of_noLIds R_ext.handle hNo.2.1)
      (maxLIdsC_eq_zero_of_noLIds R_ext.finish hNo.2.2))
  have hFin : GsuppFiniteAll I_pad A := saltPadA_gsuppFinite (Pt := Pt) (ℓ := ℓ) (n := n) hw0 hPtL C encT
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG
  let tbl := fsTblAdv ℓ Pt C encT SaltPrfG; let Rt := padRestL ℓ Pt SaltPrfG fsCov
  let RL0_at := fun iA iB => AdvLift1 P (fsSampFn ℓ Pt w hw0) (fsLSaltRedAtomic (Pt := Pt) C ℓ
    encT (idsOf iA iB))
  have hRL0_ph := liftPadC_instDynRed_heq SaltPrfG (fsSampFn ℓ Pt w hw0) idA idB R_ext (hInst_eq idA idB)
  have hInitAll := fun iA iB => lSalt_init_ok (ℓ := ℓ) (n := n) hw0 hPtL hWin C encT (idsOf iA iB)
  have hStepAll := fun iA iB => lSalt_step_ok (ℓ := ℓ) (n := n) (qep := qep) (q := q)
    hWin hw0 hPtL hPtF hℓ hW C encT (idsOf iA iB)
  have hFinAll := fun iA iB => lSalt_finish_ok (ℓ := ℓ) (n := n) hw0 hPtL hWin C encT (idsOf iA iB)
  have hReqPh := compReq_elimDynPhases_fs_le_gen hw64 C encT true I_src (fsSampFn ℓ Pt w hw0) Emb
    tbl (fsTblAdv_pure_false SaltPrfG) Rt (fsAdvSampCode ℓ Pt C encT SaltPrfG w hw0)
    (saltPrfQC ℓ Pt C encT w hw0 n) idA idB
  have hExtR := fsEMF_extR7 (Pt := Pt) (ℓ := ℓ) hw64 C encT
  have hExtRC := saltEC_extRC7 (Pt := Pt) (ℓ := ℓ) (n := n) hw0 C encT
  obtain ⟨hcInit0, hcStep0, hcFin0⟩ := lSalt_phase_costs hw0 hℓ C encT (idsOf idA idB)
  have hb := (fsCostedRedsInst_bounds (Pt := Pt) C protoSignalCodec ℓ encT
    (idsOf idA idB) (fsQ q) (qep + 1)).2.2.2.2.1
  rw [hR0_eq idA idB] at hb
  have hDynPh := elimDynRed_liftPad_phases SaltPrfG (fsSampFn ℓ Pt w hw0) R_ext
  refine dynSlot1Stage_simW hWin hPtL hPtF P idA idB qep q hℓ hW (fun _ _ => True) I_src
    (fsSampFn ℓ Pt w hw0) hI (saltPrfTargetIface_fwdU ℓ Pt) A hFin Q E0 EC0
    (fsEMF_extOKOn_false ℓ Pt C encT (atomicSignalMsgParseTbl ℓ Pt w) (by decide)) R_ext
    (fsLSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB)) (RL0_at idA idB)
    (hInst_eq idA idB) rfl (tyDflt encT R_ext.σ rfl) (LSaltReach (Pt := Pt) ℓ w) (fun _ _ h => h.1)
    (Or.inr ⟨hGen0, RL0_at,
      fun iA iB => congrArg (AdvLift1 P (fsSampFn ℓ Pt w hw0)) (hInst_eq iA iB).symm, rfl,
      Or.inr ⟨hNo.1, fun iA iB => (hInitAll iA iB).1.choose,
        fun iA iB => (hInitAll iA iB).1.choose_spec.1,
        (hInitAll idA idB).1.choose_spec.2.trans (by
          change 6 ≤ fsOtherXMax ℓ n q; unfold fsOtherXMax; omega)⟩,
      ⟨hNo.2.1, fun iA iB => (hStepAll iA iB).choose, fun iA iB => (hStepAll iA iB).choose_spec.1,
        fun _ t s _ hQt hR => (((hStepAll idA idB).choose_spec.2 t s hQt hR).2.1).trans (Nat.sub_le _ _)⟩,
      Or.inr ⟨hNo.2.2, fun iA iB => (hFinAll iA iB).1.choose,
        fun iA iB => (hFinAll iA iB).1.choose_spec.1,
        fun _ _ _ _ _ => ((hFinAll idA idB).1.choose_spec.2 _).trans (Nat.zero_le _)⟩⟩)
    ⟨by dsimp only [E0, saltE, EC0, saltEC]
        exact lay_of_elim_nodes _ _ hExtR hExtRC hDynPh.1 (hReqPh.1 R_ext.init hNo.1)
          (eq_of_heq hRL0_ph.1) (lSalt_init_nodes (ℓ := ℓ) hw0 C encT (idsOf idA idB)) (by decide),
     by dsimp only [E0, saltE, EC0, saltEC]
        exact lay_of_elim_nodes _ _ hExtR hExtRC hDynPh.2.1 (hReqPh.2.1 R_ext.handle hNo.2.1)
          (eq_of_heq hRL0_ph.2.1) (lSalt_handle_nodes (ℓ := ℓ) hw0 C encT (idsOf idA idB)) (by decide),
     by dsimp only [E0, saltE, EC0, saltEC]
        exact lay_of_elim_nodes _ _ hExtR hExtRC hDynPh.2.2 (hReqPh.2.2.1 R_ext.finish hNo.2.2)
          (eq_of_heq hRL0_ph.2.2) (lSalt_finish_nodes (ℓ := ℓ) hw0 C encT (idsOf idA idB)) (by decide)⟩
    (slot1_costs_le hcInit0 hcStep0 hcFin0 hL0.1.le hL0.2.1.le hL0.2.2.le
      (by generalize fsQ q = a; omega))
    ⟨(hInitAll idA idB).2.1, fun _ t s _ hQt hR => ((hStepAll idA idB).choose_spec.2 t s hQt hR).1,
     fun _ s b _ hR => (hFinAll idA idB).2 s b hR.1⟩
    ⟨fun v hv => (hInitAll idA idB).2.2 (fsQ q) v hv,
     fun _ s _ hR t hQt v hv => (((hStepAll idA idB).choose_spec.2 t s hQt hR).2.2 v hv).2⟩
    (Or.inr fun _ t s _ hQt hR v hv => by
      rcases v with ⟨r0, s0⟩; have hp := (((hStepAll idA idB).choose_spec.2 t s hQt hR).2.2 (r0, s0) hv).1
      rcases t with _ | _ <;> rcases r0 with o | o <;>
        [exact fun ct hct => (hp ct hct).trans (by omega); exact hp; exact hp; exact hp])
    (Or.inl fun _ _ => Iff.rfl) (lSalt_hdflt (ℓ := ℓ) (n := n) hw0 C encT) (fun _ _ _ h => h)
    (fun _ _ h => Bool.noConfusion h)
    (fun g₀ x' _ y _ => lSalt_hChal (ℓ := ℓ) (n := n) hw0 C encT g₀ x' y) hb.2.2.1 hb.1

private theorem dynSlotWireRed_simW (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (j : ℕ) (hj : j < fsSlotCount (fsQ q)) :
    let hw0 := hwOf hWin; let m := slotToHybridHopIndex (fsQ q) j
    let cd := dynFsCompileCodeInst ℓ Pt P.C P.encT w hw0 n q
    let R0 := fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT (idsOf idA idB) (fsQ q)
    DynFsAdv1SimW P (fsWF_slot Pt ℓ w) (slotOtccaWireSurjR ℓ Pt w hw0) (gameOf (SlotG Pt ℓ))
      (sessionClassesAbs Pt ℓ w n q).slot idA idB w (fsQ q) (fsQ q)
      (fsBud q qep) (cd.slotWireRed m)
      (reSampR (fsSampFn ℓ Pt w hw0) (dynFsSlotWireRed (Pt := Pt) ℓ P.C P.encT (fsQ q) m))
      (reSampR (fsSampFn ℓ Pt w hw0) (R0.slotWireRed m)) := by
  intro hw0 m cd R0; let C := P.C; let encT := P.encT; obtain ⟨hPtLe, hPtEq⟩ := ptBitsOf_spec hPtF
  have hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1) := slotToHybridHopIndex_le (fsQ q) j hj
  obtain ⟨hqR32, hqR1_32, hk32, _, _, _, _, _⟩ :=
    slotWire_arith_side (ℓ := ℓ) (n := n) (q := q) (m := m) hq32 hm_le
  let hI := slotOtccaWireSurjR ℓ Pt w hw0; let I_src := slotOtccaTargetIface ℓ Pt
  let I_R := slotOtccaTargetIfaceR ℓ Pt w hw0; let I_pad := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) I_R
  let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) I_R hI
  let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) I_R hI
  let A := fsSlotPadA ℓ Pt C encT w hw0 n
  let Q : ∀ g' : I_pad.Tag, (I_pad.dom g').denote → Prop := fun g' _ => g'.isLeft = true
  let E0 := slotE ℓ Pt C encT w; let EC0 := slotEC ℓ Pt C encT w hw0 n
  let R_ext := fsSlotWireRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q) m
  let RL_dyn := AdvLift1 P (fsSampFn ℓ Pt w hw0) (elimDynRed (pureOpLiftFs ℓ Pt C encT) R_ext)
  let RL0_at := fun iA iB => slotWireRL0 ℓ w hw0 C iA iB encT q m; let RL0 := RL0_at idA idB
  have hRExt_eq : dynFsSlotWireRedExt (Pt := Pt) ℓ C encT (fsQ q) m = R_ext := by
    unfold dynFsSlotWireRedExt; simp only [hℓ, hm_le, and_self, ↓reduceIte]; rfl
  have hRD_eq : dynFsSlotWireRed (Pt := Pt) ℓ P.C P.encT (fsQ q) m =
      elimDynRed (pureOpLiftFs ℓ Pt C encT) R_ext := by
    dsimp only [dynFsSlotWireRed, C, encT]; rw [hRExt_eq]
  have hcd_eq : cd.slotWireRed m = slotNativeCode hWin P q n E0 EC0 RL_dyn := by
    dsimp only [cd, dynFsCompileCodeInst, slotNativeCode, E0, slotE, EC0, slotEC, RL_dyn, C, encT, I_R]
    rw [hRD_eq]
  have hGen0 : RedGenOK1Sum 35 w RAMMacros.none (aEnc ℓ Pt) A E0 EC0 RL_dyn := by
    rw [show RL_dyn = fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) I_R
        (reSampR (fsSampFn ℓ Pt w hw0) (dynFsSlotWireRed (Pt := Pt) ℓ C encT (fsQ q) m)) from by
      dsimp only [RL_dyn, AdvLift1, I_R, C, encT]; rw [hRD_eq]]
    exact sumInl_gen_of_asmOn_ops_sum _ _ _ _ (fun g : Sum _ _ => g.isLeft = true) _
      (fsPure_extOK35 ℓ Pt w hWin.1)
      (by rw [← sEnc_eq_aEnc]; exact fsAdvSampCode_ok35 ℓ Pt C encT (SlotG Pt ℓ) hWin.1 _ rfl)
      (slotOtccaQC_ok C encT hw0 hWin.1 hWin.2 hPtL (ptBitsOf_spec hPtF).2
        (fits_fsPrimAnsCap hWin hℓ hW) (fits_fsSlotAnsCap hWin hℓ hW))
      (concreteCompMapCfmCode_ok (by have := hWin.1; omega)) (dynFsSlotWireRedR_ops ℓ C encT hw0 (fsQ q) m)
      (redQueriesIn_liftRestRed_isLeft _ _ _ _ _) (by have := hWin.1; omega) (by have := hWin.2; omega)
  have hR0_eq : ∀ iA iB,
      (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf iA iB) (fsQ q)).slotWireRed m =
        fsSlotWireRedAtomic (Pt := Pt) C ℓ encT (idsOf iA iB) (fsQ q) m := fun _ _ => by
    simp only [fsCostedRedsInst, hℓ, hm_le, and_self, ↓reduceIte]
  rw [hcd_eq, hRD_eq, show R0.slotWireRed m = _ from hR0_eq idA idB]
  have hInst_eq : ∀ iA iB, instDynRed (pureOpLiftFs ℓ Pt C encT) iA iB R_ext =
      fsSlotWireRedAtomic (Pt := Pt) C ℓ encT (idsOf iA iB) (fsQ q) m := fun iA iB =>
    (congrArg _ hRExt_eq.symm).trans ((dynFsSlotWireRedExt_inst_fs ℓ C encT iA iB (fsQ q) m).trans
      (hR0_eq iA iB))
  have hNo := (slotAndLSalt_noLIds (Pt := Pt) (ℓ := ℓ) C encT (fsQ q) m).2.1
  have hL0 := And.intro (maxLIdsC_eq_zero_of_noLIds R_ext.init hNo.1)
    (And.intro (maxLIdsC_eq_zero_of_noLIds R_ext.handle hNo.2.1)
      (maxLIdsC_eq_zero_of_noLIds R_ext.finish hNo.2.2))
  have hFin : GsuppFiniteAll I_pad A := slotPadA_gsuppFinite (Pt := Pt) (ℓ := ℓ) (n := n) hw0 hPtL C encT
  have hStepAll : ∀ iA iB, SessOKSum hw0 n C encT (slotWireHandlePre ℓ n (fsQ q))
      (RL0_at iA iB).handle (slotWireHandlePost ℓ n (fsQ q)) (fsOtherXMax ℓ n q - 2 ^ 20) :=
    fun iA iB => sessOKSum_of_cm_eq hw0 C encT (slotWire_hHandleEq hw0 C iA iB encT q m)
      (slotWireRed_handle_okSum_at hWin hw0 hPtL hPtLe hPtEq hℓ hW C encT (idsOf iA iB)
        (m / 2) (fsQ q) hk32 hqR32 hqR1_32)
  have hStepAt : ∀ rem, rem < fsQ q →
      SessOKSum hw0 n C encT (slotWireHandlePre ℓ n (fsQ q - (rem + 1))) RL0.handle
        (slotWireHandlePost ℓ n (fsQ q - (rem + 1))) (fsOtherXMax ℓ n q - 2 ^ 20) :=
    fun rem hrem => sessOKSum_of_cm_eq hw0 C encT (slotWire_hHandleEq hw0 C idA idB encT q m)
      (slotWireRed_handle_okSum_at hWin hw0 hPtL hPtLe hPtEq hℓ hW C encT (idsOf idA idB)
        (m / 2) (fsQ q - (rem + 1)) hk32 hqR32 (by omega))
  have hInitOK : SessOK w (aEnc ℓ Pt) A (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env [.unit] => ρ = .cons () .nil) RL0.init (fun _ y => SlotWireReach (fsQ q) (fsQ
        q) y.2) 0 :=
    sessOK_of_eq hw0 C encT (slotWire_hInitEq (Pt := Pt) (ℓ := ℓ) hw0 C idA idB encT q m)
      (SessOK.ret _ _ (fun _ _ _ => ⟨trivial, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩)
        (fun _ _ _ => ⟨fun _ => ⟨trivial, by change 0 ≤ fsQ q - fsQ q; omega⟩,
          fun _ => ⟨trivial, by change 0 ≤ fsQ q - fsQ q; omega⟩⟩) (fun _ _ _ => le_refl 0))
  have hFinOK : SessOK w (aEnc ℓ Pt) A (slotSiteD ℓ Pt C encT w hw0 n)
      (fun _ : Env [RL0.σ, .bool] => True) RL0.finish (fun _ _ => True) 0 :=
    sessOK_of_eq hw0 C encT (slotWire_hFinEq (Pt := Pt) (ℓ := ℓ) hw0 C idA idB encT q m)
      (SessOK.ret _ _ (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0))
  have hb := (fsCostedRedsInst_bounds (Pt := Pt) C protoSignalCodec ℓ encT
    (idsOf idA idB) (fsQ q) (qep + 1)).2.2.2.2.2.1 j hj
  rw [hR0_eq idA idB] at hb
  refine dynSlot1Stage_simW hWin hPtL hPtF P idA idB qep q hℓ hW (fsWF_slot Pt ℓ w) I_src
    (fsSampFn ℓ Pt w hw0) hI (slotOtccaTargetIface_fwdU ℓ Pt) A hFin Q E0 EC0
    (fsEMF_extOKOn_false ℓ Pt C encT (atomicSignalMsgParseTbl ℓ Pt w) (by decide))
    R_ext (fsSlotWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q) m) RL0
    (hInst_eq idA idB) rfl (tyDflt encT R_ext.σ rfl) (slotWireReach w (fsQ q)) (fun _ _ h => h.2.1)
    (Or.inr ⟨hGen0, RL0_at,
      fun iA iB => by dsimp only [RL0_at, slotWireRL0, AdvLift1, C, encT]; rw [← hInst_eq iA iB], rfl,
      Or.inl (by rw [hL0.1, Nat.mul_zero, Nat.add_zero]
                 exact (exactX_le_dynX_slot (n := n) hw0 C encT RL0.init _).trans
                   ((hInitOK.dyn _ rfl ⟨trivial, trivial⟩).trans (Nat.zero_le _))),
      ⟨hNo.2.1, fun iA iB => (hStepAll iA iB).xb.choose, fun iA iB => (hStepAll iA iB).xb.choose_spec.1,
        fun _ t s _ hQt hR => ((hStepAll idA idB).xb.choose_spec.2
          (.cons s (.cons ((SlotCd ℓ Pt).qenc t) .nil))
          ⟨fun i => saltSlotOK_mono (Nat.sub_le _ _) (hR.2.2.1 i),
           fun i => saltSlotOK_mono (Nat.sub_le _ _) (hR.2.2.2 i), t, hQt.1, rfl⟩
          ⟨hR.2.1, valFitsW_slotQenc hWin hℓ hW t hQt.1 hQt.2, trivial⟩).trans (Nat.sub_le _ _)⟩,
      Or.inl (fun _ s b _ hR => by
        rw [hL0.2.2, Nat.mul_zero, Nat.add_zero]
        exact (exactX_le_dynX_slot (n := n) hw0 C encT RL0.finish _).trans
          ((hFinOK.dyn (.cons s (.cons b .nil)) trivial ⟨hR.2.1, trivial,
            trivial⟩).trans (Nat.zero_le _)))⟩)
    (slotTarget_lay hWin P idA idB R_ext RL0 (hInst_eq idA idB) rfl hNo
      (slotWire_init_nodes (ℓ := ℓ) hw0 C encT (idsOf idA idB) (fsQ q) m)
      ((slotWire_hHandleEq hw0 C idA idB encT q m).trans
        (slotLiftC_caseSum_qFree (Pt := Pt) (ℓ := ℓ) hw0 C encT (.var (.succ .zero)) _ _ rfl))
      (slotWire_encArm_nodes (ℓ := ℓ) hw0 C encT (idsOf idA idB) (fsQ q) (m / 2))
      (slotWire_decArm_nodes (ℓ := ℓ) hw0 C encT (idsOf idA idB) (fsQ q) (m / 2))
      (slotWire_finish_nodes (ℓ := ℓ) hw0 C encT (idsOf idA idB) (fsQ q) m) (by decide))
    (slot1_costs_le (slotWire_init_cost (ℓ := ℓ) hw0 C encT (idsOf idA idB) (fsQ q) m)
      (slotWire_handle_cost hw0 hℓ C encT (idsOf idA idB) (fsQ q) m hm_le)
      (slotWire_finish_cost (ℓ := ℓ) hw0 C encT (idsOf idA idB) (fsQ q) m)
      hL0.1.le hL0.2.1.le hL0.2.2.le (by generalize fsQ q = a; omega))
    ⟨hInitOK.fits _ rfl ⟨trivial, trivial⟩,
     fun rem t s hrem hQt hR => (hStepAt rem hrem).fits _ ⟨hR.2.2.1, hR.2.2.2, t, hQt.1, rfl⟩
       ⟨hR.2.1, valFitsW_slotQenc hWin hℓ hW t hQt.1 hQt.2, trivial⟩,
     fun _ s b _ hR => hFinOK.fits _ trivial ⟨hR.2.1, trivial, trivial⟩⟩
    ⟨fun v hv => ⟨le_rfl, (hInitOK.valFitsW rfl ⟨trivial, trivial⟩ hv).2,
      hInitOK.post _ rfl ⟨trivial, trivial⟩ v hv⟩,
     fun rem s hrem hR t hQt v hv =>
       let hEnv : EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons ((SlotCd ℓ Pt).qenc t) .nil)) :=
         ⟨hR.2.1, valFitsW_slotQenc hWin hℓ hW t hQt.1 hQt.2, trivial⟩
       let hPre : slotWireHandlePre ℓ n (fsQ q - (rem + 1)) (.cons s (.cons ((SlotCd ℓ Pt).qenc t) .nil)) :=
         ⟨hR.2.2.1, hR.2.2.2, t, hQt.1, rfl⟩
       let hPost := (hStepAt rem hrem).post _ hPre hEnv v hv
       have hSubEq : fsQ q - (rem + 1) + 1 = fsQ q - rem := by omega
       ⟨Nat.le_of_succ_le hrem, ((hStepAt rem hrem).valFitsW hw0 C encT hPre hEnv hv).2,
        ⟨fun i => hSubEq ▸ hPost.1 i, fun i => hSubEq ▸ hPost.2.1 i⟩⟩⟩
    (Or.inl fun rem t s hrem hQt hR v hv =>
      ((hStepAt rem hrem).post (.cons s (.cons ((SlotCd ℓ Pt).qenc t) .nil))
        ⟨hR.2.2.1, hR.2.2.2, t, hQt.1, rfl⟩
        ⟨hR.2.1, valFitsW_slotQenc hWin hℓ hW t hQt.1 hQt.2, trivial⟩ v hv).2.2 t hQt.1 rfl)
    (Or.inl fun _ _ => Iff.rfl) (slotPadA_hdflt (ℓ := ℓ) (n := n) hw0 C encT) (fun _ _ _ h => h)
    (fun _ _ h => Bool.noConfusion h)
    (fun g₀ x' _ y hWF => slotPadA_hChal (ℓ := ℓ) (n := n) hw0 C encT g₀ x' trivial y hWF) hb.2.2.1 hb.1

private theorem dynLWireRed_simW (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) :
    let hw0 := hwOf hWin; let cd := dynFsCompileCodeInst ℓ Pt P.C P.encT w hw0 n q
    let R0 := fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT (idsOf idA idB) (fsQ q)
    DynFsAdv1SimW P (wireGameFit (lWire P.C protoSignalCodec ℓ)) (wireOtccaSurjR ℓ Pt w hw0)
      (gameOf (SlotG Pt ℓ)) (sessionClassesAbs Pt ℓ w n q).slot idA idB w (fsQ q) (fsQ q)
      (fsBud q qep) cd.lWireRed
      (reSampR (fsSampFn ℓ Pt w hw0) (dynFsLWireRed (Pt := Pt) ℓ P.C P.encT (fsQ q)))
      (reSampR (fsSampFn ℓ Pt w hw0) R0.lWireRed) := by
  intro hw0 cd R0; let C := P.C; let encT := P.encT; let idOf := idsOf idA idB
  have hw64 : 64 ≤ w := hWin.1
  let hI := wireOtccaSurjR ℓ Pt w hw0
  let I_src := wireOtccaTargetIface ℓ Pt; let I_R := wireOtccaTargetIfaceR ℓ Pt w hw0
  let I_pad := fsPadIface ℓ Pt C encT (WireG ℓ) I_R
  let _ := padDomCodec ℓ Pt C encT (WireG ℓ) I_R hI
  let _ := padPairCodec ℓ Pt C encT (WireG ℓ) I_R hI
  let A := fsWirePadA ℓ Pt C encT w hw0 n; let Q := lWireQ (Pt := Pt) ℓ w n hw0 C encT
  let E0 := fsEMF0 ℓ Pt C encT w
  let EC0 : ExtCodeC (FsOps ℓ Pt C encT) I_pad := asmExtCodeC
    (fsAdvSampCode ℓ Pt C encT (WireG ℓ) w hw0) (wireOtccaQC ℓ Pt C encT w hw0 n) concreteCompMapCfmCode
  let R_ext := fsLWireRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q)
  let R_stat := fsLWireRedAtomic (Pt := Pt) C ℓ encT idOf (fsQ q)
  let RL_dyn := AdvLift1 P (fsSampFn ℓ Pt w hw0) (elimDynRed (pureOpLiftFs ℓ Pt C encT) R_ext)
  let RL0 := AdvLift1 P (fsSampFn ℓ Pt w hw0) R_stat
  have hRExt_eq : dynFsLWireRedExt (Pt := Pt) ℓ C encT (fsQ q) = R_ext := by
    unfold dynFsLWireRedExt; simp only [hℓ, ↓reduceIte]; rfl
  have hRD_eq : dynFsLWireRed (Pt := Pt) ℓ P.C P.encT (fsQ q) = elimDynRed (pureOpLiftFs ℓ Pt C
    encT) R_ext := by
    dsimp only [dynFsLWireRed, C, encT]; rw [hRExt_eq]
  have hR0_eq : R0.lWireRed = R_stat := by
    simp only [R0, R_stat, C, encT, fsCostedRedsInst, hℓ, ↓reduceIte]; rfl
  have hInst_eq : instDynRed (pureOpLiftFs ℓ Pt C encT) idA idB R_ext = R_stat :=
    (congrArg _ hRExt_eq.symm).trans ((dynFsLWireRedExt_inst_fs ℓ C encT idA idB (fsQ q)).trans hR0_eq)
  have hcd_eq : cd.lWireRed = slotNativeCode hWin P q n E0 EC0 RL_dyn := by
    dsimp only [cd, dynFsCompileCodeInst, slotNativeCode, E0, EC0, RL_dyn, I_R, C, encT]; rw [hRD_eq]
  have hGen0 := dynLWireRed_gen_session (qep := qep) hWin hPtL hPtF C encT hℓ hW
  rw [hRD_eq] at hGen0; rw [hcd_eq, hRD_eq, hR0_eq]
  have hFin : GsuppFiniteAll I_pad A := gsuppFiniteAll_of_padA hPtL (fun _ _ _ h => h)
    (fun g₀ => ⟨wireOtccaCod_adm g₀, fsWireAnsCap ℓ n g₀, fun _ _ h => h⟩) (fun _ _ _ h => h)
  have hRL0_ph := liftPadC_instDynRed_heq (WireG ℓ) (fsSampFn ℓ Pt w hw0) idA idB R_ext hInst_eq
  have hMaxLIds_H := maxLIdsC_fsLWire_handle_le ℓ C encT (fsQ q)
  have hExtR0 : ExtR 7 E0 := fsEMF0_extR ℓ Pt C encT w hw64
  have hExtRC0 : ExtRC 7 EC0 := asmExtRC _ _ _ (by decide)
    (fsAdvSampCode_R ℓ Pt C encT (WireG ℓ) hw0 (by decide))
    ⟨by rintro ((_ | ⟨_, hs⟩ | _) | _) <;> first | exact nomatch hs | exact (by decide : 1 + 2 ≤ 7)⟩
    (concreteCompMapCfmCode_R le_rfl)
  have hReqPh := compReq_elimDynPhases_fs_le_gen hw64 C encT false I_src (fsSampFn ℓ Pt w hw0)
    (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ)) (fsTblAdv ℓ Pt C encT (WireG ℓ))
    (fsTblAdv_pure_false (WireG ℓ)) (padRestL ℓ Pt (WireG ℓ) fsCov)
    (fsAdvSampCode ℓ Pt C encT (WireG ℓ) w hw0) (wireOtccaQC ℓ Pt C encT w hw0 n) idA idB
  have hDynPh := elimDynRed_liftPad_phases (WireG ℓ) (fsSampFn ℓ Pt w hw0) R_ext
  have hExtraLe := lIdsRhsExtra_fsEMF0_le (ℓ := ℓ) (Pt := Pt) hw64 C encT idA idB
  have hInit := lWire_init_ok (Pt := Pt) (ℓ := ℓ) (n := n) (q := q) hWin C encT idOf
  have hStep := fun rem t st hQt hReach =>
    lWire_step_ok hWin hPtF hℓ hq32 hW C idA idB encT rem t st hQt hReach
  have hFinOK := fun s b => lWire_finish_ok (ℓ := ℓ) (n := n) (q := q) hWin C encT idOf s b
  have hb := (fsCostedRedsInst_bounds (Pt := Pt) C protoSignalCodec ℓ encT
    idOf (fsQ q) (qep + 1)).2.2.2.2.2.2.1
  rw [hR0_eq] at hb
  refine dynSlot1Stage_simW hWin hPtL hPtF P idA idB qep q hℓ hW
    (wireGameFit (lWire P.C protoSignalCodec ℓ)) I_src (fsSampFn ℓ Pt w hw0) hI
    (wireOtccaTargetIface_fwdU ℓ Pt) A hFin Q E0 EC0 (fsEMF0_extOKOn_false ℓ Pt C encT (by decide))
    R_ext R_stat RL0 hInst_eq rfl (tyDflt encT R_ext.σ rfl)
    (fun k s => lWireReach q k s ∧ ValFitsW w (aEnc ℓ Pt) R_ext.σ s) (fun _ _ h => h.2)
    (Or.inl ⟨hGen0,
      by rw [show maxLIdsC R_ext.init = 0 from rfl, Nat.mul_zero, Nat.add_zero]
         exact hInit.1.trans (Nat.sub_le _ _),
      fun rem t s _ hQt hR => by
        have hpos : 2 ^ 24 ≤ fsOtherXMax ℓ n q := by unfold fsOtherXMax; omega
        exact (Nat.add_le_add (hStep rem t s hQt hR.1).1
          ((Nat.mul_le_mul hExtraLe hMaxLIds_H).trans (by decide))).trans (Nat.sub_add_cancel hpos).le,
      fun _ s b _ _ => by
        rw [show maxLIdsC R_ext.finish = 0 from rfl, Nat.mul_zero, Nat.add_zero]
        exact (hFinOK s b).1.trans (Nat.sub_le _ _)⟩)
    ⟨lay_of_elim_nodes E0 EC0 hExtR0 hExtRC0 hDynPh.1 (hReqPh.1 R_ext.init rfl)
       (eq_of_heq hRL0_ph.1) (lWire_init_nodes (ℓ := ℓ) hw0 C encT idOf (fsQ q)) (by decide),
     layoutOK_of_compReq_le <| by
       have hreq := compReq_asm_le_cDepth E0 hExtR0 (fsAdvSampCode ℓ Pt C encT (WireG ℓ) w hw0)
         (wireOtccaQC ℓ Pt C encT w hw0 n)
         (fun s => Nat.le_of_add_le_add_right
           ((fsAdvSampCode_R ℓ Pt C encT (WireG ℓ) (J := I_R) hw0 (by decide : 3 ≤ 7)).req_le s))
         (by rintro ((_ | ⟨_, hs⟩ | _) | _) <;> first | exact nomatch hs | exact (by decide : 1 ≤ 5))
         RL_dyn.handle
       have hcd1 := cDepth_liftPadC_elimDynHandle_le (pureOpEmbFs ℓ Pt C encT) I_src
         (fsSampFn ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
         (fsTblAdv ℓ Pt C encT (WireG ℓ)) (fsTblAdv_pure_false (WireG ℓ))
         (padRestL ℓ Pt (WireG ℓ) fsCov) idA idB R_ext.handle
       dsimp only [AdvPadC] at hRL0_ph; rw [eq_of_heq hRL0_ph.2.1] at hcd1
       exact (hreq.trans (Nat.mul_le_mul_left 7 (hcd1.trans (Nat.add_le_add_right
         (Nat.mul_le_mul_left 4 (lWire_handle_cDepth (ℓ := ℓ) hw0 C encT idOf (fsQ q))) 16)))).trans
         (by decide),
     lay_of_elim_nodes E0 EC0 hExtR0 hExtRC0 hDynPh.2.2 (hReqPh.2.2.1 R_ext.finish rfl)
       (eq_of_heq hRL0_ph.2.2) (lWire_finish_nodes (ℓ := ℓ) hw0 C encT idOf (fsQ q)) (by decide)⟩
    (slot1_costs_le (lWire_init_cost (ℓ := ℓ) hw0 C encT idOf (fsQ q))
      (lWire_handle_cost (ℓ := ℓ) hw0 hℓ C encT idOf (fsQ q))
      (lWire_finish_cost (ℓ := ℓ) hw0 C encT idOf (fsQ q))
      (by show maxLIdsC R_ext.init ≤ 0; rfl) hMaxLIds_H (by show maxLIdsC R_ext.finish ≤ 0; rfl)
      (by generalize fsQ q = a; omega))
    ⟨hInit.2.1, fun rem t s _ hQt hR => (hStep rem t s hQt hR.1).2.1, fun _ s b _ _ => (hFinOK s b).2.1⟩
    ⟨fun v hv => ⟨hInit.2.2.2 v hv,
       (compFitsW_val w (aEnc ℓ Pt) A RL0.init (.cons () .nil) ⟨trivial, trivial⟩ hInit.2.1 v hv).2⟩,
     fun rem s _ hR t hQt v hv => ⟨((hStep rem t s hQt hR.1).2.2.2 v hv).2,
       (compFitsW_val w (aEnc ℓ Pt) A RL0.handle (.cons s (.cons ((SlotCd ℓ Pt).qenc t) .nil))
         ⟨hR.2, valFitsW_slotQenc hWin hℓ hW t hQt.1 hQt.2, trivial⟩
         (hStep rem t s hQt hR.1).2.1 v hv).2⟩⟩
    (Or.inr fun rem t s _ hQt hR v hv => by
      rcases v with ⟨r0, s0⟩; have hp := ((hStep rem t s hQt hR.1).2.2.2 (r0, s0) hv).1
      rcases t with _ | _ <;> rcases r0 with o | o <;>
        [exact fun ct hct => (hp ct hct).trans (by omega); exact hp; exact hp; exact hp])
    (Or.inr ⟨hInit.2.2.1, fun rem t s _ hQt hR => (hStep rem t s hQt hR.1).2.2.1,
      fun _ s b _ _ => (hFinOK s b).2.2⟩)
    (lWire_hdflt hw0 C encT) (fun _ _ _ h => h) (fun _ _ h => h.elim)
    (fun (g₀ : OTCCATag) x' hQ' y hWF => by
      have hlay := wireOtcca_ans_layEnc g₀ x' ((wireOtccaSurj ℓ Pt).ansBack g₀ x' y)
      rw [(wireOtccaSurj ℓ Pt).fwd_back g₀ x' y] at hlay
      dsimp only [A, fsWirePadA] at hlay ⊢; erw [hlay]
      cases g₀ with
      | enc =>
        rcases x' with ⟨ids, hdr, m⟩
        have hfit := wireGameFit_enc_len C (ReductionDsl.fitBytesN 66 ids) (wireSignalHdrOfV hdr) m y hWF
        have hids_len := encode_ids_len (ReductionDsl.fitBytesN 66 ids)
        change (BitCodec.encode (wireSignalHdrOfV hdr)).length + (BitCodec.encode m).length ≤
          sessSendMaxSlot ℓ + 328 at hQ'
        simp only [encode_prod_len] at hfit
        change (BitCodec.encode (α := Option (List (BitVec 8) × BitVec 64))
          y).length ≤ fsWireAnsCap ℓ n .enc
        dsimp only [sessSendMaxSlot, fsWireAnsCap] at hQ' ⊢; omega
      | dec =>
        rcases x' with ⟨ids, ser, tag⟩
        have hfit := wireGameFit_dec_len C (ReductionDsl.fitBytesN 66 ids) ser tag y hWF
        have hids_len := encode_ids_len (ReductionDsl.fitBytesN 66 ids)
        have htag_len : (BitCodec.encode tag).length = 64 := encode_bitVec_length tag
        change (BitCodec.encode ser).length ≤ sessQueryMaxSlot ℓ n at hQ'
        simp only [encode_prod_len] at hfit
        change (BitCodec.encode (α := Option (CryptoGames.LibsignalSession.SignalHeader ×
          List (BitVec 8))) y).length ≤ fsWireAnsCap ℓ n .dec
        dsimp only [fsWireAnsCap]; omega) hb.2.2.1 hb.1

end Slot1StageCtx

private theorem elimDyn_ramAdv1Congr_advEqW {qF qOut cc : ℕ} (hw64 : 64 ≤ w) {P : SessPrimArgs ℓ Pt}
    {ιW κ : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    [∀ t, Inhabited (W t)] {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (f : SampFn I)
    (hf : ∀ s x, f s x =ᵈ I.smp.samp s x) (hI : WireSurj W (reSampI I f))
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (hCoin : I.fwdU = advCoin W) {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    {g : GameWireCodec G} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {WFit : ∀ t : W.Domain, W.Range t → Prop} {WF_in : ∀ t : G.Domain, G.Range t → Prop}
    {Q_dsl : G.Domain → Prop} {K_in : OracleComp (unifSpec + G) Bool → Prop}
    {idA idB : IdentityKey} {cd : FsAdv1Code ℓ Pt P.C P.encT W (reSampI I f)}
    (R_ext : CostedReduction (dynExtOps (FsOps ℓ Pt P.C P.encT)) I G Cd .unit .unit .bool .bool)
    {R_stat : CostedReduction (FsOps ℓ Pt P.C P.encT) I G Cd .unit .unit .bool .bool}
    (hInst : instDynRed (OpLift P) idA idB R_ext = R_stat)
    (hSim : DynFsAdv1SimW P WFit hI g K_in idA idB w qF qOut cc cd
      (reSampR f (elimDynRed (OpLift P) R_ext)) (reSampR f R_stat))
    (hQIn : ∀ X, K_in X → AllGameQueries Q_dsl X)
    (hFit : OuterDFCongrW.DslRedWFit WFit WF_in Q_dsl qF R_stat)
    (hqOut : R_stat.totalQueries (fun _ => 1) (fun _ => 0) qF ≤ qOut) (hcc : R_stat.totalCost qF ≤ cc)
    (hDef : ∀ t, WF_in t default) :
    let prog := PrependConstIds.prependConstIds w (BitCodec.encode (idA, idB))
      (cd.compile ℓ Pt P.C P.encT w (reSampR f (elimDynRed (OpLift P) R_ext)))
    ∀ (X X' : OracleComp (unifSpec + G) Bool), K_in X' → AdvEqW WF_in X X' →
      AdvEqW WFit (runAdv P W g () () w qF qOut cc prog (fun _ => X) ())
        (runAdv P W g () () w qF qOut cc prog (fun _ => X') ()) := by
  subst hInst
  let hEv := liftPadC_elimDyn1_eval (pureOpEmbFs ℓ Pt P.C P.encT) I f (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (fsTblAdv ℓ Pt P.C P.encT W) (fsTblAdv_pure_false W) (padRestL ℓ Pt W fsCov) idA idB
    R_ext.init R_ext.handle R_ext.finish
  obtain ⟨_, hQRam, hDyn⟩ := dynRamAdv1CongrOK_of_sim (P := P) (WFit := WFit) (WF_in := WF_in)
    (RD := elimDynRed (OpLift P) R_ext)
    (RS := instDynRed (OpLift P) idA idB R_ext)
    hf hI hIU hCoin (fun s : R_ext.σ.denote => (s, (idA,
      idB))) (hEv.1 ()) hEv.2.1 hSim hQIn hFit hqOut hcc
  exact fun _ _ hX' hXX' =>
    ramAdv1CongrOK_advEqW (ramAdv1CongrOK_of_dyn hw64 (by change 6 ≤ numRegs; decide) hDyn)
      hDef (hQRam _ hX') hXX'

end ConcreteDynFsOneStage

/-! ## §3. Concrete 2-Stage Dynamic FS Simulations (`#35–#38`) & Public Export -/

section ConcreteDynFsTwoStage

attribute [local irreducible] hybGsupp

private theorem red2_prop_of_eq {S : Sig} {O : Ops S} {ι₁ ι₂ κ : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} {I₁ : Iface S T₁} {I₂ : Iface S T₂}
    {G : OracleSpec κ} {Cd : GameCodec S G} {In₁ AIn AOut Ch In₂ Out : Ty S}
    (F : TwoStageCostedReduction O I₁ G Cd In₁ AIn AOut Ch In₂ Out →
      TwoStageCostedReduction O I₂ G Cd In₁ AIn AOut Ch In₂ Out)
    (Prop2 : TwoStageCostedReduction O I₂ G Cd In₁ AIn AOut Ch In₂ Out → Prop)
    {R₁ R₂ : TwoStageCostedReduction O I₁ G Cd In₁ AIn AOut Ch In₂ Out}
    (h : R₁ = R₂) (h2 : Prop2 (F R₂)) : Prop2 (F R₁) := h ▸ h2

variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ w n : ℕ}

private structure DynCoin2SimAndCongr (P : SessPrimArgs ℓ Pt) (idA idB : IdentityKey)
    (w : ℕ) (hw0 : 0 < w) (n q qep : ℕ) (cd : FsCoin2CodeR ℓ Pt P.C P.encT w hw0)
    (RD : TwoStageCostedReduction (FsOps ℓ Pt P.C P.encT) (coinOnlyBaseIface ℓ Pt)
      (FsPubG Pt ℓ) (RatchCd ℓ Pt) (dynInTy (.prod BV256 BV256))
      .unit .bool .unit .unit .bool)
    (RS : TwoStageCostedReduction (FsOps ℓ Pt P.C P.encT) (coinOnlyBaseIface ℓ Pt)
      (FsPubG Pt ℓ) (RatchCd ℓ Pt) (.prod BV256 BV256)
      .unit .bool .unit .unit .bool) : Prop where
  prgEq : ∀ X, (sessionClassesAbs Pt ℓ w n q).pub X →
    PrgEq (fun rc => runCoin2 P (gameOf (FsPubG Pt ℓ)) (dId, rc) () w
        (fsQ q) (ratchBud q qep)
        (cd.compile ℓ Pt P.C P.encT (reSampR2 (fsSampFn ℓ Pt w hw0) RD))
        (fun _ => X) ((idA, idB), rc))
      (fun rc => evalTwoStage1 RS (fsQ q) false (fun _ => X) rc)
  congrOK : RamCoin2CongrAt (In := BitVec 256 × BitVec 256) P (fsWF_pub Pt ℓ w q)
    (sessionClassesAbs Pt ℓ w n q).pub (gameOf (FsPubG Pt ℓ)) w (fsQ q)
    (ratchBud q qep)
    (PrependConstIds.prependConstIds2 w (BitCodec.encode (idA, idB))
      (cd.compile ℓ Pt P.C P.encT (reSampR2 (fsSampFn ℓ Pt w hw0) RD)))

private structure DynAdv2SimAndCongr (P : SessPrimArgs ℓ Pt) (idA idB : IdentityKey)
    (w : ℕ) (hw0 : 0 < w) (n q qep : ℕ)
    (cd : FsAdv2Code ℓ Pt P.C P.encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0))
    (RD : TwoStageCostedReduction (FsOps ℓ Pt P.C P.encT) (slotOtccaTargetIface ℓ Pt)
      (FsPubG Pt ℓ) (RatchCd ℓ Pt) (dynInTy .unit) .unit .bool .unit .unit .bool)
    (RS : TwoStageCostedReduction (FsOps ℓ Pt P.C P.encT) (slotOtccaTargetIface ℓ Pt)
      (FsPubG Pt ℓ) (RatchCd ℓ Pt) .unit .unit .bool .unit .unit .bool) : Prop where
  advEqW : ∀ X, (sessionClassesAbs Pt ℓ w n q).pub X →
    AdvEqW (fsWF_slot Pt ℓ w)
      (runAdv2 P (SlotG Pt ℓ) (gameOf (FsPubG Pt ℓ)) (dId, ()) () w
        (fsQ q) (fsQ q) (ratchBud q qep)
        (cd.compile ℓ Pt P.C P.encT w (reSampR2 (fsSampFn ℓ Pt w hw0) RD))
        (fun _ => X) ((idA, idB), ()))
      (evalTwoStage1 RS (fsQ q) false (fun _ => X) ())
  congrOK : RamAdv2CongrAt P (SlotG Pt ℓ) (fsWF_slot Pt ℓ w) (fsWF_pub Pt ℓ w q)
    (sessionClassesAbs Pt ℓ w n q).pub (gameOf (FsPubG Pt ℓ)) w (fsQ q) (fsQ q)
    (ratchBud q qep)
    (PrependConstIds.prependConstIds2 w (BitCodec.encode (idA, idB))
      (cd.compile ℓ Pt P.C P.encT w (reSampR2 (fsSampFn ℓ Pt w hw0) RD)))

section Concrete2StageCtx
variable (hWin : RAMWordWindow w) (hPtL : LawfulBitCodec Pt)
  (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
  (P : SessPrimArgs ℓ Pt) (idA idB : IdentityKey) (qep q : ℕ)
  (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
include hWin hPtL hPtF P idA idB qep q hℓ hq32 hW

private abbrev AdvLift2Slot {rIn : Ty (atomicSig ℓ Pt)}
    (R : TwoStageCostedReduction (FsOps ℓ Pt P.C P.encT) (slotOtccaTargetIface ℓ Pt)
      (FsPubG Pt ℓ) (RatchCd ℓ Pt) rIn .unit .bool .unit .unit .bool) :=
  fsLiftRest2 ℓ Pt P.C P.encT (SlotG Pt ℓ)
    (slotOtccaTargetIfaceR ℓ Pt w (hwOf hWin))
    (reSampR2 (fsSampFn ℓ Pt w (hwOf hWin)) R)

private abbrev PrgRedStat (m : ℕ)
    (pFin : ∀ iA iB, Comp (HOps0 P.C ℓ P.encT (idsOf iA iB))
      (Iface.withSamp (Iface.withSamp (prgIface (HSig0 Pt ℓ))
          (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
            (lIdeal P.C cPSC ℓ P.encT) 1))
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) [stTy, .bool, .unit] .bool)
    (iA iB : IdentityKey) :=
  compilePureTwoStageRed (RatchCd ℓ Pt)
    (prgZeroMacroBundle (Pt := Pt) P.C ℓ P.encT (idsOf iA iB))
    { prgRedZeroProg (lAeadR P.C cPSC ℓ P.encT (idsOf iA iB))
        (lChainPRG P.C.F) 1 1 (lIdeal P.C cPSC ℓ P.encT) 1
        (fsQ q) maxForwardJumps m with finish := pFin iA iB }

omit [Inhabited Pt] [SampleableType Pt] hPtL idA idB in
private theorem coin2_phases_ok (iA iB : IdentityKey) (m : ℕ)
    (hm : m ≤ 2 * (fsQ q + maxForwardJumps + 1))
    (pFin : ∀ a b, Comp (HOps0 P.C ℓ P.encT (idsOf a b))
      (Iface.withSamp (Iface.withSamp (prgIface (HSig0 Pt ℓ))
          (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
            (lIdeal P.C cPSC ℓ P.encT) 1))
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) [stTy, .bool, .unit] .bool)
    (hFinOK : ∀ s b y, hybCompOK (idsOf iA iB)
      (coinLiftKit ℓ Pt P.C P.encT w (hwOf hWin) n)
      (prgSampL (ℓ := ℓ) (Pt := Pt) (C := P.C) (encT := P.encT) (n := n) (hwOf hWin))
      (prgQueryM (ℓ := ℓ) (Pt := Pt) (C := P.C) (encT := P.encT) (n := n) (hwOf hWin))
      (fun ρ : Env (mapPureCtx (S₁ := HSig0 Pt ℓ) (hybBaseTy (Pt := Pt) (ℓ := ℓ))
        [stTy, .bool, .unit]) => ρ = .cons s (.cons b (.cons y .nil)))
      (pFin iA iB) (fun _ _ => True) (fsOtherXMax ℓ n q))
    (rInit : Comp (FsOps ℓ Pt P.C P.encT) (coinOnlyBaseIface ℓ Pt) [.prod BV256 BV256] (.prod
      .unit (HybStT ℓ Pt)))
    (rPre : Comp (FsOps ℓ Pt P.C P.encT) (coinOnlyBaseIface ℓ Pt) [HybStT ℓ Pt, (RatchCd ℓ Pt).Q]
      (.sum (.prod (RatchCd ℓ Pt).R (HybStT ℓ Pt)) (.prod .unit (.prod .unit (HybStT ℓ Pt)))))
    (rCD : Comp (FsOps ℓ Pt P.C P.encT) (coinOnlyBaseIface ℓ Pt) [HybStT ℓ Pt, .bool] .unit)
    (rRes : Comp (FsOps ℓ Pt P.C P.encT) (coinOnlyBaseIface ℓ Pt) [HybStT ℓ Pt, .unit, .unit]
      (.prod (RatchCd ℓ Pt).R (HybStT ℓ Pt)))
    (rPost : Comp (FsOps ℓ Pt P.C P.encT) (coinOnlyBaseIface ℓ Pt) [HybStT ℓ Pt, (RatchCd ℓ Pt).Q]
      (.prod (RatchCd ℓ Pt).R (HybStT ℓ Pt)))
    (rFin : Comp (FsOps ℓ Pt P.C P.encT) (coinOnlyBaseIface ℓ Pt) [HybStT ℓ Pt, .bool, .unit] .bool)
    (hr_eq : let R_src := PrgRedStat P q m pFin iA iB
      rInit = R_src.init ∧ rPre = R_src.handlePre ∧ rCD = R_src.chDone ∧
      rRes = R_src.resume ∧ rPost = R_src.handlePost ∧ rFin = R_src.finish) :
    let hw0 := hwOf hWin; let K := coinLiftKit ℓ Pt P.C P.encT w hw0 n
    let RL := CoinLift2 P hw0 ⟨HybStT ℓ Pt, .unit, rInit, rPre, rCD, rRes, rPost, rFin⟩
    (∀ rc : BitVec 256 × BitVec 256, K.ok (fun ρ => ρ = .cons rc .nil) RL.init
        (fun _ (y : Unit × (HybStT ℓ Pt).denote) =>
          HybHsOK ℓ maxForwardJumps (fsQ q) 0 y.2.1 ∧ HybSlotOK y.2.2) (fsOtherXMax ℓ n q)) ∧
    (∀ k t s, PubQIn Pt ℓ w n t → k < fsQ q → HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s →
      K.ok (fun ρ => ρ = .cons s (.cons ((RatchCd ℓ Pt).qenc t) .nil)) RL.handlePre
        (fun _ y => HybPrePost maxForwardJumps (fsQ q) k t y)
        (fsQ q * 2 ^ 30 + (360 * sessQueryMaxPub ℓ n + 5000 * ℓ + 2 ^ 47))) ∧
    (∀ s b, K.ok (fun ρ => ρ = .cons s (.cons b .nil)) RL.chDone (fun _ _ => True) (fsOtherXMax ℓ n q)) ∧
    (∀ t pv s y, PubQIn Pt ℓ w n t → HybReachP ℓ w maxForwardJumps (fsQ q) Pt t pv s →
      K.ok (fun ρ => ρ = .cons s (.cons pv (.cons y .nil))) RL.resume
        (fun _ (v : (RatchCd ℓ Pt).R.denote × (HybStT ℓ Pt).denote) =>
          RatchetTagMatch t v.1 ∧ RatchetSizeOK ℓ (fsQ q) v.1) (fsOtherXMax ℓ n q)) ∧
    (∀ k t s, PubQIn Pt ℓ w n t → k < fsQ q → HybReach2 ℓ w Pt (k + 1) s →
      K.ok (fun ρ => ρ = .cons s (.cons ((RatchCd ℓ Pt).qenc t) .nil)) RL.handlePost
        (fun _ (v : (RatchCd ℓ Pt).R.denote × (HybStT ℓ Pt).denote) => v.1 = .inl none)
        (fsOtherXMax ℓ n q)) ∧
    (∀ s b y, K.ok (fun ρ => ρ = .cons s (.cons b (.cons y .nil))) RL.finish (fun _ _ => True)
      (fsOtherXMax ℓ n q)) ∧
    (∃ XP, CompXBSum K.A (FsE ℓ w Pt P.C P.encT) K.EC RL.handlePre XP ∧
      ∀ k t s, PubQIn Pt ℓ w n t → k < fsQ q → HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s →
        XP (.cons s (.cons ((RatchCd ℓ Pt).qenc t) .nil)) ≤ fsOtherXMax ℓ n q) ∧
    (∀ rc : BitVec 256 × BitVec 256, ValFitsW w (aEnc ℓ Pt) (.prod BV256 BV256) rc →
      ReachOK2QYT RL K.A (PubQIn Pt ℓ w n) (fun _ : Unit => True)
        (HybReach1 ℓ w maxForwardJumps (fsQ q) Pt) (HybReach2 ℓ w Pt)
        (HybReachP ℓ w maxForwardJumps (fsQ q) Pt) (fsQ q) (fsQ q) rc) := by
  intro hw0 K RL; let C := P.C; let encT := P.encT
  have hqR32 : fsQ q < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  have hm60 : m / 2 < 2 ^ 60 := by have : maxForwardJumps = 25000 := rfl; omega
  let idOf := idsOf iA iB
  let P0 := prgRedZeroProg (lAeadR C cPSC ℓ encT idOf)
    (lChainPRG C.F) 1 1 (lIdeal C cPSC ℓ encT) 1 (fsQ q) maxForwardJumps m
  let sampL := prgSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n) hw0
  let queryM := prgQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n) hw0
  let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
  let I_prg := (Iface.withSamp (prgIface (HSig0 Pt ℓ))
      (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
        (lIdeal C cPSC ℓ encT) 1)).withSamp
    (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))
  have ok_eq : ∀ {Γ t P' Q' B} {c₁ c₂ : Comp (FsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w hw0) Γ t},
      c₁ = c₂ → K.ok P' c₂ Q' B → K.ok P' c₁ Q' B := fun hc h => hc ▸ h
  have sum_eq : ∀ {Γ t XP} {c₁ c₂ : Comp (FsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w hw0) Γ t},
      c₁ = c₂ → CompXBSum K.A (FsE ℓ w Pt C encT) K.EC c₂ XP →
        CompXBSum K.A (FsE ℓ w Pt C encT) K.EC c₁ XP := fun hc h => hc ▸ h
  have hPh0 := coin2_lift_phases (w := w) (n := n) C encT idOf hw0 P0.init P0.handlePre P0.chDone
    P0.resume P0.handlePost (pFin iA iB)
  have hPh : RL.init = K.liftC (compilePureComp MB P0.init) ∧
      RL.handlePre = K.liftC (compilePureComp MB P0.handlePre) ∧
      RL.chDone = K.liftC (compilePureComp MB P0.chDone) ∧
      RL.resume = K.liftC (compilePureComp MB P0.resume) ∧
      RL.handlePost = K.liftC (compilePureComp MB P0.handlePost) ∧
      RL.finish = K.liftC (compilePureComp MB (pFin iA iB)) :=
    ⟨(congrArg K.liftC hr_eq.1).trans hPh0.1, (congrArg K.liftC hr_eq.2.1).trans hPh0.2.1,
     (congrArg K.liftC hr_eq.2.2.1).trans hPh0.2.2.1, (congrArg K.liftC hr_eq.2.2.2.1).trans hPh0.2.2.2.1,
     (congrArg K.liftC hr_eq.2.2.2.2.1).trans hPh0.2.2.2.2.1,
     (congrArg K.liftC hr_eq.2.2.2.2.2).trans hPh0.2.2.2.2.2⟩
  have hInitOK := fun rc => ok_eq hPh.1
    (prgInit_ok (n := n) (q := q) idOf K sampL queryM hWin maxForwardJumps (fsQ q) m hm60 rc)
  have hPreOK := fun k t s ht hk (hs : HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s) =>
    ok_eq hPh.2.1 (hybHandlePreC_ok (qep := qep) (q := q) idOf K sampL queryM hWin hPtF hℓ hW
      maxForwardJumps (fsQ q) k (m / 2) 0 (isLookaheadHop m) le_rfl hk hqR32 hm60 (by decide)
      (fun ia => Comp.sample (O := HOps0 C ℓ encT idOf) (I := I_prg)
        (.inl (.inr ()) : (Empty ⊕ Unit) ⊕ ReductionDsl.UniformSamplerTag Bool) ia)
      none none (fun ia hno _ hia => coinSampleIdeal_ok idOf hw0 hWin hPtF hℓ hW ia hno hia)
      (fun _ h => by cases h) (fun _ h => by cases h) t ht s ⟨hs.2.1, hs.2.2⟩)
  have hCDOK := fun s b => ok_eq hPh.2.2.1 (hybChDoneC_ok (n := n) (q := q) idOf K sampL queryM s b)
  have hResOK := fun t pv s y (_ : PubQIn Pt ℓ w n t) (hp : HybReachP ℓ w maxForwardJumps (fsQ q)
    Pt t pv s) =>
    ok_eq hPh.2.2.2.1 (hybResumeC_ok idOf K sampL queryM hWin hℓ hq32 hW (isLookaheadHop m) t pv y s hp)
  have hPostOK := fun (k : ℕ) t s (_ : PubQIn Pt ℓ w n t) (_ : k < fsQ q) (_ : HybReach2 ℓ w Pt (k + 1) s) =>
    ok_eq hPh.2.2.2.2.1 (hybHandlePostC_ok (n := n) (q := q) idOf K sampL queryM t s)
  have hFinOK' := fun s b y => ok_eq hPh.2.2.2.2.2 (hFinOK s b y)
  obtain ⟨XP, hSum, hLe⟩ := hybHandlePreC_compXBSum idOf K sampL queryM hWin hPtF hℓ hq32 hW
    (prgSampOps hw0) (prgQueryOps hw0) (m / 2) 0 (isLookaheadHop m) hm60 (by decide)
    (fun ia => Comp.sample (O := HOps0 C ℓ encT idOf) (I := I_prg)
      (.inl (.inr ()) : (Empty ⊕ Unit) ⊕ ReductionDsl.UniformSamplerTag Bool) ia)
    none none (fun ia hno P' hia => coinSampleIdeal_sum idOf hw0 hWin hPtF hℓ hW ia hno P' hia)
    (fun _ h => by cases h) (fun _ h => by cases h)
  exact ⟨hInitOK, hPreOK, hCDOK, hResOK, hPostOK, hFinOK', ⟨XP, sum_eq hPh.2.1 hSum, hLe⟩,
    fun rc hrc_fit => hyb_reachOK2QYT K hWin hℓ hW hrc_fit RL.init RL.handlePre RL.chDone
      RL.resume RL.handlePost RL.finish _ (hInitOK rc) hPreOK hResOK hPostOK⟩

private abbrev MultiRedStat (la : Bool)
    (pFin : ∀ iA iB, Comp (HOps0 P.C ℓ P.encT (idsOf iA iB))
      (Iface.withSamp (otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg)
          (.base .ct) (lIdeal P.C cPSC ℓ P.encT) 1)
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) [stTy, .bool, .unit] .bool)
    (iA iB : IdentityKey) :=
  compilePureTwoStageRed (RatchCd ℓ Pt)
    (multiMacroBundle (Pt := Pt) P.C ℓ P.encT (idsOf iA iB))
    { multiRedProg (lAeadR P.C cPSC ℓ P.encT (idsOf iA iB))
        (lChainPRG P.C.F) 1 1 (lIdeal P.C cPSC ℓ P.encT) 1
        (fsQ q) maxForwardJumps (if la then fsQ q + (maxForwardJumps + 1) else fsQ q) la with
      finish := pFin iA iB }

omit [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  hWin hPtL hPtF hℓ hq32 hW qep q in
private theorem dynTwoStage_guard_eq {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {rIn : Ty (atomicSig ℓ Pt)}
    {R_guard R_atom : TwoStageCostedReduction (dynExtOps (FsOps ℓ Pt P.C P.encT)) I (FsPubG Pt ℓ)
      (RatchCd ℓ Pt) rIn .unit .bool .unit .unit .bool}
    {R_cl R_stat : IdentityKey → IdentityKey → TwoStageCostedReduction (FsOps ℓ Pt P.C P.encT) I
      (FsPubG Pt ℓ) (RatchCd ℓ Pt) rIn .unit .bool .unit .unit .bool}
    (hG : R_guard = R_atom) (hR0 : ∀ iA iB, R_cl iA iB = R_stat iA iB)
    (hInst : ∀ iA iB, instDynRed2 (OpLift P) iA iB R_guard = R_cl iA iB) :
    elimDynRed2 (OpLift P) R_guard = elimDynRed2 (OpLift P) R_atom ∧
    (∀ iA iB, instDynRed2 (OpLift P) iA iB R_atom = R_stat iA iB) ∧
    R_cl idA idB = instDynRed2 (OpLift P) idA idB R_atom :=
  ⟨congrArg _ hG, fun iA iB => (congrArg _ hG.symm).trans ((hInst iA iB).trans (hR0 iA iB)),
   (hR0 idA idB).trans ((congrArg _ hG.symm).trans ((hInst idA idB).trans (hR0 idA idB))).symm⟩

private theorem dynCoin2_of_prog (m : ℕ) (hm : m ≤ 2 * (fsQ q + maxForwardJumps + 1))
    {R_guard R_atom_ext : TwoStageCostedReduction (dynExtOps (FsOps ℓ Pt P.C P.encT))
      (coinOnlyBaseIface ℓ Pt) (FsPubG Pt ℓ) (RatchCd ℓ Pt)
      (.prod BV256 BV256) .unit .bool .unit .unit .bool}
    {R_cl : IdentityKey → IdentityKey → TwoStageCostedReduction (FsOps ℓ Pt P.C P.encT)
      (coinOnlyBaseIface ℓ Pt) (FsPubG Pt ℓ) (RatchCd ℓ Pt)
      (.prod BV256 BV256) .unit .bool .unit .unit .bool}
    (hG : R_guard = R_atom_ext) (hσ : R_atom_ext.σ = HybStT ℓ Pt) (hπ : R_atom_ext.π = .unit)
    (hNo : Fs2NoLIds R_atom_ext)
    (pFin : ∀ iA iB, Comp (HOps0 P.C ℓ P.encT (idsOf iA iB))
      (Iface.withSamp (Iface.withSamp (prgIface (HSig0 Pt ℓ))
          (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
            (lIdeal P.C cPSC ℓ P.encT) 1))
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) [stTy, .bool, .unit] .bool)
    (hFinOK : ∀ iA iB s b y, hybCompOK (idsOf iA iB)
      (coinLiftKit ℓ Pt P.C P.encT w (hwOf hWin) n)
      (prgSampL (ℓ := ℓ) (Pt := Pt) (C := P.C) (encT := P.encT) (n := n) (hwOf hWin))
      (prgQueryM (ℓ := ℓ) (Pt := Pt) (C := P.C) (encT := P.encT) (n := n) (hwOf hWin))
      (fun ρ : Env (mapPureCtx (S₁ := HSig0 Pt ℓ) (hybBaseTy (Pt := Pt) (ℓ := ℓ))
        [stTy, .bool, .unit]) => ρ = .cons s (.cons b (.cons y .nil)))
      (pFin iA iB) (fun _ _ => True) (fsOtherXMax ℓ n q))
    (hR0 : ∀ iA iB, R_cl iA iB = PrgRedStat P q m pFin iA iB)
    (hInst : ∀ iA iB, instDynRed2 (OpLift P) iA iB R_guard = R_cl iA iB)
    (cd : FsCoin2CodeR ℓ Pt P.C P.encT w (hwOf hWin))
    (hcd : let hw0 := hwOf hWin; let E := FsE ℓ w Pt P.C P.encT
      let EC := asmExtCodeC (fsCoinSampCode ℓ Pt P.C P.encT w hw0)
        (fsCoinQC ℓ Pt P.C P.encT w hw0 n) concreteCompMapCfmCode
      let RL_dyn := CoinLift2 P hw0 (elimDynRed2 (OpLift P) R_guard)
      cd = { B := 35, E := E, EC := EC, rc := (fsRatchet2StageRC (dynInTy (.prod BV256 BV256))
        ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩ w hw0 n q E EC RL_dyn) })
    (hOpsDyn0 : Red2Ops (fsOpB (ℓ := ℓ) (Pt := Pt) (C := P.C) (encT := P.encT))
      (CoinLift2 P (hwOf hWin) (elimDynRed2 (OpLift P) R_guard)))
    (hOps0' : ∀ iA iB, Red2Ops (fsOpB (ℓ := ℓ) (Pt := Pt) (C := P.C) (encT := P.encT))
      (CoinLift2 P (hwOf hWin) (R_cl iA iB)))
    (hReq0' : let hw0 := hwOf hWin
      Fs2Req0 (FsE ℓ w Pt P.C P.encT) (asmExtCodeC (fsCoinSampCode ℓ Pt P.C P.encT w hw0)
        (fsCoinQC ℓ Pt P.C P.encT w hw0 n) concreteCompMapCfmCode)
        (CoinLift2 P hw0 (PrgRedStat P q m pFin idA idB)))
    (hCost0' : Fs2Cost0 q (CoinLift2 P (hwOf hWin) (PrgRedStat P q m pFin idA idB)))
    (hStepWF' : ∀ rc, Dsl2CoinStepWF (fsWF_pub Pt ℓ w q) (fun _ => True) (fsQ q) rc (R_cl idA idB))
    (hChDone0' : ∀ wt', (liftC (coinOnlyBaseIfaceR ℓ Pt w (hwOf hWin))
      (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt P.C P.encT)
      (noStbl (coinOnlyBaseIfaceR ℓ Pt w (hwOf hWin)))
      (reSampC (fsSampFn ℓ Pt w (hwOf hWin)) (R_cl idA idB).chDone)).queries
        wt' (fun _ => 0) = 0)
    (hPost0' : ∀ wt', (liftC (coinOnlyBaseIfaceR ℓ Pt w (hwOf hWin))
      (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt P.C P.encT)
      (noStbl (coinOnlyBaseIfaceR ℓ Pt w (hwOf hWin)))
      (reSampC (fsSampFn ℓ Pt w (hwOf hWin)) (R_cl idA idB).handlePost)).queries
        wt' (fun _ => 0) = 0)
    (hTotalCost' : (R_cl idA idB).totalCost (fsQ q) ≤ ratchBud q qep) :
    DynCoin2SimAndCongr P idA idB w (hwOf hWin) n q qep cd
      (elimDynRed2 (OpLift P) R_guard) (R_cl idA idB) := by
  let C := P.C; let encT := P.encT; let hw0 := hwOf hWin
  obtain ⟨hRD, hInstSrc, hEq0⟩ := dynTwoStage_guard_eq P idA idB hG hR0 hInst
  rw [hRD] at hcd ⊢; rw [hEq0]; subst cd
  have hOpsDyn := hRD ▸ hOpsDyn0
  have hOps0 := fun iA iB => red2_prop_of_eq (CoinLift2 P hw0)
    (Red2Ops (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)))
    ((hInstSrc iA iB).trans (hR0 iA iB).symm) (hOps0' iA iB)
  have hReq0 := red2_prop_of_eq (CoinLift2 P hw0) (Fs2Req0 _ _) (hInstSrc idA idB) hReq0'
  have hCost0 := red2_prop_of_eq (CoinLift2 P hw0) (Fs2Cost0 q) (hInstSrc idA idB) hCost0'
  have hStepWF := fun rc => hEq0 ▸ hStepWF' rc
  have hChDone0 := fun wt => hEq0 ▸ hChDone0' wt
  have hPost0 := hEq0 ▸ hPost0'; have hTotalCost := hEq0 ▸ hTotalCost'
  rcases R_atom_ext with ⟨σ', π', rInit_ext, rPre_ext, rCD_ext, rRes_ext, rPost_ext, rFin_ext⟩
  dsimp only at hσ hπ; subst hσ; subst hπ
  have hw64 : 64 ≤ w := hWin.1; have hw192 : w ≤ 192 := hWin.2
  have hB : 28 ≤ 35 := by decide
  have hwB : 23 * w + 30 ≤ 128 * 35 := by omega
  let Jc := fsCoinPadIfaceR ℓ Pt C encT w hw0
  let _ := coinDomCodecR ℓ Pt C encT w hw0; let _ := coinPairCodecR ℓ Pt C encT w hw0
  let A := fsCoinPadA ℓ Pt C encT w hw0 n
  let Q : ∀ g' : Jc.Tag, (Jc.dom g').denote → Prop := fun g' _ => g'.isLeft = true
  let I_src := coinOnlyBaseIface ℓ Pt; let Emb := coinEmb (sessPrimSpec ℓ Pt)
  let tbl := fsTblCoin ℓ Pt C encT; let Rt := padRestC ℓ Pt fsCov
  let R_ext := mkHybExt2 rInit_ext rPre_ext rCD_ext rRes_ext rPost_ext rFin_ext
  let RD := elimDynRed2 (OpLift P) R_ext; let RS := instDynRed2 (OpLift P) idA idB R_ext
  let RL_dyn := CoinLift2 P hw0 RD; let E0 := FsE ℓ w Pt C encT
  let EC0 := asmExtCodeC (O := FsOps ℓ Pt C encT) (fsCoinSampCode ℓ Pt C encT w hw0)
    (fsCoinQC ℓ Pt C encT w hw0 n) concreteCompMapCfmCode
  let cd0 : FsCoin2CodeR ℓ Pt P.C P.encT w hw0 :=
    { B := 35, E := E0, EC := EC0,
      rc := fsRatchet2StageRC (dynInTy (.prod BV256 BV256)) ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
        w hw0 n q E0 EC0 RL_dyn }
  have hGen : RedGenOKSum 35 w RAMMacros.none (aEnc ℓ Pt) A E0 EC0 RL_dyn :=
    sumInl_gen2_of_asmOn_ops_sum (I := Jc) _ _ _ _ (fun g : Sum _ _ => g.isLeft = true) _
      (fsPure_extOK35 ℓ Pt w hw64)
      (by rw [← sEnc_eq_aEnc]; exact fsCoinSampCode_ok35 ℓ Pt C encT hw64 _)
      (fsCoinQC_ok C encT hw0 hw64 hw192 hPtL (ptBitsOf_spec hPtF).2 (fits_fsPrimAnsCap hWin hℓ hW))
      (concreteCompMapCfmCode_ok (by omega)) hOpsDyn (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _)
      (by omega) (by omega)
  have hPhAll := fun iA iB => coin2_phases_ok hWin hPtF P qep q hℓ hq32 hW iA iB m hm
    pFin (hFinOK iA iB) _ _ _ _ _ _ (twoStage_phases_eq_of_eq (hInstSrc iA iB))
  have hSimRC : ∀ rc : BitVec 256 × BitVec 256, ∃ Inv1 Inv2 InvP Reach1D Reach2D ReachPD,
      Coin2Holes P (gameOf (FsPubG Pt ℓ)) hw0 cd0 (aEnc ℓ Pt) A (PubQIn Pt ℓ w n) RD
        Inv1 Inv2 InvP Reach1D Reach2D ReachPD (fsQ q) idA idB rc := fun rc => by
    obtain ⟨hInitOKAll, hPreOK, hCDOK, hResOK, hPostOK, hFinOK', _, hReach0All⟩ := hPhAll idA idB
    have hrc_fit : ValFitsW w (aEnc ℓ Pt) (.prod BV256 BV256) rc :=
      ⟨valFitsW_bv256 hWin rc.1, valFitsW_bv256 hWin rc.2⟩
    let _ : BitCodec (Σ g : (LiftPadI I_src (fsSampFn ℓ Pt w hw0) Emb tbl Rt).Tag,
        ((LiftPadI I_src (fsSampFn ℓ Pt w hw0) Emb tbl Rt).dom g).denote) :=
      coinDomCodecR ℓ Pt C encT w hw0
    let _ : BitCodec (Σ qy : (Σ g : (LiftPadI I_src (fsSampFn ℓ Pt w hw0) Emb tbl Rt).Tag,
        ((LiftPadI I_src (fsSampFn ℓ Pt w hw0) Emb tbl Rt).dom g).denote),
        (wireSpec (LiftPadI I_src (fsSampFn ℓ Pt w hw0) Emb tbl Rt)).Range qy) :=
      coinPairCodecR ℓ Pt C encT w hw0
    exact dynFs2_simRC_gen hWin hPtF C encT idA idB qep q hℓ hW I_src (fsSampFn ℓ Pt w hw0) Emb tbl
      fsTblCoin_pure_false Rt (fsCoinSampCode ℓ Pt C encT w hw0) (fsCoinQC ℓ Pt C encT w hw0 n)
      A (coinLiftKit ℓ Pt C encT w hw0 n).hfin (.prod BV256 BV256) ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
      rfl rfl (by dsimp only [flatDesConst, dynInTy, BV256, B]; omega) rc hrc_fit
      (by rw [encode_prod_len, encode_idKeyPair_length, encode_prod_len,
              encode_bitVec_length, encode_bitVec_length]; decide)
      ((sLayPt_layEnc (dynInTy (.prod BV256 BV256)) (adm_noTbl _ rfl) ((idA, idB), rc)).symm)
      rInit_ext rPre_ext rCD_ext rRes_ext rPost_ext rFin_ext hNo
      ((coinWire2 ℓ Pt (gameOf (FsPubG Pt ℓ)) (dId, rc) ()).withBridges
        (wireBridgeT Jc) (wireBridgeT Jc))
      ⟨rfl, fun _ _ => rfl, fun b => by cases b <;> rfl, fun _ _ => rfl, fun _ => rfl,
       fun b => by cases b <;> rfl, fun _ => rfl, fun _ _ => rfl⟩
      hGen hOps0 hReq0 hCost0 ⟨hInitOKAll rc, hPreOK, hCDOK, hResOK, hPostOK, hFinOK'⟩
      (fun iA iB => let h := (hPhAll iA iB).2.2.2.2.2.2.1
        ⟨h.choose, h.choose_spec.1, fun h1 h2 => by subst h1; subst h2; exact h.choose_spec.2⟩)
      (hReach0All rc hrc_fit)
  refine
    { prgEq := fun X hX => dynFsCoin2_prgEq (P := P) (g := gameOf (FsPubG Pt ℓ)) (idA := idA) (idB := idB)
        (qF := fsQ q) (cc := ratchBud q qep) (cd := cd0) (RD := RD) (RS := RS) hB hwB
        (fun Adv rc => elimDynRed2_run_eq I_src (fsSampFn ℓ Pt w hw0) Emb tbl fsTblCoin_pure_false
          Rt idA idB rc R_ext (fsQ q) Adv)
        (allGameQueries_pubQIn hX) fun rc => by
          obtain ⟨Inv1, Inv2, InvP, Reach1D, Reach2D, ReachPD, hh⟩ := hSimRC rc
          exact ⟨aEnc ℓ Pt, A, fun i => ∀ g' x', Jc.enc g' x' = i → Q g' x',
            Inv1, Inv2, InvP, Reach1D, Reach2D, ReachPD, hh,
            fun g' x' hq => fsCoinPadA_coinDflt C encT hw0 g' x' (hq g' x' rfl),
            fun g' x' hq u hu => fsCoinPadA_simCoin P hw0 g' x' (hq g' x' rfl) u hu,
            allTargetQueries_fsLiftCoin2R_isLeft _ rc X (fsQ q),
            liftRed2_coinCls_queryBound (I := coinOnlyBaseIfaceR ℓ Pt w hw0) Empty.elim _
              (fsTblCoin_one_le_cost C encT) (coinOnlyBaseIface_fwdU ℓ Pt)
              (reSampR2 (fsSampFn ℓ Pt w hw0) RS) hChDone0 hPost0
              (reSampR2_totalCost_le (fsSampFn ℓ Pt w hw0) RS hTotalCost) (fun _ => X) rc⟩
      congrOK := by
        obtain ⟨Q_ram, hQRam, hDynOK⟩ := dynRamCoin2CongrOK_of_phaseHoles (P := P)
          (WF_in := fsWF_pub Pt ℓ w q) (Q_in := PubQIn Pt ℓ w n) (Q_dsl := fun _ => True)
          (g := gameOf (FsPubG Pt ℓ)) (K_in := (sessionClassesAbs Pt ℓ w n q).pub)
          (idA := idA) (idB := idB) (w := w) (hw := hw0) (qF := fsQ q)
          (cc := ratchBud q qep) (cd := cd0) (RD := RD) (RS := RS)
          (fun rc => phaseMap2Core_of_elimDyn I_src (fsSampFn ℓ Pt w hw0) Emb tbl
            fsTblCoin_pure_false Rt idA idB rc R_ext)
          hB hwB (fun rc => by
            obtain ⟨Inv1, Inv2, InvP, Reach1D, Reach2D, ReachPD, hh⟩ := hSimRC rc
            exact ⟨aEnc ℓ Pt, A, Q, Inv1, Inv2, InvP, Reach1D, Reach2D, ReachPD, hh,
              compQFit_inlR_isLeft _ A _ _, fun _ _ _ _ _ _ => compQFit_inlR_isLeft _ A _ _,
              fun _ _ _ _ _ _ => compQFit_inlR_isLeft _ A _ _, fun _ _ _ _ _ _ => compQFit_inlR_isLeft _ A _ _,
              fun g' x' hq => fsCoinPadA_coinDflt C encT hw0 g' x' hq,
              fun g' x' hq u hu => fsCoinPadA_simCoin P hw0 g' x' hq u hu⟩)
          (fun _ hX => allGameQueries_pubQIn hX) (fun X _ => allGameQueries_true
            X) hStepWF hPost0 hTotalCost
        exact ⟨Q_ram, hQRam, fun rc => ramCoin2CongrOK_of_dyn hw64 (by change 6 ≤ numRegs; decide)
          (hDynOK rc)⟩ }

section Adv2Ctx
variable (la : Bool)
  (R_guard R_atom_ext : TwoStageCostedReduction (dynExtOps (FsOps ℓ Pt P.C P.encT))
    (slotOtccaTargetIface ℓ Pt) (FsPubG Pt ℓ) (RatchCd ℓ Pt)
    .unit .unit .bool .unit .unit .bool)
  (R_cl : IdentityKey → IdentityKey → TwoStageCostedReduction (FsOps ℓ Pt P.C P.encT)
    (slotOtccaTargetIface ℓ Pt) (FsPubG Pt ℓ) (RatchCd ℓ Pt)
    .unit .unit .bool .unit .unit .bool)
  (hG : R_guard = R_atom_ext) (hσ : R_atom_ext.σ = HybStT ℓ Pt) (hπ : R_atom_ext.π = .unit)
  (hNo : Fs2NoLIds R_atom_ext)
  (pFin : ∀ iA iB, Comp (HOps0 P.C ℓ P.encT (idsOf iA iB))
    (Iface.withSamp (otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg)
        (.base .ct) (lIdeal P.C cPSC ℓ P.encT) 1)
      (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) [stTy, .bool, .unit] .bool)
  (hFinOK : ∀ iA iB s b y, hybCompOK (idsOf iA iB)
    (slotLiftKit ℓ Pt P.C P.encT w (hwOf hWin) n)
    (slotSampL (ℓ := ℓ) (Pt := Pt) (C := P.C) (encT := P.encT) (n := n) (hwOf hWin))
    (slotQueryM (ℓ := ℓ) (Pt := Pt) (C := P.C) (encT := P.encT) (n := n) (hwOf hWin))
    (fun ρ : Env (mapPureCtx (S₁ := HSig0 Pt ℓ) (hybBaseTy (Pt := Pt) (ℓ := ℓ))
      [stTy, .bool, .unit]) => ρ = .cons s (.cons b (.cons y .nil)))
    (pFin iA iB) (fun _ _ => True) (fsOtherXMax ℓ n q))
  (hR0 : ∀ iA iB, R_cl iA iB = MultiRedStat P q la pFin iA iB)
  (hInst : ∀ iA iB, instDynRed2 (OpLift P) iA iB R_guard = R_cl iA iB)
  (cd : FsAdv2Code ℓ Pt P.C P.encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (hwOf hWin)))
  (hcd : let hw0 := hwOf hWin; let E := FsE ℓ w Pt P.C P.encT
    let EC := asmExtCodeC (fsAdvSampCode ℓ Pt P.C P.encT (SlotG Pt ℓ) w hw0)
      (slotOtccaQC ℓ Pt P.C P.encT w hw0 n) concreteCompMapCfmCode
    let RL_dyn := AdvLift2Slot hWin P (elimDynRed2 (OpLift P) R_guard)
    cd = { B := 35, E := E, EC := EC,
           rc := fsRatchet2StageRC (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ w hw0 n q E EC RL_dyn })
  (hOpsDyn0 : Red2Ops (fsOpB (ℓ := ℓ) (Pt := Pt) (C := P.C) (encT := P.encT))
    (AdvLift2Slot hWin P (elimDynRed2 (OpLift P) R_guard)))
  (hOps0' : ∀ iA iB, Red2Ops (fsOpB (ℓ := ℓ) (Pt := Pt) (C := P.C) (encT := P.encT))
    (AdvLift2Slot hWin P (R_cl iA iB)))
  (hReq0' : let hw0 := hwOf hWin
    Fs2Req0 (FsE ℓ w Pt P.C P.encT) (asmExtCodeC (fsAdvSampCode ℓ Pt P.C P.encT (SlotG Pt ℓ) w hw0)
      (slotOtccaQC ℓ Pt P.C P.encT w hw0 n) concreteCompMapCfmCode)
      (AdvLift2Slot hWin P (MultiRedStat P q la pFin idA idB)))
  (hCost0' : Fs2Cost0 q (AdvLift2Slot hWin P (MultiRedStat P q la pFin idA idB)))
include la R_guard R_atom_ext R_cl hG hσ hπ hNo pFin hFinOK hR0 hInst cd hcd hOpsDyn0 hOps0' hReq0' hCost0'

private theorem dynAdv2_simRC :
    let hw0 := hwOf hWin; let I_R := slotOtccaTargetIfaceR ℓ Pt w hw0
    let hI := slotOtccaWireSurjR ℓ Pt w hw0; let J := fsPadIface ℓ Pt P.C P.encT (SlotG Pt ℓ) I_R
    let RL := AdvLift2Slot hWin P (elimDynRed2 (OpLift P) R_atom_ext)
    ∃ Inv1 Inv2 InvP Reach1D Reach2D ReachPD,
      @RedHoles2NYBT _ _ _ _ J _ (FsPubG Pt ℓ) (RatchCd ℓ Pt)
        (dynInTy .unit) .unit .bool .unit .unit .bool
        (fsPadSurj ℓ Pt P.C P.encT (SlotG Pt ℓ) I_R hI).domCodec
        (fsPadSurj ℓ Pt P.C P.encT (SlotG Pt ℓ) I_R hI).pairCodec cd.B w RAMMacros.none
        (aEnc ℓ Pt) (fsSlotPadA ℓ Pt P.C P.encT w hw0 n) (PubQIn Pt ℓ w n) (fun _ => True) cd.E cd.EC
        RL cd.rc ((advWire2 ℓ Pt (SlotG Pt ℓ) (gameOf (FsPubG Pt ℓ))
          (dId, ()) ()).withBridges (wireBridgeT J) (wireBridgeT J))
        Inv1 Inv2 InvP Reach1D Reach2D ReachPD (fsQ q) (fsQ q) ((idA, idB), ()) := by
  let C := P.C; let encT := P.encT; let hw0 := hwOf hWin
  obtain ⟨hRD, hInstSrc, _⟩ := dynTwoStage_guard_eq P idA idB hG hR0 hInst
  rw [hRD] at hcd; subst cd
  have hOpsDyn := hRD ▸ hOpsDyn0
  have hOps0 := fun iA iB => red2_prop_of_eq (AdvLift2Slot hWin P)
    (Red2Ops (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)))
    ((hInstSrc iA iB).trans (hR0 iA iB).symm) (hOps0' iA iB)
  have hReq0 := red2_prop_of_eq (AdvLift2Slot hWin P) (Fs2Req0 _ _) (hInstSrc idA idB) hReq0'
  have hCost0 := red2_prop_of_eq (AdvLift2Slot hWin P) (Fs2Cost0 q) (hInstSrc idA idB) hCost0'
  rcases R_atom_ext with ⟨σ', π', rInit_ext, rPre_ext, rCD_ext, rRes_ext, rPost_ext, rFin_ext⟩
  dsimp only at hσ hπ; subst hσ; subst hπ
  let hI := slotOtccaWireSurjR ℓ Pt w hw0; let I_src := slotOtccaTargetIface ℓ Pt
  let I_R := slotOtccaTargetIfaceR ℓ Pt w hw0; let J := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) I_R
  let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) I_R hI
  let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) I_R hI
  let A := fsSlotPadA ℓ Pt C encT w hw0 n; let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
  let tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ); let Rt := padRestL ℓ Pt (SlotG Pt ℓ) fsCov
  let R_ext := mkHybExt2 rInit_ext rPre_ext rCD_ext rRes_ext rPost_ext rFin_ext
  have hGen : RedGenOKSum 35 w RAMMacros.none (aEnc ℓ Pt) A (FsE ℓ w Pt C encT)
      (asmExtCodeC (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) w hw0)
        (slotOtccaQC ℓ Pt C encT w hw0 n) concreteCompMapCfmCode)
      (AdvLift2Slot hWin P (elimDynRed2 (OpLift P) R_ext)) :=
    sumInl_gen2_of_asmOn_ops_sum (I := J) _ _ _ _ (fun g : J.Tag => g.isLeft = true) _
      (fsPure_extOK35 ℓ Pt w hWin.1)
      (by rw [← sEnc_eq_aEnc]; exact fsAdvSampCode_ok35 ℓ Pt C encT (SlotG Pt ℓ) hWin.1 _ rfl)
      (slotOtccaQC_ok C encT hw0 hWin.1 hWin.2 hPtL (ptBitsOf_spec hPtF).2
        (fits_fsPrimAnsCap hWin hℓ hW) (fits_fsSlotAnsCap hWin hℓ hW))
      (concreteCompMapCfmCode_ok (by have := hWin.1; omega)) hOpsDyn
      (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _) (by have := hWin.1; omega) (by have := hWin.2; omega)
  have hPhAll := fun iA iB => adv2_phases_ok (qep := qep) hWin hPtF C iA iB encT hℓ hq32 hW la
    (pFin iA iB) (hFinOK iA iB) _ _ _ _ _ _ (twoStage_phases_eq_of_eq (hInstSrc iA iB))
  obtain ⟨hInitOK, hPreOK, hCDOK, hResOK, hPostOK, hFinOK', _, hReach0⟩ := hPhAll idA idB
  let _ : BitCodec (Σ g : (LiftPadI I_src (fsSampFn ℓ Pt w hw0) Emb tbl Rt).Tag,
      ((LiftPadI I_src (fsSampFn ℓ Pt w hw0) Emb tbl Rt).dom g).denote) :=
    padDomCodec ℓ Pt C encT (SlotG Pt ℓ) I_R hI
  let _ : BitCodec (Σ qy : (Σ g : (LiftPadI I_src (fsSampFn ℓ Pt w hw0) Emb tbl Rt).Tag,
      ((LiftPadI I_src (fsSampFn ℓ Pt w hw0) Emb tbl Rt).dom g).denote),
      (wireSpec (LiftPadI I_src (fsSampFn ℓ Pt w hw0) Emb tbl Rt)).Range qy) :=
    padPairCodec ℓ Pt C encT (SlotG Pt ℓ) I_R hI
  exact dynFs2_simRC_gen hWin hPtF C encT idA idB qep q hℓ hW I_src (fsSampFn ℓ Pt w hw0) Emb tbl
    (fsTblAdv_pure_false (SlotG Pt ℓ)) Rt (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) w hw0)
    (slotOtccaQC ℓ Pt C encT w hw0 n) A (@gsuppFiniteAll_fsSlotPadA ℓ w n Pt _ ⟨0⟩ _ C encT hw0)
    .unit ⟨⟨trivial, trivial⟩, trivial⟩ rfl rfl (by dsimp only [flatDesConst, dynInTy]; omega)
    () trivial (by rw [encode_prod_len, encode_idKeyPair_length, encode_unit_length]; decide)
    ((sLayPt_layEnc (dynInTy .unit) (adm_noTbl (dynInTy .unit) rfl) ((idA, idB), ())).symm)
    rInit_ext rPre_ext rCD_ext rRes_ext rPost_ext rFin_ext hNo
    ((advWire2 ℓ Pt (SlotG Pt ℓ) (gameOf (FsPubG Pt ℓ)) (dId, ()) ()).withBridges
      (wireBridgeT J) (wireBridgeT J))
    ⟨rfl, fun _ _ => rfl, fun b => by cases b <;> rfl, fun _ _ => rfl, fun _ => rfl,
     fun b => by cases b <;> rfl, fun _ => rfl, fun _ _ => rfl⟩
    hGen hOps0 hReq0 hCost0 ⟨hInitOK, hPreOK, hCDOK, hResOK, hPostOK, hFinOK'⟩
    (fun iA iB => let h := (hPhAll iA iB).2.2.2.2.2.2.1
      ⟨h.choose, h.choose_spec.1, fun h1 h2 => by subst h1; subst h2; exact h.choose_spec.2⟩)
    hReach0

attribute [local irreducible] TwoStageCostedReduction.eval1 TwoStageCostedReduction.eval2
  runAdv2 fsRatchet2StageRC slotOtccaQC fsAdvSampCode in
private theorem dynAdv2_of_prog
    (hStepWF' : Dsl2StepWF (fsWF_slot Pt ℓ w) (fsWF_pub Pt ℓ w q) (fun _ => True) (fsQ q) () (R_cl idA idB))
    (hChDone0' : ∀ wt', (liftC (slotOtccaTargetIfaceR ℓ Pt w (hwOf hWin))
      (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)) (fsTblAdv ℓ Pt P.C P.encT (SlotG Pt ℓ))
      (noStbl (slotOtccaTargetIfaceR ℓ Pt w (hwOf hWin)))
      (reSampC (fsSampFn ℓ Pt w (hwOf hWin)) (R_cl idA idB).chDone)).queries
        wt' (fun _ => 0) = 0)
    (hPost0' : ∀ wt', (liftC (slotOtccaTargetIfaceR ℓ Pt w (hwOf hWin))
      (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)) (fsTblAdv ℓ Pt P.C P.encT (SlotG Pt ℓ))
      (noStbl (slotOtccaTargetIfaceR ℓ Pt w (hwOf hWin)))
      (reSampC (fsSampFn ℓ Pt w (hwOf hWin)) (R_cl idA idB).handlePost)).queries
        wt' (fun _ => 0) = 0)
    (hqOut' : (R_cl idA idB).totalQueries (fun _ => 1) (fun _ => 0) (fsQ q) ≤ fsQ q)
    (hTotalCost' : (R_cl idA idB).totalCost (fsQ q) ≤ ratchBud q qep) :
    DynAdv2SimAndCongr P idA idB w (hwOf hWin) n q qep cd
      (elimDynRed2 (OpLift P) R_guard) (R_cl idA idB) := by
  let hw0 := hwOf hWin
  obtain ⟨hRD, _, hEq0⟩ := dynTwoStage_guard_eq P idA idB hG hR0 hInst
  rw [hRD, hEq0]
  have hStepWF := hEq0 ▸ hStepWF'; have hChDone0 := fun wt => hEq0 ▸ hChDone0' wt
  have hPost0 := hEq0 ▸ hPost0'; have hqOut := hEq0 ▸ hqOut'; have hTotalCost := hEq0 ▸ hTotalCost'
  have hw64 : 64 ≤ w := hWin.1; have hw192 : w ≤ 192 := hWin.2
  have hcdB : cd.B = 35 := congrArg FsAdv2Code.B hcd
  have hB : 28 ≤ cd.B := by omega
  have hwB : 23 * w + 30 ≤ 128 * cd.B := by omega
  let hI := slotOtccaWireSurjR ℓ Pt w hw0; let I_src := slotOtccaTargetIface ℓ Pt
  let A := fsSlotPadA ℓ Pt P.C P.encT w hw0 n; let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
  let tbl := fsTblAdv ℓ Pt P.C P.encT (SlotG Pt ℓ); let Rt := padRestL ℓ Pt (SlotG Pt ℓ) fsCov
  let RD := elimDynRed2 (OpLift P) R_atom_ext; let RS := instDynRed2 (OpLift P) idA idB R_atom_ext
  obtain ⟨Inv1, Inv2, InvP, Reach1D, Reach2D, ReachPD, hh⟩ := dynAdv2_simRC hWin hPtL hPtF P
    idA idB qep q hℓ hq32 hW la R_guard R_atom_ext R_cl hG hσ hπ hNo pFin hFinOK hR0 hInst cd hcd
    hOpsDyn0 hOps0' hReq0' hCost0'
  have hAdv : ∀ X, (sessionClassesAbs Pt ℓ w n q).pub X →
      AdvEqW (fsWF_slot Pt ℓ w)
        (runAdv2 P (SlotG Pt ℓ) (gameOf (FsPubG Pt ℓ)) (dId, ()) () w
          (fsQ q) (fsQ q) (ratchBud q qep)
          (cd.compile ℓ Pt P.C P.encT w (reSampR2 (fsSampFn ℓ Pt w hw0) RD))
          (fun _ => X) ((idA, idB), ()))
        (evalTwoStage1 RS (fsQ q) false (fun _ => X) ()) := fun X hX =>
    dynFsAdv2_advEqW (P := P) (W := SlotG Pt ℓ) (WFit := fsWF_slot Pt ℓ w)
      (I := I_src) (f := fsSampFn ℓ Pt w hw0) (atomicSampR_deq w
        hw0) hI (slotOtccaTargetIface_fwdU ℓ Pt) rfl
      (g := gameOf (FsPubG Pt ℓ)) (idA := idA) (idB := idB) (qF := fsQ q) (qOut := fsQ q)
      (cc := ratchBud q qep) (cd := cd) (RD := RD) (RS := RS) hB hwB hh
      (fun g' x' hq => fsSlotPadA_advDflt P.C P.encT hw0 g' x' hq)
      (fun o x' u hu => fsSlotPadA_simAdv P hw0 o x' u hu)
      (fun g₀ x' y hwf => fsSlotPadA_chal P.C P.encT hw0 g₀ x' y hwf) (allGameQueries_pubQIn hX)
      (elimDynRed2_run_eq I_src (fsSampFn ℓ Pt w hw0) Emb tbl (fsTblAdv_pure_false (SlotG Pt ℓ))
        Rt idA idB () R_atom_ext (fsQ q) (fun _ => X)) hChDone0 hPost0 hqOut hTotalCost
  have hCongr : RamAdv2CongrAt P (SlotG Pt ℓ) (fsWF_slot Pt ℓ w) (fsWF_pub Pt ℓ w q)
      (sessionClassesAbs Pt ℓ w n q).pub (gameOf (FsPubG Pt ℓ)) w (fsQ q) (fsQ q)
      (ratchBud q qep)
      (PrependConstIds.prependConstIds2 w (BitCodec.encode (idA, idB))
        (cd.compile ℓ Pt P.C P.encT w (reSampR2 (fsSampFn ℓ Pt w hw0) RD))) := by
    obtain ⟨Q_ram, hQRam, hDynOK⟩ := dynRamAdv2CongrOK_of_phaseHoles (P := P) (W := SlotG Pt ℓ)
      (WFit := fsWF_slot Pt ℓ w) (I := I_src) (f := fsSampFn ℓ Pt w hw0)
      (atomicSampR_deq w hw0) hI (slotOtccaTargetIface_fwdU ℓ Pt) rfl (WF_in := fsWF_pub Pt ℓ w q)
      (Q_in := PubQIn Pt ℓ w n) (Q_dsl := fun _ => True) (g := gameOf (FsPubG Pt ℓ))
      (K_in := (sessionClassesAbs Pt ℓ w n q).pub) (idA := idA) (idB := idB) (w := w) (qF := fsQ q)
      (qOut := fsQ q) (cc := ratchBud q qep) (cd := cd) (RD := RD) (RS := RS)
      (phaseMap2Core_of_elimDyn I_src (fsSampFn ℓ Pt w hw0) Emb tbl (fsTblAdv_pure_false (SlotG Pt ℓ))
        Rt idA idB () R_atom_ext) hB hwB (Q := fun g' _ => g'.isLeft = true) hh
      (compQFit_inlR_isLeft _ A _ _) (fun _ _ _ _ _ _ => compQFit_inlR_isLeft _ A _ _)
      (fun _ _ _ _ _ _ => compQFit_inlR_isLeft _ A _ _) (fun _ _ _ _ _ _ => compQFit_inlR_isLeft _ A _ _)
      (fun g' x' hq => fsSlotPadA_advDflt P.C P.encT hw0 g' x' hq)
      (fun o x' _ u hu => fsSlotPadA_simAdv P hw0 o x' u hu) (fun _ _ hq => Bool.noConfusion hq)
      (fun g₀ x' _ y hwf => fsSlotPadA_chal P.C P.encT hw0 g₀ x' y hwf)
      (fun _ hX => allGameQueries_pubQIn hX) (fun X _ => allGameQueries_true X)
      hStepWF hPost0 hqOut hTotalCost
    exact ⟨Q_ram, hQRam, ramAdv2CongrOK_of_dyn hw64 (by change 6 ≤ numRegs; decide) hDynOK⟩
  exact ⟨hAdv, hCongr⟩

end Adv2Ctx

private theorem dynPrgRed_simAndCongr (isAuth : Bool) (j : ℕ) (hj : j < fsSlotCount (fsQ q)) :
    let hw0 := hwOf hWin; let m := slotToHybridHopIndex (fsQ q) j
    let cd := dynFsCompileCodeInst ℓ Pt P.C P.encT w hw0 n q
    let R0 := fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT (idsOf idA idB) (fsQ q)
    if isAuth then
      DynCoin2SimAndCongr P idA idB w hw0 n q qep (cd.prgRedAuth m)
        (dynFsPrgRedAuth (Pt := Pt) ℓ P.C P.encT (fsQ q) m) (R0.prgRedAuth m)
    else
      DynCoin2SimAndCongr P idA idB w hw0 n q qep (cd.prgRedZero m)
        (dynFsPrgRedZero (Pt := Pt) ℓ P.C P.encT (fsQ q) m) (R0.prgRedZero m) := by
  intro hw0 m cd R0; let C := P.C; let encT := P.encT
  have hm : m ≤ 2 * (fsQ q + maxForwardJumps + 1) := slotToHybridHopIndex_le (fsQ q) j hj
  have hbd := fsCostedRedsInst_bounds (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ
    q) (qep + 1)
  cases isAuth
  · exact dynCoin2_of_prog hWin hPtL hPtF P idA idB qep q hℓ hq32 hW m hm
      (guardTwoStageRed_pos ⟨hℓ, hm⟩ _ _ _ _ _) rfl rfl
      ⟨hybPrgZeroExt_noLIds C encT _, hybPrgZeroExt_noLIds C encT _, hybPrgZeroExt_noLIds C encT _,
       hybPrgZeroExt_noLIds C encT _, hybPrgZeroExt_noLIds C encT _, hybPrgZeroExt_noLIds C encT _⟩
      (fun iA iB => (prgRedZeroProg (lAeadR C cPSC ℓ encT (idsOf iA iB))
        (lChainPRG C.F) 1 1 (lIdeal C cPSC ℓ encT) 1 (fsQ q) maxForwardJumps m).finish)
      (fun iA iB s b y => hybFinishC_ok (idsOf iA iB) _ _ _ (isLookaheadHop m) s b y)
      (fun _ _ => guardTwoStageRed_pos ⟨hℓ, hm⟩ _ _ _ _ _)
      (fun iA iB => dynFsPrgRedZeroExt_inst_fs ℓ C encT iA iB (fsQ q) m)
      (cd.prgRedZero m) rfl (dynFsPrgRedZeroR_ops ℓ C encT hw0 (fsQ q) m)
      (fun iA iB => prgRedZeroR_ops (ℓ := ℓ) (Pt := Pt) C encT (idsOf iA iB) hw0 (fsQ q) m)
      (prgRedZero_phase_req C encT (idsOf idA idB) hw0 hWin.1)
      (prgRedZero_phase_costs C encT (idsOf idA idB) hw0 hℓ hm)
      (fun rc => prgRedZero_dsl2CoinStepWF hWin.1 hℓ hq32 C idA idB encT m rc)
      (fun wt => reSampR2_guard_chDone_zero _ _ _ _ _ wt rfl rfl)
      (prgRedZeroR_handlePost_zero (P := P) (idOf := idsOf idA idB) (fsQ q) m) (hbd.2.1 j hj).1
  · exact dynCoin2_of_prog hWin hPtL hPtF P idA idB qep q hℓ hq32 hW m hm
      (guardTwoStageRed_pos ⟨hℓ, hm⟩ _ _ _ _ _) rfl rfl
      ⟨hybPrgZeroExt_noLIds C encT _, hybPrgZeroExt_noLIds C encT _, hybPrgZeroExt_noLIds C encT _,
       hybPrgZeroExt_noLIds C encT _, hybPrgZeroExt_noLIds C encT _, hybPrgZeroExt_noLIds C encT _⟩
      (fun iA iB => (prgRedAuthProg (lAeadR C cPSC ℓ encT (idsOf iA iB))
        (lChainPRG C.F) 1 1 (lIdeal C cPSC ℓ encT) 1 (fsQ q) maxForwardJumps m).finish)
      (fun iA iB s b y => hybFinishAuthC_ok (idsOf iA iB) _ _ _ s b y)
      (fun _ _ => guardTwoStageRed_pos ⟨hℓ, hm⟩ _ _ _ _ _)
      (fun iA iB => dynFsPrgRedAuthExt_inst_fs ℓ C encT iA iB (fsQ q) m)
      (cd.prgRedAuth m) rfl (dynFsPrgRedAuthR_ops ℓ C encT hw0 (fsQ q) m)
      (fun iA iB => prgRedAuthR_ops (ℓ := ℓ) (Pt := Pt) C encT (idsOf iA iB) hw0 (fsQ q) m)
      (prgRedAuth_phase_req C encT (idsOf idA idB) hw0 hWin.1)
      (prgRedAuth_phase_costs C encT (idsOf idA idB) hw0 hℓ hm)
      (fun rc => prgRedAuth_dsl2CoinStepWF hWin.1 hℓ hq32 C idA idB encT m rc)
      (fun wt => reSampR2_guard_chDone_zero _ _ _ _ _ wt rfl rfl)
      (prgRedAuthR_handlePost_zero (P := P) (idOf := idsOf idA idB) (fsQ q)
        m) (hbd.2.2.2.2.2.2.2.1 j hj).1

private theorem dynMultiRed_simAndCongr (isAuth la : Bool) :
    let hw0 := hwOf hWin; let cd := dynFsCompileCodeInst ℓ Pt P.C P.encT w hw0 n q
    let R0 := fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT (idsOf idA idB) (fsQ q)
    if isAuth then
      DynAdv2SimAndCongr P idA idB w hw0 n q qep (cd.multiRedAuth la)
        (dynFsMultiRedAuth (Pt := Pt) ℓ P.C P.encT (fsQ q) la) (R0.multiRedAuth la)
    else
      DynAdv2SimAndCongr P idA idB w hw0 n q qep (cd.multiRed la)
        (dynFsMultiRed (Pt := Pt) ℓ P.C P.encT (fsQ q) la) (R0.multiRed la) := by
  intro hw0 cd R0; let C := P.C; let encT := P.encT
  have hbd := fsCostedRedsInst_bounds (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ
    q) (qep + 1)
  cases isAuth
  · exact dynAdv2_of_prog hWin hPtL hPtF P idA idB qep q hℓ hq32 hW la _ _ _
      (guardTwoStageRed_pos hℓ _ _ _ _ _) rfl rfl
      ⟨hybMultiExt_noLIds C encT _, hybMultiExt_noLIds C encT _, hybMultiExt_noLIds C encT _,
       hybMultiExt_noLIds C encT _, hybMultiExt_noLIds C encT _, hybMultiExt_noLIds C encT _⟩
      (fun iA iB => (multiRedProg (lAeadR C cPSC ℓ encT (idsOf iA iB))
        (lChainPRG C.F) 1 1 (lIdeal C cPSC ℓ encT) 1 (fsQ q) maxForwardJumps
        (if la then fsQ q + (maxForwardJumps + 1) else fsQ q) la).finish)
      (fun iA iB s b y => hybFinishC_ok (idsOf iA iB) _ _ _ la s b y)
      (fun _ _ => guardTwoStageRed_pos hℓ _ _ _ _ _)
      (fun iA iB => dynFsMultiRedExt_inst_fs ℓ C encT iA iB (fsQ q) la)
      (cd.multiRed la) rfl (dynFsMultiRedR_ops ℓ C encT hw0 (fsQ q) la)
      (fun iA iB => multiRedR_ops (ℓ := ℓ) (Pt := Pt) C encT (idsOf iA iB) hw0 (fsQ q) la)
      (multiRed_phase_req C encT (idsOf idA idB) hw0 hWin.1 la)
      (multiRed_phase_costs C encT (idsOf idA idB) hw0 hℓ la)
      (multiRed_dsl2StepWF hWin.1 hℓ hq32 C idA idB encT la)
      (fun wt => reSampR2_guard_chDone_zero _ _ _ _ _ wt rfl rfl)
      (multiRedR_handlePost_zero (P := P) (idOf := idsOf idA idB) (fsQ q) la)
      (hbd.2.2.1 la).2.2.1 (hbd.2.2.1 la).1
  · exact dynAdv2_of_prog hWin hPtL hPtF P idA idB qep q hℓ hq32 hW la _ _ _
      (guardTwoStageRed_pos hℓ _ _ _ _ _) rfl rfl
      ⟨hybMultiExt_noLIds C encT _, hybMultiExt_noLIds C encT _, hybMultiExt_noLIds C encT _,
       hybMultiExt_noLIds C encT _, hybMultiExt_noLIds C encT _, hybMultiExt_noLIds C encT _⟩
      (fun iA iB => (multiRedAuthProg (lAeadR C cPSC ℓ encT (idsOf iA iB))
        (lChainPRG C.F) 1 1 (lIdeal C cPSC ℓ encT) 1 (fsQ q) maxForwardJumps
        (if la then fsQ q + (maxForwardJumps + 1) else fsQ q) la).finish)
      (fun iA iB s b y => hybFinishAuthC_ok (idsOf iA iB) _ _ _ s b y)
      (fun _ _ => guardTwoStageRed_pos hℓ _ _ _ _ _)
      (fun iA iB => dynFsMultiRedAuthExt_inst_fs ℓ C encT iA iB (fsQ q) la)
      (cd.multiRedAuth la) rfl (dynFsMultiRedAuthR_ops ℓ C encT hw0 (fsQ q) la)
      (fun iA iB => multiRedAuthR_ops (ℓ := ℓ) (Pt := Pt) C encT (idsOf iA iB) hw0 (fsQ q) la)
      (multiRedAuth_phase_req C encT (idsOf idA idB) hw0 hWin.1 la)
      (multiRedAuth_phase_costs C encT (idsOf idA idB) hw0 hℓ la)
      (multiRedAuth_dsl2StepWF hWin.1 hℓ hq32 C idA idB encT la)
      (fun wt => reSampR2_guard_chDone_zero _ _ _ _ _ wt rfl rfl)
      (multiRedAuthR_handlePost_zero (P := P) (idOf := idsOf idA idB) (fsQ q) la)
      (hbd.2.2.2.2.2.2.2.2 la).2.2.1 (hbd.2.2.2.2.2.2.2.2 la).1

end Concrete2StageCtx

end ConcreteDynFsTwoStage

private theorem wrapDynFs_oneStage_congr_and_agree {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (P : SessPrimArgs ℓ Pt) (idA idB : IdentityKey) (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 := hwOf hWin; let Kc := sessionClassesAbs Pt ℓ w n q
    let qR := min (2 * q) (q + 2)
    let W := wrapFsRAMReds w idA idB (dynFsCompiledReds ℓ Pt P.C P.encT w hw0 n q)
    let M_fs := W.toMaps P w (fsQ q) (qep + 1)
    let M_cl := fsDslMaps qR
      (fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT (idsOf idA idB) (fsQ q))
    (∀ {X X'}, Kc.fs X' → AdvEqW (sharedWF_fs Pt ℓ w n q) X X' →
        AdvEqW (fsWF_pub Pt ℓ w q) (M_fs.pubRed X) (M_fs.pubRed X')) ∧
    (∀ j < fsSlotCount qR, ∀ {X X'}, Kc.slot X' → AdvEqW (fsWF_slot Pt ℓ w) X X' →
        AdvEqW (fsWF_slot Pt ℓ w) (M_fs.slotSaltRed (slotToHybridHopIndex qR j) X)
          (M_fs.slotSaltRed (slotToHybridHopIndex qR j) X')) ∧
    (∀ {X X'}, Kc.slot X' → AdvEqW (fsWF_slot Pt ℓ w) X X' →
        AdvEq (M_fs.lSaltRed X) (M_fs.lSaltRed X')) ∧
    (∀ j < fsSlotCount qR, ∀ {X X'}, Kc.slot X' → AdvEqW (fsWF_slot Pt ℓ w) X X' →
        AdvEqW (fsWF_slot Pt ℓ w) (M_fs.slotWireRed (slotToHybridHopIndex qR j) X)
          (M_fs.slotWireRed (slotToHybridHopIndex qR j) X')) ∧
    (∀ {X X'}, Kc.slot X' → AdvEqW (fsWF_slot Pt ℓ w) X X' →
        AdvEqW (wireGameFit (lWire P.C protoSignalCodec ℓ)) (M_fs.lWireRed X) (M_fs.lWireRed X')) ∧
    (∀ X, Kc.fs X → AdvEqW (fsWF_pub Pt ℓ w q) (M_fs.pubRed X) (M_cl.pubRed X)) ∧
    (∀ j < fsSlotCount qR, ∀ X, Kc.slot X →
        AdvEqW (fsWF_slot Pt ℓ w) (M_fs.slotSaltRed (slotToHybridHopIndex qR j) X)
          (M_cl.slotSaltRed (slotToHybridHopIndex qR j) X)) ∧
    (∀ X, Kc.slot X → AdvEq (M_fs.lSaltRed X) (M_cl.lSaltRed X)) ∧
    (∀ j < fsSlotCount qR, ∀ X, Kc.slot X →
        AdvEqW (fsWF_slot Pt ℓ w) (M_fs.slotWireRed (slotToHybridHopIndex qR j) X)
          (M_cl.slotWireRed (slotToHybridHopIndex qR j) X)) ∧
    (∀ X, Kc.slot X →
        AdvEqW (wireGameFit (lWire P.C protoSignalCodec ℓ)) (M_fs.lWireRed X) (M_cl.lWireRed X)) := by
  intro hw0 Kc qR W M_fs M_cl; have hw64 : 64 ≤ w := hWin.1; let C := P.C; let encT := P.encT
  let R0 := fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q)
  have hb := fsCostedRedsInst_bounds (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ
    q) (qep + 1)
  have hToMaps := wrap_dynFsCompiledReds_toMaps_eq (ℓ := ℓ) (Pt := Pt) P.C P.K P.Dh P.encPt P.encT
    P.decT P.lam hw64 n q (fsQ q) (qep + 1) idA idB
  have hPubSim := dynPubRed_simW hWin hPtL hPtF P idA idB qep q hℓ hW hq32
  have hSSSim := fun j hj => dynSlotSaltRed_simW hWin hPtL hPtF P idA idB qep q hℓ hW hq32 j hj
  have hLSSim := dynLSaltRed_simW hWin hPtL hPtF P idA idB qep q hℓ hW
  have hSWSim := fun j hj => dynSlotWireRed_simW hWin hPtL hPtF P idA idB qep q hℓ hW hq32 j hj
  have hLWSim := dynLWireRed_simW hWin hPtL hPtF P idA idB qep q hℓ hW hq32
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hRD_eq : dynFsPubRed (Pt := Pt) ℓ C encT = prependIdsRed (fsPubRedAtomic (Pt := Pt) C ℓ encT) := by
      simp only [dynFsPubRed, hℓ, ↓reduceIte]
    have hR0_eq : R0.pubRed = fsPubRedAtomic (Pt := Pt) C ℓ encT := by simp only [R0,
      fsCostedRedsInst, hℓ, ↓reduceIte]
    have hPubSim' := hPubSim; dsimp only at hPubSim'; rw [hRD_eq, hR0_eq] at hPubSim'
    have hFitPub := pubRed_dslRedWFit hWin hℓ hq32 hW C idA idB encT (fsQ q); rw [hR0_eq] at hFitPub
    have hb1 := hb.1; rw [hR0_eq] at hb1
    obtain ⟨_, hQRam, hDyn⟩ := dynRamAdv1CongrOK_of_sim (P := P) (WFit := fsWF_pub Pt ℓ w q)
      (WF_in := sharedWF_fs Pt ℓ w n q) (RD := prependIdsRed (fsPubRedAtomic (Pt := Pt) C ℓ encT))
      (RS := fsPubRedAtomic (Pt := Pt) C ℓ encT) (atomicSampR_deq w hw0) (fsaeadPubWireSurjR ℓ Pt w hw0)
      (fsaeadPubTargetIface_fwdU ℓ Pt) rfl id
      ((fsLiftRest1_prependIdsRed_init_eval (FsPubG Pt ℓ) (fsSampFn ℓ Pt w hw0)
        (fsPubRedAtomic (Pt := Pt) C ℓ encT) idA idB).trans (id_map _).symm)
      (fun _ _ => (id_map _).symm) hPubSim' (fun _ hX => hX.2.1) hFitPub hb1.2.2.1 hb1.1
    have hCompEq : W.pubRed = PrependConstIds.prependConstIds w (BitCodec.encode (idA, idB))
        ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).pubRed.compile ℓ Pt C encT w
          (reSampR (fsSampFn ℓ Pt w hw0) (prependIdsRed (fsPubRedAtomic (Pt := Pt) C ℓ encT)))) := by
      change PrependConstIds.prependConstIds w (BitCodec.encode (idA, idB))
        ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).pubRed.compile ℓ Pt C encT w
          (reSampR (fsSampFn ℓ Pt w hw0) (dynFsPubRed (Pt := Pt) ℓ C encT))) = _; rw [hRD_eq]
    have hPubCongr : RamAdv1CongrAt P (FsPubG Pt ℓ) (fsWF_pub Pt ℓ w q) (sharedWF_fs Pt ℓ w n q)
        Kc.fs (gameOf (FsG Pt ℓ)) w (fsQ q) (fsQ q) (fsBud q qep) W.pubRed := by
      rw [hCompEq]; exact ⟨_, hQRam, ramAdv1CongrOK_of_dyn hw64 (by change 6 ≤ numRegs; decide) hDyn⟩
    exact fun {_ _} hX' hXX' => let ⟨_, hQ, hOK⟩ := hPubCongr
      ramAdv1CongrOK_advEqW hOK (sharedWF_fs_default ℓ w n q) (hQ _ hX') hXX'
  · intro j hj; rw [show qR = fsQ q from rfl]; let m := slotToHybridHopIndex (fsQ q) j
    have h := elimDyn_ramAdv1Congr_advEqW hw64 (P := P) (fsSampFn ℓ Pt w hw0)
      (atomicSampR_deq w hw0) (slotOtccaWireSurjR ℓ Pt w hw0) (slotOtccaTargetIface_fwdU ℓ Pt) rfl
      (cd := (dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).slotSaltRed m)
      (dynFsSlotSaltRedExt (Pt := Pt) ℓ C encT (fsQ q) m) (dynFsSlotSaltRedExt_inst_fs ℓ C encT
        idA idB (fsQ q) m)
      (hSSSim j hj) (fun _ _ => allGameQueries_true _) (slotSaltRed_dslRedWFit hw64 hℓ C idA idB
        encT (fsQ q) m)
      (hb.2.2.2.1 j hj).2.2.1 (hb.2.2.2.1 j hj).1 (fsWF_slot_default ℓ w)
    exact fun {X X'} hX' hXX' => h X X' hX' hXX'
  · have h := elimDyn_ramAdv1Congr_advEqW hw64 (P := P)
      (fsSampFn ℓ Pt w hw0) (atomicSampR_deq w hw0) (saltPrfWireSurjR ℓ Pt w hw0)
      (saltPrfTargetIface_fwdU ℓ Pt) rfl (cd := (dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).lSaltRed)
      (dynFsLSaltRedExt (Pt := Pt) ℓ C encT) (dynFsLSaltRedExt_inst_fs ℓ C encT idA idB (fsQ q))
      hLSSim (fun _ _ => allGameQueries_true _) (lSaltRed_dslRedWFit hw64 hℓ C idA idB encT (fsQ q))
      hb.2.2.2.2.1.2.2.1 hb.2.2.2.2.1.1 (fsWF_slot_default ℓ w)
    exact fun {X X'} hX' hXX' => advEqW_true_iff.mp (h X X' hX' hXX')
  · intro j hj; rw [show qR = fsQ q from rfl]; let m := slotToHybridHopIndex (fsQ q) j
    have h := elimDyn_ramAdv1Congr_advEqW hw64 (P := P) (fsSampFn ℓ Pt w hw0)
      (atomicSampR_deq w hw0) (slotOtccaWireSurjR ℓ Pt w hw0) (slotOtccaTargetIface_fwdU ℓ Pt) rfl
      (cd := (dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).slotWireRed m)
      (dynFsSlotWireRedExt (Pt := Pt) ℓ C encT (fsQ q) m) (dynFsSlotWireRedExt_inst_fs ℓ C encT
        idA idB (fsQ q) m)
      (hSWSim j hj) (fun _ _ => allGameQueries_true _) (slotWireRed_dslRedWFit hw64 hℓ C idA idB
        encT (fsQ q) m)
      (hb.2.2.2.2.2.1 j hj).2.2.1 (hb.2.2.2.2.2.1 j hj).1 (fsWF_slot_default ℓ w)
    exact fun {X X'} hX' hXX' => h X X' hX' hXX'
  · have h := elimDyn_ramAdv1Congr_advEqW hw64 (P := P) (fsSampFn ℓ Pt w hw0)
      (atomicSampR_deq w hw0) (wireOtccaSurjR ℓ Pt w hw0) (wireOtccaTargetIface_fwdU ℓ Pt) rfl
      (cd := (dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).lWireRed)
      (dynFsLWireRedExt (Pt := Pt) ℓ C encT (fsQ q)) (dynFsLWireRedExt_inst_fs ℓ C encT idA idB (fsQ q))
      hLWSim (fun _ hX => hX.2.1) (lWireRed_dslRedWFit (n := n) hw64 hℓ C idA idB encT (fsQ q))
      hb.2.2.2.2.2.2.1.2.2.1 hb.2.2.2.2.2.2.1.1 (fsWF_slot_default ℓ w)
    exact fun {X X'} hX' hXX' => h X X' hX' hXX'
  · intro X hX; rw [hToMaps.1 X]; exact hPubSim.advEqW (atomicSampR_deq w
    hw0) _ (fsaeadPubTargetIface_fwdU ℓ Pt) rfl hX
  · intro j hj X hX; rw [hToMaps.2.2.2.1 _ X]; exact (hSSSim j hj).advEqW (atomicSampR_deq w
    hw0) _ (slotOtccaTargetIface_fwdU ℓ Pt) rfl hX
  · intro X hX; rw [hToMaps.2.2.2.2.1 X]; exact advEqW_true_iff.mp (hLSSim.advEqW (atomicSampR_deq
    w hw0) _ (saltPrfTargetIface_fwdU ℓ Pt) rfl hX)
  · intro j hj X hX; rw [hToMaps.2.2.2.2.2.1 _ X]; exact (hSWSim j hj).advEqW (atomicSampR_deq w
    hw0) _ (slotOtccaTargetIface_fwdU ℓ Pt) rfl hX
  · intro X hX; rw [hToMaps.2.2.2.2.2.2.1 X]; exact hLWSim.advEqW (atomicSampR_deq w
    hw0) _ (wireOtccaTargetIface_fwdU ℓ Pt) rfl hX

public section

/-- **Unconditional Dynamic FS Congruence & Agreement (`#30–#39`, Zero Residual)** on
`dynFsMapsAt P w (fsQ q) (qep + 1) idA idB (dynFsCompiledReds ℓ Pt C encT w hw0 n q)` for
arbitrary `lam : Pt` (including `lam = 0`). -/
theorem dynFs_congr_and_agree {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hn : sessionWireMin ≤ n)
    (WF_f8 : ∀ t : (Fig8G Pt ℓ).Domain, (Fig8G Pt ℓ).Range t → Prop)
    (WF_df : ∀ t : (Fig8DFG Pt ℓ).Domain, (Fig8DFG Pt ℓ).Range t → Prop)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 := pos_of_ramWordWindow hWin
    let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
    let wf : WFits Pt ℓ :=
      { f8 := WF_f8, df := WF_df, fs := sharedWF_fs Pt ℓ w n q,
        pub := fsWF_pub Pt ℓ w q, slot := fsWF_slot Pt ℓ w,
        wire := wireGameFit (lWire C protoSignalCodec ℓ) }
    let Kc := sessionClassesAbs Pt ℓ w n q
    let M_fs := dynFsMapsAt P w (fsQ q) (qep + 1) idA idB (dynFsCompiledReds ℓ Pt C encT w hw0 n q)
    let M_cl := dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q)
    FsCongrW wf Kc (min (2 * q) (q + 2)) M_fs ∧
      FsAgreeW wf Kc (min (2 * q) (q + 2)) M_fs M_cl.fs := by
  let _ := hn; intro hw0 P wf Kc M_fs M_cl
  have h6 : 6 ≤ numRegs := by decide
  have heq : (wrapFsRAMReds w idA idB (dynFsCompiledReds ℓ Pt C encT w hw0 n q)).toMaps P w (fsQ
    q) (qep + 1) = M_fs :=
    wrapFsRAMReds_toMaps_eq_record P hWin.1 (fsQ q) (qep + 1) idA idB _
      h6 (fun _ => h6) (fun _ => h6) (fun _ => h6) h6 (fun _ => h6) h6 (fun _ => h6) (fun _ => h6)
  rw [← heq]
  let R0 := fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q)
  have hMcl_eq : M_cl.fs = fsDslMaps (min (2 * q) (q + 2)) R0 := by
    change fsDslMaps (min (2 * q) (q + 2)) (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh
      encPt encT decT lam qep q).fs = _
    rw [v1SessionRedsHaltedClamped_fs]; rfl
  have hToMaps := wrap_dynFsCompiledReds_toMaps_eq (ℓ := ℓ) (Pt :=
    Pt) C K Dh encPt encT decT lam hWin.1 n q (fsQ q) (qep + 1) idA idB
  obtain ⟨cPub, cSS, cLS, cSW, cLW, aPub, aSS, aLS, aSW, aLW⟩ :=
    wrapDynFs_oneStage_congr_and_agree hWin hPtL hPtF P idA idB qep q hℓ hq32 hW
  have hPZ := fun j hj => dynPrgRed_simAndCongr hWin hPtL hPtF P idA idB qep q hℓ hq32 hW false j hj
  have hPA := fun j hj => dynPrgRed_simAndCongr hWin hPtL hPtF P idA idB qep q hℓ hq32 hW true j hj
  have hMR := fun la => dynMultiRed_simAndCongr hWin hPtL hPtF P idA idB qep q hℓ hq32 hW false la
  have hMA := fun la => dynMultiRed_simAndCongr hWin hPtL hPtF P idA idB qep q hℓ hq32 hW true la
  exact
    ⟨{ pubRed := cPub
       prgRedZero := fun j hj {_ _} hX' hXX' => let ⟨_, hQ, hOK⟩ := (hPZ j hj).congrOK
         ramCoin2CongrOK_prgEq hOK (fsWF_pub_default ℓ w q) (hQ _ hX') hXX'
       multiRed := fun la {_ _} hX' hXX' => let ⟨_, hQ, hOK⟩ := (hMR la).congrOK
         ramAdv2CongrOK_advEqW hOK (fsWF_pub_default ℓ w q) (hQ _ hX') hXX'
       slotSaltRed := cSS, lSaltRed := cLS, slotWireRed := cSW, lWireRed := cLW
       prgRedAuth := fun j hj {_ _} hX' hXX' => let ⟨_, hQ, hOK⟩ := (hPA j hj).congrOK
         ramCoin2CongrOK_prgEq hOK (fsWF_pub_default ℓ w q) (hQ _ hX') hXX'
       multiRedAuth := fun la {_ _} hX' hXX' => let ⟨_, hQ, hOK⟩ := (hMA la).congrOK
         ramAdv2CongrOK_advEqW hOK (fsWF_pub_default ℓ w q) (hQ _ hX') hXX' },
     { pubRed := fun X hX => by rw [hMcl_eq]; exact aPub X hX
       prgRedZero := fun j hj X hX rc => by
         rw [hMcl_eq, hToMaps.2.1 _ X rc]; exact (hPZ j hj).prgEq X hX rc
       multiRed := fun la X hX => by
         rw [hMcl_eq, hToMaps.2.2.1 la X]; exact (hMR la).advEqW X hX
       slotSaltRed := fun j hj X hX => by rw [hMcl_eq]; exact aSS j hj X hX
       lSaltRed := fun X hX => by rw [hMcl_eq]; exact aLS X hX
       slotWireRed := fun j hj X hX => by rw [hMcl_eq]; exact aSW j hj X hX
       lWireRed := fun X hX => by rw [hMcl_eq]; exact aLW X hX
       prgRedAuth := fun j hj X hX rc => by
         rw [hMcl_eq, hToMaps.2.2.2.2.2.2.2.1 _ X rc]; exact (hPA j hj).prgEq X hX rc
       multiRedAuth := fun la X hX => by
         rw [hMcl_eq, hToMaps.2.2.2.2.2.2.2.2 la X]; exact (hMA la).advEqW X hX }⟩

end

end Computational.Proofs.WordRAM.Session.DynSpkRegimeFsCongr
