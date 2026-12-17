/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt -- proof-setup: allow-public-import WCost appears in exported S1 budget theorem signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ -- proof-setup: allow-public-import wtStageExtra appears in exported S1 budget theorem signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import SessAdv1Spec, SessCoin1Spec, and sessPhaseTimeStd appear in exported S1 signatures
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight -- proof-setup: allow-public-import dynSessionRAMRedsTight appears in exported S1 signatures
public import Computational.Proofs.WordRAM.Session.SessionAllPrimCap -- proof-setup: allow-public-import sessAllPrimCap appears in exported S1 signatures
public import Computational.Proofs.WordRAM.Session.SpkCompile -- proof-setup: allow-public-import compileSessBaseAdv, compileSessCoinBase, and extractPtPrfBaseWireBij appear in exported S1 signatures
public import Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit -- proof-setup: allow-public-import Hop2BaseRuntimeBounds, Hop2CoinRuntimeBounds, unqueryPtEqR, and wOpSampNonPtEq appear in exported S1 signatures
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib -- proof-setup: allow-public-import SessBaseTightRuntimeBounds, SessCoinTightRuntimeBounds, SpkFlatInputTy2048, and spkOpCapTight appear in exported S1 signatures
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Session.AutoSessBankedCore
import Computational.Proofs.WordRAM.Session.BankedSessionCanonQ
import Computational.Proofs.WordRAM.Session.SessionTouchedSlices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unified Slice `s1` (`#25`–`#29` + `spkLeakRedU`) Core Functor (`Session/BankedRegimeS1Core`)

**Not trusted.** Consolidates and parameterizes the shared Slice `s1` compiler, query-cap,
`1024`-divisor `XQ`, `spkLeakRedU`, and 4-regime (`sessBaseTight` / `hop2PtPrf` /
`sessCoinTight` / `hop2Coin`) banked-phase reducers.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.BankedRegimeS1Core

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoVerification.E2E (Bytes ratchetCostBudgetN spkHopBudgetN spkLeakRedUBudgetN
  spkSwapHybridCount)
open CryptoVerification.E2E.Abstract (ptPrfAnsBudget ratchetCostBudgetA sessGameAnsBudget
  sessionAnsSlack sessionGameAnsBound)
open CryptoVerification.E2E.HeadlineSpk (spkLeakRedUAtomicProg)
open CryptoVerification.E2E.RAM (PtPrfG SessG SessionRAMReds advWire gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open SessionPrim (SessOp sessPrimSpec)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer OracleRangeCodec RAMCfg
  RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK
  RAMWordWindow ShortAnsAt ansBudgetSum evalRAMPhase restrictAnsAt stepFuel)
open _root_.MainSecurity.RAMBound (nativeWire ramQueryIOK ramTime ramTime0 ramTimeK)
open _root_.ReductionDsl (B BV256 Comp CostedReduction Env Expr GameCodec Iface Ops PK PtT Sig
  Ty U32 U64 atomicSessionOps atomicSig coinOnlyIface e2eSessionCodec extractPtPrfBaseIface
  extractPtPrfCodec spqrDirT spqrEpochLinkT spqrParamsT spqrPrevEntryT)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_bool_length
  encode_unit_length lawfulBitCodec_bitVec lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl PostLe SampQTbl TEmbed liftC liftC_cost_le
  postC_get withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (grpIn noStbl sampRest sessIface sessTblL
  spqrIn symIn)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_plain_len
  shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Compile.CanonLoops (concreteCompileComp_canonOn_on
  concreteLoopCanonOK)
open Computational.Proofs.WordRAM.Compile.CanonQueries (GenCanonC QueryCodeCanonOn
  exprGenOKF_of_genOK genCanon_bind genCanon_caseOpt genCanon_caseSum genCanon_ite
  genCanon_queryAt genCanon_ret genCanon_sample
  ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso ramPhaseCanonQueriesWhere_of_desSerOK_wireIso
  wireQDom_of_compQFit)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq
  compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode blockAt_cons_right
  blockAt_whole frameDiscipline_mono)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK compilePhase phaseFuel
  phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG RedGenOK1 compileRedB
  desSerOKG_of_desSerOK phaseOKG_of_genOKC wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode compileExpr exprExtra exprLen
  exprReq)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (CompMapCfmCode QueryCode SampCode
  SampCodeOK asmExtCodeC concreteCompMapCfmCode concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl
  atomicSpqrStateSplitTbl_OK atomicSpqrStateSplitTbl_covers_spqrStateSplit)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW FrameDiscipline
  FrameRepr Repr ValFitsW gsupp numRegs regFp regHp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (Repr_lower_all)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK DesPre Hmax InOK InvN LayoutOK
  Repr_valFitsW desStore_facts desStore_spec det_post fits_mono loadCfg pairLoadCode
  pairLoadCode_exec pairLoadCode_safe ramLoad_eq regLen regOut regSt regX serPreCode
  serPreCode_exec stStoreCode writeWords_input_lt)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltSnap)
open Computational.Proofs.WordRAM.Compile.Prims (Repr_stable SafeAll exec execs straight_spec)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.ReSamp (cost_reSampC queries_reSampC reSampC reSampI
  reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono det_seq)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (GenOKT)
open Computational.Proofs.WordRAM.Compile.Touched.CompLoops (CompMapCfmOKHT SampCodeOKHT
  concreteCompMapCfmCode_okHT genCHT_bind genCHT_caseOpt genCHT_caseSum genCHT_foldM
  genCHT_ite genCHT_iter genCHT_query_on genCHT_sample)
open Computational.Proofs.WordRAM.Compile.Touched.ExprComp (genCHT_anyM genCHT_findM)
open Computational.Proofs.WordRAM.Compile.Touched.Inline.BlobEq (blobEqOp_OKT)
open Computational.Proofs.WordRAM.Compile.Touched.MacroWord (DesOKT)
open Computational.Proofs.WordRAM.Compile.Touched.Native (NSerIT)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (SerNatOKPT)
open Computational.Proofs.WordRAM.Compile.Touched.Queries (curveOpDomSer_t
  extractPtPrfChalSer_t grpOpDomSer_t ptDecDomSer_t ptEncDomSer_t samplePtDomSer_t
  spqrFlatOpDomSer_t symOpDomSer_t)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (CompOKGHT_ret GenOKCHT PrimOKCHT
  QueryCodeOKOnHT)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR
  atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt (WCost wCost_of_guarded
  wCost_pure wCost_query_inr_bind)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_sessPrimQuery)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (CoinPhaseQBound CoinPhaseQSpec)
open Computational.Proofs.WordRAM.Link.BankedChainStages (PhaseQSpec StagePhaseQBound
  primCallWords stageQBufOKWhere stageQBufOKWhere_true_iff)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Link.TransducerCompose (simPrimAdv)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl grpCod_adm
  singleOracleSigma_encode_split spqrCod_adm symCod_adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (layNoNatTag_sLayPt ptBitsOf ptBitsOf_spec
  sLayPt)
open Computational.Proofs.WordRAM.Native.SessQuerySer (curveOpDomSer curveOpDomSer_bits
  extractPtPrfChalSer extractPtPrfChalSer_bits extractPtPrfChalSer_bits_inr flatTimeConst
  grpOpDomSer grpOpDomSer_bits layNoNatTag lawful_wireBij_domCodec prefixedFlatSer_time_le
  ptDecDomSer ptDecDomSer_bits ptEncDomSer ptEncDomSer_bits regQ_ge13 sEnc_eq_aEnc
  samplePtDomSer samplePtDomSer_bits sessDomSer sessDomTy sessOpFlat spqrFlatOpDomSer
  spqrFlatOpDomSer_bits spqrOpFlat symOpDomSer symOpDomSer_bits tyFlat tyFlat_noTbl)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.Session.AutoSessBankedCore (sessCod_cap_16_le_ndesTD_2048
  sessDomSer_bits_32_le_pre wCost_mono_rem wCost_of_compXB_div wCost_zero_of_queries_zero)
open Computational.Proofs.WordRAM.Session.BankedSessionCanonQ (coinQBufOK_of_sessCoinBase
  sessBasePtPrfQueryCodeTight_canonOn sessCoinBaseQueryCodeTight_canonOn
  spkPureRestQueryCode_canonOn stageQBufOK_of_sessBasePtPrf stageQBufOK_of_spkPureRest)
open Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ (PrimQWithin
  phaseOKG_wCost_ramRunPhase_q primCallWords_le_div primQWithin_restrictAnsAt_iff_wCost2
  splitQWithin_restrictAnsAt_iff_wCost3 wCost_evalRAMPhase_wireIso wtStageExtra wtStageGame
  wtStagePrim)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (AllGameQueriesWhere SessAdv1Spec
  SessCoin1Spec sessAdv1Spec_hQOutSem_of_qGame_le sessPhaseTimeStd sessQueryMaxPtPrf
  sessRefuseCtCap)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynSessionRAMRedsTight)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (reSampQC)
open Computational.Proofs.WordRAM.Session.Fig8LiftCosts (postC_sessTbl_le_one)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (atomicSessionOps_cost_pos
  wOpSamp)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (coinEmb compileRedB_reSampR
  dropSamplePtC dropSamplePtC_cost dropSamplePtC_queries isSamplePt
  liftC_queries_wBaseQ_eq liftSessBaseRed liftSessCoinBaseRed noSamp noSamplePt_sessCoinPt_liftC
  noSamplePt_sessPt_liftC ptStbl ptStblC pureToSessOps reSampEC sessBaseIface sessBaseReSampFn
  sessBaseReSampWireBij sessBaseWireBij sessCoinBaseIface sessCoinBaseReSampFn
  sessCoinBaseReSampWireBij sessCoinBaseWireBij sessPtIface sessRestReSampFn sessRestReSampWireBij
  sessTblC wBaseQ withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr (KSerI kFlatSer kListBits
  kListLoopT kserBase kserBool kserListGen kserListInner kserListOuter kserNat kserOpt
  kserPrefixed kserProd kserSum kserUnit spqrChainAddEpochDomSer spqrChainAddEpochDomSer_bits
  spqrChainKSer spqrDirKSer spqrEpochLinkKSer)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFCodec (encode_nat_length_le)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (compileExpr_sessSpqrExtCode_ok
  pureOkOpB sessOkOpB sessSpqrExtCode)
open Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile (SessHonestAns)
open Computational.Proofs.WordRAM.Session.SessionAllPrimCap (sessAllPrimCap
  shortAnsNonemptyAt_sessAllPrimCap)
open Computational.Proofs.WordRAM.Session.SessionTouchedClose
  (compileComp_sessPureExtCode_ok35HT
  nativeQueryPrimOKNPt_cap_HT nativeRC_finish_touched_lt nativeRC_handle_touched_lt
  nativeRC_init_touched_lt ramPhaseHaltsStepAt_mono_post_sess sessAtomicSampCodeR_ok35HT
  sessSpqrExtCode_genOKT_35 sessionRAMTimeMax_four_mul_lt_bankSize shortAnsNonemptyAt_ptPrf)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices (desSerOKG_nativeRC_finish
  desSerOKG_nativeRC_handle flatPtCodecCode_desOKT_of_fits
  flatPtCodecCode_serNatOKPT queriesIn_true_s1 ramPhaseHaltsStepAt_of_phaseOKG_q_wireIso
  sessGameCodecCode_desOKT_flat sessGameCodecCode_desOKT_step_sharp
  sessGameCodecCode_serNatOKPT_flat sessGameCodecCode_serNatOKPT_step
  sessGameCodecCode_serNatOKPT_step_zero smRBits_pair_encode
  spkPureRestExtCodeC_extOKCHaltOn_uncond spkPureRest_cod_le_cap spkSess_bool_tD_le_s1
  spkSess_lay_ok_s1 spkSess_q_tD_le_s1 spkSess_tD_ge3_s1 spqrChainAddEpochDomSer_nserIT)
open Computational.Proofs.WordRAM.Session.SpkCompile (compilePureRestAdv compileSessBaseAdv
  compileSessCoinBase extractPtPrfBaseWireBij postLe_sessTblC ptPrf_primAdd_domain)
open Computational.Proofs.WordRAM.Session.SpkExtCode (SerNatOKP blockAt_finN_des
  blockAt_finN_ser blockAt_initN_des blockAt_initN_ser blockAt_stepN_des blockAt_stepN_ser
  finishPCN gen_of_exprGen_asmOn handlePCN initPCN nativeRC preReSampAtomicSampCode
  reSampEC_sessBase_eq reSampEC_sessCoinBase_eq reSampEC_sessRest_eq serHaltNat_spec
  sessInlineExtCode_extOKOn_false sessLiftOpPred sessPureExtCode)
open Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit (CompPE ExprPureOrTopPtEq
  Hop2BaseRuntimeBounds Hop2CoinRuntimeBounds PtEqTagWit compPE_unqueryPtEqC
  compileExpr_hop2ExtCode_ok compileSessBaseAdv_hop2_eq compileSessCoinBase_hop2_eq
  cost_unqueryPtEqC_bounds hop2Coin_compReq_le hop2Coin_tight_redGenOK1 hop2ExtCode
  hop2PtPrf_compReq_le hop2PtPrf_tight_redGenOK1 mkHop2CoinParamsTight mkHop2PtPrfParamsTight
  mkPtEqRet ptBlobEqSpec ptEqTagBase? ptEqTagBase?_qCost ptEqTagCoin? ptEqTagCoin?_qCost
  queriesIn_unqueryPtEqC unqueryPtEqC unqueryPtEqR wOpSampNonPtEq)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (flatPtCodecCode nativeWire_decodeOut
  sessRest_ptPrf_adm spkLeakRedUParams spkLeakUCap spkLeakUReSampProg spkLeakUReSampProg_eq
  spkPhaseSlack spkPureRestQueryCode spkPureRestQueryCode_okOn)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps
  (reSamp_liftSessCoinBaseRed_redOps_spqrSplit)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinSim
  (reSamp_liftSessBaseRedPt_redOps_spqrSplit)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (inOK_of_len_le sessGameCodecCode
  smRBits smRMaxFlatConst smR_decR)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SessBaseTightRuntimeBounds
  SessCoinTightRuntimeBounds SpkFlatInputTy2048 mkSpkSessBaseParamsTight
  mkSpkSessCoinParamsTight sessBasePtPrfAnsPredTight sessBasePtPrfCapTight
  sessBasePtPrfCapTight_le sessBasePtPrfQueryCodeTight sessBasePtPrf_tight_compReq_le
  sessBasePtPrf_tight_redGenOK1 sessCoinBaseAnsPredTight sessCoinBaseCapTight
  sessCoinBaseCapTight_le sessCoinBaseQueryCodeTight sessCoinBaseTightDynKit
  sessCoinBase_tight_compReq_le sessCoinBase_tight_redGenOK1 spkOpCapTight)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (compQFit_true compReq_reSampC
  mkCapTagEntry nativeRC_reSampR_eq sessBasePtPrf_adm sessBasePtPrf_pair_split
  sessCoinBase_adm sessCoinBase_pair_split spkSessDelta spkSessDst spkSessFB spkSessHB
  spkSessRespCap spkSessTD spkSessTS spkSessXF spkSessXI spkSessXS)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)

/-! ## §1. Public Bundles, Static Bounds, Cost/Bank Bounds, & Budget Helpers -/

public section

structure SessionS1PhaseSpecs (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (w n_red qep q : ℕ) (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (D : SessionRAMReds)
    (nAns_sess : ℕ := sessionGameAnsBound ℓ qep n_red)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1) : Prop where
  spkLeakRed :
    SessAdv1Spec ℓ Pt (SessG ℓ) (PtPrfG Pt) (fun _ => nAns_sess) n_red
      ptPrfAnsBudget sessQueryMaxPtPrf ((IdentityKey × IdentityKey) × BitVec 256) Unit ()
      .unitAIn w n_red q (q + 1) (spkHopBudgetN q qep ℓ)
      (sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red)
      primImpl D.spk.spkLeakRed (fun _ => True) (fun _ => True) (fun _ _ => True) bPrim
  spkLeakRedU :
    SessAdv1Spec ℓ Pt (PtPrfG Pt) (PtPrfG Pt) ptPrfAnsBudget sessQueryMaxPtPrf
      ptPrfAnsBudget sessQueryMaxPtPrf Unit (BitVec 256) (0 : BitVec 256) (.slotAIn 256)
      w n_red (q + 1) (q + 1) (spkLeakRedUBudgetN q)
      (sessPhaseTimeStd ℓ q (q + 1) (spkLeakRedUBudgetN q) n_red)
      primImpl D.spk.spkLeakRedU (fun _ => True) (fun _ => True) (fun _ _ => True) bPrim
  hop2PrgRedK : ∀ j < spkSwapHybridCount,
    SessCoin1Spec ℓ Pt (SessG ℓ) (fun _ => nAns_sess) n_red
      ((IdentityKey × IdentityKey) × (BitVec 256 × (BitVec 256 × BitVec 256)))
      w n_red q (spkHopBudgetN q qep ℓ)
      (sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red)
      (D.spk.hop2PrgRedK j) (fun _ => True) (fun _ _ => True) bPrim
  hop2PrfRedK : ∀ j < spkSwapHybridCount,
    SessAdv1Spec ℓ Pt (SessG ℓ) (PtPrfG Pt) (fun _ => nAns_sess) n_red
      ptPrfAnsBudget sessQueryMaxPtPrf ((IdentityKey × IdentityKey) × BitVec 256) Unit ()
      .unitAIn w n_red q q (spkHopBudgetN q qep ℓ)
      (sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red)
      primImpl (D.spk.hop2PrfRedK j) (fun _ => True) (fun _ => True) (fun _ _ => True) bPrim
  epoch0Red :
    SessCoin1Spec ℓ Pt (SessG ℓ) (fun _ => nAns_sess) n_red
      ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256))
      w n_red q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      D.epoch0Red (fun _ => True) (SessHonestAns (sessRefuseCtCap ℓ) w) bPrim
  uniformStartRed :
    SessCoin1Spec ℓ Pt (SessG ℓ) (fun _ => nAns_sess) n_red
      ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256))
      w n_red q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      D.uniformStartRed (fun _ => True) (SessHonestAns (sessRefuseCtCap ℓ) w) bPrim

theorem sessGameAnsBudget_le_sessionGameAnsBound {ℓ qep : ℕ} (hℓ : ℓ < 10 ^ 6)
    (gq : (SessG ℓ).Domain) :
    sessGameAnsBudget ℓ qep gq ≤ sessionGameAnsBound ℓ qep 0 := by
  rcases gq with (((_ | _) | _) | _) | _ <;>
    (dsimp only [sessGameAnsBudget, sessionGameAnsBound, sessionAnsSlack]; omega)

@[expose, reducible] def S1ThreePhases {ι_out κ : Type} (T_out : OracleSpec ι_out)
    [BitCodec T_out.Domain] [BitCodec (Σ q', T_out.Range q')]
    (G : OracleSpec κ) [BitCodec G.Domain] [OracleRangeCodec G] [BitCodec (Σ q', G.Range q')]
    (w : ℕ) (ansW : T_out.Domain → ℕ) (qBufW : ℕ → List Bool → Prop)
    (ansG : G.Domain → ℕ) (nG : ℕ) (ansPredIn : (gq : G.Domain) → G.Range gq → Prop)
    (αIn : Type) [BitCodec αIn]
    (qI qS qF : ℕ)
    (QBI : ∀ {r}, RAMProgram r → ℕ → αIn → Prop)
    (QBS : ∀ {r}, RAMProgram r → ℕ → RAMSnapshot r → G.Domain → Prop)
    (QBF : ∀ {r}, RAMProgram r → ℕ → RAMSnapshot r → Bool → Prop)
    (T_ram : OracleRAMTransducer) (tInit tStep tFin : ℕ)
    (initPost : αIn → List Bool → RAMSnapshot T_ram.r → Prop)
    (Inv : αIn → ℕ → RAMSnapshot T_ram.r → Prop) : Prop :=
  ∀ x : αIn, (BitCodec.encode x).length ≤ 4096 →
    (RAMPhaseHaltsStepAt T_out w T_ram.initP tInit qI (bankSz w) ansW
      (fun s => ∀ a ∈ s, a < bankSz w) (initPost x)
      (RAMSnapshot.empty T_ram.r) (BitCodec.encode x) ∧
     RAMPhaseCanonQueriesWhere T_out w qBufW
       T_ram.initP tInit ansW (RAMSnapshot.empty T_ram.r) (BitCodec.encode x) ∧
     QBI T_ram.initP tInit x) ∧
    (∀ (fuel : ℕ) (snap : RAMSnapshot T_ram.r), Inv x (fuel + 1) snap →
      ∀ gq : G.Domain, True → (BitCodec.encode gq).length ≤ nG →
        RAMPhaseHaltsStepAt T_out w T_ram.handleP tStep qS (bankSz w) ansW
          (fun s => ∀ a ∈ s, a < bankSz w)
          (fun outBits snap' =>
            outBits.length ≤ ansG gq ∧
            BitCodec.encode (⟨gq, (gameOf G).decR gq outBits⟩ : Σ q', G.Range q') =
              BitCodec.encode gq ++ outBits ∧
            ansPredIn gq ((gameOf G).decR gq outBits) ∧ Inv x fuel snap')
          snap (BitCodec.encode gq) ∧
        RAMPhaseCanonQueriesWhere T_out w qBufW
          T_ram.handleP tStep ansW snap (BitCodec.encode gq) ∧
        QBS T_ram.handleP tStep snap gq) ∧
    (∀ (fuel : ℕ) (snap : RAMSnapshot T_ram.r), Inv x fuel snap → ∀ b : Bool,
        RAMPhaseHaltsStepAt T_out w T_ram.finishP tFin qF (bankSz w) ansW
          (fun s => ∀ a ∈ s, a < bankSz w) (fun _ _ => True) snap [b] ∧
        RAMPhaseCanonQueriesWhere T_out w qBufW T_ram.finishP tFin ansW snap [b] ∧
        QBF T_ram.finishP tFin snap b)

@[expose, reducible] def S1Adv1GoalGen {κ : Type} (ℓ w n_red q qStep qOut c_map : ℕ)
    (G_in : OracleSpec κ) [BitCodec G_in.Domain] [OracleRangeCodec G_in] [BitCodec (Σ q', G_in.Range q')]
    (ansIn : G_in.Domain → ℕ) (nG : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (aIn : Type) [BitCodec aIn] (dA : aIn) (rInT : Type) [BitCodec rInT]
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) (T_ram : OracleRAMTransducer)
    (initOut : rInT → List Bool → Prop) : Prop :=
  ((∀ pq a, a ∈ support (primImpl pq) → ShortAnsAt (sessPrimSpec ℓ Pt) bPrim pq a) →
    ∀ (A_adv : aIn → OracleComp (unifSpec + G_in) Bool),
      (∀ a, IsQueryBoundP (A_adv a) (fun q' => q'.isRight = true) qStep) →
      (∀ a, AllGameQueriesWhere nG (fun _ => True) (A_adv a)) →
      ∀ (x dIn_x : rInT), (BitCodec.encode x).length ≤ 4096 →
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := PtPrfG Pt) ptPrfAnsBudget)
            (simulateQ (simPrimAdv primImpl (PtPrfG Pt))
              (T_ram.evalKernel w RAMMacros.none
                (advWire ℓ Pt (PtPrfG Pt) (gameOf G_in) dIn_x dA) A_adv x qStep)))
          (fun q' => q'.isRight = true) qOut) ∧
  (∃ (tInit tStep tFin : ℕ) (Q_init Q_step Q_fin : PhaseQSpec)
    (Inv : rInT → ℕ → RAMSnapshot T_ram.r → Prop),
    tInit ≤ T_ram.tInit ∧
    (∀ gq : G_in.Domain, True → (BitCodec.encode gq).length ≤ nG →
      tStep ≤ stepFuel w T_ram.tStep T_ram.tStepK (gameOf G_in) gq) ∧
    tFin ≤ T_ram.tFin ∧
    tInit + qStep * tStep + tFin ≤ sessPhaseTimeStd ℓ q qStep c_map n_red ∧
    Q_init.qPrim + qStep * Q_step.qPrim + Q_fin.qPrim ≤ c_map ∧
    Q_init.qGame ≤ 4 ∧ Q_step.qGame ≤ 2 ∧ Q_fin.qGame ≤ 4 ∧
    Q_init.bPrimWords ≤ 512 ∧ Q_step.bPrimWords ≤ 512 ∧ Q_fin.bPrimWords ≤ 512 ∧
    Q_init.wPrimExtra + qStep * Q_step.wPrimExtra + Q_fin.wPrimExtra ≤
      64 * c_map + 4 * (qStep + 1) * (n_red + 1) ∧
    S1ThreePhases (sessPrimSpec ℓ Pt + PtPrfG Pt) G_in w (ansBudgetSum bPrim ptPrfAnsBudget)
      (stageQBufOKWhere (sessPrimSpec ℓ Pt) (PtPrfG Pt) sessQueryMaxPtPrf (fun _ => True))
      ansIn nG (fun _ _ => True) rInT Q_init.qTotal Q_step.qTotal Q_fin.qTotal
      (fun {r} p t x => StagePhaseQBound (sessPrimSpec ℓ Pt) (PtPrfG Pt) w bPrim ptPrfAnsBudget
        p t Q_init (RAMSnapshot.empty r) (BitCodec.encode x))
      (fun {_} p t snap gq => StagePhaseQBound (sessPrimSpec ℓ Pt) (PtPrfG Pt) w bPrim ptPrfAnsBudget
        p t Q_step snap (BitCodec.encode gq))
      (fun {_} p t snap b => StagePhaseQBound (sessPrimSpec ℓ Pt) (PtPrfG Pt) w bPrim ptPrfAnsBudget
        p t Q_fin snap [b])
      T_ram tInit tStep tFin (fun x aBits snap₀ => initOut x aBits ∧ Inv x qStep snap₀) Inv)

@[expose, reducible] def S1Adv1Goal (ℓ w n_red q qOut c_map : ℕ) (ansSess : (SessG ℓ).Domain → ℕ)
    (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (rIn : Ty (atomicSig ℓ Pt)) [BitCodec rIn.denote]
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) (T_ram : OracleRAMTransducer) : Prop :=
  S1Adv1GoalGen ℓ w n_red q q qOut c_map (SessG ℓ) ansSess n_red Pt Unit () rIn.denote primImpl
    bPrim T_ram (fun _ aBits => BitCodec.encode ((nativeWire ()).decodeOut aBits) = [])

@[expose, reducible] def S1Coin1Goal (ℓ w n_red q c_map : ℕ) (ansSess : (SessG ℓ).Domain → ℕ)
    (Pt : Type) [BitCodec Pt] [Inhabited Pt] (rIn : Ty (atomicSig ℓ Pt)) [BitCodec rIn.denote]
    (ansPredIn : (gq : (SessG ℓ).Domain) → (SessG ℓ).Range gq → Prop)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) (T_ram : OracleRAMTransducer) : Prop :=
  ∃ (tInit tStep tFin : ℕ) (Q_init Q_step Q_fin : CoinPhaseQSpec)
    (Inv : rIn.denote → ℕ → RAMSnapshot T_ram.r → Prop),
    tInit ≤ T_ram.tInit ∧
    (∀ gq : (SessG ℓ).Domain, True → (BitCodec.encode gq).length ≤ n_red →
      tStep ≤ stepFuel w T_ram.tStep T_ram.tStepK (gameOf (SessG ℓ)) gq) ∧
    tFin ≤ T_ram.tFin ∧
    tInit + q * tStep + tFin ≤ sessPhaseTimeStd ℓ q q c_map n_red ∧
    Q_init.qPrim + q * Q_step.qPrim + Q_fin.qPrim ≤ c_map ∧
    Q_init.bPrimWords ≤ 512 ∧ Q_step.bPrimWords ≤ 512 ∧ Q_fin.bPrimWords ≤ 512 ∧
    Q_init.wPrimExtra + q * Q_step.wPrimExtra + Q_fin.wPrimExtra ≤
      64 * c_map + 4 * (q + 1) * (n_red + 1) ∧
    S1ThreePhases (sessPrimSpec ℓ Pt) (SessG ℓ) w bPrim
      (fun rawLen qbs => ∃ pq : (sessPrimSpec ℓ Pt).Domain,
        qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
      ansSess n_red ansPredIn rIn.denote Q_init.qPrim Q_step.qPrim Q_fin.qPrim
      (fun {r} p t x => CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim p t Q_init
        (RAMSnapshot.empty r) (BitCodec.encode x))
      (fun {_} p t snap gq => CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim p t Q_step snap
        (BitCodec.encode gq))
      (fun {_} p t snap b => CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim p t Q_fin snap [b])
      T_ram tInit tStep tFin (fun x _ snap₀ => Inv x q snap₀) Inv

@[expose, reducible] def S1ExtraWordsOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι_rs : Type} {T_rs : OracleSpec ι_rs} {J_rs : Iface (atomicSig ℓ Pt) T_rs}
    {rIn : Ty (atomicSig ℓ Pt)}
    (R_fin : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      J_rs (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (A : AnsPred J_rs) (wt : (wireSpec J_rs).Domain → ℕ)
    (Reach : rIn.denote → ℕ → R_fin.σ.denote → Prop)
    (n_red q wExI wExS : ℕ) : Prop :=
  (∀ x, WCost (fun q' y => A q'.1 q'.2 y) wt (wireEval R_fin.init (.cons x .nil)) wExI) ∧
  (∀ x k gq s, k < q → (BitCodec.encode gq).length ≤ n_red → Reach x (k + 1) s →
    WCost (fun q' y => A q'.1 q'.2 y) wt
      (wireEval R_fin.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))) wExS)

end

private theorem ratchetCostBudgetA_ge_quad (qep q : ℕ) :
    25001 * 2 ^ 12 * (q + 3) ^ 2 ≤ ratchetCostBudgetA (q + 2) (qep + 1) := by
  unfold ratchetCostBudgetA
  have hmfj : maxForwardJumps = 25000 := rfl
  rw [hmfj]
  have h1 : 25001 ≤ 25000 + (Nat.log 2 (qep + 1) + 1) := by omega
  have hq : q + 2 + 1 = q + 3 := by omega
  rw [hq]
  calc 25001 * 2 ^ 12 * (q + 3) ^ 2 = 2 ^ 12 * (q + 3) ^ 2 * 25001 := by ring
    _ ≤ 2 ^ 12 * (q + 3) ^ 2 * (25000 + (Nat.log 2 (qep + 1) + 1)) :=
      Nat.mul_le_mul_left _ h1

private theorem sessionRAMTimeMax_ge_quad (ℓ qep q n : ℕ) :
    2 ^ 16 * (25001 * 2 ^ 12 * (q + 3) ^ 2) + 1024 * ((q + 2 + 1) * (n + 1)) ≤
      sessionRAMTimeMax ℓ qep q n := by
  have hRat : 25001 * 2 ^ 12 * (q + 3) ^ 2 ≤ ratchetCostBudgetN (q + 2) (qep + 1) :=
    ratchetCostBudgetA_ge_quad qep q
  unfold sessionRAMTimeMax ramTime ramTimeK ramQueryIOK ramTime0; nlinarith

private theorem s1_bankSz_quad_bound {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let Q := (q + 3) ^ 2
    9 ≤ Q ∧ q + 3 ≤ Q ∧ (q + 2) * (q + 1) ≤ Q ∧
    4 * (2 ^ 16 * (25001 * 2 ^ 12 * Q) + 1024 * ((q + 3) * (n + 1))) < bankSz w := by
  intro Q
  have hBank := sessionRAMTimeMax_four_mul_lt_bankSize hWin.1 hW
  have hMax := sessionRAMTimeMax_ge_quad ℓ qep q n
  unfold Computational.Proofs.WordRAM.Session.SessionTouchedClose.sessionBankSize at hBank
  unfold bankSz
  refine ⟨by dsimp only [Q]; rw [Nat.pow_two]; nlinarith,
    by dsimp only [Q]; rw [Nat.pow_two]; nlinarith,
    by dsimp only [Q]; rw [Nat.pow_two]; nlinarith, by dsimp only [Q]; nlinarith⟩

private theorem hmax_spkSess_le_bankSz {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Hmax (spkSessHB n) (spkSessDelta ℓ q n) q + spkSessTS ℓ ≤ bankSz w := by
  obtain ⟨hQ9, hq3, hq_quad, hBank⟩ := s1_bankSz_quad_bound hWin hW
  set Q := (q + 3) ^ 2
  unfold Hmax spkSessHB spkSessDelta spkSessTS spkSessRespCap
  have h1 : (q + 2) * (1024 * n + 2 ^ 18 * ℓ + 2 ^ 41 * (q + 1)) =
      1024 * (q + 2) * n + (2 ^ 18 * ℓ) * (q + 2) + 2 ^ 41 * ((q + 2) * (q + 1)) := by ring
  have hA : (2 ^ 18 * ℓ) * (q + 2) ≤ 2 ^ 38 * Q := Nat.mul_le_mul (by linarith) (by omega)
  have hB : 2 ^ 41 * ((q + 2) * (q + 1)) ≤ 2 ^ 41 * Q := Nat.mul_le_mul_left _ hq_quad
  clear_value Q; nlinarith

private theorem hmax_spkLeakU_le_bankSz {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Hmax 2048 (2 ^ 35 + 4 * spkPhaseSlack ℓ n) (q + 1) + (2 ^ 26 + spkPhaseSlack ℓ n) ≤
      bankSz w := by
  obtain ⟨hQ9, hq3, _, hBank⟩ := s1_bankSz_quad_bound hWin hW
  set Q := (q + 3) ^ 2
  unfold Hmax spkPhaseSlack
  have h1 : (q + 1 + 2) * (2 ^ 35 + 4 * (64 * (n + 36 * ℓ + 2 ^ 25))) =
      2 ^ 35 * (q + 3) + 256 * (q + 3) * n + (9216 * ℓ) * (q + 3) + 2 ^ 33 * (q + 3) := by ring
  have hA : (9216 * ℓ) * (q + 3) ≤ 2 ^ 34 * Q := Nat.mul_le_mul (by linarith) hq3
  have hB : 2 ^ 35 * (q + 3) ≤ 2 ^ 35 * Q := Nat.mul_le_mul_left _ hq3
  have hC : 2 ^ 33 * (q + 3) ≤ 2 ^ 33 * Q := Nat.mul_le_mul_left _ hq3
  clear_value Q; nlinarith

private theorem nativeRC_fuel_le_sessPhaseTimeStd {ℓ w n q c_map : ℕ} {Pt : Type} [BitCodec Pt]
    [Zero Pt] (hw0 : 0 < w) (_hℓ : ℓ < 10 ^ 6)
    {O : Ops (atomicSig ℓ Pt)} {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} (E : ExtCode O) (EC : ExtCodeC O I)
    (R' : CostedReduction O I G Cd rIn aIn aOut out)
    (hcI : R'.init.cost ≤ 60 * (2 ^ 29 * (q + 1)))
    (hcS : R'.handle.cost ≤ 60 * (2 ^ 29 * (q + 1)))
    (hcF : R'.finish.cost ≤ 60 * (2 ^ 22 * (q + 1))) :
    let cc := sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)
    let rc := nativeRC E EC R' cc spkSessFB (spkSessHB n) spkSessDst
      (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)
    let Tr := compileRedB 35 w E EC R' rc
    Tr.tInit + q * Tr.tStep + Tr.tFin ≤ sessPhaseTimeStd ℓ q q c_map n := by
  intro cc rc Tr
  dsimp only [Tr, compileRedB, Computational.Proofs.WordRAM.Compile.Transducer.mkTransducer,
    rc, nativeRC, initPCN, handlePCN, finishPCN, phaseFuel, cc, sessGameCodecCode]
  unfold spkSessTD spkSessTS spkSessRespCap spkSessXI spkSessXS spkSessXF sessPhaseTimeStd
  have hI_le : (1 + (256 * n + 32768 * ℓ + 2 ^ 22 + 5)) +
      (35 * R'.init.cost + (64 * n + 2 ^ 17 * ℓ + 2 ^ 38 * (q + 1))) +
      (7 + (2 + (128 * (128 * ℓ + 2 ^ 27) + 2 ^ 24))) + 1 ≤
      320 * n + 180224 * ℓ + 2 ^ 41 * (q + 2) := by linarith
  have hS_le : (256 * n + 32768 * ℓ + 2 ^ 22 + 5) +
      (35 * R'.handle.cost + (640 * n + 2 ^ 17 * ℓ + 2 ^ 39 * (q + 1))) +
      (7 + (2 + (128 * (128 * ℓ + 2 ^ 27) + 2 ^ 24))) + 1 ≤
      896 * n + 180224 * ℓ + 2 ^ 41 * (q + 2) := by linarith
  have hF_le : (256 * n + 32768 * ℓ + 2 ^ 22 + 5) +
      (35 * R'.finish.cost + (64 * n + 2 ^ 17 * ℓ + 2 ^ 32 * (q + 1))) +
      (3 + (2 + (128 * (128 * ℓ + 2 ^ 27) + 2 ^ 24))) + 1 ≤
      320 * n + 180224 * ℓ + 2 ^ 41 * (q + 2) := by linarith
  have hMulS := Nat.mul_le_mul_left q hS_le
  have hN : (640 + 896 * q) * n ≤ 1024 * (q + 1) * (n + 1) := by nlinarith
  have hL : (q + 2) * (180224 * ℓ) ≤ 2 ^ 24 * (q + 2) * (ℓ + 1) := by nlinarith
  have hQ : (q + 2) * (2 ^ 41 * (q + 2)) ≤ 8 * 2 ^ 40 * (q + 3) ^ 2 := by
    rw [Nat.pow_two]; nlinarith
  nlinarith

private theorem spkLeakRedU_fuel_le_sessPhaseTimeStd {ℓ w n q c_map : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let Tr := compilePureRestAdv (extractPtPrfBaseWireBij ℓ Pt) w
      (spkLeakRedUParams ℓ n Pt C K Dh encPt encT decT lam w hw0)
      (spkLeakRedUAtomicProg (Pt := Pt) ℓ)
    Tr.tInit + (q + 1) * Tr.tStep + Tr.tFin ≤ sessPhaseTimeStd ℓ q (q + 1) c_map n := by
  intro Tr
  let R₀ := liftRestRed (withBaseSmp (extractPtPrfBaseIface ℓ Pt))
    (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
    (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
    (noStbl (withBaseSmp (extractPtPrfBaseIface ℓ Pt))) (sampRest ℓ Pt (PtPrfG Pt))
    (pureToSessOps C K Dh encPt encT decT lam (spkLeakRedUAtomicProg (Pt := Pt) ℓ))
  let f := sessRestReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt) w hw0
  let R_rs := spkLeakUReSampProg ℓ Pt (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam) f
  have hR_rs : reSampR f R₀ = R_rs := spkLeakUReSampProg_eq ℓ Pt C K Dh encPt encT decT lam w hw0
  have hcI : R₀.init.cost ≤ 20 := by
    have h := congrArg (fun r => r.init.cost) hR_rs; dsimp only [reSampR] at h
    rw [← cost_reSampC f R₀.init, h]; exact Nat.le_of_ble_eq_true rfl
  have hcS : R₀.handle.cost ≤ 20 := by
    have h := congrArg (fun r => r.handle.cost) hR_rs; dsimp only [reSampR] at h
    rw [← cost_reSampC f R₀.handle, h]; exact Nat.le_of_ble_eq_true rfl
  have hcF : R₀.finish.cost ≤ 20 := by
    have h := congrArg (fun r => r.finish.cost) hR_rs; dsimp only [reSampR] at h
    rw [← cost_reSampC f R₀.finish, h]; exact Nat.le_of_ble_eq_true rfl
  let pU := spkLeakRedUParams ℓ n Pt C K Dh encPt encT decT lam w hw0
  change (compileRedB 35 w pU.E pU.EC R₀ pU.rc).tInit +
    (q + 1) * (compileRedB 35 w pU.E pU.EC R₀ pU.rc).tStep +
    (compileRedB 35 w pU.E pU.EC R₀ pU.rc).tFin ≤ _
  dsimp only [pU, spkLeakRedUParams, compileRedB,
    Computational.Proofs.WordRAM.Compile.Transducer.mkTransducer,
    nativeRC, initPCN, handlePCN, finishPCN, phaseFuel, flatPtCodecCode]
  set cI := R₀.init.cost; set cS := R₀.handle.cost; set cF := R₀.finish.cost
  clear_value cI cS cF; unfold spkPhaseSlack sessPhaseTimeStd
  have hQ : (q + 3) * 2 ^ 36 ≤ 8 * 2 ^ 40 * (q + 3) ^ 2 := by rw [Nat.pow_two]; nlinarith
  have hN : 192 * (q + 3) * n ≤ 1024 * (q + 1 + 1) * (n + 1) := by nlinarith
  have hL : 6912 * (q + 3) * ℓ ≤ 2 ^ 24 * (q + 2) * (ℓ + 1) := by nlinarith
  nlinarith

private theorem smRBits_length_le_sessGameAnsBudget {ℓ qep w : ℕ} {Pt : Type} [BitCodec Pt]
    (hw192 : w ≤ 192) (gq : (SessG ℓ).Domain)
    (v : (ReductionDsl.smRT (ℓ := ℓ) (Pt := Pt) ReductionDsl.GhostStT).denote)
    (hFit : ValFitsW w (aEnc ℓ Pt)
      (ReductionDsl.smRT (ℓ := ℓ) (Pt := Pt) ReductionDsl.GhostStT) v)
    (hCap : (smRBits gq v).length ≤ spkSessRespCap ℓ) :
    (smRBits gq v).length ≤ sessGameAnsBudget ℓ qep gq := by
  have h2pow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hRecv : (BitCodec.encode v.2.1).length ≤ 8 * ℓ + 1024 := by
    have hFit2 := hFit.2.1
    rcases hv2 : v.2.1 with _ | (⟨⟩ | ⟨ep, idx, m?⟩)
    · change 1 ≤ _; omega
    · change 2 ≤ _; omega
    · rw [hv2] at hFit2; obtain ⟨hep, hidx, _⟩ := hFit2
      have lep : (BitCodec.encode ep).length ≤ 2 * 192 + 2 :=
        encode_nat_length_le (lt_of_lt_of_le hep h2pow)
      have lidx : (BitCodec.encode idx).length ≤ 2 * 192 + 2 :=
        encode_nat_length_le (lt_of_lt_of_le hidx h2pow)
      rcases m? with _ | m
      · change (true :: true :: (BitCodec.encode ep ++ (BitCodec.encode idx ++ [false]))).length ≤ _
        simp only [List.length_cons, List.length_append, List.length_nil]; omega
      · change (true :: true ::
          (BitCodec.encode ep ++ (BitCodec.encode idx ++ (true :: BitCodec.encode m)))).length ≤ _
        simp only [List.length_cons, List.length_append, encode_plain_len ℓ m]; omega
  rcases gq with (((s | ch) | dl) | ij) | cr
  · exact hCap
  · exact hCap
  · exact hRecv.trans (by dsimp only [sessGameAnsBudget]; omega)
  · exact hRecv.trans (by dsimp only [sessGameAnsBudget]; omega)
  · exact hCap.trans (by dsimp only [spkSessRespCap, sessGameAnsBudget]; omega)

/-! ## §2. Unified `QueryCodeOKOnHT`, `1024`-Divisor `XQ`, & `CompPE` Compiler Helpers -/

section UnifiedS1Queries

private theorem shortAnsAt_le_capAnsPred {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {ι_rs ι_out : Type} {T_rs : OracleSpec ι_rs} {T_out : OracleSpec ι_out}
    {J_rs : Iface (atomicSig ℓ Pt) T_rs}
    [BitCodec (wireSpec J_rs).Domain] [BitCodec (Σ q', (wireSpec J_rs).Range q')]
    [BitCodec T_out.Domain] [BitCodec (Σ q', T_out.Range q')]
    (e : WireIso (wireSpec J_rs) T_out) (ansW : T_out.Domain → ℕ)
    (cap : J_rs.Tag → ℕ) (hadm : ∀ g, Computational.Proofs.WordRAM.Native.SessLay.adm ℓ Pt (J_rs.cod g) = true)
    (hCap : ∀ g x, ansW (e.toQ ⟨g, x⟩) ≤ cap g)
    (hsplit : ∀ (g : J_rs.Tag) (x : (J_rs.dom g).denote) (y : (J_rs.cod g).denote),
      (BitCodec.encode (⟨⟨g, x⟩, y⟩ : Σ q', (wireSpec J_rs).Range q')).length =
        (BitCodec.encode (⟨g, x⟩ : (wireSpec J_rs).Domain)).length +
          (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (J_rs.cod g) (adm_noTbl _ (hadm g))) y).length)
    (g : J_rs.Tag) (x : (J_rs.dom g).denote) (y : (J_rs.cod g).denote)
    (hS : ShortAnsAt (wireSpec J_rs) (ansW ∘ e.toQ) ⟨g, x⟩ y) :
    (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (J_rs.cod g) (adm_noTbl _ (hadm g))) y).length ≤ cap g := by
  unfold ShortAnsAt at hS; rw [hsplit g x y] at hS
  exact (Nat.le_of_add_le_add_left hS).trans (hCap g x)

local macro "dispatch_s1_prim_okOnHT" htag:ident qcDef:ident w:ident ℓ:ident Pt:ident
    g0:ident "," pref:term "=>" base:tacticSeq : tactic => `(tactic| (
  rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | $g0)) _
  · exact nomatch h
  · exact $htag (.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), h⟩) rfl
      (ptEncDomSer (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 $pref)
      (ptEncDomSer_t $w regQ_ge13 $pref)
      (ptEncDomSer_bits (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 $pref)
  · exact $htag (.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), h⟩)
      ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl))
      (symOpDomSer (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 $pref o)
      (symOpDomSer_t $w regQ_ge13 $pref o)
      (symOpDomSer_bits (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 $pref o)
  · exact $htag (.inl ⟨.inl (.inl (.inr o)), h⟩)
      ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl))
      (grpOpDomSer (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 $pref o)
      (grpOpDomSer_t $w regQ_ge13 $pref o)
      (grpOpDomSer_bits (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 $pref o)
  · exact $htag (.inl ⟨.inl (.inr (.inl .ptDecPk)), h⟩) rfl
      (ptDecDomSer (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 $pref)
      (ptDecDomSer_t $w regQ_ge13 $pref)
      (ptDecDomSer_bits (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 $pref)
  · exact $htag (.inl ⟨.inl (.inr (.inr .decEncCheck)), h⟩) rfl
      (curveOpDomSer (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 $pref .decEncCheck)
      (curveOpDomSer_t $w regQ_ge13 $pref .decEncCheck)
      (curveOpDomSer_bits (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 $pref .decEncCheck)
  · exact $htag (.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), h⟩) rfl
      (curveOpDomSer (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 $pref .checkRatchetKeyOnCurve)
      (curveOpDomSer_t $w regQ_ge13 $pref .checkRatchetKeyOnCurve)
      (curveOpDomSer_bits (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 $pref .checkRatchetKeyOnCurve)
  · by_cases ho : spqrOpFlat o = true
    · change PrimOKCHT _ _ _ _ _ _ _ _ _ _
      dsimp only [reSampQC]; unfold $qcDef; simp only [ho, ↓reduceDIte]
      exact $htag (.inl ⟨.inr o, h⟩) ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl))
        (spqrFlatOpDomSer (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 $pref o ho)
        (spqrFlatOpDomSer_t $w regQ_ge13 $pref o ho)
        (spqrFlatOpDomSer_bits (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 $pref o ho)
    · have ho' : o = .spqrChainAddEpoch := by cases o <;> first | rfl | exact absurd rfl ho
      subst ho'
      have hf : spqrOpFlat .spqrChainAddEpoch = false := rfl
      change PrimOKCHT _ _ _ _ _ _ _ _ _ _
      dsimp only [reSampQC]; unfold $qcDef; simp only [hf, Bool.false_eq_true, ↓reduceDIte]
      exact $htag (.inl ⟨.inr .spqrChainAddEpoch, h⟩) rfl
        (spqrChainAddEpochDomSer (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 $pref)
        (spqrChainAddEpochDomSer_nserIT $w regQ_ge13 $pref)
        (spqrChainAddEpochDomSer_bits (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 $pref)
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact $htag (.inr (.inl ⟨.base .pt, hs⟩)) rfl
        (samplePtDomSer (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 $pref)
        (samplePtDomSer_t $w regQ_ge13 $pref)
        (fun x => by cases x; exact samplePtDomSer_bits (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 $pref ())
  · $base
))

private theorem s1_mkCapTagEntry_okHT {ℓ w Bmul : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι_out : Type} {T_out : OracleSpec ι_out}
    {J : Iface (atomicSig ℓ Pt) (unifSpec + T_out)}
    (f : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn J)
    [BitCodec T_out.Domain] [BitCodec (Σ q', T_out.Range q')]
    (BR : Computational.Proofs.ReductionDsl.OpQuery.WireBij T_out (reSampI J f))
    (Bw : Computational.Proofs.ReductionDsl.OpQuery.WireBij T_out J)
    (hDomLaw : LawfulBitCodec T_out.Domain)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hw0 : 0 < w) (hcap : Fits w (64 * ℓ + 2 ^ 26)) (M : RAMMacros)
    (cap : (reSampI J f).Tag → ℕ) (hcapLe : ∀ g, cap g ≤ 64 * ℓ + 2 ^ 26)
    (hadm : ∀ g, Computational.Proofs.WordRAM.Native.SessLay.adm ℓ Pt ((reSampI J f).cod g) = true)
    (hsplit : letI := BR.domCodec; letI := BR.pairCodec;
      ∀ (g : (reSampI J f).Tag) (x : ((reSampI J f).dom g).denote) (y : ((reSampI J f).cod g).denote),
        BitCodec.encode (⟨⟨g, x⟩, y⟩ : Σ q', (wireSpec (reSampI J f)).Range q') =
          BitCodec.encode (⟨g, x⟩ : (wireSpec (reSampI J f)).Domain) ++
            layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((reSampI J f).cod g) (adm_noTbl _ (hadm g))) y)
    (hBw : ∀ g x, Bw.toQ g x = BR.toQ g x)
    (P : ∀ q : (wireSpec (reSampI J f)).Domain, (wireSpec (reSampI J f)).Range q → Prop)
    (hPA : ∀ g x y, P ⟨g, x⟩ y →
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((reSampI J f).cod g) (adm_noTbl _ (hadm g))) y).length ≤ cap g)
    (g : (reSampI J f).Tag) (hno : layNoNatTag (sLayPt ℓ Pt ((reSampI J f).cod g) (adm_noTbl _ (hadm g))) = true)
    (S0 : NSerI w (aEnc ℓ Pt) regQ ((reSampI J f).dom g) []) (hS0 : NSerIT S0)
    (hbits : letI := BR.domCodec;
      ∀ x, S0.bits x = BitCodec.encode (⟨g, x⟩ : Σ g' : (reSampI J f).Tag, ((reSampI J f).dom g').denote)) :
    letI := BR.domCodec; letI := BR.pairCodec
    let e := mkCapTagEntry Bw w hw0 (g := g) (cap g) S0 (adm_noTbl _ (hadm g))
    PrimOKCHT (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := reSampI J f) P (w := w)
      (M := M) (enc := aEnc ℓ Pt)
      (A := fun g' _ y =>
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((reSampI J f).cod g') (adm_noTbl _ (hadm g'))) y).length ≤ cap g')
      e.1 e.2.1 1 (fun _ => Comp.query g (.var .zero)) (fun x => Bmul * (reSampI J f).qCost g + e.2.2.2 x) := by
  let _ := BR.domCodec; let _ := BR.pairCodec
  have hdec : ∀ x : ((reSampI J f).dom g).denote,
      BitCodec.decode (α := Σ g' : (reSampI J f).Tag, ((reSampI J f).dom g').denote)
        (BitCodec.encode (⟨g, x⟩ : Σ g' : (reSampI J f).Tag, ((reSampI J f).dom g').denote)) =
      some (⟨g, x⟩, []) := fun x => by simpa using lawful_wireBij_domCodec BR hDomLaw ⟨g, x⟩ []
  have hOK := nativeQueryPrimOKNPt_cap_HT
    (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := reSampI J f) (M := M) P hw0 cap g
    (fits_mono (hcapLe g) hcap) hPt hadm hno S0 hS0 hbits hdec hsplit (hPA g)
  dsimp only [mkCapTagEntry]
  exact PrimOKCHT.mono_time hOK (fun x => by
    dsimp only; rw [hBw g x]; exact Nat.le_add_left _ (Bmul * (reSampI J f).qCost g))

private theorem sessBasePtPrfQueryCodeTight_okOnHT (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w Bmul : ℕ} (hw0 : 0 < w) (hcap : Fits w (64 * ℓ + 2 ^ 26)) (M : RAMMacros)
    (P : ∀ q : (wireSpec (reSampI
      (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt))
      (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0))).Domain, (wireSpec _).Range q → Prop)
    (hPA : ∀ g x y, P ⟨g, x⟩ y →
      sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam g x y) :
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    letI := BR.domCodec; letI := BR.pairCodec
    QueryCodeOKOnHT (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (I := reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)) f)
      P w M (aEnc ℓ Pt)
      (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam) Bmul (fun _ => True)
      (reSampQC f (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)) := by
  intro f BR; let _ := BR.domCodec; let _ := BR.pairCodec
  let Bw := sessBaseWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt) (extractPtPrfBaseWireBij ℓ Pt)
  have htag := s1_mkCapTagEntry_okHT (Bmul := Bmul) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) f BR Bw
    (ptPrf_primAdd_domain ℓ Pt hLaw) hPt hw0 hcap M (sessBasePtPrfCapTight ℓ)
    (sessBasePtPrfCapTight_le ℓ) (sessBasePtPrf_adm ℓ Pt C K Dh encPt encT decT lam)
    (sessBasePtPrf_pair_split ℓ Pt C K Dh encPt encT decT lam w hw0) (fun _ _ => rfl) P hPA
  dispatch_s1_prim_okOnHT htag sessBasePtPrfQueryCodeTight w ℓ Pt g₀, [false] =>
    cases g₀
    exact htag (.inr (.inr ())) rfl
      (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true])
      (extractPtPrfChalSer_t w regQ_ge13 [true])
      (extractPtPrfChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13)

private theorem sessCoinBaseQueryCodeTight_okOnHT (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w Bmul : ℕ} (hw0 : 0 < w) (hcap : Fits w (64 * ℓ + 2 ^ 26)) (M : RAMMacros)
    (P : ∀ q : (wireSpec (reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam)
      (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0))).Domain,
      (wireSpec _).Range q → Prop)
    (hPA : ∀ g x y, P ⟨g, x⟩ y →
      sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam g x y) :
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let BR := sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
    letI := BR.domCodec; letI := BR.pairCodec
    QueryCodeOKOnHT (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (I := reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f)
      P w M (aEnc ℓ Pt)
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam) Bmul (fun _ => True)
      (reSampQC f (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)) := by
  intro f BR; let _ := BR.domCodec; let _ := BR.pairCodec
  let Bw := sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam
  have htag := s1_mkCapTagEntry_okHT (Bmul := Bmul) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) f BR Bw
    (lawful_sessPrimQuery ℓ Pt hLaw) hPt hw0 hcap M (sessCoinBaseCapTight ℓ)
    (sessCoinBaseCapTight_le ℓ) (sessCoinBase_adm ℓ Pt C K Dh encPt encT decT lam)
    (sessCoinBase_pair_split ℓ Pt C K Dh encPt encT decT lam w hw0) (fun _ _ => rfl) P hPA
  dispatch_s1_prim_okOnHT htag sessCoinBaseQueryCodeTight w ℓ Pt g₀, [] => exact nomatch g₀

private theorem kFlatSer_bits_32_le {S : Sig} {enc : (b : S.Base) → S.den b → List Bool}
    {w : ℕ} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : tyFlat t = true) (π : List Bool) (v : t.denote),
      32 * ((kFlatSer (w := w) (enc := enc) h13 t h π).bits v).length ≤
        2 * (kFlatSer (w := w) (enc := enc) h13 t h π).time v
  | .base _, _, _, _ | .unit, _, _, _ | .bool, _, _, _ | .nat, _, _, _
  | .opt _, _, _, none => by
      simp only [kFlatSer, kserBase, kserUnit, kserBool, kserNat, kserOpt,
        List.length_nil, List.length_singleton]; omega
  | .opt t, h, π, some a => by
      have ih := kFlatSer_bits_32_le (enc := enc) (w := w) h13 t h (π ++ [false]) a
      simp only [kFlatSer, kserOpt, List.length_cons]; omega
  | .prod t u, h, π, v => by
      have ih1 := kFlatSer_bits_32_le (enc := enc) (w := w) h13 t
        (Bool.and_eq_true_iff.1 h).1 (π ++ [false]) v.1
      have ih2 := kFlatSer_bits_32_le (enc := enc) (w := w) h13 u
        (Bool.and_eq_true_iff.1 h).2 (π ++ [true]) v.2
      simp only [kFlatSer, kserProd, List.length_append]; omega
  | .sum t _, h, π, .inl a => by
      have ih := kFlatSer_bits_32_le (enc := enc) (w := w) h13 t
        (Bool.and_eq_true_iff.1 h).1 (π ++ [true]) a
      simp only [kFlatSer, kserSum, List.length_cons]; omega
  | .sum _ u, h, π, .inr b => by
      have ih := kFlatSer_bits_32_le (enc := enc) (w := w) h13 u
        (Bool.and_eq_true_iff.1 h).2 (π ++ [true]) b
      simp only [kFlatSer, kserSum, List.length_cons]; omega
  | .list _, h, _, _ | .tbl _, h, _, _ => Bool.noConfusion h

private theorem kListBits_32_le_loopT {α : Type} (eb : α → List Bool) (et : α → ℕ)
    (hle : ∀ a, 32 * (eb a).length ≤ 2 * et a) :
    ∀ l : List α, 32 * (kListBits eb l).length ≤ 2 * kListLoopT et l + 30
  | [] => by simp [kListBits, kListLoopT]
  | a :: l => by
      have h1 := hle a; have ih := kListBits_32_le_loopT eb et hle l
      simp only [kListBits, kListLoopT, List.length_cons, List.length_append]; omega

section SpqrBitLe

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]

private theorem spqrDirKSer_bits_32_le
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (π : List Bool)
    (d : (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote) :
    32 * ((spqrDirKSer (ℓ := ℓ) (Pt := Pt) w h13 π).bits d).length ≤
      2 * (spqrDirKSer (ℓ := ℓ) (Pt := Pt) w h13 π).time d := by
  rcases d with ⟨u, b1, prevs, b2⟩
  have hu := kFlatSer_bits_32_le (enc := aEnc ℓ Pt) (w := w) h13 U32 rfl (π ++ [false]) u
  have hb1 := kFlatSer_bits_32_le (enc := aEnc ℓ Pt) (w := w) h13 (B 32) rfl
    ((π ++ [true]) ++ [false]) b1
  have hb2 := kFlatSer_bits_32_le (enc := aEnc ℓ Pt) (w := w) h13 (B 35) rfl
    (((π ++ [true]) ++ [true]) ++ [true]) b2
  have hp := kListBits_32_le_loopT _ _
    (fun e => kFlatSer_bits_32_le (enc := aEnc ℓ Pt) (w := w) h13 spqrPrevEntryT rfl [false] e)
    prevs
  simp only [spqrDirKSer, kserProd, KSerI.liftLvl, kserListInner, kserListGen,
    List.length_append]; omega

private theorem spqrEpochLinkKSer_bits_32_le
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (π : List Bool)
    (lk : (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote) :
    32 * ((spqrEpochLinkKSer (ℓ := ℓ) (Pt := Pt) w h13 π).bits lk).length ≤
      2 * (spqrEpochLinkKSer (ℓ := ℓ) (Pt := Pt) w h13 π).time lk := by
  rcases lk with ⟨d1, d2⟩
  rcases d1 with _ | a1 <;> rcases d2 with _ | a2
  · simp only [spqrEpochLinkKSer, kserProd, kserOpt, List.length_append, List.length_singleton]
    omega
  · have h2 := spqrDirKSer_bits_32_le (ℓ := ℓ) (Pt := Pt) (w := w) h13
      ((π ++ [true]) ++ [false]) a2
    simp only [spqrEpochLinkKSer, kserProd, kserOpt, List.length_append, List.length_cons,
      List.length_nil]; omega
  · have h1 := spqrDirKSer_bits_32_le (ℓ := ℓ) (Pt := Pt) (w := w) h13
      ((π ++ [false]) ++ [false]) a1
    simp only [spqrEpochLinkKSer, kserProd, kserOpt, List.length_append, List.length_cons,
      List.length_nil]; omega
  · have h1 := spqrDirKSer_bits_32_le (ℓ := ℓ) (Pt := Pt) (w := w) h13
      ((π ++ [false]) ++ [false]) a1
    have h2 := spqrDirKSer_bits_32_le (ℓ := ℓ) (Pt := Pt) (w := w) h13
      ((π ++ [true]) ++ [false]) a2
    simp only [spqrEpochLinkKSer, kserProd, kserOpt, List.length_append, List.length_cons]; omega

public theorem spqrChainAddEpochDomSer_bits_32_le
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (x : (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)).denote) :
    32 * ((spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre).bits x).length ≤
      2 * (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre).time x := by
  rcases x with ⟨⟨v0, e0, links, next, e1, params⟩, ep, sec⟩
  have hv0 := kFlatSer_bits_32_le (enc := aEnc ℓ Pt) (w := w) h13 U32 rfl ([false] ++ [false]) v0
  have he0 := kFlatSer_bits_32_le (enc := aEnc ℓ Pt) (w := w) h13 U64 rfl
    (([false] ++ [true]) ++ [false]) e0
  have htail := kFlatSer_bits_32_le (enc := aEnc ℓ Pt) (w := w) h13
    (.prod (B 32) (.prod U64 (.opt spqrParamsT)))
    rfl ((([false] ++ [true]) ++ [true]) ++ [true]) (next, (e1, params))
  have hep := kFlatSer_bits_32_le (enc := aEnc ℓ Pt) (w := w) h13 (.prod U64 BV256)
    rfl [true] (ep, sec)
  have hlk := kListBits_32_le_loopT _ _
    (fun lk => spqrEpochLinkKSer_bits_32_le (ℓ := ℓ) (Pt := Pt) (w := w) h13 [false] lk) links
  simp only [spqrChainAddEpochDomSer, KSerI.toNSerI, kserPrefixed, kserProd, spqrChainKSer,
    KSerI.liftLvl, kserListOuter, kserListGen, List.length_append]; omega

private theorem primExtra_1024_arith [Zero Pt]
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} (hw64 : 64 ≤ w) (o : SessOp)
    (pq : (sessPrimSpec ℓ Pt).Domain) (qLen tSer : ℕ)
    (hbPrim : bPrim pq ≤ spkOpCapTight ℓ o) (hqLen : (BitCodec.encode pq).length ≤ qLen)
    (hser : 32 * qLen ≤ 2 * tSer + qLen + 64) (codT : Ty (atomicSig ℓ Pt)) (hnt : codT.NoTbl)
    (hUnit : codT = .unit → spkOpCapTight ℓ o ≤ 2048) :
    1024 * (primCallWords w bPrim pq - 512) ≤
      2 * (5 + tSer + 5) + (qLen + spkOpCapTight ℓ o) +
        4 + ndesTD (sLayPt ℓ Pt codT hnt) w (spkOpCapTight ℓ o) + 12 := by
  by_cases hle : primCallWords w bPrim pq ≤ 512
  · have hz : primCallWords w bPrim pq - 512 = 0 := by omega
    rw [hz]; omega
  · have hdiv := primCallWords_le_div hw64 bPrim pq
    have hdes := sessCod_cap_16_le_ndesTD_2048 (ℓ := ℓ) (Pt := Pt) (w := w) codT hnt
      (spkOpCapTight ℓ o) hUnit
    have hq32 : 32 * ((BitCodec.encode pq).length / 32) ≤ (BitCodec.encode pq).length :=
      Nat.mul_div_le _ 32
    have hb64 : 64 * (bPrim pq / 64) ≤ bPrim pq := Nat.mul_div_le _ 64
    omega

private theorem primExtra_1024_flat_pref [Zero Pt]
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} (hw64 : 64 ≤ w) (pref : List Bool)
    (o : SessOp) (ho : sessOpFlat o = true) (x : (sessDomTy ℓ Pt o).denote)
    (pq : (sessPrimSpec ℓ Pt).Domain) (qLen : ℕ) (hb : bPrim pq ≤ spkOpCapTight ℓ o)
    (hqLe : (BitCodec.encode pq).length ≤ qLen)
    (hbits : ((sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pref o ho).bits x).length = qLen)
    (codT : Ty (atomicSig ℓ Pt)) (hnt : codT.NoTbl)
    (hU : codT = .unit → spkOpCapTight ℓ o ≤ 2048) :
    1024 * (primCallWords w bPrim pq - 512) ≤
      2 * (5 + (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pref o ho).time x + 5) +
        (qLen + spkOpCapTight ℓ o) + 4 + ndesTD (sLayPt ℓ Pt codT hnt) w (spkOpCapTight ℓ o) + 12 :=
  primExtra_1024_arith hw64 o pq qLen _ hb hqLe
    (hbits ▸ sessDomSer_bits_32_le_pre (ℓ := ℓ) (Pt := Pt) (w := w) pref o ho x) codT hnt hU

private theorem primExtra_1024_spqrAdd_pref [Zero Pt]
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} (hw64 : 64 ≤ w) (pref : List Bool)
    (x : (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)).denote) (qLen : ℕ)
    (hb : bPrim ⟨.spqr .spqrChainAddEpoch, spqrIn ℓ Pt .spqrChainAddEpoch x⟩ ≤
      spkOpCapTight ℓ (.spqr .spqrChainAddEpoch))
    (hqLe : (BitCodec.encode (⟨.spqr .spqrChainAddEpoch,
      spqrIn ℓ Pt .spqrChainAddEpoch x⟩ : (sessPrimSpec ℓ Pt).Domain)).length ≤ qLen)
    (hbits : ((spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pref).bits x).length = qLen) :
    1024 * (primCallWords w bPrim ⟨.spqr .spqrChainAddEpoch, spqrIn ℓ Pt .spqrChainAddEpoch x⟩ - 512) ≤
      2 * (5 + (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pref).time x + 5) +
        (qLen + spkOpCapTight ℓ (.spqr .spqrChainAddEpoch)) +
        4 + ndesTD (sLayPt ℓ Pt _ (adm_noTbl _ (spqrCod_adm .spqrChainAddEpoch))) w
          (spkOpCapTight ℓ (.spqr .spqrChainAddEpoch)) + 12 :=
  primExtra_1024_arith hw64 (.spqr .spqrChainAddEpoch)
    ⟨.spqr .spqrChainAddEpoch, spqrIn ℓ Pt .spqrChainAddEpoch x⟩ qLen _ hb hqLe
    (by have h1 := spqrChainAddEpochDomSer_bits_32_le (ℓ := ℓ) (Pt := Pt) (w := w) regQ_ge13 pref x
        rw [hbits] at h1; omega)
    _ (adm_noTbl _ (spqrCod_adm .spqrChainAddEpoch)) (fun h' => nomatch h')

end SpqrBitLe

local macro "dispatch_s1_1024_XQ" hflat:ident hspqrAdd:ident qcDef:ident
    w:ident ℓ:ident Pt:ident hbPrim:ident g0:ident "," pref:term "=>" base:tacticSeq : tactic => `(tactic| (
  rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | $g0)) x
  · exact nomatch h
  · exact $hflat .ptEnc rfl x ⟨.ptEnc, x⟩ ($hbPrim _)
      (ptEncDomSer_bits (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 $pref x) PK trivial (fun h' => nomatch h')
  · exact $hflat (.sym o) rfl x ⟨.sym o, symIn $ℓ $Pt o x⟩ ($hbPrim _)
      (symOpDomSer_bits (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 $pref o x) _
      (adm_noTbl _ (symCod_adm o)) (fun h' => by cases o <;> cases h')
  · exact $hflat (.grp o) rfl x ⟨.grp o, grpIn $ℓ $Pt o x⟩ ($hbPrim _)
      (grpOpDomSer_bits (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 $pref o x) _
      (adm_noTbl _ (grpCod_adm o)) (fun h' => by cases o <;> cases h')
  · exact $hflat .ptDec rfl x ⟨.ptDec, x⟩ ($hbPrim _)
      (ptDecDomSer_bits (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 $pref x) (.opt PtT) trivial
      (fun h' => nomatch h')
  · cases o with
    | decEncCheck =>
        exact $hflat (.curve .decEncCheck) rfl x ⟨.curve .decEncCheck, x⟩ ($hbPrim _)
          (curveOpDomSer_bits (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 $pref .decEncCheck x) .bool
          trivial (fun h' => nomatch h')
    | checkRatchetKeyOnCurve =>
        exact $hflat (.curve .checkRatchetKeyOnCurve) rfl x ⟨.curve .checkRatchetKeyOnCurve, x⟩
          ($hbPrim _)
          (curveOpDomSer_bits (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 $pref .checkRatchetKeyOnCurve x)
          .bool trivial (fun h' => nomatch h')
  · by_cases ho : spqrOpFlat o = true
    · dsimp only [reSampQC]; unfold $qcDef; simp only [ho, ↓reduceDIte]
      exact $hflat (.spqr o) ho x ⟨.spqr o, spqrIn $ℓ $Pt o x⟩ ($hbPrim _)
        (spqrFlatOpDomSer_bits (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 $pref o ho x) _
        (adm_noTbl _ (spqrCod_adm o)) (fun h' => by cases o <;> cases h')
    · have ho' : o = .spqrChainAddEpoch := by cases o <;> first | rfl | exact absurd rfl ho
      subst ho'
      have hf : spqrOpFlat .spqrChainAddEpoch = false := rfl
      dsimp only [reSampQC, mkCapTagEntry]; unfold $qcDef; simp only [hf, Bool.false_eq_true, ↓reduceDIte]
      exact $hspqrAdd x
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · cases x
      exact $hflat .samplePt rfl () ⟨.samplePt, ()⟩ ($hbPrim _)
        (samplePtDomSer_bits (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 $pref ()) PtT trivial
        (fun h' => nomatch h')
  · $base
))

public theorem mul_1024_primExtra_le_coinTight_XQ {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbPrim : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1) :
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let J_rs := reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f
    let BR := sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
    let qc := reSampQC f (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
    ∀ (g : J_rs.Tag) (x : (J_rs.dom g).denote),
      1024 * (primCallWords w bPrim (BR.toQ g x) - 512) ≤ qc.XQ g x := by
  intro f J_rs BR qc
  have hflat := fun o ho x pq hb hbits codT hnt hU =>
    primExtra_1024_flat_pref (bPrim := bPrim) hw64 [] o ho x pq _ hb le_rfl
      (congrArg List.length hbits) codT hnt hU
  have hspqrAdd := fun x =>
    primExtra_1024_spqrAdd_pref hw64 [] x _ (hbPrim _) le_rfl
      (by rw [spqrChainAddEpochDomSer_bits]; rfl)
  dsimp only [qc]
  dispatch_s1_1024_XQ hflat hspqrAdd sessCoinBaseQueryCodeTight w ℓ Pt hbPrim g₀, [] => exact nomatch g₀

public theorem mul_1024_wtStageExtra_le_baseTight_XQ {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbPrim : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1) :
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let J_rs := reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)) f
    let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    let qc := reSampQC f (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
    ∀ (g : J_rs.Tag) (x : (J_rs.dom g).denote),
      1024 * wtStageExtra (G := PtPrfG Pt) w bPrim 512 (BR.toQ g x) ≤ qc.XQ g x := by
  intro f J_rs BR qc
  have hflat := fun o ho x pq hb hbits codT hnt hU =>
    primExtra_1024_flat_pref (bPrim := bPrim) hw64 [false] o ho x pq
      (BitCodec.encode (.inl pq : (sessPrimSpec ℓ Pt + PtPrfG Pt).Domain)).length hb (Nat.le_succ _)
      (congrArg List.length hbits) codT hnt hU
  have hspqrAdd := fun x =>
    primExtra_1024_spqrAdd_pref hw64 [false] x
      (BitCodec.encode (.inl ⟨.spqr .spqrChainAddEpoch,
        spqrIn ℓ Pt .spqrChainAddEpoch x⟩ : (sessPrimSpec ℓ Pt + PtPrfG Pt).Domain)).length
      (hbPrim _) (Nat.le_succ _) (by rw [spqrChainAddEpochDomSer_bits]; rfl)
  dsimp only [qc]
  dispatch_s1_1024_XQ hflat hspqrAdd sessBasePtPrfQueryCodeTight w ℓ Pt hbPrim g₀, [false] =>
    cases g₀
    dsimp only [BR, sessBaseReSampWireBij, sessBaseWireBij, wtStageExtra]
    exact Nat.zero_le _

private theorem hop2ExtCode_eq_spqr_on_pure_local {ℓ : ℕ} (w : ℕ) {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t),
      ExprOps (sessLiftOpPred (fun p => pureOkOpB p = true)) e →
      let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
      let E₀ := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
      compileExpr w E e = compileExpr w E₀ e ∧ exprLen E e = exprLen E₀ e ∧
      exprReq E e = exprReq E₀ e ∧ exprExtra E e = exprExtra E₀ e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil =>
      fun _ => ⟨rfl, rfl, rfl, rfl⟩
  | _, _, .op o a => fun ⟨ho, ha⟩ => by
      obtain ⟨h1, h2, h3, h4⟩ := hop2ExtCode_eq_spqr_on_pure_local w a ha
      rcases o with ((((p | _) | _) | _) | _)
      · dsimp only [compileExpr, exprLen, exprReq, exprExtra]
        rw [h1, h2, h3, h4]; exact ⟨rfl, rfl, rfl, rfl⟩
      all_goals exact ho.elim
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => fun ha => by
      obtain ⟨h1, h2, h3, h4⟩ := hop2ExtCode_eq_spqr_on_pure_local w a ha
      dsimp only [compileExpr, exprLen, exprReq, exprExtra]
      rw [h1, h2, h3, h4]; exact ⟨rfl, rfl, rfl, rfl⟩
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .letE a b | _, _, .findB _ a b | _, _, .anyB _ a b
  | _, _, .mapB _ a b => fun ⟨ha, hb⟩ => by
      obtain ⟨a1, a2, a3, a4⟩ := hop2ExtCode_eq_spqr_on_pure_local w a ha
      obtain ⟨b1, b2, b3, b4⟩ := hop2ExtCode_eq_spqr_on_pure_local w b hb
      dsimp only [compileExpr, exprLen, exprReq, exprExtra]
      rw [a1, a2, a3, a4, b1, b2, b3, b4]; exact ⟨rfl, rfl, rfl, rfl⟩
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .tset a b c
  | _, _, .foldrB _ a b c => fun ⟨ha, hb, hc⟩ => by
      obtain ⟨a1, a2, a3, a4⟩ := hop2ExtCode_eq_spqr_on_pure_local w a ha
      obtain ⟨b1, b2, b3, b4⟩ := hop2ExtCode_eq_spqr_on_pure_local w b hb
      obtain ⟨c1, c2, c3, c4⟩ := hop2ExtCode_eq_spqr_on_pure_local w c hc
      dsimp only [compileExpr, exprLen, exprReq, exprExtra]
      rw [a1, a2, a3, a4, b1, b2, b3, b4, c1, c2, c3, c4]; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem compileExpr_hop2ExtCode_okT {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (he : ExprPureOrTopPtEq e) :
    let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
    GenOKT w RAMMacros.none (aEnc ℓ Pt) 35
      (compileExpr w E e) (exprLen E e) (exprReq E e) (exprExtra E e) e := by
  have hpure : ∀ {Γ' t'} (e' : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ' t'),
      ExprOps (sessLiftOpPred (fun p => pureOkOpB p = true)) e' →
      let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
      GenOKT w RAMMacros.none (aEnc ℓ Pt) 35
        (compileExpr w E e') (exprLen E e') (exprReq E e') (exprExtra E e') e' := by
    intro Γ' t' e' he'
    obtain ⟨h1, h2, h3, h4⟩ := hop2ExtCode_eq_spqr_on_pure_local w e' he'
    dsimp only; rw [h1, h2, h3, h4]
    exact sessSpqrExtCode_genOKT_35 hWin RAMMacros.none e' he'
  rcases he with hp | ⟨ea, rfl, rfl, ha⟩
  · exact hpure e hp
  · exact blobEqOp_OKT w 35 (ptBlobEqSpec (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hLaw) RAMMacros.none ea _ _ _ _ (hpure ea ha)

private theorem asmCompileComp_of_exprPE_HT {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {PE : ∀ {Γ' : List (Ty S)} {t' : Ty S}, Expr O Γ' t' → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode) (U : I.Tag → Prop)
    (hExpr : ∀ {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t'), PE e →
      GenOKT w M enc B (compileExpr w E e) (exprLen E e) (exprReq E e) (exprExtra E e) e)
    (hsc : SampCodeOKHT (O := O) P (w := w) (M := M) (enc := enc) (A := A) B sc)
    (hqc : QueryCodeOKOnHT (O := O) P w M enc A B U qc)
    (hmc : CompMapCfmOKHT (O := O) P w M enc A B mc) (hB : 28 ≤ B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A E (asmExtCodeC sc qc mc) cm X) (hO : CompPE PE cm) (hU : QueriesIn U cm) :
    GenOKCHT P w M enc A B (compileComp w E (asmExtCodeC sc qc mc) cm)
      (compLen E (asmExtCodeC sc qc mc) cm) (compReq E (asmExtCodeC sc qc mc) cm) X cm := by
  revert hO hU
  induction hX with
  | ret e X h =>
    intro hO _; obtain ⟨hl, time, hb, ok⟩ := hExpr e hO
    refine ⟨hl, time, fun ρ => ?_, fun p offs dst room o hr hblk =>
      CompOKGHT_ret P e (ok p offs dst room o hr hblk)⟩
    have := hb ρ; have := h ρ; simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; omega
  | bind c k _ _ _ _ _ h ihc ihk =>
    intro hO hU; exact genCHT_bind P c k (ihc hO.1 hU.1) (ihk hO.2 hU.2) h (by omega)
  | ite b c d _ _ _ _ _ h ihc ihd =>
    intro hO hU
    exact (genCHT_ite P b c d (hExpr b hO.1) (ihc hO.2.1 hU.1) (ihd hO.2.2 hU.2) (by omega)).mono_X h
  | caseOpt e n s _ _ _ _ _ h ihn ihs =>
    intro hO hU
    exact (genCHT_caseOpt P e n s (hExpr e hO.1) (ihn hO.2.1 hU.1) (ihs hO.2.2 hU.2) (by omega)).mono_X h
  | caseSum e l r _ _ _ _ _ h ihl ihr =>
    intro hO hU
    exact (genCHT_caseSum P e l r (hExpr e hO.1) (ihl hO.2.1 hU.1) (ihr hO.2.2 hU.2) (by omega)).mono_X h
  | sample s e _ h => intro hO _; exact (genCHT_sample P s e hsc (hExpr e hO)).mono_X h
  | query g e _ h => intro hO hU; exact (genCHT_query_on P g e hqc hU (hExpr e hO)).mono_X h
  | iter n e body _ Y _ _ hY h ihb =>
    intro hO hU; exact (genCHT_iter P n e body Y (hExpr e hO.1) (ihb hO.2 hU) hY (by omega)).mono_X h
  | findM K l p _ _ _ h ihp =>
    intro hO hU; exact (genCHT_findM P K l p (hExpr l hO.1) (ihp hO.2 hU) (by omega)).mono_X h
  | anyM K l p _ _ _ h ihp =>
    intro hO hU; exact (genCHT_anyM P K l p (hExpr l hO.1) (ihp hO.2 hU) (by omega)).mono_X h
  | mapM K l f _ _ _ h ihf =>
    intro hO hU; exact (hmc.mapM_ok K l f _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihf hO.2 hU)).mono_X h
  | consumeFirstM K l p mk _ _ _ h ihp =>
    intro hO hU
    exact (hmc.consumeFirstM_ok K l p mk _ _ _ _ _ _ _ _ _ _ _ _ (hExpr l hO.1)
      (ihp hO.2.1 hU) (hExpr mk hO.2.2)).mono_X h
  | foldM K l z f _ Y _ _ hY h ihf =>
    intro hO hU
    exact (genCHT_foldM P K l z f Y (hExpr l hO.1) (hExpr z hO.2.1) (ihf hO.2.2 hU) hY
      (by omega)).mono_X h

private theorem asmCompileComp_of_exprPE_canon {S : Sig} {O : Ops S} {ι : Type}
    {T : OracleSpec ι} {I : Iface S T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {qBufOK : ℕ → List Bool → Prop}
    {B w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {PE : ∀ {Γ' : List (Ty S)} {t' : Ty S}, Expr O Γ' t' → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (U : I.Tag → Prop)
    (hExpr : ∀ {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t'), PE e →
      Computational.Proofs.WordRAM.Compile.ExprCompile.GenOK w RAMMacros.none enc B
        (compileExpr w E e) (exprLen E e) (exprReq E e) (exprExtra E e) e)
    (hsc : SampCodeOK (O := O) w RAMMacros.none enc A B sc)
    (hqc : QueryCodeCanonOn (O := O) P Q qBufOK w enc A B U qc) (hB : 35 ≤ B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A E (asmExtCodeC sc qc concreteCompMapCfmCode) cm X)
    (hO : CompPE PE cm) (hU : QueriesIn U cm) :
    GenCanonC P Q qBufOK w enc A B
      (compileComp w E (asmExtCodeC sc qc concreteCompMapCfmCode) cm)
      (compLen E (asmExtCodeC sc qc concreteCompMapCfmCode) cm)
      (compReq E (asmExtCodeC sc qc concreteCompMapCfmCode) cm) X cm := by
  have hLoop := concreteLoopCanonOK (O := O) (P := P) (Q := Q) (qBufOK := qBufOK) (w := w)
    (enc := enc) (A := A) sc qc hB
  revert hO hU
  induction hX with
  | ret e _ h =>
    intro hO _
    refine (genCanon_ret e (exprGenOKF_of_genOK (hExpr e hO))).mono fun ρ => ?_
    have := h ρ; simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; omega
  | bind c k Xc _ X _ _ h ihc ihk =>
    intro hO hU
    refine (genCanon_bind c k (fun ρ => B * k.cost + (X ρ - Xc ρ))
      (ihc hO.1 hU.1) (ihk hO.2 hU.2) fun ρ x hx => ?_).mono fun ρ => ?_
    · have := (h ρ).2 x hx; omega
    · have := (h ρ).1; simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; omega
  | ite b c d _ _ _ _ _ h ihc ihd =>
    intro hO hU
    refine (genCanon_ite b c d (exprGenOKF_of_genOK (hExpr b hO.1))
      (ihc hO.2.1 hU.1) (ihd hO.2.2 hU.2) (B := B) (by omega)).mono fun ρ => ?_
    have := Nat.mul_le_mul_left B (le_max_left c.cost d.cost)
    have := Nat.mul_le_mul_left B (le_max_right c.cost d.cost); have h3 := h ρ
    simp only [Comp.cost, Nat.mul_add, Nat.mul_one]
    cases hbv : b.eval ρ <;> simp only [hbv, Bool.false_eq_true, ↓reduceIte] at h3 ⊢ <;> omega
  | caseOpt e n s _ _ _ _ _ h ihn ihs =>
    intro hO hU
    refine (genCanon_caseOpt e n s (exprGenOKF_of_genOK (hExpr e hO.1))
      (ihn hO.2.1 hU.1) (ihs hO.2.2 hU.2) (B := B) (by omega)).mono fun ρ => ?_
    have := Nat.mul_le_mul_left B (le_max_left n.cost s.cost)
    have := Nat.mul_le_mul_left B (le_max_right n.cost s.cost); have h3 := h ρ
    simp only [Comp.cost, Nat.mul_add, Nat.mul_one]
    cases he : e.eval ρ <;> simp only [he, Option.elim] at h3 ⊢ <;> omega
  | caseSum e l r _ _ _ _ _ h ihl ihr =>
    intro hO hU
    refine (genCanon_caseSum e l r (exprGenOKF_of_genOK (hExpr e hO.1))
      (ihl hO.2.1 hU.1) (ihr hO.2.2 hU.2) (B := B) (by omega)).mono fun ρ => ?_
    have := Nat.mul_le_mul_left B (le_max_left l.cost r.cost)
    have := Nat.mul_le_mul_left B (le_max_right l.cost r.cost); have h3 := h ρ
    simp only [Comp.cost, Nat.mul_add, Nat.mul_one]
    cases he : e.eval ρ <;> simp only [he, Sum.elim_inl, Sum.elim_inr] at h3 ⊢ <;> omega
  | sample s e _ h => intro hO _; exact (genCanon_sample s e hsc (hExpr e hO)).mono_X h
  | query g e _ h => intro hO hU; exact (genCanon_queryAt g e (hqc g hU) (hExpr e hO)).mono_X h
  | iter n e body _ Y _ _ hY h ihb =>
    intro hO hU; exact (hLoop.iter_ok n e body _ _ _ _ _ _ _ _ Y (hExpr e hO.1) (ihb hO.2 hU) hY).mono_X h
  | findM K l p _ _ _ h ihp =>
    intro hO hU; exact (hLoop.findM_ok K l p _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihp hO.2 hU)).mono_X h
  | anyM K l p _ _ _ h ihp =>
    intro hO hU; exact (hLoop.anyM_ok K l p _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihp hO.2 hU)).mono_X h
  | mapM K l f _ _ _ h ihf =>
    intro hO hU; exact (hLoop.mapM_ok K l f _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihf hO.2 hU)).mono_X h
  | consumeFirstM K l p mk _ _ _ h ihp =>
    intro hO hU
    exact (hLoop.consumeFirstM_ok K l p mk _ _ _ _ _ _ _ _ _ _ _ _ (hExpr l hO.1)
      (ihp hO.2.1 hU) (hExpr mk hO.2.2)).mono_X h
  | foldM K l z f _ Y _ _ hY h ihf =>
    intro hO hU
    exact (hLoop.foldM_ok K l z f _ _ _ _ _ _ _ _ _ _ _ _ Y (hExpr l hO.1) (hExpr z hO.2.1)
      (ihf hO.2.2 hU) hY).mono_X h

private theorem queries_subadd {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (w₁ w₂ : I.Tag → ℕ) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    c.queries (fun g => w₁ g + w₂ g) (fun _ => 0) ≤
      c.queries w₁ (fun _ => 0) + c.queries w₂ (fun _ => 0) := by
  induction c with
  | ret _ | sample _ _ | query _ _ | bind _ _ _ _ | ite _ _ _ _ _
  | caseOpt _ _ _ _ _ | caseSum _ _ _ _ _ => simp only [Comp.queries]; omega
  | iter n _ _ ih | findM n _ _ ih | anyM n _ _ ih | mapM n _ _ ih
  | consumeFirstM n _ _ _ ih | foldM n _ _ _ ih =>
    simp only [Comp.queries]; exact (Nat.mul_le_mul_left n ih).trans_eq (Nat.mul_add _ _ _)

private theorem queries_le_of_queriesIn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {U : I.Tag → Prop} {w₁ w₂ : I.Tag → ℕ} (hw : ∀ g, U g → w₁ g ≤ w₂ g)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (hU : QueriesIn U c) :
    c.queries w₁ (fun _ => 0) ≤ c.queries w₂ (fun _ => 0) := by
  induction c with
  | ret _ | sample _ _ => simp [Comp.queries]
  | query g _ => simp only [Comp.queries]; exact hw g hU
  | bind _ _ ih1 ih2 => simp only [Comp.queries]; exact Nat.add_le_add (ih1 hU.1) (ih2 hU.2)
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp only [Comp.queries]; exact max_le_max (ih1 hU.1) (ih2 hU.2)
  | iter n _ _ ih | findM n _ _ ih | anyM n _ _ ih | mapM n _ _ ih
  | consumeFirstM n _ _ _ ih | foldM n _ _ _ ih =>
    simp only [Comp.queries]; exact Nat.mul_le_mul_left n (ih hU)

end UnifiedS1Queries

/-! ## §3. Closed `spkLeakRedU` Runtime Phases & Unified `nativeRC` 3-Phase Reducers -/

section PhaseReducers

private theorem desSerOK_nativeRC_init_out {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S₀ G} {rIn aIn aOut out : Ty S₀}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : ℕ) (_hw0 : 0 < w) (M : RAMMacros) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (E : ExtCode O) (EC : ExtCodeC O I) (R : CostedReduction O I G Cd rIn aIn aOut out)
    (cc : CodecCode S₀) (FB HB dst xI xS xF Δ qFuel tB : ℕ)
    (hlB : (compileComp w E EC R.init [1] dst (1 + cc.desLen rIn + 5)).length =
      compLen E EC R.init)
    (InD : List Bool → rIn.denote → Prop) {β : Type} (rd : aIn.denote → β) (dec : List Bool → β)
    (Out : List Bool → aIn.denote → Prop) (hWH : Fits w (Hmax HB Δ qFuel + cc.tS))
    (hL : LayoutOK FB HB dst (compReq E EC R.init)) (hΔ : cc.tD + tB ≤ Δ)
    (hDes : DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).init R.init) 1
      (cc.desLen rIn) HB cc.tD rIn InD)
    (hser : SerNatOKP (spec := wireSpec I) w M enc
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).init R.init)
      (1 + cc.desLen rIn + 5 + compLen E EC R.init + 7 + 2) (cc.serLen aIn) HB (Hmax HB Δ qFuel)
      cc.tS aIn (fun _ => True) (fun _ => True) Out)
    (hgA : ∀ bs r, Out bs r → dec bs = rd r) (bs : List Bool) (x : rIn.denote)
    (hin : InOK w HB bs) (hx : InD bs x) :
    DesSerOK I w M enc (nativeRC E EC R cc FB HB dst xI xS xF).init
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).init R.init)
      (compLen E EC R.init) tB (RAMSnapshot.empty numRegs) bs (.prod aIn R.σ) (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (z : aIn.denote × R.σ.denote) =>
        dec p.1 = rd z.1 ∧ InvN w enc HB Δ qFuel R.σ qFuel p.2 z.2) := by
  let body := compileComp w E EC R.init [1] dst (1 + cc.desLen rIn + 5)
  let room := compReq E EC R.init; let lB := compLen E EC R.init
  have hPinit : compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).init R.init =
      phaseProg (initPCN cc FB HB dst room xI lB rIn aIn) body := by
    dsimp only [compilePhase, nativeRC, initPCN, body, room, lB]
    refine congrArg (phaseProg _) (congrArg (compileComp w E EC R.init [1] dst) ?_)
    simp [cc.des_length, stStoreCode]; omega
  rw [hPinit] at hDes hser ⊢; dsimp only [nativeRC]
  set P := phaseProg (initPCN cc FB HB dst room xI lB rIn aIn) body with hPdef
  set lD := cc.desLen rIn with hlD; set lS := cc.serLen aIn with hlS
  have h0 : BlockAt P 0 ([.const regHp HB] ++ (cc.des rIn 1 ++ (stStoreCode FB ++ (body ++
      (pairLoadCode dst ++ (serPreCode ++ (cc.ser aIn (1 + lD + 5 + lB + 7 + 2) ++
        [.halt regOut regLen]))))))) := by
    rw [hPdef]; simp only [phaseProg, initPCN, List.append_assoc]; exact blockAt_whole _
  have h0a := blockAt_cons_right h0 (o' := 1) (by simp)
  have h1 := blockAt_cons_right h0a (o' := 1 + lD) (by simp [hlD, cc.des_length])
  have h2 := blockAt_cons_right h1 (o' := 1 + lD + 5) (by simp [stStoreCode])
  have h3 := blockAt_cons_right h2 (o' := 1 + lD + 5 + lB)
    (by dsimp only [body, lB, lD] at hlB ⊢; simp [hlB])
  have h4 := blockAt_cons_right h3 (o' := 1 + lD + 5 + lB + 7) (by simp [pairLoadCode])
  obtain ⟨hdst, hHB0, hFB⟩ := hL; set Hm := Hmax HB Δ qFuel
  have hk3 : Δ ≤ (qFuel + 2) * Δ := Nat.le_mul_of_pos_left _ (by omega)
  have hHm' : Hm = HB + (qFuel + 2) * Δ := rfl
  have hFm : Fits w Hm := fits_mono (by omega) hWH
  have hHBf : Fits w HB := fits_mono (by omega) hFm
  have hload := ramLoad_eq w HB (RAMSnapshot.empty numRegs) bs hin hHBf
  set c0 := loadCfg w (RAMSnapshot.empty numRegs) bs; obtain ⟨gD, hD⟩ := hDes bs x hx
  have hDS := desStore_spec w M enc P 1 lD FB HB cc.tD rIn bs x (by simpa using hD)
    (by simpa using h1.left) (fits_mono (by omega) hFm)
  have hConst : BlockSpec (spec := wireSpec I) w M P 0 1 (fun c => c = c0)
      (fun c c' => c' = execs [.const regHp HB] c) 1
      (fun c => pure (some (execs [.const regHp HB] c))) :=
    block_mono (straight_spec (spec := wireSpec I) w M P [.const regHp HB] 0 h0.left)
      (fun _ _ _ => ⟨hHBf, trivial⟩) (fun _ _ _ _ _ h => h) le_rfl
  set cI := execs [.const regHp HB] c0
  have hA1 : cI.data.regs regHp = HB := by
    simp [cI, execs, exec, _root_.MainSecurity.RAMData.set, Function.update]
  have hA2 : cI.data.mem = c0.data.mem := by
    simp [cI, execs, exec, _root_.MainSecurity.RAMData.set]
  have hDpre : DesPre w HB cc.tD bs cI :=
    ⟨fun i hi => by rw [hA2]; exact writeWords_input_lt _ bs w i hi, hin.2, hHB0, by omega,
      by rw [hA1]; exact fits_mono (by omega) hWH⟩
  have hPref := det_seq (o := 0) (la := 1) hConst hDS (by rintro c - rfl - -; exact hDpre)
  obtain ⟨_, hDSpost, -⟩ := det_post hDS (c := cI) (by simp [cI, c0, loadCfg, execs, exec]) hDpre
  set cD := gD cI; set c1 := execs (stStoreCode FB) cD
  obtain ⟨f1, f2, _, _, _, _, f7, _⟩ := desStore_facts w enc FB HB cc.tD rIn x cI hDSpost (by omega)
  have hframe : FramePre w enc (.cons x .nil : Env [rIn]) [1] HB dst room tB c1 := by
    show FrameRepr w enc HB (c1.data.regs regHp) c1.data.mem (c1.data.regs regFp)
        (.cons x .nil) [1] ∧ (∀ o ∈ [1], o < dst) ∧ 0 < HB ∧
      c1.data.regs regFp + dst + room ≤ HB ∧ HB ≤ c1.data.regs regHp ∧
      Fits w (c1.data.regs regHp + tB) ∧ EnvFitsW w enc (.cons x .nil)
    rw [f1, f2]
    exact ⟨⟨f7, trivial⟩, fun o ho => by simp at ho; omega, hHB0, by omega, by omega,
      fits_mono (by omega) hFm, ⟨Repr_valFitsW w enc _ _ _ rIn x _ f7, trivial⟩⟩
  have hL1 := straight_spec (spec := wireSpec I) w M P (pairLoadCode dst) (1 + lD + 5 + lB) h3.left
  rw [show (pairLoadCode dst).length = 7 from rfl] at hL1
  obtain ⟨tSH, hw', gH, _, hH⟩ := serHaltNat_spec (spec := wireSpec I) w M enc P
    (1 + lD + 5 + lB + 7) lS HB Hm cc.tS aIn (fun _ => True) (fun _ => True)
    (fun _ _ => trivial) Out h4.left hser
  let FD : (aIn.prod R.σ).denote → RAMCfg numRegs → Prop := fun v c' =>
    FrameDiscipline w enc (aIn.prod R.σ) HB dst room tB c1 v c'
  have hFD : ∀ v c', FD v c' →
      c'.data.regs regFp = FB ∧ c'.data.regs regHp ≤ HB + Δ ∧ SafeAll w (pairLoadCode dst) c' ∧
      Repr w enc HB ((execs (pairLoadCode dst) c').data.regs regHp)
        (execs (pairLoadCode dst) c').data.mem aIn v.1
        ((execs (pairLoadCode dst) c').data.regs regX) ∧
      Repr w enc HB (c'.data.regs regHp) c'.data.mem R.σ v.2
        ((execs (pairLoadCode dst) c').data.regs regSt) ∧ HB ≤ c'.data.regs regHp := by
    intro v c' ⟨d1, d2, d3, d4, _⟩; rw [f1] at d1 d4; rw [f2] at d2 d3
    obtain ⟨_, _, _, x3, x4⟩ := d4; obtain ⟨e1, e2, e3, _, e5⟩ := pairLoadCode_exec dst c'
    refine ⟨d1, by omega,
      pairLoadCode_safe w dst c' (fits_mono (by omega) hFm) (by rw [d1]; exact fits_mono (by omega) hFm)
        (by rw [d1]; exact fits_mono (by omega) hFm),
      by rw [e1, e3, e5, d1]; exact x3, by rw [e2, d1]; exact x4, by omega⟩
  have hSfx := det_seq (block_mono hL1 (Pre' := fun c => ∃ v, FD v c)
      (fun c _ h => (hFD h.choose c h.choose_spec).2.2.1) (fun _ _ _ _ _ h => h) le_rfl) hH (by
    rintro c - ⟨v, hv⟩ - -; obtain ⟨_, _, -, hR1, -, hHB⟩ := hFD v c hv
    obtain ⟨_, _, e3, _, _⟩ := pairLoadCode_exec dst c
    exact ⟨v.1, trivial, hR1, by rw [e3]; exact hHB, by rw [e3]; omega, hWH, trivial⟩)
  have hpl : (initPCN cc FB HB dst room xI lB rIn aIn).pre.length = 1 + (lD + 5) := by
    simp [initPCN, hlD, cc.des_length, stStoreCode]; omega
  have hsl : (initPCN cc FB HB dst room xI lB rIn aIn).suf.length = 7 + (2 + lS) := by
    simp [initPCN, hlS, cc.ser_length, pairLoadCode, serPreCode]; omega
  refine ⟨c0, 1 + (cc.tD + 5), 7 + tSH, hw',
    fun c => execs (stStoreCode FB) (gD (execs [.const regHp HB] c)),
    fun c => gH (execs (pairLoadCode dst) c), HB, fun c => ∃ v, FD v c, hload, le_rfl,
    by simp [initPCN]; omega,
    by rw [hpl]; exact block_mono hPref (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl,
    hframe,
    by rw [hpl, hsl]; exact block_mono hSfx (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl,
    fun tm htm v c' hpc hv => ?_⟩
  rw [hpl] at hpc; have hv' := frameDiscipline_mono hv htm
  obtain ⟨_, _, -, hR1, hSt, hHB⟩ := hFD v c' hv'
  obtain ⟨_, _, e3, _, e5⟩ := pairLoadCode_exec dst c'
  have h1le : 1 * Δ ≤ (qFuel + 2) * Δ := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨-, -, hHpost⟩ := (det_post hSfx (c := c') hpc ⟨v, hv'⟩).2
  obtain ⟨o1, o2, o3, o4, _, o6, o7⟩ :=
    hHpost v.1 trivial hR1 (by rw [e3]; exact hHB) (by rw [e3]; omega) hWH trivial
  refine ⟨⟨v, hv'⟩, o2, o3, hgA _ v.1 o1, ?_⟩
  simp only [InvN, haltSnap]; rw [o4, e3, o6]
  exact ⟨hHB, by simp; omega,
    Repr_stable w enc (fun a _ ha => by rw [o7 a (by rw [e3]; exact ha), e5]) R.σ v.2 _ hSt⟩

private theorem wCost_zero_of_unit {ι : Type} {spec : OracleSpec ι}
    {Ok : ∀ q : spec.Domain, spec.Range q → Prop} (wt : spec.Domain → ℕ)
    {α : Type} {oa : OracleComp (unifSpec + spec) α} (h : WCost Ok (fun _ => 1) oa 0) :
    WCost Ok wt oa 0 := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [WCost]
  | query_bind t mx ih =>
    simp only [WCost, construct_query_bind] at h ⊢
    rcases t with u | q
    · exact fun v => ih v (h v)
    · exact absurd h.1 (by decide)

private theorem wCost_wireEval_query_ret {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {Ok : ∀ q : (wireSpec J).Domain, (wireSpec J).Range q → Prop}
    {wt : (wireSpec J).Domain → ℕ} {Γ : List (Ty S)} {u : Ty S}
    (g : J.Tag) (e : Expr O Γ (J.dom g)) (e' : Expr O (J.cod g :: Γ) u)
    (ρ : Env Γ) (rem : ℕ) (hle : wt ⟨g, e.eval ρ⟩ ≤ rem) :
    WCost Ok wt (wireEval (.bind (.query g e) (.ret e')) ρ) rem :=
  (wCost_query_inr_bind (Ok := Ok) (wt := wt) (ob := fun x => pure (e'.eval (.cons x ρ)))
    ⟨g, e.eval ρ⟩).2 ⟨hle, fun y _ => wCost_pure (e'.eval (.cons y ρ)) _⟩

private theorem stageQB_of_phaseOKG {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι_rs : Type} {T_rs : OracleSpec ι_rs}
    {J_rs : Iface (atomicSig ℓ Pt) T_rs}
    [BitCodec (wireSpec J_rs).Domain] [BitCodec (Σ q', (wireSpec J_rs).Range q')]
    (e : WireIso (wireSpec J_rs) (sessPrimSpec ℓ Pt + PtPrfG Pt))
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (A : AnsPred J_rs) (U : ∀ g : J_rs.Tag, (J_rs.dom g).denote → Prop)
    (hPA : ∀ g z y, U g z →
      ShortAnsAt (wireSpec J_rs) (ansBudgetSum bPrim ptPrfAnsBudget ∘ e.toQ) ⟨g, z⟩ y → A g z y)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c : Comp O J_rs Γ t} {env : Env Γ} {P : RAMProgram numRegs} {tMax : ℕ}
    {snap : RAMSnapshot numRegs} {inBits : List Bool}
    {Post : List Bool × RAMSnapshot numRegs → t.denote → Prop}
    (hPOK : PhaseOKG (I := J_rs) w RAMMacros.none (aEnc ℓ Pt) A P tMax snap inBits c env id Post)
    (hQFit : Computational.Proofs.WordRAM.Compile.CompileSim.compQFit A U c env)
    {qP wE qG : ℕ}
    (hP : WCost (fun q' y => A q'.1 q'.2 y) (fun q' => wtStagePrim (e.toQ q')) (wireEval c env) qP)
    (hE : WCost (fun q' y => A q'.1 q'.2 y) (fun q' => wtStageExtra w bPrim 512 (e.toQ q'))
      (wireEval c env) wE)
    (hG : WCost (fun q' y => A q'.1 q'.2 y) (fun q' => wtStageGame (e.toQ q')) (wireEval c env) qG) :
    StagePhaseQBound (sessPrimSpec ℓ Pt) (PtPrfG Pt) w bPrim ptPrfAnsBudget
      P tMax ⟨qP, qG, 512, wE⟩ snap inBits := by
  unfold StagePhaseQBound; rw [splitQWithin_restrictAnsAt_iff_wCost3]
  have step := fun wt (B : ℕ) (hW : WCost (fun q' y => A q'.1 q'.2 y) (fun q' => wt (e.toQ q'))
      (wireEval c env) B) =>
    wCost_evalRAMPhase_wireIso e (ansBudgetSum bPrim ptPrfAnsBudget) wt w P tMax snap inBits
      (fun q' => wt (e.toQ q')) (fun _ _ => le_rfl) B
      (phaseOKG_wCost_ramRunPhase_q w (aEnc ℓ Pt) A U P tMax snap inBits c env id Post hPOK
        (ShortAnsAt (wireSpec J_rs) (ansBudgetSum bPrim ptPrfAnsBudget ∘ e.toQ)) hPA hQFit _ B hW)
  exact ⟨step wtStagePrim qP hP, step (wtStageExtra w bPrim 512) wE hE, step wtStageGame qG hG⟩

section NativeRCPhases

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {O : Ops (atomicSig ℓ Pt)}
  {ι_rs ι_out κ : Type} {T_rs : OracleSpec ι_rs} {T_out : OracleSpec ι_out}
  {J_rs : Iface (atomicSig ℓ Pt) T_rs} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
  {rIn aIn : Ty (atomicSig ℓ Pt)}
  [BitCodec (wireSpec J_rs).Domain] [BitCodec (Σ q', (wireSpec J_rs).Range q')]
  [BitCodec T_out.Domain] [BitCodec (Σ q', T_out.Range q')]

private structure NativeRCCtx (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (O : Ops (atomicSig ℓ Pt))
    {ι_rs ι_out κ : Type} {T_rs : OracleSpec ι_rs} (T_out : OracleSpec ι_out)
    (J_rs : Iface (atomicSig ℓ Pt) T_rs) (G : OracleSpec κ) (Cd : GameCodec (atomicSig ℓ Pt) G)
    (rIn aIn : Ty (atomicSig ℓ Pt))
    [BitCodec (wireSpec J_rs).Domain] [BitCodec (Σ q', (wireSpec J_rs).Range q')]
    [BitCodec T_out.Domain] [BitCodec (Σ q', T_out.Range q')] where
  hw0 : 0 < w
  e : WireIso (wireSpec J_rs) T_out
  ansW : T_out.Domain → ℕ
  hNE : ShortAnsNonemptyAt T_out ansW
  A : AnsPred J_rs
  U : ∀ g : J_rs.Tag, (J_rs.dom g).denote → Prop
  hPA : ∀ g z y, U g z → ShortAnsAt (wireSpec J_rs) (ansW ∘ e.toQ) ⟨g, z⟩ y → A g z y
  qBufW : ℕ → List Bool → Prop
  E : ExtCode O
  EC : ExtCodeC O J_rs
  R : CostedReduction O J_rs G Cd rIn aIn .bool .bool
  cc : CodecCode (atomicSig ℓ Pt)
  FB : ℕ
  HB : ℕ
  dst : ℕ
  xI : ℕ
  xS : ℕ
  xF : ℕ
  Δ : ℕ
  qFuel : ℕ
  B : ℕ
  hB : Hmax HB Δ qFuel + cc.tS ≤ B
  hBank : B ≤ bankSz w
  hdstB : FB + dst < B
  hWH : Fits w (Hmax HB Δ qFuel + cc.tS)

private abbrev NativeRCCtx.rc (C : NativeRCCtx ℓ w Pt O T_out J_rs G Cd rIn aIn) :=
  nativeRC C.E C.EC C.R C.cc C.FB C.HB C.dst C.xI C.xS C.xF

private abbrev NativeRCCtx.Tr (C : NativeRCCtx ℓ w Pt O T_out J_rs G Cd rIn aIn) :=
  compileRedB 35 w C.E C.EC C.R C.rc

private abbrev NativePhaseGen (C : NativeRCCtx ℓ w Pt O T_out J_rs G Cd rIn aIn)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (cm : Comp O J_rs Γ t)
    (X : Env Γ → ℕ) : Prop :=
  Computational.Proofs.WordRAM.Compile.CompCompile.GenOKC w RAMMacros.none (aEnc ℓ Pt) C.A 35
      (compileComp w C.E C.EC cm) (compLen C.E C.EC cm) (compReq C.E C.EC cm) X cm ∧
    GenOKCHT (ShortAnsAt (wireSpec J_rs) (C.ansW ∘ C.e.toQ)) w RAMMacros.none (aEnc ℓ Pt) C.A 35
      (compileComp w C.E C.EC cm) (compLen C.E C.EC cm) (compReq C.E C.EC cm) X cm ∧
    GenCanonC (ShortAnsAt (wireSpec J_rs) (C.ansW ∘ C.e.toQ)) (fun _ _ => True) C.qBufW w
      (aEnc ℓ Pt) C.A 35 (compileComp w C.E C.EC cm) (compLen C.E C.EC cm) (compReq C.E C.EC cm) X cm

variable (C : NativeRCCtx ℓ w Pt O T_out J_rs G Cd rIn aIn)

private theorem nativeRC_init_phase (qI : ℕ)
    (hLI : LayoutOK C.FB C.HB C.dst (compReq C.E C.EC C.R.init))
    (hΔI : C.cc.tD + (35 * C.R.init.cost + C.xI) ≤ C.Δ) {XI : Env [rIn] → ℕ}
    (hGen : NativePhaseGen C C.R.init XI)
    (x : rIn.denote) (bs : List Bool) (hXI_le : XI (.cons x .nil) ≤ C.xI)
    (hInI : InOK w C.HB bs) {InD : List Bool → rIn.denote → Prop} (hx : InD bs x)
    (hDesIT : DesOKT (spec := wireSpec J_rs) w RAMMacros.none (aEnc ℓ Pt)
      (compilePhase w C.E C.EC C.rc.init C.R.init) 1 (C.cc.desLen rIn) C.HB C.cc.tD rIn InD)
    {β : Type} (rd : aIn.denote → β) (dec : List Bool → β) (Out : List Bool → aIn.denote → Prop)
    (hSerIHB : SerNatOKPT (spec := wireSpec J_rs) w RAMMacros.none (aEnc ℓ Pt)
      (compilePhase w C.E C.EC C.rc.init C.R.init)
      (1 + C.cc.desLen rIn + 5 + compLen C.E C.EC C.R.init + 7 + 2) (C.cc.serLen aIn) C.HB
      (Hmax C.HB C.Δ C.qFuel) C.cc.tS aIn (fun _ => True) (fun _ => True) Out)
    (hSerI0 : SerNatOKPT (spec := wireSpec J_rs) w RAMMacros.none (aEnc ℓ Pt)
      (compilePhase w C.E C.EC C.rc.init C.R.init)
      (1 + C.cc.desLen rIn + 5 + compLen C.E C.EC C.R.init + 7 + 2) (C.cc.serLen aIn) 0
      (Hmax C.HB C.Δ C.qFuel) C.cc.tS aIn (fun _ => True) (fun _ => True) Out)
    (hgA : ∀ bs' r, Out bs' r → dec bs' = rd r)
    (hFitsI : compFitsW w (aEnc ℓ Pt) C.A C.R.init (.cons x .nil))
    (hQFitI : Computational.Proofs.WordRAM.Compile.CompileSim.compQFit C.A C.U C.R.init
      (.cons x .nil))
    (hQI : C.R.init.queries (fun _ => 1) (fun _ => 0) ≤ qI)
    (initOut : List Bool → Prop) (Reach : C.R.σ.denote → Prop)
    (hPost : ∀ aBits snap₀ (v : aIn.denote × C.R.σ.denote),
      v ∈ gsupp J_rs C.A (wireEval C.R.init (.cons x .nil)) →
      dec aBits = rd v.1 ∧ InvN w (aEnc ℓ Pt) C.HB C.Δ C.qFuel C.R.σ C.qFuel snap₀ v.2 →
      initOut aBits ∧ Reach v.2)
    (QBI : RAMProgram numRegs → ℕ → Prop)
    (hQBI : ∀ Post, PhaseOKG (I := J_rs) w RAMMacros.none (aEnc ℓ Pt) C.A C.Tr.initP C.Tr.tInit
      (RAMSnapshot.empty numRegs) bs C.R.init (.cons x .nil) id Post →
      QBI C.Tr.initP C.Tr.tInit) :
    RAMPhaseHaltsStepAt T_out w C.Tr.initP C.Tr.tInit qI (bankSz w) C.ansW
      (fun s => ∀ a ∈ s, a < bankSz w)
      (fun aBits snap₀ => initOut aBits ∧
        (C.qFuel ≤ C.qFuel ∧ ∃ s : C.R.σ.denote,
          InvN w (aEnc ℓ Pt) C.HB C.Δ C.qFuel C.R.σ C.qFuel snap₀ s ∧ Reach s ∧
          ∀ a ∈ snap₀.touched, a < C.B))
      (RAMSnapshot.empty numRegs) bs ∧
    RAMPhaseCanonQueriesWhere T_out w C.qBufW C.Tr.initP C.Tr.tInit C.ansW
      (RAMSnapshot.empty numRegs) bs ∧
    QBI C.Tr.initP C.Tr.tInit := by
  obtain ⟨hGenI, hGenI_HT, hCanI⟩ := hGen
  have hlI := hGenI.1 [1] C.dst (1 + C.cc.desLen rIn + 5)
  have hDSI := desSerOK_nativeRC_init_out w C.hw0 RAMMacros.none (aEnc ℓ Pt) C.E C.EC C.R C.cc
    C.FB C.HB C.dst C.xI C.xS C.xF C.Δ C.qFuel (35 * C.R.init.cost + C.xI) hlI InD rd dec Out
    C.hWH hLI hΔI hDesIT.1 hSerIHB.toSerNatOKP hgA bs x hInI hx
  have hPOKI := phaseOKG_of_genOKC hGenI C.rc.init le_rfl (RAMSnapshot.empty numRegs) bs
    (.cons x .nil) hXI_le id _ (desSerOKG_of_desSerOK hDSI) hFitsI
  exact ⟨ramPhaseHaltsStepAt_mono_post_sess T_out
      (fun _ _ h => h.1.2.elim fun s hs => ⟨h.1.1, le_rfl, s, hs.1, hs.2, h.2⟩)
      (ramPhaseHaltsStepAt_of_phaseOKG_q_wireIso C.e C.hw0 (aEnc ℓ Pt) C.A C.U C.Tr.initP C.Tr.tInit
        qI C.B (bankSz w) C.ansW C.hNE C.hBank (RAMSnapshot.empty numRegs) bs C.R.init
        (.cons x .nil) id _
        (fun aBits snap₀ => initOut aBits ∧ ∃ s : C.R.σ.denote,
          InvN w (aEnc ℓ Pt) C.HB C.Δ C.qFuel C.R.σ C.qFuel snap₀ s ∧ Reach s)
        hPOKI hQFitI C.hPA hQI
        (fun ho => nativeRC_init_touched_lt (WireIso.refl (wireSpec J_rs)) (C.ansW ∘ C.e.toQ) C.E
          C.EC C.R C.cc C.FB C.HB C.dst C.xI C.xS C.xF C.Δ C.qFuel C.hB C.hWH hLI hΔI hDSI hInI hx
          hDesIT (fun _ _ => trivial) hSerI0 hXI_le hGenI_HT hFitsI C.Tr.tInit C.hdstB ho)
        (fun aBits snap₀ v _ hvg hp =>
          let ⟨ho, hr⟩ := hPost aBits snap₀ v hvg hp
          ⟨ho, v.2, hp.2, hr⟩)),
    ramPhaseCanonQueriesWhere_of_desSerOK_wireIso C.e C.ansW w (aEnc ℓ Pt) C.A (fun _ _ => True)
      C.qBufW C.rc.init C.R.init hCanI le_rfl (35 * C.R.init.cost + C.xI) C.Tr.tInit
      (RAMSnapshot.empty numRegs) bs (.cons x .nil) (Nat.add_le_add_left hXI_le _) id _ hFitsI
      (wireQDom_of_compQFit J_rs C.R.init _ (compQFit_true C.A _ _)) hDSI,
    hQBI _ hPOKI⟩

private theorem nativeRC_handle_phase [BitCodec G.Domain] [OracleRangeCodec G]
    [BitCodec (Σ q', G.Range q')] (qS : ℕ)
    (hLS : LayoutOK C.FB C.HB C.dst (compReq C.E C.EC C.R.handle))
    (hΔS : C.cc.tD + (35 * C.R.handle.cost + C.xS) ≤ C.Δ) {XS : Env [C.R.σ, Cd.Q] → ℕ}
    (hGen : NativePhaseGen C C.R.handle XS)
    (fuel : ℕ) (hk : fuel < C.qFuel) (snap : RAMSnapshot numRegs) (s : C.R.σ.denote)
    (hinv : InvN w (aEnc ℓ Pt) C.HB C.Δ C.qFuel C.R.σ (fuel + 1) snap s)
    (htch : ∀ a ∈ snap.touched, a < C.B) (gq : G.Domain) (hInS : InOK w C.HB (BitCodec.encode gq))
    {InD : List Bool → Cd.Q.denote → Prop} (hqIn : InD (BitCodec.encode gq) (Cd.qenc gq))
    (hDesST : DesOKT (spec := wireSpec J_rs) w RAMMacros.none (aEnc ℓ Pt)
      (compilePhase w C.E C.EC C.rc.step C.R.handle) 0 (C.cc.desLen Cd.Q) C.HB C.cc.tD Cd.Q InD)
    {Pser : Cd.R.denote → Prop} {Extra : RAMCfg numRegs → Prop} (rd : Cd.R.denote → List Bool)
    (hPG : ∀ v ∈ gsupp J_rs C.A (wireEval C.R.handle (.cons s (.cons (Cd.qenc gq) .nil))),
      Pser v.1)
    (hExtra_pre : ∀ c, Extra c → Extra (execs serPreCode c))
    (hExtra_load : ∀ c, Repr w (aEnc ℓ Pt) C.HB (c.data.regs regHp) c.data.mem Cd.Q (Cd.qenc gq)
        (c.data.mem (C.FB + 1)) → C.HB ≤ c.data.regs regHp → Extra (execs (pairLoadCode C.dst) c))
    (hSerSHB : SerNatOKPT (spec := wireSpec J_rs) w RAMMacros.none (aEnc ℓ Pt)
      (compilePhase w C.E C.EC C.rc.step C.R.handle)
      (C.cc.desLen Cd.Q + 5 + compLen C.E C.EC C.R.handle + 7 + 2) (C.cc.serLen Cd.R) C.HB
      (Hmax C.HB C.Δ C.qFuel) C.cc.tS Cd.R Pser
      (fun c => Repr w (aEnc ℓ Pt) C.HB (c.data.regs regHp) c.data.mem Cd.Q (Cd.qenc gq)
        (c.data.mem (C.FB + 1))) (fun bs' v => bs' = rd v))
    (hSerS0 : SerNatOKPT (spec := wireSpec J_rs) w RAMMacros.none (aEnc ℓ Pt)
      (compilePhase w C.E C.EC C.rc.step C.R.handle)
      (C.cc.desLen Cd.Q + 5 + compLen C.E C.EC C.R.handle + 7 + 2) (C.cc.serLen Cd.R) 0
      (Hmax C.HB C.Δ C.qFuel) C.cc.tS Cd.R Pser Extra (fun bs' v => bs' = rd v))
    (hXS_le : XS (.cons s (.cons (Cd.qenc gq) .nil)) ≤ C.xS)
    (hFitsS : compFitsW w (aEnc ℓ Pt) C.A C.R.handle (.cons s (.cons (Cd.qenc gq) .nil)))
    (hQFitS : Computational.Proofs.WordRAM.Compile.CompileSim.compQFit C.A C.U C.R.handle
      (.cons s (.cons (Cd.qenc gq) .nil)))
    (hQS : C.R.handle.queries (fun _ => 1) (fun _ => 0) ≤ qS)
    (ansG : G.Domain → ℕ) (ansPredIn : (gq : G.Domain) → G.Range gq → Prop)
    (Reach : C.R.σ.denote → Prop)
    (hPost : ∀ (v : Cd.R.denote × C.R.σ.denote),
      v ∈ gsupp J_rs C.A (wireEval C.R.handle (.cons s (.cons (Cd.qenc gq) .nil))) →
      (rd v.1).length ≤ ansG gq ∧
      BitCodec.encode (⟨gq, (gameOf G).decR gq (rd v.1)⟩ : Σ q', G.Range q') =
        BitCodec.encode gq ++ rd v.1 ∧
      ansPredIn gq ((gameOf G).decR gq (rd v.1)) ∧ Reach v.2)
    (QBS : RAMProgram numRegs → ℕ → Prop)
    (hQBS : ∀ Post, PhaseOKG (I := J_rs) w RAMMacros.none (aEnc ℓ Pt) C.A C.Tr.handleP C.Tr.tStep
      snap (BitCodec.encode gq) C.R.handle (.cons s (.cons (Cd.qenc gq) .nil)) id Post →
      QBS C.Tr.handleP C.Tr.tStep) :
    RAMPhaseHaltsStepAt T_out w C.Tr.handleP C.Tr.tStep qS (bankSz w) C.ansW
      (fun s => ∀ a ∈ s, a < bankSz w)
      (fun outBits snap' =>
        outBits.length ≤ ansG gq ∧
        BitCodec.encode (⟨gq, (gameOf G).decR gq outBits⟩ : Σ q', G.Range q') =
          BitCodec.encode gq ++ outBits ∧
        ansPredIn gq ((gameOf G).decR gq outBits) ∧
        (fuel ≤ C.qFuel ∧ ∃ s' : C.R.σ.denote,
          InvN w (aEnc ℓ Pt) C.HB C.Δ C.qFuel C.R.σ fuel snap' s' ∧ Reach s' ∧
          ∀ a ∈ snap'.touched, a < C.B))
      snap (BitCodec.encode gq) ∧
    RAMPhaseCanonQueriesWhere T_out w C.qBufW C.Tr.handleP C.Tr.tStep C.ansW snap
      (BitCodec.encode gq) ∧
    QBS C.Tr.handleP C.Tr.tStep := by
  obtain ⟨hGenS, hGenS_HT, hCanS⟩ := hGen
  have hlS := hGenS.1 [0, 1] C.dst (C.cc.desLen Cd.Q + 5)
  have hDSS := desSerOKG_nativeRC_handle w RAMMacros.none (aEnc ℓ Pt) C.A C.E C.EC C.R C.cc C.FB
    C.HB C.dst C.xI C.xS C.xF C.Δ C.qFuel (35 * C.R.handle.cost + C.xS) hlS InD rd id Pser
    (fun bs' v => bs' = rd v) C.hWH hLS hΔS hDesST.1 fuel hk snap s hinv (BitCodec.encode gq)
    (Cd.qenc gq) hInS hqIn hPG hSerSHB.toSerNatOKP (fun _ _ _ h => h)
  have hPOKS := phaseOKG_of_genOKC hGenS C.rc.step le_rfl snap (BitCodec.encode gq)
    (.cons s (.cons (Cd.qenc gq) .nil)) hXS_le id _ hDSS hFitsS
  exact ⟨ramPhaseHaltsStepAt_mono_post_sess T_out
      (fun _ _ h => h.1.2.2.2.elim fun s' hs' =>
        ⟨h.1.1, h.1.2.1, h.1.2.2.1, Nat.le_of_lt hk, s', hs'.1, hs'.2, h.2⟩)
      (ramPhaseHaltsStepAt_of_phaseOKG_q_wireIso C.e C.hw0 (aEnc ℓ Pt) C.A C.U C.Tr.handleP
        C.Tr.tStep qS C.B (bankSz w) C.ansW C.hNE C.hBank snap (BitCodec.encode gq) C.R.handle
        (.cons s (.cons (Cd.qenc gq) .nil)) id _
        (fun outBits snap' => outBits.length ≤ ansG gq ∧
          BitCodec.encode (⟨gq, (gameOf G).decR gq outBits⟩ : Σ q', G.Range q') =
            BitCodec.encode gq ++ outBits ∧
          ansPredIn gq ((gameOf G).decR gq outBits) ∧
          ∃ s' : C.R.σ.denote, InvN w (aEnc ℓ Pt) C.HB C.Δ C.qFuel C.R.σ fuel snap' s' ∧ Reach s')
        hPOKS hQFitS C.hPA hQS
        (fun ho => nativeRC_handle_touched_lt (WireIso.refl (wireSpec J_rs)) (C.ansW ∘ C.e.toQ) C.E
          C.EC C.R C.cc C.FB C.HB C.dst C.xI C.xS C.xF C.Δ C.qFuel C.hB C.hWH hLS hΔS hk
          ⟨hinv, htch⟩ hDSS hInS hqIn hDesST hExtra_pre hExtra_load hPG hSerS0 hXS_le hGenS_HT
          hFitsS C.Tr.tStep C.hdstB ho)
        (fun outBits _ v _ hvg hp => by
          have hout : outBits = rd v.1 := hp.1
          rw [hout]; obtain ⟨h1, h2, h3, h4⟩ := hPost v hvg
          exact ⟨h1, h2, h3, v.2, hp.2, h4⟩)),
    ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso C.e C.ansW w (aEnc ℓ Pt) C.A (fun _ _ => True)
      C.qBufW C.rc.step C.R.handle hCanS le_rfl (35 * C.R.handle.cost + C.xS) C.Tr.tStep snap
      (BitCodec.encode gq) (.cons s (.cons (Cd.qenc gq) .nil)) (Nat.add_le_add_left hXS_le _) id _
      hFitsS (wireQDom_of_compQFit J_rs C.R.handle _ (compQFit_true C.A _ _)) hDSS,
    hQBS _ hPOKS⟩

private theorem nativeRC_finish_phase (qF : ℕ)
    (hLF : LayoutOK C.FB C.HB C.dst (compReq C.E C.EC C.R.finish))
    (hΔF : C.cc.tD + (35 * C.R.finish.cost + C.xF) ≤ C.Δ) {XF : Env [C.R.σ, .bool] → ℕ}
    (hGen : NativePhaseGen C C.R.finish XF)
    (fuel : ℕ) (hkle : fuel ≤ C.qFuel) (snap : RAMSnapshot numRegs) (s : C.R.σ.denote)
    (hinv : InvN w (aEnc ℓ Pt) C.HB C.Δ C.qFuel C.R.σ fuel snap s)
    (htch : ∀ a ∈ snap.touched, a < C.B) (b : Bool) (hInF : InOK w C.HB (BitCodec.encode b))
    (hDesFT : DesOKT (spec := wireSpec J_rs) w RAMMacros.none (aEnc ℓ Pt)
      (compilePhase w C.E C.EC C.rc.fin C.R.finish) 0 (C.cc.desLen .bool) C.HB C.cc.tD .bool
      (fun bs' b' => bs' = BitCodec.encode b'))
    (hSerFHB : SerNatOKPT (spec := wireSpec J_rs) w RAMMacros.none (aEnc ℓ Pt)
      (compilePhase w C.E C.EC C.rc.fin C.R.finish)
      (C.cc.desLen .bool + 5 + compLen C.E C.EC C.R.finish + 3 + 2) (C.cc.serLen .bool) C.HB
      (Hmax C.HB C.Δ C.qFuel) C.cc.tS .bool (fun _ => True) (fun _ => True)
      (fun bs' v => bs' = BitCodec.encode v))
    (hSerF0 : SerNatOKPT (spec := wireSpec J_rs) w RAMMacros.none (aEnc ℓ Pt)
      (compilePhase w C.E C.EC C.rc.fin C.R.finish)
      (C.cc.desLen .bool + 5 + compLen C.E C.EC C.R.finish + 3 + 2) (C.cc.serLen .bool) 0
      (Hmax C.HB C.Δ C.qFuel) C.cc.tS .bool (fun _ => True) (fun _ => True)
      (fun bs' v => bs' = BitCodec.encode v))
    (hXF_le : XF (.cons s (.cons b .nil)) ≤ C.xF)
    (hFitsF : compFitsW w (aEnc ℓ Pt) C.A C.R.finish (.cons s (.cons b .nil)))
    (hQFitF : Computational.Proofs.WordRAM.Compile.CompileSim.compQFit C.A C.U C.R.finish
      (.cons s (.cons b .nil)))
    (hQF : C.R.finish.queries (fun _ => 1) (fun _ => 0) ≤ qF)
    (QBF : RAMProgram numRegs → ℕ → Prop)
    (hQBF : ∀ Post, PhaseOKG (I := J_rs) w RAMMacros.none (aEnc ℓ Pt) C.A C.Tr.finishP C.Tr.tFin
      snap (BitCodec.encode b) C.R.finish (.cons s (.cons b .nil)) id Post →
      QBF C.Tr.finishP C.Tr.tFin) :
    RAMPhaseHaltsStepAt T_out w C.Tr.finishP C.Tr.tFin qF (bankSz w) C.ansW
      (fun s => ∀ a ∈ s, a < bankSz w) (fun _ _ => True) snap [b] ∧
    RAMPhaseCanonQueriesWhere T_out w C.qBufW C.Tr.finishP C.Tr.tFin C.ansW snap [b] ∧
    QBF C.Tr.finishP C.Tr.tFin := by
  obtain ⟨hGenF, hGenF_HT, hCanF⟩ := hGen
  change RAMPhaseHaltsStepAt _ _ _ _ _ _ _ _ _ _ (BitCodec.encode b) ∧
    RAMPhaseCanonQueriesWhere _ _ _ _ _ _ _ (BitCodec.encode b) ∧ _
  have hlF := hGenF.1 [0, 1] C.dst (C.cc.desLen .bool + 5)
  have hDSF := desSerOKG_nativeRC_finish w RAMMacros.none (aEnc ℓ Pt) C.A C.E C.EC C.R C.cc C.FB
    C.HB C.dst C.xI C.xS C.xF C.Δ C.qFuel (35 * C.R.finish.cost + C.xF) hlF
    (fun bs' v => bs' = BitCodec.encode v) (nativeWire false).decodeOut (fun _ => True)
    (fun bs' v => bs' = BitCodec.encode v) C.hWH hLF hΔF hDesFT.1 fuel hkle snap s hinv
    (BitCodec.encode b) b hInF rfl (fun _ _ => trivial) hSerFHB.toSerNatOKP
    (fun bs' v _ hbs => hbs ▸ nativeWire_decodeOut lawfulBitCodec_bool false v)
  have hPOKF := phaseOKG_of_genOKC hGenF C.rc.fin le_rfl snap (BitCodec.encode b)
    (.cons s (.cons b .nil)) hXF_le id _ hDSF hFitsF
  exact ⟨ramPhaseHaltsStepAt_mono_post_sess T_out (fun _ _ _ => trivial)
      (ramPhaseHaltsStepAt_of_phaseOKG_q_wireIso C.e C.hw0 (aEnc ℓ Pt) C.A C.U C.Tr.finishP
        C.Tr.tFin qF C.B (bankSz w) C.ansW C.hNE C.hBank snap (BitCodec.encode b) C.R.finish
        (.cons s (.cons b .nil)) id _ (fun _ _ => True) hPOKF hQFitF C.hPA hQF
        (fun ho => nativeRC_finish_touched_lt (WireIso.refl (wireSpec J_rs)) (C.ansW ∘ C.e.toQ)
          C.E C.EC C.R C.cc C.FB C.HB C.dst C.xI C.xS C.xF C.Δ C.qFuel C.hB C.hWH hLF hΔF hkle
          ⟨hinv, htch⟩ hDSF hInF rfl hDesFT (fun _ _ => trivial) hSerF0 hXF_le hGenF_HT hFitsF
          C.Tr.tFin C.hdstB ho)
        (fun _ _ _ _ _ _ => trivial)),
    ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso C.e C.ansW w (aEnc ℓ Pt) C.A (fun _ _ => True)
      C.qBufW C.rc.fin C.R.finish hCanF le_rfl (35 * C.R.finish.cost + C.xF) C.Tr.tFin snap
      (BitCodec.encode b) (.cons s (.cons b .nil)) (Nat.add_le_add_left hXF_le _) id _ hFitsF
      (wireQDom_of_compQFit J_rs C.R.finish _ (compQFit_true C.A _ _)) hDSF,
    hQBF _ hPOKF⟩

end NativeRCPhases

private theorem s1_shortAnsNonempty_sum {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbPrimNE : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim) :
    ShortAnsNonemptyAt (sessPrimSpec ℓ Pt + PtPrfG Pt) (ansBudgetSum bPrim ptPrfAnsBudget) := by
  rintro (pq | gq)
  · obtain ⟨a, ha⟩ := hbPrimNE pq; exact ⟨a, (shortAnsAt_sum_inl_iff _ _ _ _ pq a).2 ha⟩
  · obtain ⟨a, ha⟩ := shortAnsNonemptyAt_ptPrf (Pt := Pt) gq
    exact ⟨a, (shortAnsAt_sum_inr_iff _ _ _ _ gq a).2 ha⟩

private theorem s1_adv1GoalGen_of_threePhases {κ : Type} {ℓ w n_red q qStep qOut c_map : ℕ}
    {G_in : OracleSpec κ} [BitCodec G_in.Domain] [OracleRangeCodec G_in]
    [BitCodec (Σ q', G_in.Range q')] {ansIn : G_in.Domain → ℕ} {nG : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] {aIn : Type} [BitCodec aIn] (dA : aIn) {rInT : Type}
    [BitCodec rInT] (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) (Tr : OracleRAMTransducer)
    (initOut : rInT → List Bool → Prop) (Q_init Q_step Q_fin : PhaseQSpec)
    (Inv : rInT → ℕ → RAMSnapshot Tr.r → Prop)
    (hStepK : Tr.tStepK = [])
    (hFuelTot : Tr.tInit + qStep * Tr.tStep + Tr.tFin ≤ sessPhaseTimeStd ℓ q qStep c_map n_red)
    (hqPrim : Q_init.qPrim + qStep * Q_step.qPrim + Q_fin.qPrim ≤ c_map)
    (hqGame : Q_init.qGame + qStep * Q_step.qGame + Q_fin.qGame ≤ qOut)
    (hqGI : Q_init.qGame ≤ 4) (hqGS : Q_step.qGame ≤ 2) (hqGF : Q_fin.qGame ≤ 4)
    (hbI : Q_init.bPrimWords ≤ 512) (hbS : Q_step.bPrimWords ≤ 512) (hbF : Q_fin.bPrimWords ≤ 512)
    (hwEx : Q_init.wPrimExtra + qStep * Q_step.wPrimExtra + Q_fin.wPrimExtra ≤
      64 * c_map + 4 * (qStep + 1) * (n_red + 1))
    (hMain : S1ThreePhases (sessPrimSpec ℓ Pt + PtPrfG Pt) G_in w
      (ansBudgetSum bPrim ptPrfAnsBudget)
      (stageQBufOKWhere (sessPrimSpec ℓ Pt) (PtPrfG Pt) sessQueryMaxPtPrf (fun _ => True))
      ansIn nG (fun _ _ => True) rInT Q_init.qTotal Q_step.qTotal Q_fin.qTotal
      (fun {r} p t x => StagePhaseQBound (sessPrimSpec ℓ Pt) (PtPrfG Pt) w bPrim ptPrfAnsBudget
        p t Q_init (RAMSnapshot.empty r) (BitCodec.encode x))
      (fun {_} p t snap gq => StagePhaseQBound (sessPrimSpec ℓ Pt) (PtPrfG Pt) w bPrim ptPrfAnsBudget
        p t Q_step snap (BitCodec.encode gq))
      (fun {_} p t snap b => StagePhaseQBound (sessPrimSpec ℓ Pt) (PtPrfG Pt) w bPrim ptPrfAnsBudget
        p t Q_fin snap [b])
      Tr Tr.tInit Tr.tStep Tr.tFin (fun x aBits snap₀ => initOut x aBits ∧ Inv x qStep snap₀) Inv) :
    S1Adv1GoalGen ℓ w n_red q qStep qOut c_map G_in ansIn nG Pt aIn dA rInT primImpl bPrim Tr initOut := by
  have hStepFuel : ∀ gq : G_in.Domain, True → (BitCodec.encode gq).length ≤ nG →
      Tr.tStep ≤ stepFuel w Tr.tStep Tr.tStepK (gameOf G_in) gq :=
    fun _ _ _ => by rw [hStepK]; exact le_rfl
  exact ⟨sessAdv1Spec_hQOutSem_of_qGame_le (dA := dA) (R := Tr)
      (qPredIn := fun _ => True) (ansPredIn := fun _ _ => True)
      (Q_init := Q_init) (Q_step := Q_step) (Q_fin := Q_fin) (Inv := Inv)
      le_rfl hStepFuel le_rfl hqGame
      (fun x hx => by
        obtain ⟨⟨hHI, _, hQI⟩, hStp, hFn⟩ := hMain x hx
        exact ⟨⟨ramPhaseHaltsStepAt_mono_post_sess _ (fun _ _ h => h.2) hHI, hQI⟩,
          fun fuel snap hI gq hqP hgq =>
            ⟨(hStp fuel snap hI gq hqP hgq).1, (hStp fuel snap hI gq hqP hgq).2.2⟩,
          fun fuel snap hI b => ⟨(hFn fuel snap hI b).1, (hFn fuel snap hI b).2.2⟩⟩),
    ⟨Tr.tInit, Tr.tStep, Tr.tFin, Q_init, Q_step, Q_fin, Inv, le_rfl, hStepFuel, le_rfl,
      hFuelTot, hqPrim, hqGI, hqGS, hqGF, hbI, hbS, hbF, hwEx, hMain⟩⟩

public theorem dynSpkLeakRedU_s1RuntimePhases {ℓ w n_red qep q : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1)
    (hbPrimLo : ∀ pq, sessAllPrimCap ℓ pq.1 ≤ bPrim pq) :
    let hw0 := pos_of_ramWordWindow hWin
    S1Adv1GoalGen ℓ w n_red q (q + 1) (q + 1) (spkLeakRedUBudgetN q) (PtPrfG Pt) ptPrfAnsBudget
      sessQueryMaxPtPrf Pt (BitVec 256) (0 : BitVec 256) Unit primImpl bPrim
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n_red qep q).spk.spkLeakRedU
      (fun _ aBits => aBits.length = 256 ∧
        aBits = BitCodec.encode ((nativeWire (0 : BitVec 256)).decodeOut aBits)) := by
  intro hw0
  let R_tr := (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n_red qep q).spk.spkLeakRedU
  obtain ⟨hPtLe, hPtEq⟩ := ptBitsOf_spec hPtFixed
  have hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hPtEq p).trans_le hPtLe
  have hw64 := hWin.1; have hw192 := hWin.2
  have h2pow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hFit256 : Fits w 256 := (show 256 < 2 ^ 64 by decide).trans_le h2pow64
  have hFitBV : ∀ v : BitVec 256, Fits w (BitCodec.encode v).length :=
    fun v => by rw [encode_bitVec_length]; exact hFit256
  let sl := spkPhaseSlack ℓ n_red
  let B := Hmax 2048 (2 ^ 35 + 4 * sl) (q + 1) + (2 ^ 26 + sl)
  have hBank : B ≤ bankSz w := hmax_spkLeakU_le_bankSz hWin hℓ hWRAM
  have hdstB : 512 + 2 < B := by dsimp only [B]; unfold Hmax; omega
  have hWH : Fits w B :=
    lt_of_le_of_lt hBank (by unfold bankSz; exact Nat.pow_lt_pow_right (by decide) (by omega))
  let f := sessRestReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt) w hw0
  let wb := sessRestReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
  let _ := wb.domCodec; let _ := wb.pairCodec
  let J_rs := reSampI (sessIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (withBaseSmp (extractPtPrfBaseIface ℓ Pt))) f
  let e : WireIso (wireSpec J_rs) (sessPrimSpec ℓ Pt + PtPrfG Pt) := WireIso.ofBij wb
  let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
  let qc0 := spkPureRestQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0 spkLeakUCap
  let EC₀ := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (preReSampAtomicSampCode rfl w hw0) qc0 concreteCompMapCfmCode
  let EC := reSampEC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) f EC₀
  let R_rs := spkLeakUReSampProg ℓ Pt (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam) f
  let cc := flatPtCodecCode ℓ Pt w hw0 (2 ^ 26 + sl) (2 ^ 26 + sl)
  let rc := nativeRC E EC R_rs cc 512 2048 2 (2 ^ 32 + sl) (2 ^ 34 + sl) (2 ^ 32 + sl)
  let A : AnsPred J_rs := fun g' _ y =>
    (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (J_rs.cod g')
      (adm_noTbl (J_rs.cod g') (sessRest_ptPrf_adm ℓ Pt C K Dh encPt encT decT lam w hw0 g')))
      y).length ≤ spkLeakUCap
  have hTeq : R_tr = compileRedB 35 w E EC R_rs rc := by
    let R₀ := liftRestRed (withBaseSmp (extractPtPrfBaseIface ℓ Pt))
      (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
      (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
      (noStbl (withBaseSmp (extractPtPrfBaseIface ℓ Pt))) (sampRest ℓ Pt (PtPrfG Pt))
      (pureToSessOps C K Dh encPt encT decT lam (spkLeakRedUAtomicProg (Pt := Pt) ℓ))
    change compileRedB 35 w E EC₀ R₀
      (nativeRC E EC₀ R₀ cc 512 2048 2 (2 ^ 32 + sl) (2 ^ 34 + sl) (2 ^ 32 + sl)) = _
    have hR_rs : R_rs = reSampR f R₀ :=
      (spkLeakUReSampProg_eq ℓ Pt C K Dh encPt encT decT lam w hw0).symm
    dsimp only [rc]; rw [hR_rs]; dsimp only [EC]
    rw [compileRedB_reSampR f,
        nativeRC_reSampR_eq f E EC₀ R₀ cc 512 2048 2 (2 ^ 32 + sl) (2 ^ 34 + sl) (2 ^ 32 + sl)]
  let ansW : (sessPrimSpec ℓ Pt + PtPrfG Pt).Domain → ℕ := ansBudgetSum bPrim ptPrfAnsBudget
  have hNE := s1_shortAnsNonempty_sum bPrim (shortAnsNonemptyAt_sessAllPrimCap hPt512 bPrim hbPrimLo)
  have hCapFit : Fits w spkLeakUCap :=
    (show 2 ^ 25 + 2 ^ 20 < 2 ^ 64 by decide).trans_le h2pow64
  have hQC := spkPureRestQueryCode_okOn ℓ Pt hLaw hPtEq C K Dh encPt encT decT lam (B := 35) hw0
    hCapFit RAMMacros.none
  have hSampOK : SampCodeOK (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_rs)
      w RAMMacros.none (aEnc ℓ Pt) A 35 (atomicSampCodeR (I := J_rs) w hw0 rfl) := by
    rw [← sEnc_eq_aEnc ℓ Pt]
    exact atomicSampCodeR_ok35' (I := J_rs) (qc := wb.domCodec) (ac := wb.pairCodec) A hw64 rfl
  have hGen : RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) A E EC R_rs := by
    dsimp only [EC]; rw [reSampEC_sessRest_eq w hw0]
    exact gen_of_exprGen_asmOn E (atomicSampCodeR (I := J_rs) w hw0 rfl) _ concreteCompMapCfmCode
      (fun g => g = .inl (.inr (.inr ()))) R_rs
      (P := sessLiftOpPred (fun o =>
        Computational.Proofs.WordRAM.Compile.CompMFTable.compMFOpB o = true))
      (fun e' he' => Computational.Proofs.WordRAM.Session.SpkExtCode.compileExpr_sessPureExtCode_ok
        hw64 (by decide) (by omega) e' he')
      hSampOK hQC (concreteCompMapCfmCode_ok le_rfl)
      ⟨⟨trivial, ⟨trivial, trivial⟩⟩, ⟨trivial, ⟨trivial, trivial⟩⟩, trivial⟩
      ⟨⟨trivial, trivial⟩, ⟨rfl, trivial⟩, trivial⟩ (by decide)
  have hXI : CompXB A E EC R_rs.init (fun _ => 10) := by
    dsimp only [EC]; rw [reSampEC_sessRest_eq w hw0]
    exact CompXB.bind _ _ (fun _ => 6) (fun _ => 4) (fun _ => 10)
      (CompXB.sample _ _ _ (fun _ => show 0 + 6 ≤ 6 by decide))
      (CompXB.ret _ _ (fun _ => show 0 ≤ 4 by decide))
      (fun _ => ⟨by decide, fun _ _ => by decide⟩)
  have hXS : CompXB A E EC R_rs.handle
      (fun ρ => qc0.XQ (.inl (.inr (.inr ()))) (ρ.get (.succ .zero)) + 10) := by
    dsimp only [EC]; rw [reSampEC_sessRest_eq w hw0]
    exact CompXB.bind _ _ (fun ρ => qc0.XQ (.inl (.inr (.inr ()))) (ρ.get (.succ .zero)) + 6)
      (fun _ => 4) (fun ρ => qc0.XQ (.inl (.inr (.inr ()))) (ρ.get (.succ .zero)) + 10)
      (CompXB.query _ _ _ (fun ρ => by
        change 0 + (qc0.XQ (.inl (.inr (.inr ()))) (ρ.get (.succ .zero)) + 6) ≤
          qc0.XQ (.inl (.inr (.inr ()))) (ρ.get (.succ .zero)) + 6; omega))
      (CompXB.ret _ _ (fun _ => show 0 ≤ 4 by decide))
      (fun _ => ⟨by omega, fun _ _ => by omega⟩)
  have hXF : CompXB A E EC R_rs.finish (fun _ => 2) := by
    dsimp only [EC]; rw [reSampEC_sessRest_eq w hw0]
    exact CompXB.ret _ _ (fun _ => show 0 ≤ 2 by decide)
  have hGenI := hGen.init hXI; have hGenS := hGen.handle hXS; have hGenF := hGen.finish hXF
  let P_wire := ShortAnsAt (wireSpec J_rs) (ansW ∘ e.toQ)
  have hEC_HT := spkPureRestExtCodeC_extOKCHaltOn_uncond ℓ Pt hLaw hPtEq C K Dh encPt encT
    decT lam hw0 hw64 RAMMacros.none E P_wire
  let qBufW := stageQBufOKWhere (sessPrimSpec ℓ Pt) (PtPrfG Pt) sessQueryMaxPtPrf (fun _ => True)
  have hQCCan := spkPureRestQueryCode_canonOn ℓ Pt hLaw hPtEq C K Dh encPt encT decT lam
    (B := 35) hw0 hCapFit P_wire (fun _ _ => True) qBufW
    (fun x _ => stageQBufOKWhere_true_iff.2 (stageQBufOK_of_spkPureRest hw0 hPtEq hPtLe x))
  have hExtPure : Computational.Proofs.WordRAM.Compile.ExprCompileOn.ExtOKOn
      (fun _ => False) w RAMMacros.none (aEnc ℓ Pt) 35 E :=
    sessInlineExtCode_extOKOn_false (compMFTbl ℓ Pt w) (by decide)
  have mkCan : ∀ {Γ t} {cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J_rs Γ t}
      {X : Env Γ → ℕ}, CompXB A E EC cm X → CompOps (fun _ => False) cm →
      QueriesIn (I := J_rs) (fun g => g = .inl (.inr (.inr ()))) cm →
      GenCanonC P_wire (fun _ _ => True) qBufW w (aEnc ℓ Pt) A 35
        (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) X cm := fun hX hO hQ => by
    dsimp only [EC] at hX ⊢; rw [reSampEC_sessRest_eq w hw0] at hX ⊢
    exact concreteCompileComp_canonOn_on E (atomicSampCodeR (I := J_rs) w hw0 rfl) _
      hExtPure hSampOK hQCCan le_rfl (by omega) hX hO hQ
  have hLay : ∀ {Γ t} (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J_rs Γ t),
      (compReq E (reSampEC f EC₀) cm ≤ 2048 - (512 + 2)) → LayoutOK 512 2048 2 (compReq E EC cm) :=
    fun _ h => ⟨by decide, by decide, by dsimp only [EC]; omega⟩
  have hLI := hLay R_rs.init (by dsimp only [EC₀]; rw [reSampEC_sessRest_eq w hw0]; exact Nat.le_of_ble_eq_true rfl)
  have hLS := hLay R_rs.handle (by dsimp only [EC₀]; rw [reSampEC_sessRest_eq w hw0]; exact Nat.le_of_ble_eq_true rfl)
  have hLF := hLay R_rs.finish (by dsimp only [EC₀]; rw [reSampEC_sessRest_eq w hw0]; exact Nat.le_of_ble_eq_true rfl)
  have hΔ : ∀ {c0 x0 : ℕ}, c0 ≤ 20 → x0 ≤ 2 ^ 34 + sl → cc.tD + (35 * c0 + x0) ≤ 2 ^ 35 + 4 * sl :=
    fun hc hx => by change (2 ^ 26 + sl) + _ ≤ _; omega
  have hPA : ∀ g x y, g = .inl (.inr (.inr ())) → P_wire ⟨g, x⟩ y → A g x y := by
    rintro g x y rfl _; exact spkPureRest_cod_le_cap ℓ Pt y
  have hFuelTot : R_tr.tInit + (q + 1) * R_tr.tStep + R_tr.tFin ≤
      sessPhaseTimeStd ℓ q (q + 1) (spkLeakRedUBudgetN q) n_red :=
    spkLeakRedU_fuel_le_sessPhaseTimeStd (ℓ := ℓ) (n := n_red) (q := q)
      (c_map := spkLeakRedUBudgetN q) hw0 C K Dh encPt encT decT lam
  let nCtx : NativeRCCtx ℓ w Pt (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessPrimSpec ℓ Pt + PtPrfG Pt) J_rs (PtPrfG Pt) (extractPtPrfCodec ℓ Pt) .unit BV256 :=
    ⟨hw0, e, ansW, hNE, A, fun g _ => g = .inl (.inr (.inr ())), hPA, qBufW, E, EC, R_rs, cc,
      512, 2048, 2, 2 ^ 32 + sl, 2 ^ 34 + sl, 2 ^ 32 + sl, 2 ^ 35 + 4 * sl, q + 1, B,
      le_rfl, hBank, hdstB, hWH⟩
  let Tr := compileRedB 35 w E EC R_rs rc
  let Q_init : PhaseQSpec := ⟨0, 0, 512, 0⟩
  let Q_step : PhaseQSpec := ⟨0, 1, 512, 0⟩
  let Q_fin : PhaseQSpec := ⟨0, 0, 512, 0⟩
  let Inv0 : ℕ → RAMSnapshot numRegs → Prop := fun k snap =>
    k ≤ q + 1 ∧ ∃ s : R_rs.σ.denote,
      InvN w (aEnc ℓ Pt) 2048 (2 ^ 35 + 4 * sl) (q + 1) R_rs.σ k snap s ∧ True ∧
      ∀ a ∈ snap.touched, a < B
  have hSerBV := fun {p : RAMProgram numRegs} {o : ℕ} (lo : ℕ) (P0 : RAMCfg numRegs → Prop)
      (hblk : BlockAt p o (cc.ser (BV256 (ℓ := ℓ) (Pt := Pt)) o)) =>
    flatPtCodecCode_serNatOKPT (spec := wireSpec J_rs) hw0 (BV256 (ℓ := ℓ) (Pt := Pt)) rfl
      RAMMacros.none _ _ lo (Hmax 2048 (2 ^ 35 + 4 * sl) (q + 1)) (fun _ => True) P0
      (fun v _ => by
        have hFlatC : flatTimeConst (BV256 (ℓ := ℓ) (Pt := Pt)) [] = 18 := rfl
        have hLen : ((BV256 (ℓ := ℓ) (Pt := Pt)).bitCodec trivial).encode v = BitCodec.encode v := rfl
        rw [hFlatC, hLen, encode_bitVec_length]; dsimp only [cc, sl, flatPtCodecCode, spkPhaseSlack]; omega) hblk
  have hMain : S1ThreePhases (sessPrimSpec ℓ Pt + PtPrfG Pt) (PtPrfG Pt) w ansW qBufW
      ptPrfAnsBudget sessQueryMaxPtPrf (fun _ _ => True) Unit
      Q_init.qTotal Q_step.qTotal Q_fin.qTotal
      (fun {r} p t x => StagePhaseQBound (sessPrimSpec ℓ Pt) (PtPrfG Pt) w bPrim ptPrfAnsBudget
        p t Q_init (RAMSnapshot.empty r) (BitCodec.encode x))
      (fun {_} p t snap gq => StagePhaseQBound (sessPrimSpec ℓ Pt) (PtPrfG Pt) w bPrim ptPrfAnsBudget
        p t Q_step snap (BitCodec.encode gq))
      (fun {_} p t snap b => StagePhaseQBound (sessPrimSpec ℓ Pt) (PtPrfG Pt) w bPrim ptPrfAnsBudget
        p t Q_fin snap [b])
      Tr Tr.tInit Tr.tStep Tr.tFin
      (fun _ aBits snap₀ => (aBits.length = 256 ∧
        aBits = BitCodec.encode ((nativeWire (0 : BitVec 256)).decodeOut aBits)) ∧ Inv0 (q + 1) snap₀)
      (fun _ => Inv0) := by
    intro x _; have hEncU : BitCodec.encode x = ([] : List Bool) := rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hEncU]
      have hDesIT := flatPtCodecCode_desOKT_of_fits (spec := wireSpec J_rs) hw0 hPtEq .unit rfl rfl
        RAMMacros.none (compilePhase w E EC rc.init R_rs.init) 1 2048 (fun bs v => bs = [] ∧ v = ())
        (fun bs v ⟨hbs, hv⟩ => by
          subst hbs; subst hv
          refine ⟨rfl, Nat.two_pow_pos w, ?_⟩
          dsimp only [ndesTD, sLayPt, layK, cc, sl, flatPtCodecCode, spkPhaseSlack]
          rw [List.length_nil]; omega)
        (by dsimp only [cc, sl, flatPtCodecCode, spkPhaseSlack]; omega)
        (blockAt_initN_des w E EC R_rs cc 512 2048 2 (2 ^ 32 + sl) (2 ^ 34 + sl) (2 ^ 32 + sl))
      have hBlkSI := blockAt_initN_ser w E EC R_rs cc 512 2048 2 (2 ^ 32 + sl) (2 ^ 34 + sl)
        (2 ^ 32 + sl) (hGenI.1 [1] 2 (1 + cc.desLen .unit + 5))
      have hQFitI : Computational.Proofs.WordRAM.Compile.CompileSim.compQFit A
          (fun g _ => g = .inl (.inr (.inr ()))) R_rs.init (.cons () .nil) := ⟨trivial, fun _ _ => trivial⟩
      have hWI0 : WCost (fun q' y => A q'.1 q'.2 y) (fun _ => 1)
          (wireEval R_rs.init (.cons () .nil)) 0 :=
        wCost_of_guarded (wt := fun _ => 1) (fun q' y => A q'.1 q'.2 y) (fun _ _ _ _ h => h) _ 0
          (wireEval_queriesWithin A (fun g _ => g = .inl (.inr (.inr ()))) (fun _ => 1)
            (fun _ => 0) R_rs.init (.cons () .nil) hQFitI)
      exact nativeRC_init_phase nCtx Q_init.qTotal hLI
        (hΔ (Nat.le_of_ble_eq_true rfl) (by change 2 ^ 32 + sl ≤ 2 ^ 34 + sl; omega))
        ⟨hGenI, compileComp_sessPureExtCode_ok35HT P_wire hWin EC hEC_HT hXI
          ⟨trivial, ⟨trivial, trivial⟩⟩ ⟨trivial, trivial⟩,
         mkCan hXI ⟨trivial, ⟨trivial, trivial⟩⟩ ⟨trivial, trivial⟩⟩ () []
        (show 10 ≤ 2 ^ 32 + sl by dsimp only [sl]; unfold spkPhaseSlack; omega)
        (inOK_of_len_le (HB := 2048) (n := 0) hw0 le_rfl (Nat.two_pow_pos w) (by decide)) ⟨rfl, rfl⟩ hDesIT
        (fun r : BitVec 256 => BitCodec.encode r) id (fun bs r => bs = BitCodec.encode r)
        (hSerBV 2048 (fun _ => True) hBlkSI) (hSerBV 0 (fun _ => True) hBlkSI) (fun _ _ h => h)
        ⟨⟨trivial, fun v _ => hFitBV v⟩, fun v _ => ⟨hFitBV v, trivial, trivial⟩⟩
        hQFitI le_rfl _ (fun _ => True)
        (fun aBits _ v _ ⟨hout, _⟩ => by
          let r : BitVec 256 := v.1; have hout' : aBits = BitCodec.encode r := hout
          exact ⟨⟨by rw [hout', encode_bitVec_length],
            by rw [hout', nativeWire_decodeOut (lawfulBitCodec_bitVec 256) (0 : BitVec 256) r]⟩, trivial⟩)
        (fun p t => StagePhaseQBound (sessPrimSpec ℓ Pt) (PtPrfG Pt) w bPrim ptPrfAnsBudget p t Q_init
          (RAMSnapshot.empty numRegs) [])
        (fun _ hPOKI => stageQB_of_phaseOKG e bPrim A _ hPA hPOKI hQFitI
          (wCost_zero_of_unit _ hWI0) (wCost_zero_of_unit _ hWI0) (wCost_zero_of_unit _ hWI0))
    · intro fuel snap ⟨hkle, s, hinv, _, htch⟩ p _ _
      have hk : fuel < q + 1 := by omega
      have hDesST := flatPtCodecCode_desOKT_of_fits (spec := wireSpec J_rs) hw0 hPtEq
        (PtT (ℓ := ℓ) (Pt := Pt)) rfl rfl RAMMacros.none (compilePhase w E EC rc.step R_rs.handle)
        0 2048 (fun bs' v => bs' = BitCodec.encode v)
        (fun bs' v hv => by
          subst hv; have := hPt512 v
          have hLayK : layK (sLayPt ℓ Pt (PtT (ℓ := ℓ) (Pt := Pt)) trivial) = 147 := rfl
          refine ⟨rfl, (show (BitCodec.encode v).length < 2 ^ 64 by omega).trans_le h2pow64, ?_⟩
          dsimp only [ndesTD, cc, sl, flatPtCodecCode, spkPhaseSlack]; rw [hLayK]; omega)
        (by dsimp only [cc, sl, flatPtCodecCode, spkPhaseSlack]; omega)
        (blockAt_stepN_des w E EC R_rs cc 512 2048 2 (2 ^ 32 + sl) (2 ^ 34 + sl) (2 ^ 32 + sl))
      have hBlkSS := blockAt_stepN_ser w E EC R_rs cc 512 2048 2 (2 ^ 32 + sl) (2 ^ 34 + sl)
        (2 ^ 32 + sl) (hGenS.1 [0, 1] 2 (cc.desLen (extractPtPrfCodec ℓ Pt).Q + 5))
      have hXS_le : qc0.XQ (.inl (.inr (.inr ()))) p + 10 ≤ 2 ^ 34 + sl := by
        dsimp only [qc0, spkPureRestQueryCode]
        have hencInr : (BitCodec.encode (.inr p : (sessPrimSpec ℓ Pt + PtPrfG Pt).Domain)).length =
            (BitCodec.encode p).length + 1 := by
          rw [Computational.Proofs.MainSecurity.BitCodecProofs.encode_sum_inr, List.length_cons]
        have hSerTime : (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]).time p ≤
            48 * ((BitCodec.encode p).length + 1) + flatTimeConst (PtT (ℓ := ℓ) (Pt := Pt)) [] := by
          have ht := prefixedFlatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 [true]
            (PtT (ℓ := ℓ) (Pt := Pt)) rfl p
          rw [← extractPtPrfChalSer, extractPtPrfChalSer_bits] at ht; simpa using ht
        have hFlatC : flatTimeConst (PtT (ℓ := ℓ) (Pt := Pt)) [] = 18 := rfl
        have hLayK : layK (sLayPt ℓ Pt (BV256 (ℓ := ℓ) (Pt := Pt)) trivial) = 147 := rfl
        have := hPt512 p
        dsimp only [ndesTD, spkLeakUCap, sl]; unfold spkPhaseSlack
        rw [hencInr, hLayK]; rw [hFlatC] at hSerTime; omega
      have hQFitS : Computational.Proofs.WordRAM.Compile.CompileSim.compQFit A
          (fun g _ => g = .inl (.inr (.inr ()))) R_rs.handle (.cons s (.cons p .nil)) := ⟨rfl, fun _ _ => trivial⟩
      have hToQInr : e.toQ ⟨(.inl (.inr (.inr ())) : J_rs.Tag), p⟩ = Sum.inr p := rfl
      have mkWQ := fun (wt : (wireSpec J_rs).Domain → ℕ) (rem : ℕ)
          (h : wt ⟨(.inl (.inr (.inr ())) : J_rs.Tag), p⟩ ≤ rem) =>
        wCost_wireEval_query_ret (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (Ok := fun q' y => A q'.1 q'.2 y) (wt := wt) (J := J_rs)
          (.inl (.inr (.inr ()))) (.var (.succ .zero)) (.pair (.var .zero) .unit)
          (.cons s (.cons p .nil)) rem h
      exact nativeRC_handle_phase nCtx Q_step.qTotal hLS (hΔ (Nat.le_of_ble_eq_true rfl) le_rfl)
        ⟨hGenS, compileComp_sessPureExtCode_ok35HT P_wire hWin EC hEC_HT hXS
          ⟨trivial, ⟨trivial, trivial⟩⟩ ⟨rfl, trivial⟩,
         mkCan hXS ⟨trivial, ⟨trivial, trivial⟩⟩ ⟨rfl, trivial⟩⟩ fuel hk snap s
        hinv htch p (inOK_of_len_le (HB := 2048) (n := 512) hw0 (hPt512 p)
          ((show 512 < 2 ^ 64 by decide).trans_le h2pow64) (by decide)) rfl hDesST
        (fun r : BitVec 256 => BitCodec.encode r) (fun _ _ => trivial) (fun _ h => h) (fun _ _ _ => trivial)
        (hSerBV 2048 _ hBlkSS) (hSerBV 0 (fun _ => True) hBlkSS) hXS_le
        ⟨⟨trivial, fun y _ => hFitBV y⟩, fun y _ => ⟨hFitBV y, trivial, trivial⟩⟩
        hQFitS le_rfl ptPrfAnsBudget (fun _ _ => True) (fun _ => True)
        (fun v _ => by
          let r : BitVec 256 := v.1
          exact ⟨by rw [encode_bitVec_length]; unfold ptPrfAnsBudget; decide,
            by rw [show (gameOf (PtPrfG Pt)).decR p (BitCodec.encode r) = r from
                nativeWire_decodeOut (lawfulBitCodec_bitVec 256) (0 : BitVec 256) r]
               exact singleOracleSigma_encode_split p r, trivial, trivial⟩)
        (fun p' t' => StagePhaseQBound (sessPrimSpec ℓ Pt) (PtPrfG Pt) w bPrim ptPrfAnsBudget p' t'
          Q_step snap (BitCodec.encode p))
        (fun _ hPOKS => stageQB_of_phaseOKG e bPrim A _ hPA hPOKS hQFitS
          (mkWQ _ 0 (by change wtStagePrim (e.toQ ⟨.inl (.inr (.inr ())), p⟩) ≤ 0; rw [hToQInr]; rfl))
          (mkWQ _ 0 (by change wtStageExtra w bPrim 512 (e.toQ ⟨.inl (.inr (.inr ())), p⟩) ≤ 0; rw [hToQInr]; rfl))
          (mkWQ _ 1 (by change wtStageGame (e.toQ ⟨.inl (.inr (.inr ())), p⟩) ≤ 1; rw [hToQInr]; rfl)))
    · intro fuel snap ⟨hkle, s, hinv, _, htch⟩ b
      have hFit1 : Fits w 1 := (show 1 < 2 ^ 64 by decide).trans_le h2pow64
      have hDesFT := flatPtCodecCode_desOKT_of_fits (spec := wireSpec J_rs) hw0 hPtEq .bool rfl rfl
        RAMMacros.none (compilePhase w E EC rc.fin R_rs.finish) 0 2048
        (fun bs' v => bs' = BitCodec.encode v)
        (fun bs' v hv => by
          subst hv; refine ⟨rfl, by rw [encode_bool_length]; exact hFit1, ?_⟩
          rw [encode_bool_length]; dsimp only [ndesTD, sLayPt, layK, cc, sl, flatPtCodecCode, spkPhaseSlack]; omega)
        (by dsimp only [cc, sl, flatPtCodecCode, spkPhaseSlack]; omega)
        (blockAt_finN_des w E EC R_rs cc 512 2048 2 (2 ^ 32 + sl) (2 ^ 34 + sl) (2 ^ 32 + sl))
      have hBlkSF := blockAt_finN_ser w E EC R_rs cc 512 2048 2 (2 ^ 32 + sl) (2 ^ 34 + sl)
        (2 ^ 32 + sl) (hGenF.1 [0, 1] 2 (cc.desLen .bool + 5))
      have hSerF := fun lo => flatPtCodecCode_serNatOKPT (spec := wireSpec J_rs) hw0 .bool rfl
        RAMMacros.none (compilePhase w E EC rc.fin R_rs.finish) _ lo
        (Hmax 2048 (2 ^ 35 + 4 * sl) (q + 1)) (fun _ => True) (fun _ => True)
        (fun v _ => by
          have hFlatC : flatTimeConst (S := atomicSig ℓ Pt) .bool [] = 13 := rfl
          have hLen : ((Ty.bool (S := atomicSig ℓ Pt)).bitCodec trivial).encode v = BitCodec.encode v := rfl
          rw [hFlatC, hLen, encode_bool_length]; dsimp only [cc, sl, flatPtCodecCode, spkPhaseSlack]; omega) hBlkSF
      exact nativeRC_finish_phase nCtx Q_fin.qTotal hLF
        (hΔ (Nat.le_of_ble_eq_true rfl) (by change 2 ^ 32 + sl ≤ 2 ^ 34 + sl; omega))
        ⟨hGenF, compileComp_sessPureExtCode_ok35HT P_wire hWin EC hEC_HT hXF trivial trivial,
         mkCan hXF trivial trivial⟩ fuel hkle snap s
        hinv htch b (inOK_of_len_le (HB := 2048) (n := 1) hw0 (by rw [encode_bool_length]) hFit1 (by decide))
        hDesFT (hSerF 2048) (hSerF 0) (show 2 ≤ 2 ^ 32 + sl by dsimp only [sl]; unfold spkPhaseSlack; omega)
        trivial trivial le_rfl
        (fun p' t' => StagePhaseQBound (sessPrimSpec ℓ Pt) (PtPrfG Pt) w bPrim ptPrfAnsBudget p' t'
          Q_fin snap [b])
        (fun _ hPOKF => stageQB_of_phaseOKG e bPrim A _ hPA hPOKF trivial trivial trivial trivial)
  change S1Adv1GoalGen ℓ w n_red q (q + 1) (q + 1) (spkLeakRedUBudgetN q) (PtPrfG Pt) ptPrfAnsBudget
    sessQueryMaxPtPrf Pt (BitVec 256) (0 : BitVec 256) Unit primImpl bPrim R_tr _
  rw [hTeq] at hFuelTot ⊢
  exact s1_adv1GoalGen_of_threePhases (0 : BitVec 256) primImpl bPrim Tr _ Q_init Q_step Q_fin
    (fun _ => Inv0) rfl hFuelTot (by dsimp only [Q_init, Q_step, Q_fin]; omega)
    (by dsimp only [Q_init, Q_step, Q_fin]; omega) (by decide) (by decide) (by decide) le_rfl le_rfl
    le_rfl (by dsimp only [Q_init, Q_step, Q_fin]; omega) hMain

private theorem compPE_of_compOps {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {P : O.Op → Prop} {Γ : List (Ty S)} {t : Ty S} (c : Comp O J Γ t)
    (hc : CompOps P c) : CompPE (fun e => ExprOps P e) c := by
  induction c with
  | ret _ | sample _ _ | query _ _ => exact hc
  | bind _ _ ih1 ih2 => exact ⟨ih1 hc.1, ih2 hc.2⟩
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    exact ⟨hc.1, ih1 hc.2.1, ih2 hc.2.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih => exact ⟨hc.1, ih hc.2⟩
  | consumeFirstM _ _ _ _ ih => exact ⟨hc.1, ih hc.2.1, hc.2.2⟩
  | foldM _ _ _ _ ih => exact ⟨hc.1, hc.2.1, ih hc.2.2⟩

private theorem valFitsW_of_desOK {S : ReductionDsl.Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o len HB tD : Nat} {t : Ty S} {In : List Bool → t.denote → Prop}
    (hD : DesOK (spec := spec) w M enc p o len HB tD t In)
    {bs : List Bool} {v : t.denote} (hIn : In bs v) (hOK : InOK w HB bs)
    (h0 : 0 < HB) (hF : Fits w (HB + tD)) : ValFitsW w enc t v := by
  obtain ⟨g, hg⟩ := hD bs v hIn
  let c : RAMCfg numRegs :=
    { pc := o, data := ⟨fun _ => HB, fun i => (bs.length :: MainSecurity.packBits w bs).getD i 0⟩
      time := 0, queries := 0, touched := ∅ }
  obtain ⟨⟨_, hpost⟩, _⟩ := hg.post c ⟨rfl, fun _ _ => rfl, hOK.2, h0, le_rfl, hF⟩ (g c) (by simp)
  exact Repr_valFitsW w enc _ _ _ t v _ hpost.1

section PrivateS1Core

variable {ℓ w n_red qep q c_map : ℕ}
  {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "BaseI" => sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
  (extractPtPrfBaseIface ℓ Pt)
local notation "BaseF" hw0:arg => sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
  (extractPtPrfBaseIface ℓ Pt) w hw0
local notation "BaseBR" hw0:arg => sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
  (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
local notation "BaseA" => sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam
local notation "BaseLift" R:arg => liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
  (extractPtPrfBaseIface ℓ Pt) R
local notation "CoinI" => sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
local notation "CoinF" hw0:arg => sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
local notation "CoinBR" hw0:arg => sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
local notation "CoinA" => sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam
local notation "CoinLift" R:arg => liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R

private def wBasePrimTag [SampleableType Pt] : (BaseI).Tag → ℕ
  | .inr (.inr _) => 0
  | _ => 1

private def wBaseGameTag [SampleableType Pt] : (BaseI).Tag → ℕ
  | .inr (.inr _) => 1
  | _ => 0

omit [BitCodec Pt] in
private theorem queries_mkPtEqRet_eq_zero {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} (wt : J.Tag → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {td tc : Ty (atomicSig ℓ Pt)}
    (hp : PtEqTagWit td tc) (e : Expr AOps Γ td) :
    (mkPtEqRet (J := J) hp e).queries wt (fun _ => 0) = 0 := by
  rcases hp with ⟨rfl, rfl⟩; rfl

omit [BitCodec Pt] in
private theorem unqueryPtEqC_queries_eq_of_zero {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    (wt : J.Tag → ℕ) (h0 : ∀ g hp, ptEqTag? g = some hp → wt g = 0)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (cm : Comp AOps J Γ t) :
    (unqueryPtEqC ptEqTag? cm).queries wt (fun _ => 0) = cm.queries wt (fun _ => 0) := by
  induction cm with
  | ret _ | sample _ _ => rfl
  | query g e =>
    dsimp only [unqueryPtEqC]
    cases h : ptEqTag? g with
    | none => rfl
    | some hp => exact (queries_mkPtEqRet_eq_zero wt hp e).trans (h0 g hp h).symm
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    dsimp only [unqueryPtEqC, Comp.queries]; rw [ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    dsimp only [unqueryPtEqC, Comp.queries]; rw [ih]

private def S1CompOK {ι_rs : Type} {T_rs : OracleSpec ι_rs} {J_rs : Iface (atomicSig ℓ Pt) T_rs}
    [BitCodec (wireSpec J_rs).Domain] [BitCodec (Σ q', (wireSpec J_rs).Range q')]
    (P_wire : ∀ q' : (wireSpec J_rs).Domain, (wireSpec J_rs).Range q' → Prop)
    (A : AnsPred J_rs) (qBufW : ℕ → List Bool → Prop) (E : ExtCode AOps) (EC : ExtCodeC AOps J_rs)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (cm : Comp AOps J_rs Γ t)
    (X : Env Γ → ℕ) : Prop :=
  GenOKCHT P_wire w RAMMacros.none (aEnc ℓ Pt) A 35 (compileComp w E EC cm)
    (compLen E EC cm) (compReq E EC cm) X cm ∧
  GenCanonC P_wire (fun _ _ => True) qBufW w (aEnc ℓ Pt) A 35 (compileComp w E EC cm)
    (compLen E EC cm) (compReq E EC cm) X cm

private def S1HolesX {ι_rs : Type} {T_rs : OracleSpec ι_rs} {J_rs : Iface (atomicSig ℓ Pt) T_rs}
    {rIn : Ty (atomicSig ℓ Pt)} (A : AnsPred J_rs) (E : ExtCode AOps) (EC : ExtCodeC AOps J_rs)
    (R_fin : CostedReduction AOps J_rs (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (Reach : rIn.denote → ℕ → R_fin.σ.denote → Prop) : Prop :=
  ∀ x,
    (∃ XI, CompXB A E EC R_fin.init XI ∧ XI (.cons x .nil) ≤ spkSessXI ℓ q n_red) ∧
    (∃ XS, CompXB A E EC R_fin.handle XS ∧
      ∀ fuel gq snap s, fuel < q → (BitCodec.encode gq).length ≤ n_red →
        InvN w (aEnc ℓ Pt) (spkSessHB n_red) (spkSessDelta ℓ q n_red) q R_fin.σ (fuel + 1) snap s →
        Reach x (fuel + 1) s →
        XS (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil)) ≤ spkSessXS ℓ q n_red) ∧
    (∃ XF, CompXB A E EC R_fin.finish XF ∧
      ∀ fuel snap s b, fuel ≤ q →
        InvN w (aEnc ℓ Pt) (spkSessHB n_red) (spkSessDelta ℓ q n_red) q R_fin.σ fuel snap s →
        Reach x fuel s → XF (.cons s (.cons b .nil)) ≤ spkSessXF ℓ q n_red)

private def NativeS1HolesOK
    {ι_rs : Type} {T_rs : OracleSpec ι_rs} {J_rs : Iface (atomicSig ℓ Pt) T_rs}
    [BitCodec (wireSpec J_rs).Domain] [BitCodec (Σ q', (wireSpec J_rs).Range q')]
    {rIn : Ty (atomicSig ℓ Pt)} (A : AnsPred J_rs) (qBufW : ℕ → List Bool → Prop)
    (E : ExtCode AOps) (EC : ExtCodeC AOps J_rs)
    (R_fin : CostedReduction AOps J_rs (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (Reach : rIn.denote → ℕ → R_fin.σ.denote → Prop) : Prop :=
  ∀ (P_wire : ∀ q' : (wireSpec J_rs).Domain, (wireSpec J_rs).Range q' → Prop),
    (∀ g z y, P_wire ⟨g, z⟩ y → A g z y) →
    ∀ x : rIn.denote,
      (∃ XI, CompXB A E EC R_fin.init XI ∧ XI (.cons x .nil) ≤ spkSessXI ℓ q n_red ∧
        S1CompOK (w := w) P_wire A qBufW E EC R_fin.init XI) ∧
      (∃ XS, CompXB A E EC R_fin.handle XS ∧
        (∀ fuel gq snap s, fuel < q → (BitCodec.encode gq).length ≤ n_red →
          InvN w (aEnc ℓ Pt) (spkSessHB n_red) (spkSessDelta ℓ q n_red) q R_fin.σ (fuel + 1) snap s →
          Reach x (fuel + 1) s →
          XS (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil)) ≤ spkSessXS ℓ q n_red) ∧
        S1CompOK (w := w) P_wire A qBufW E EC R_fin.handle XS) ∧
      (∃ XF, CompXB A E EC R_fin.finish XF ∧
        (∀ fuel snap s b, fuel ≤ q →
          InvN w (aEnc ℓ Pt) (spkSessHB n_red) (spkSessDelta ℓ q n_red) q R_fin.σ fuel snap s →
          Reach x fuel s → XF (.cons s (.cons b .nil)) ≤ spkSessXF ℓ q n_red) ∧
        S1CompOK (w := w) P_wire A qBufW E EC R_fin.finish XF)

private structure NativeS1PhaseData
    {ι_rs : Type} {T_rs : OracleSpec ι_rs} {J_rs : Iface (atomicSig ℓ Pt) T_rs}
    [BitCodec (wireSpec J_rs).Domain] [BitCodec (Σ q', (wireSpec J_rs).Range q')]
    {rIn : Ty (atomicSig ℓ Pt)} (hWin : RAMWordWindow w) (A : AnsPred J_rs)
    (qBufW : ℕ → List Bool → Prop)
    (ansPredIn : (gq : (SessG ℓ).Domain) → (SessG ℓ).Range gq → Prop)
    (E : ExtCode AOps) (EC : ExtCodeC AOps J_rs)
    (R_fin : CostedReduction AOps J_rs (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (T_ram : OracleRAMTransducer) (Reach : rIn.denote → ℕ → R_fin.σ.denote → Prop) : Prop where
  hTeq :
    let cc := sessGameCodecCode ℓ Pt spkSessFB w (pos_of_ramWordWindow hWin)
      (spkSessTD ℓ n_red) (spkSessTS ℓ)
    T_ram = compileRedB 35 w E EC R_fin (nativeRC E EC R_fin cc spkSessFB (spkSessHB n_red)
      spkSessDst (spkSessXI ℓ q n_red) (spkSessXS ℓ q n_red) (spkSessXF ℓ q n_red))
  hGen : RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) A E EC R_fin
  hHoles : NativeS1HolesOK (w := w) (n_red := n_red) (q := q) A qBufW E EC R_fin Reach
  hLI : LayoutOK spkSessFB (spkSessHB n_red) spkSessDst (compReq E EC R_fin.init)
  hLS : LayoutOK spkSessFB (spkSessHB n_red) spkSessDst (compReq E EC R_fin.handle)
  hLF : LayoutOK spkSessFB (spkSessHB n_red) spkSessDst (compReq E EC R_fin.finish)
  hcI : R_fin.init.cost ≤ 60 * (2 ^ 29 * (q + 1))
  hcS : R_fin.handle.cost ≤ 60 * (2 ^ 29 * (q + 1))
  hcF : R_fin.finish.cost ≤ 60 * (2 ^ 22 * (q + 1))
  hSmR : ∀ x fuel gq s, fuel < q → (BitCodec.encode gq).length ≤ n_red → Reach x (fuel + 1) s →
    ∀ v ∈ gsupp J_rs A (wireEval R_fin.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))),
    (smRBits gq v.1).length ≤ spkSessRespCap ℓ
  hAnsPred : ∀ x fuel gq s, fuel < q → (BitCodec.encode gq).length ≤ n_red →
    Reach x (fuel + 1) s → ValFitsW w (aEnc ℓ Pt) R_fin.σ s →
    ∀ v ∈ gsupp J_rs A (wireEval R_fin.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))),
    ansPredIn gq ((e2eSessionCodec ℓ Pt).rdec gq v.1)
  hFitsI : ∀ x, compFitsW w (aEnc ℓ Pt) A R_fin.init (.cons x .nil)
  hFitsS : ∀ x fuel gq s, fuel < q → (BitCodec.encode gq).length ≤ n_red → Reach x (fuel + 1) s →
    compFitsW w (aEnc ℓ Pt) A R_fin.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))
  hFitsF : ∀ x fuel s b, fuel ≤ q → Reach x fuel s →
    compFitsW w (aEnc ℓ Pt) A R_fin.finish (.cons s (.cons b .nil))
  hReachI : ∀ x v, v ∈ gsupp J_rs A (wireEval R_fin.init (.cons x .nil)) → Reach x q v.2
  hReachS : ∀ x fuel s, fuel < q → Reach x (fuel + 1) s →
    ∀ gq, (BitCodec.encode gq).length ≤ n_red →
    ∀ v ∈ gsupp J_rs A (wireEval R_fin.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))),
    Reach x fuel v.2

private theorem wCost_ram_of_phaseOKG
    {ι_rs ι_out : Type} {T_rs : OracleSpec ι_rs} {T_out : OracleSpec ι_out}
    {J_rs : Iface (atomicSig ℓ Pt) T_rs}
    [BitCodec (wireSpec J_rs).Domain] [BitCodec (Σ q', (wireSpec J_rs).Range q')]
    [BitCodec T_out.Domain] [BitCodec (Σ q', T_out.Range q')]
    (e : WireIso (wireSpec J_rs) T_out) (ansW : T_out.Domain → ℕ)
    (A : AnsPred J_rs) (hPA : ∀ g z y, ShortAnsAt (wireSpec J_rs) (ansW ∘ e.toQ) ⟨g, z⟩ y → A g z y)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c : Comp AOps J_rs Γ t}
    {env : Env Γ} {P : RAMProgram numRegs} {tMax : ℕ}
    {snap : RAMSnapshot numRegs} {inBits : List Bool}
    {Post : List Bool × RAMSnapshot numRegs → t.denote → Prop}
    (hPOK : PhaseOKG (I := J_rs) w RAMMacros.none (aEnc ℓ Pt) A P tMax snap inBits c env id Post)
    (wtOut : T_out.Domain → ℕ) (wtIn : (wireSpec J_rs).Domain → ℕ)
    (hw : ∀ g z, wtOut (e.toQ ⟨g, z⟩) ≤ wtIn ⟨g, z⟩)
    {B : ℕ} (hWC : WCost (fun q' y => A q'.1 q'.2 y) wtIn (wireEval c env) B) :
    WCost (fun q' y => ShortAnsAt T_out ansW q' y) wtOut
      (evalRAMPhase (spec := T_out) w RAMMacros.none P tMax snap inBits) B :=
  wCost_evalRAMPhase_wireIso e ansW wtOut w P tMax snap inBits wtIn hw B
    (phaseOKG_wCost_ramRunPhase_q w (aEnc ℓ Pt) A _ P tMax snap inBits c env id Post hPOK
      (ShortAnsAt (wireSpec J_rs) (ansW ∘ e.toQ)) (fun g z y _ => hPA g z y)
      (compQFit_true A _ _) wtIn B hWC)

private theorem wCost_ram_q_of_phaseOKG
    {ι_rs ι_out : Type} {T_rs : OracleSpec ι_rs} {T_out : OracleSpec ι_out}
    {J_rs : Iface (atomicSig ℓ Pt) T_rs}
    [BitCodec (wireSpec J_rs).Domain] [BitCodec (Σ q', (wireSpec J_rs).Range q')]
    [BitCodec T_out.Domain] [BitCodec (Σ q', T_out.Range q')]
    (e : WireIso (wireSpec J_rs) T_out) (ansW : T_out.Domain → ℕ)
    (A : AnsPred J_rs) (hPA : ∀ g z y, ShortAnsAt (wireSpec J_rs) (ansW ∘ e.toQ) ⟨g, z⟩ y → A g z y)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c : Comp AOps J_rs Γ t}
    {env : Env Γ} {P : RAMProgram numRegs} {tMax : ℕ}
    {snap : RAMSnapshot numRegs} {inBits : List Bool}
    {Post : List Bool × RAMSnapshot numRegs → t.denote → Prop}
    (hPOK : PhaseOKG (I := J_rs) w RAMMacros.none (aEnc ℓ Pt) A P tMax snap inBits c env id Post)
    (wtOut : T_out.Domain → ℕ) (wTag : J_rs.Tag → ℕ)
    (hw : ∀ g z, wtOut (e.toQ ⟨g, z⟩) ≤ wTag g) :
    WCost (fun q' y => ShortAnsAt T_out ansW q' y) wtOut
      (evalRAMPhase (spec := T_out) w RAMMacros.none P tMax snap inBits)
      (c.queries wTag (fun _ => 0)) :=
  wCost_ram_of_phaseOKG e ansW A hPA hPOK wtOut (fun q' => wTag q'.1) hw
    (wCost_of_guarded (fun q' y => A q'.1 q'.2 y) (fun _ _ _ _ h => h) _ _
      (wireEval_queriesWithin A (fun _ _ => True) wTag (fun _ => 0) c env (compQFit_true A _ _)))

private theorem nativeRC_s1Phases_core {ansSess : (SessG ℓ).Domain → ℕ}
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hAnsSess : ∀ gq, sessGameAnsBudget ℓ qep gq ≤ ansSess gq)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    {ι_rs ι_out : Type} {T_rs : OracleSpec ι_rs} {T_out : OracleSpec ι_out}
    {J_rs : Iface (atomicSig ℓ Pt) T_rs}
    [BitCodec (wireSpec J_rs).Domain] [BitCodec (Σ q', (wireSpec J_rs).Range q')]
    [BitCodec T_out.Domain] [BitCodec (Σ q', T_out.Range q')]
    (e : WireIso (wireSpec J_rs) T_out)
    (ansW : T_out.Domain → ℕ) (hNE : ShortAnsNonemptyAt T_out ansW)
    (A : AnsPred J_rs) (hPA : ∀ g z y, ShortAnsAt (wireSpec J_rs) (ansW ∘ e.toQ) ⟨g, z⟩ y → A g z y)
    (qBufW : ℕ → List Bool → Prop)
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (hrIn : SpkFlatInputTy2048 ℓ w n_red Pt rIn)
    (ansPredIn : (gq : (SessG ℓ).Domain) → (SessG ℓ).Range gq → Prop)
    (E : ExtCode AOps) (EC : ExtCodeC AOps J_rs)
    (R_fin : CostedReduction AOps J_rs (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (T_ram : OracleRAMTransducer) (Reach : rIn.denote → ℕ → R_fin.σ.denote → Prop)
    (D : NativeS1PhaseData (n_red := n_red) (q := q) hWin A qBufW ansPredIn E EC R_fin T_ram Reach)
    (qI qS qF : ℕ)
    (hQI_tot : R_fin.init.queries (fun _ => 1) (fun _ => 0) ≤ qI)
    (hQS_tot : R_fin.handle.queries (fun _ => 1) (fun _ => 0) ≤ qS)
    (hQF_tot : R_fin.finish.queries (fun _ => 1) (fun _ => 0) ≤ qF)
    (QBI : ∀ {r}, RAMProgram r → ℕ → rIn.denote → Prop)
    (QBS : ∀ {r}, RAMProgram r → ℕ → RAMSnapshot r → (SessG ℓ).Domain → Prop)
    (QBF : ∀ {r}, RAMProgram r → ℕ → RAMSnapshot r → Bool → Prop)
    (hQBI : ∀ (p : RAMProgram numRegs) (tMax : ℕ) x Post,
      PhaseOKG (I := J_rs) w RAMMacros.none (aEnc ℓ Pt) A p tMax
        (RAMSnapshot.empty numRegs) (BitCodec.encode x) R_fin.init (.cons x .nil) id Post →
        QBI p tMax x)
    (hQBS : ∀ (p : RAMProgram numRegs) (tMax : ℕ) x fuel snap s gq Post,
      fuel < q → (BitCodec.encode gq).length ≤ n_red → Reach x (fuel + 1) s →
      PhaseOKG (I := J_rs) w RAMMacros.none (aEnc ℓ Pt) A p tMax snap (BitCodec.encode gq)
        R_fin.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil)) id Post →
        QBS p tMax snap gq)
    (hQBF : ∀ (p : RAMProgram numRegs) (tMax : ℕ) x fuel snap s b Post,
      fuel ≤ q → Reach x fuel s →
      PhaseOKG (I := J_rs) w RAMMacros.none (aEnc ℓ Pt) A p tMax snap (BitCodec.encode b)
        R_fin.finish (.cons s (.cons b .nil)) id Post → QBF p tMax snap b) :
    T_ram.tStepK = [] ∧
    ∃ Inv0 : rIn.denote → ℕ → RAMSnapshot T_ram.r → Prop,
      T_ram.tInit + q * T_ram.tStep + T_ram.tFin ≤ sessPhaseTimeStd ℓ q q c_map n_red ∧
      S1ThreePhases T_out (SessG ℓ) w ansW qBufW ansSess n_red ansPredIn rIn.denote
        qI qS qF QBI QBS QBF T_ram T_ram.tInit T_ram.tStep T_ram.tFin
        (fun x aBits snap₀ => BitCodec.encode ((nativeWire ()).decodeOut aBits) = [] ∧ Inv0 x q snap₀)
        Inv0 := by
  let hw0 := pos_of_ramWordWindow hWin
  let cc := sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n_red) (spkSessTS ℓ)
  let rc := nativeRC E EC R_fin cc spkSessFB (spkSessHB n_red) spkSessDst
    (spkSessXI ℓ q n_red) (spkSessXS ℓ q n_red) (spkSessXF ℓ q n_red)
  let Tr := compileRedB 35 w E EC R_fin rc
  have hTeq : T_ram = Tr := D.hTeq
  rw [hTeq]
  have hw192 := hWin.2; obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtFixed
  let B := Hmax (spkSessHB n_red) (spkSessDelta ℓ q n_red) q + spkSessTS ℓ
  have hBank := hmax_spkSess_le_bankSz hWin hℓ hWRAM
  have hWH : Fits w B :=
    lt_of_le_of_lt hBank (by unfold bankSz; exact Nat.pow_lt_pow_right (by decide) (by omega))
  have hCapFit : Fits w (64 * ℓ + 2 ^ 26) :=
    fits_mono (by dsimp only [B]; unfold Hmax spkSessHB spkSessDelta spkSessTS spkSessRespCap; omega) hWH
  have hFitN : Fits w n_red :=
    fits_mono (by dsimp only [B]; unfold Hmax spkSessHB spkSessDelta spkSessTS; omega) hWH
  let P_wire := ShortAnsAt (wireSpec J_rs) (ansW ∘ e.toQ)
  have hΔI : cc.tD + (35 * R_fin.init.cost + spkSessXI ℓ q n_red) ≤ spkSessDelta ℓ q n_red := by
    have := D.hcI; dsimp only [cc, sessGameCodecCode]; unfold spkSessDelta spkSessTD spkSessXI; linarith
  have hΔS : cc.tD + (35 * R_fin.handle.cost + spkSessXS ℓ q n_red) ≤ spkSessDelta ℓ q n_red := by
    have := D.hcS; dsimp only [cc, sessGameCodecCode]; unfold spkSessDelta spkSessTD spkSessXS; linarith
  have hΔF : cc.tD + (35 * R_fin.finish.cost + spkSessXF ℓ q n_red) ≤ spkSessDelta ℓ q n_red := by
    have := D.hcF; dsimp only [cc, sessGameCodecCode]; unfold spkSessDelta spkSessTD spkSessXF; linarith
  have hSerFlat := fun {p : RAMProgram numRegs} {o : ℕ} (t : Ty (atomicSig ℓ Pt))
      (hNotProd : ∀ a b, t ≠ .prod a b) (hf : tyFlat t = true) (hfc : flatTimeConst t [] ≤ 20)
      (hlen : ∀ v : t.denote, ((t.bitCodec (tyFlat_noTbl t hf)).encode v).length ≤ 1)
      (hblk : BlockAt p o (cc.ser t o)) (lo : ℕ) =>
    sessGameCodecCode_serNatOKPT_flat (spec := wireSpec J_rs) hw0 t hNotProd hf RAMMacros.none p o lo
      (Hmax (spkSessHB n_red) (spkSessDelta ℓ q n_red) q) (fun _ => True) (fun _ => True)
      (fun v _ => by have := hlen v; unfold spkSessTS spkSessRespCap; linarith) hblk
  have hdstB : spkSessFB + spkSessDst < B := by
    have hHB_le : spkSessHB n_red ≤ B :=
      (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans le_rfl)
    unfold spkSessHB at hHB_le; unfold spkSessFB spkSessDst; linarith
  let nCtx : NativeRCCtx ℓ w Pt AOps T_out J_rs (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit :=
    ⟨hw0, e, ansW, hNE, A, fun _ _ => True, fun g z y _ => hPA g z y, qBufW, E, EC, R_fin, cc,
      spkSessFB, spkSessHB n_red, spkSessDst, spkSessXI ℓ q n_red, spkSessXS ℓ q n_red,
      spkSessXF ℓ q n_red, spkSessDelta ℓ q n_red, q, B, le_rfl, hBank, hdstB, hWH⟩
  let Inv0 : rIn.denote → ℕ → RAMSnapshot numRegs → Prop := fun x k snap =>
    k ≤ q ∧ ∃ s : R_fin.σ.denote,
      InvN w (aEnc ℓ Pt) (spkSessHB n_red) (spkSessDelta ℓ q n_red) q R_fin.σ k snap s ∧
      Reach x k s ∧ ∀ a ∈ snap.touched, a < B
  refine ⟨rfl, Inv0, nativeRC_fuel_le_sessPhaseTimeStd hw0 hℓ E EC R_fin D.hcI D.hcS D.hcF, fun x _ => ?_⟩
  obtain ⟨⟨XI, hXI, hXI_le, hGenI_HT, hCanI⟩, ⟨XS, hXS, hXS_le, hGenS_HT, hCanS⟩,
    ⟨XF, hXF, hXF_le, hGenF_HT, hCanF⟩⟩ := D.hHoles P_wire hPA x
  have hGenI := D.hGen.init hXI; have hGenS := D.hGen.handle hXS; have hGenF := D.hGen.finish hXF
  refine ⟨?_, ?_, ?_⟩
  · have hblkDI := blockAt_initN_des w E EC R_fin cc spkSessFB (spkSessHB n_red) spkSessDst
      (spkSessXI ℓ q n_red) (spkSessXS ℓ q n_red) (spkSessXF ℓ q n_red)
    rw [hrIn.hdes_eq hw0 1] at hblkDI
    have hDesIT : DesOKT (spec := wireSpec J_rs) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC rc.init R_fin.init) 1 (cc.desLen rIn) (spkSessHB n_red) cc.tD rIn
        (fun bs v => bs = BitCodec.encode x ∧ v = x) := by
      dsimp only [cc]; rw [hrIn.hdesLen_eq hw0]
      exact flatPtCodecCode_desOKT_of_fits (spec := wireSpec J_rs)
        (tD := spkSessTD ℓ n_red) (tS := spkSessTS ℓ) hw0 hPtEq rIn hrIn.hadm hrIn.hno
        RAMMacros.none (compilePhase w E EC rc.init R_fin.init) 1 (spkSessHB n_red) _
        (fun bs v ⟨hbs, hv⟩ => by
          rw [hv]; obtain ⟨he1, he2, he3⟩ := hrIn.henc x
          exact ⟨hbs.trans he1, fits_mono (hbs ▸ he2.trans (by linarith)) hCapFit, hbs ▸ he3⟩)
        (spkSess_tD_ge3_s1 ℓ n_red) hblkDI
    have hSerI := hSerFlat .unit (fun _ _ h => nomatch h) rfl
      (by dsimp only [flatTimeConst]; decide) (fun _ => by rw [encode_unit_length]; exact Nat.zero_le 1)
      (blockAt_initN_ser w E EC R_fin cc spkSessFB (spkSessHB n_red) spkSessDst
        (spkSessXI ℓ q n_red) (spkSessXS ℓ q n_red) (spkSessXF ℓ q n_red)
        (hGenI.1 [1] spkSessDst (1 + cc.desLen rIn + 5)))
    exact nativeRC_init_phase nCtx qI D.hLI hΔI ⟨hGenI, hGenI_HT, hCanI⟩ x (BitCodec.encode x) hXI_le
      (inOK_of_len_le (HB := spkSessHB n_red) (n := 2048) hw0 (hrIn.henc x).2.1
        (fits_mono (by linarith) hCapFit) (by unfold spkSessHB; omega)) ⟨rfl, rfl⟩ hDesIT
      (fun _ => ()) (fun _ => ()) (fun bs u => bs = BitCodec.encode u)
      (hSerI (spkSessHB n_red)) (hSerI 0) (fun _ _ _ => rfl) (D.hFitsI x) (compQFit_true A _ _)
      hQI_tot _ (Reach x q) (fun _ _ v hvg _ => ⟨rfl, D.hReachI x v hvg⟩)
      (fun p t => QBI p t x) (fun _ hPOKI => hQBI Tr.initP Tr.tInit x _ hPOKI)
  · intro fuel snap ⟨hkle, s, hinv, hR, htch⟩ gq _ hgqLen
    have hk : fuel < q := by omega
    have hsFit := Repr_valFitsW w (aEnc ℓ Pt) _ _ _ R_fin.σ s _ hinv.2.2
    have hInS : InOK w (spkSessHB n_red) (BitCodec.encode gq) :=
      inOK_of_len_le hw0 hgqLen hFitN (by unfold spkSessHB; omega)
    have hDesST := sessGameCodecCode_desOKT_step_sharp (spec := wireSpec J_rs) hw0 hPtEq
      RAMMacros.none (compilePhase w E EC rc.step R_fin.handle) 0 (spkSessHB n_red)
      (fun bs' vR => ∃ t' : (SessG ℓ).Domain, (BitCodec.encode t').length ≤ n_red ∧
        bs' = BitCodec.encode t' ∧ vR = (e2eSessionCodec ℓ Pt).qenc t')
      (fun bs' vR ⟨t', ht', hbs', hvR⟩ =>
        ⟨t', hbs', hvR, fits_mono (hbs' ▸ ht') hFitN, by rw [hbs']; exact spkSess_q_tD_le_s1 ht' hw192⟩)
      (spkSess_tD_ge3_s1 ℓ n_red)
      (blockAt_stepN_des w E EC R_fin cc spkSessFB (spkSessHB n_red) spkSessDst
        (spkSessXI ℓ q n_red) (spkSessXS ℓ q n_red) (spkSessXF ℓ q n_red))
    have hblkSS := blockAt_stepN_ser w E EC R_fin cc spkSessFB (spkSessHB n_red) spkSessDst
      (spkSessXI ℓ q n_red) (spkSessXS ℓ q n_red) (spkSessXF ℓ q n_red)
      (hGenS.1 [0, 1] spkSessDst (cc.desLen (e2eSessionCodec ℓ Pt).Q + 5))
    have hFBlt : spkSessFB + 1 < spkSessHB n_red := by unfold spkSessFB spkSessHB; linarith
    have htS_le : 70 + 2 * (5 + (48 * spkSessRespCap ℓ + smRMaxFlatConst ℓ Pt) + 5) ≤ spkSessTS ℓ := by
      have : smRMaxFlatConst ℓ Pt ≤ 1024 := by dsimp only [smRMaxFlatConst, flatTimeConst]; decide
      unfold spkSessTS spkSessRespCap; linarith
    have hFitsStep := D.hFitsS x fuel gq s hk hgqLen hR
    exact nativeRC_handle_phase nCtx qS D.hLS hΔS ⟨hGenS, hGenS_HT, hCanS⟩ fuel hk snap s hinv htch gq
      hInS ⟨gq, hgqLen, rfl, rfl⟩ hDesST (smRBits gq) (fun v hv => D.hSmR x fuel gq s hk hgqLen hR v hv)
      (fun c hc => by obtain ⟨_, _, e3, _, _, _, e7⟩ := serPreCode_exec c; exact ⟨e3 ▸ hc.1, e7 ▸ e3 ▸ hc.2⟩)
      (fun c hqR hc => by
        obtain ⟨_, _, e3, _, e5⟩ := pairLoadCode_exec spkSessDst c
        exact ⟨by rwa [e3], by rw [e3, e5]; exact Repr_lower_all (Nat.zero_le _) _ _ _ hqR⟩)
      (sessGameCodecCode_serNatOKPT_step (spec := wireSpec J_rs) hw0 RAMMacros.none
        (compilePhase w E EC rc.step R_fin.handle) _ (spkSessHB n_red)
        (Hmax (spkSessHB n_red) (spkSessDelta ℓ q n_red) q) (spkSessRespCap ℓ) hFBlt gq htS_le hblkSS)
      (sessGameCodecCode_serNatOKPT_step_zero (spec := wireSpec J_rs) hw0 RAMMacros.none
        (compilePhase w E EC rc.step R_fin.handle) _ (spkSessHB n_red)
        (Hmax (spkSessHB n_red) (spkSessDelta ℓ q n_red) q) (spkSessRespCap ℓ) hFBlt gq htS_le hblkSS)
      (hXS_le fuel gq snap s hk hgqLen hinv hR) hFitsStep (compQFit_true A _ _) hQS_tot
      ansSess ansPredIn (Reach x fuel)
      (fun v hvg => by
        have hqFit := valFitsW_of_desOK hDesST.1 ⟨gq, hgqLen, rfl, rfl⟩ hInS
          (by unfold spkSessHB; omega)
          (fits_mono (by
            have htd : cc.tD = spkSessTD ℓ n_red := rfl
            dsimp only [B]
            have : spkSessDelta ℓ q n_red ≤ (q + 2) * spkSessDelta ℓ q n_red :=
              Nat.le_mul_of_pos_left _ (by omega)
            unfold Hmax; omega) hWH)
        have hvFit := (compFitsW_val w (aEnc ℓ Pt) A R_fin.handle
          (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil)) ⟨hsFit, hqFit, trivial⟩ hFitsStep v hvg).1
        exact ⟨(smRBits_length_le_sessGameAnsBudget (qep := qep) hw192 gq v.1 hvFit
            (D.hSmR x fuel gq s hk hgqLen hR v hvg)).trans (hAnsSess gq),
          smRBits_pair_encode gq v.1,
          by rw [smR_decR]; exact D.hAnsPred x fuel gq s hk hgqLen hR hsFit v hvg,
          D.hReachS x fuel s hk hR gq hgqLen v hvg⟩)
      (fun p t => QBS p t snap gq) (fun _ hPOKS => hQBS Tr.handleP Tr.tStep x fuel snap s gq _ hk hgqLen hR hPOKS)
  · intro fuel snap ⟨hkle, s, hinv, hR, htch⟩ b
    have hFit1 : Fits w 1 := fits_mono (by linarith) hCapFit
    have hDesFT := sessGameCodecCode_desOKT_flat (spec := wireSpec J_rs) hw0 hPtEq .bool
      (fun _ _ h => nomatch h) rfl rfl RAMMacros.none (compilePhase w E EC rc.fin R_fin.finish)
      0 (spkSessHB n_red) (fun bs' b' => bs' = BitCodec.encode b')
      (fun bs' b' hb' => by
        have hl : bs'.length = 1 := by rw [hb', encode_bool_length]
        exact ⟨hb', hl ▸ hFit1, by rw [hl]; exact spkSess_bool_tD_le_s1 Pt hw192⟩)
      (spkSess_tD_ge3_s1 ℓ n_red)
      (blockAt_finN_des w E EC R_fin cc spkSessFB (spkSessHB n_red) spkSessDst
        (spkSessXI ℓ q n_red) (spkSessXS ℓ q n_red) (spkSessXF ℓ q n_red))
    have hSerF := hSerFlat .bool (fun _ _ h => nomatch h) rfl
      (by dsimp only [flatTimeConst]; decide) (fun _ => by rw [encode_bool_length])
      (blockAt_finN_ser w E EC R_fin cc spkSessFB (spkSessHB n_red) spkSessDst
        (spkSessXI ℓ q n_red) (spkSessXS ℓ q n_red) (spkSessXF ℓ q n_red)
        (hGenF.1 [0, 1] spkSessDst (cc.desLen .bool + 5)))
    exact nativeRC_finish_phase nCtx qF D.hLF hΔF ⟨hGenF, hGenF_HT, hCanF⟩ fuel hkle snap s hinv htch b
      (inOK_of_len_le (HB := spkSessHB n_red) (n := 1) hw0 (by rw [encode_bool_length]) hFit1
        (by unfold spkSessHB; omega))
      hDesFT (hSerF (spkSessHB n_red)) (hSerF 0) (hXF_le fuel snap s b hkle hinv hR)
      (D.hFitsF x fuel s b hkle hR) (compQFit_true A _ _) hQF_tot
      (fun p t => QBF p t snap b) (fun _ hPOKF => hQBF Tr.finishP Tr.tFin x fuel snap s b _ hkle hR hPOKF)

private theorem nativeRC_sessAdv1_s1Phases_budget [Inhabited Pt] [SampleableType Pt] {qOut : ℕ}
    {ansSess : (SessG ℓ).Domain → ℕ}
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hAnsSess : ∀ gq, sessGameAnsBudget ℓ qep gq ≤ ansSess gq)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (hrIn : SpkFlatInputTy2048 ℓ w n_red Pt rIn)
    (E : ExtCode AOps)
    (R_fin : CostedReduction AOps (reSampI BaseI (BaseF (pos_of_ramWordWindow hWin)))
      (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (T_ram : OracleRAMTransducer) (Reach : rIn.denote → ℕ → R_fin.σ.denote → Prop)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbPrimNE : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim)
    (hbPrimCap : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1) {wExI wExS : ℕ}
    (hwExTot : wExI + q * wExS ≤ 64 * c_map + 4 * (q + 1) * (n_red + 1)) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := BaseF hw0; let BR := BaseBR hw0; let _ := BR.domCodec; let _ := BR.pairCodec
    let J_rs := reSampI BaseI f; let A : AnsPred J_rs := BaseA
    let EC := reSampEC f (asmExtCodeC (O := AOps) (preReSampAtomicSampCode rfl w hw0)
      (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) concreteCompMapCfmCode)
    let qBufW := stageQBufOKWhere (sessPrimSpec ℓ Pt) (PtPrfG Pt) sessQueryMaxPtPrf (fun _ => True)
    let wP : J_rs.Tag → ℕ := wBasePrimTag (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
    let wG : J_rs.Tag → ℕ := wBaseGameTag (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
    (NativeS1PhaseData (n_red := n_red) (q := q) hWin A qBufW (fun _ _ => True) E EC R_fin T_ram Reach ∧
     R_fin.init.queries (I := J_rs) wP (fun _ => 0) + q * R_fin.handle.queries (I := J_rs) wP (fun _ => 0) ≤ c_map ∧
     R_fin.init.queries (I := J_rs) wG (fun _ => 0) + q * R_fin.handle.queries (I := J_rs) wG (fun _ => 0) ≤ qOut ∧
     R_fin.init.queries (I := J_rs) wG (fun _ => 0) ≤ 4 ∧
     R_fin.handle.queries (I := J_rs) wG (fun _ => 0) ≤ 2 ∧
     R_fin.finish.queries (fun _ => 1) (fun _ => 0) = 0 ∧
     (∀ x, WCost (fun q' y => A q'.1 q'.2 y)
       (fun q' => wtStageExtra (G := PtPrfG Pt) w bPrim 512 (BR.toQ q'.1 q'.2))
       (wireEval R_fin.init (.cons x .nil)) wExI) ∧
     (∀ x k gq s, k < q → (BitCodec.encode gq).length ≤ n_red → Reach x (k + 1) s →
       WCost (fun q' y => A q'.1 q'.2 y)
         (fun q' => wtStageExtra (G := PtPrfG Pt) w bPrim 512 (BR.toQ q'.1 q'.2))
         (wireEval R_fin.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))) wExS)) →
    S1Adv1Goal ℓ w n_red q qOut c_map ansSess Pt primImpl rIn bPrim T_ram := by
  intro hw0 f BR _ _ J_rs A EC qBufW wP wG
  rintro ⟨D, hqPrimSum, hqGameSum, hqGameI, hqGameS, hQFin0, hwExI, hwExS⟩
  let e : WireIso (wireSpec J_rs) (sessPrimSpec ℓ Pt + PtPrfG Pt) := WireIso.ofBij BR
  let ansW : (sessPrimSpec ℓ Pt + PtPrfG Pt).Domain → ℕ :=
    ansBudgetSum bPrim (ptPrfAnsBudget (Pt := Pt))
  have hNE := s1_shortAnsNonempty_sum bPrim hbPrimNE
  have hPA := shortAnsAt_le_capAnsPred e ansW (sessBasePtPrfCapTight ℓ)
    (sessBasePtPrf_adm ℓ Pt C K Dh encPt encT decT lam)
    (fun g z => by
      change ansW ((sessBaseWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) (extractPtPrfBaseWireBij ℓ Pt)).toQ g z) ≤ _
      rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | ⟨⟩) <;>
        first | contradiction | exact hbPrimCap _ | exact le_rfl |
          (rcases s with _ | _ | (_ | _ | _ | _) <;> first | contradiction | exact hbPrimCap _))
    (fun g x y => by rw [sessBasePtPrf_pair_split ℓ Pt C K Dh encPt encT decT lam w hw0,
      List.length_append])
  have hWtPrim : ∀ (g : J_rs.Tag) (z : (J_rs.dom g).denote), wtStagePrim (e.toQ ⟨g, z⟩) ≤ wP g := by
    rintro (⟨(((p | (⟨⟩ | _)) | _) | (⟨⟩ | (_ | _))) | _, h⟩ | (⟨s, hs⟩ | ⟨⟩)) z <;>
      first | contradiction | exact le_rfl |
        (rcases s with _ | _ | (_ | _ | _ | _) <;> first | contradiction | exact le_rfl)
  have hWtGame : ∀ (g : J_rs.Tag) (z : (J_rs.dom g).denote), wtStageGame (e.toQ ⟨g, z⟩) ≤ wG g := by
    rintro (⟨(((p | (⟨⟩ | _)) | _) | (⟨⟩ | (_ | _))) | _, h⟩ | (⟨s, hs⟩ | ⟨⟩)) z <;>
      first | contradiction | exact le_rfl |
        (rcases s with _ | _ | (_ | _ | _ | _) <;> first | contradiction | exact le_rfl)
  let Q_init : PhaseQSpec := ⟨R_fin.init.queries wP (fun _ => 0), R_fin.init.queries wG (fun _ => 0), 512, wExI⟩
  let Q_step : PhaseQSpec := ⟨R_fin.handle.queries wP (fun _ => 0), R_fin.handle.queries wG (fun _ => 0), 512, wExS⟩
  let Q_fin : PhaseQSpec := ⟨0, 0, 512, 0⟩
  have hSplit1 : (fun _ : J_rs.Tag => (1 : ℕ)) = (fun g => wP g + wG g) := by
    funext g; rcases g with _ | (_ | _) <;> rfl
  have mkSQB := fun {Γ t} {c : Comp AOps J_rs Γ t} {env : Env Γ} {P : RAMProgram numRegs}
      {tMax : ℕ} {snap : RAMSnapshot numRegs} {inBits : List Bool}
      {Post : List Bool × RAMSnapshot numRegs → t.denote → Prop} {wE : ℕ}
      (hPOK : PhaseOKG (I := J_rs) w RAMMacros.none (aEnc ℓ Pt) A P tMax snap inBits c env id Post)
      (hWE : WCost (fun q' y => A q'.1 q'.2 y)
        (fun q' => wtStageExtra (G := PtPrfG Pt) w bPrim 512 (BR.toQ q'.1 q'.2)) (wireEval c env) wE) => by
    show StagePhaseQBound (sessPrimSpec ℓ Pt) (PtPrfG Pt) w bPrim ptPrfAnsBudget P tMax
      ⟨c.queries wP (fun _ => 0), c.queries wG (fun _ => 0), 512, wE⟩ snap inBits
    unfold StagePhaseQBound; rw [splitQWithin_restrictAnsAt_iff_wCost3]
    exact ⟨wCost_ram_q_of_phaseOKG e ansW A hPA hPOK wtStagePrim wP hWtPrim,
      wCost_ram_of_phaseOKG e ansW A hPA hPOK (wtStageExtra w bPrim 512)
        (fun q' => wtStageExtra (G := PtPrfG Pt) w bPrim 512 (BR.toQ q'.1 q'.2))
        (fun _ _ => le_rfl) hWE,
      wCost_ram_q_of_phaseOKG e ansW A hPA hPOK wtStageGame wG hWtGame⟩
  obtain ⟨hStepK, Inv0, hFuelTot, hMain⟩ := nativeRC_s1Phases_core (c_map := c_map) hPtFixed hWin
    hℓ hAnsSess hWRAM e ansW hNE A hPA qBufW hrIn (fun _ _ => True) E EC R_fin T_ram Reach D
    Q_init.qTotal Q_step.qTotal Q_fin.qTotal
    (hSplit1 ▸ queries_subadd wP wG R_fin.init) (hSplit1 ▸ queries_subadd wP wG R_fin.handle)
    (by rw [hQFin0]; exact Nat.zero_le _)
    (fun {r} p tMax x => StagePhaseQBound (sessPrimSpec ℓ Pt) (PtPrfG Pt) w bPrim ptPrfAnsBudget
      p tMax Q_init (RAMSnapshot.empty r) (BitCodec.encode x))
    (fun {_} p tMax snap gq => StagePhaseQBound (sessPrimSpec ℓ Pt) (PtPrfG Pt) w bPrim ptPrfAnsBudget
      p tMax Q_step snap (BitCodec.encode gq))
    (fun {_} p tMax snap b => StagePhaseQBound (sessPrimSpec ℓ Pt) (PtPrfG Pt) w bPrim ptPrfAnsBudget
      p tMax Q_fin snap [b])
    (fun _ _ x _ hPOK => mkSQB hPOK (hwExI x))
    (fun _ _ x fuel _ s gq _ hk hgq hR hPOK => mkSQB hPOK (hwExS x fuel gq s hk hgq hR))
    (fun p tMax _ _ snap s b _ _ _ hPOK => by
      change StagePhaseQBound (sessPrimSpec ℓ Pt) (PtPrfG Pt) w bPrim ptPrfAnsBudget
        p tMax Q_fin snap (BitCodec.encode b)
      exact stageQB_of_phaseOKG e bPrim A (fun _ _ => True) (fun g z y _ => hPA g z y) hPOK
        (compQFit_true A _ _)
        (wCost_zero_of_queries_zero R_fin.finish hQFin0 (.cons s (.cons b .nil)) _)
        (wCost_zero_of_queries_zero R_fin.finish hQFin0 (.cons s (.cons b .nil)) _)
        (wCost_zero_of_queries_zero R_fin.finish hQFin0 (.cons s (.cons b .nil)) _))
  exact s1_adv1GoalGen_of_threePhases () primImpl bPrim T_ram _ Q_init Q_step Q_fin Inv0 hStepK
    hFuelTot (by dsimp only [Q_init, Q_step, Q_fin]; omega)
    (by dsimp only [Q_init, Q_step, Q_fin]; omega) hqGameI hqGameS (Nat.zero_le 4) le_rfl le_rfl
    le_rfl (by dsimp only [Q_init, Q_step, Q_fin]; omega) hMain

private theorem nativeRC_sessCoin1_s1Phases_budget [Inhabited Pt] [SampleableType Pt]
    {ansSess : (SessG ℓ).Domain → ℕ}
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hAnsSess : ∀ gq, sessGameAnsBudget ℓ qep gq ≤ ansSess gq)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (hrIn : SpkFlatInputTy2048 ℓ w n_red Pt rIn)
    (ansPredIn : (gq : (SessG ℓ).Domain) → (SessG ℓ).Range gq → Prop)
    (E : ExtCode AOps)
    (R_fin : CostedReduction AOps (reSampI CoinI (CoinF (pos_of_ramWordWindow hWin)))
      (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (T_ram : OracleRAMTransducer) (Reach : rIn.denote → ℕ → R_fin.σ.denote → Prop)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbPrimNE : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim)
    (hbPrimCap : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1) {wExI wExS wExF : ℕ}
    (hwExTot : wExI + q * wExS + wExF ≤ 64 * c_map + 4 * (q + 1) * (n_red + 1)) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := CoinF hw0; let BR := CoinBR hw0; let _ := BR.domCodec; let _ := BR.pairCodec
    let J_rs := reSampI CoinI f; let A : AnsPred J_rs := CoinA
    let EC := reSampEC f (asmExtCodeC (O := AOps) (preReSampAtomicSampCode rfl w hw0)
      (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) concreteCompMapCfmCode)
    let qBufW : ℕ → List Bool → Prop := fun rawLen qbs =>
      ∃ pq : (sessPrimSpec ℓ Pt).Domain, qbs = BitCodec.encode pq ∧ rawLen = qbs.length
    (NativeS1PhaseData (n_red := n_red) (q := q) hWin A qBufW ansPredIn E EC R_fin T_ram Reach ∧
     R_fin.init.queries (fun _ => 1) (fun _ => 0) + q * R_fin.handle.queries (fun _ => 1) (fun _ => 0) +
       R_fin.finish.queries (fun _ => 1) (fun _ => 0) ≤ c_map ∧
     (∀ x, WCost (fun q' y => A q'.1 q'.2 y)
       (fun q' => primCallWords w bPrim (BR.toQ q'.1 q'.2) - 512)
       (wireEval R_fin.init (.cons x .nil)) wExI) ∧
     (∀ x k gq s, k < q → (BitCodec.encode gq).length ≤ n_red → Reach x (k + 1) s →
       WCost (fun q' y => A q'.1 q'.2 y)
         (fun q' => primCallWords w bPrim (BR.toQ q'.1 q'.2) - 512)
         (wireEval R_fin.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))) wExS) ∧
     (∀ x k s b, k ≤ q → Reach x k s →
       WCost (fun q' y => A q'.1 q'.2 y)
         (fun q' => primCallWords w bPrim (BR.toQ q'.1 q'.2) - 512)
         (wireEval R_fin.finish (.cons s (.cons b .nil))) wExF)) →
    S1Coin1Goal ℓ w n_red q c_map ansSess Pt rIn ansPredIn bPrim T_ram := by
  intro hw0 f BR _ _ J_rs A EC qBufW
  rintro ⟨D, hqPrimSum, hwExI, hwExS, hwExF⟩
  let e : WireIso (wireSpec J_rs) (sessPrimSpec ℓ Pt) := WireIso.ofBij BR
  have hPA := shortAnsAt_le_capAnsPred e bPrim (sessCoinBaseCapTight ℓ)
    (sessCoinBase_adm ℓ Pt C K Dh encPt encT decT lam)
    (fun g z => by
      change bPrim ((sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam).toQ g z) ≤ _
      rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | g₀) <;>
        first | contradiction | exact hbPrimCap _ |
          (rcases s with _ | _ | (_ | _ | _ | _) <;> first | contradiction | exact hbPrimCap _))
    (fun g x y => by rw [sessCoinBase_pair_split ℓ Pt C K Dh encPt encT decT lam w hw0,
      List.length_append])
  let Q_init : CoinPhaseQSpec := ⟨R_fin.init.queries (fun _ => 1) (fun _ => 0), 512, wExI⟩
  let Q_step : CoinPhaseQSpec := ⟨R_fin.handle.queries (fun _ => 1) (fun _ => 0), 512, wExS⟩
  let Q_fin : CoinPhaseQSpec := ⟨R_fin.finish.queries (fun _ => 1) (fun _ => 0), 512, wExF⟩
  have mkCQB : ∀ {Γ t} {c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J_rs Γ t}
      {env : Env Γ} {P : RAMProgram numRegs} {tMax : ℕ} {snap : RAMSnapshot numRegs}
      {inBits : List Bool} {Post : List Bool × RAMSnapshot numRegs → t.denote → Prop} {wE : ℕ},
      PhaseOKG (I := J_rs) w RAMMacros.none (aEnc ℓ Pt) A P tMax snap inBits c env id Post →
      WCost (fun q' y => A q'.1 q'.2 y)
        (fun q' => primCallWords w bPrim (BR.toQ q'.1 q'.2) - 512) (wireEval c env) wE →
      CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim P tMax
        ⟨c.queries (fun _ => 1) (fun _ => 0), 512, wE⟩ snap inBits := fun hPOK hWE => by
    change PrimQWithin w bPrim 512 _ _ _; rw [primQWithin_restrictAnsAt_iff_wCost2]
    exact ⟨wCost_ram_q_of_phaseOKG e bPrim A hPA hPOK (fun _ => 1) (fun _ => 1) (fun _ _ => le_rfl),
      wCost_ram_of_phaseOKG e bPrim A hPA hPOK (fun pq => primCallWords w bPrim pq - 512)
        (fun q' => primCallWords w bPrim (BR.toQ q'.1 q'.2) - 512) (fun _ _ => le_rfl) hWE⟩
  obtain ⟨hStepK, Inv0, hFuelTot, hMain⟩ := nativeRC_s1Phases_core (c_map := c_map) hPtFixed hWin
    hℓ hAnsSess hWRAM e bPrim hbPrimNE A hPA qBufW hrIn ansPredIn E EC R_fin T_ram Reach D
    Q_init.qPrim Q_step.qPrim Q_fin.qPrim le_rfl le_rfl le_rfl
    (fun {r} p tMax x => CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim p tMax Q_init
      (RAMSnapshot.empty r) (BitCodec.encode x))
    (fun {_} p tMax snap gq => CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim p tMax Q_step
      snap (BitCodec.encode gq))
    (fun {_} p tMax snap b => CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim p tMax Q_fin snap [b])
    (fun _ _ x _ hPOK => mkCQB hPOK (hwExI x))
    (fun _ _ x fuel _ s gq _ hk hgq hR hPOK => mkCQB hPOK (hwExS x fuel gq s hk hgq hR))
    (fun _ _ x fuel _ s b _ hkle hR hPOK => mkCQB hPOK (hwExF x fuel s b hkle hR))
  exact ⟨T_ram.tInit, T_ram.tStep, T_ram.tFin, Q_init, Q_step, Q_fin, Inv0, le_rfl,
    fun _ _ _ => by rw [hStepK]; exact le_rfl,
    le_rfl, hFuelTot, hqPrimSum, le_rfl, le_rfl, le_rfl, hwExTot, fun x hx => by
      obtain ⟨⟨hHI, hCI, hQI⟩, hStp, hFn⟩ := hMain x hx
      exact ⟨⟨ramPhaseHaltsStepAt_mono_post_sess _ (fun _ _ h => h.2) hHI, hCI, hQI⟩, hStp, hFn⟩⟩

private theorem s1_capFit (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) :
    Fits w (64 * ℓ + 2 ^ 26) :=
  fits_mono (by unfold Hmax spkSessHB spkSessDelta spkSessTS spkSessRespCap; omega)
    (lt_of_le_of_lt (hmax_spkSess_le_bankSz hWin hℓ hWRAM)
      (by unfold bankSz; exact Nat.pow_lt_pow_right (by decide) (by have := hWin.1; omega)))

omit [BitCodec Pt] in
private theorem s1_postLe_base :
    PostLe (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam) := fun o h => by
  have hp : (((sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam) o).get h).post.cost ≤ 1 := by
    rw [← postC_get h]; exact postC_sessTbl_le_one ℓ Pt _ C K Dh encPt encT decT lam o
  have hc := atomicSessionOps_cost_pos (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) o
  omega

private theorem s1_holes_reSamp [SampleableType Pt]
    {ι_out : Type} {T_out : OracleSpec ι_out}
    {J : Iface (atomicSig ℓ Pt) (unifSpec + T_out)}
    (hsmp : J.smp = ReductionDsl.atomicBaseSamplers ℓ Pt)
    (f : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn J)
    [BitCodec T_out.Domain] [BitCodec (Σ q', T_out.Range q')]
    (BR : Computational.Proofs.ReductionDsl.OpQuery.WireBij T_out (reSampI J f))
    (hWin : RAMWordWindow w)
    (hsmpR : (reSampI J f).smp = Computational.Proofs.WordRAM.Compile.UnifSampRand.unifSamplersR
      ReductionDsl.AtomicBaseUnif.cost
      (Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic.atomicBaseRand ℓ Pt w
        (pos_of_ramWordWindow hWin)))
    {rIn : Ty (atomicSig ℓ Pt)}
    (A : AnsPred (reSampI J f)) (qBufW : ℕ → List Bool → Prop) (E : ExtCode AOps)
    (qc0 : QueryCode J)
    (hEC : reSampEC f (asmExtCodeC (O := AOps)
        (preReSampAtomicSampCode hsmp w (pos_of_ramWordWindow hWin)) qc0 concreteCompMapCfmCode) =
      asmExtCodeC (O := AOps) (atomicSampCodeR (I := reSampI J f) w (pos_of_ramWordWindow hWin) hsmpR)
        (reSampQC f qc0) concreteCompMapCfmCode)
    (PE : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}, Expr AOps Γ' t' → Prop)
    (U : (reSampI J f).Tag → Prop)
    (R_fin : CostedReduction AOps (reSampI J f) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (Reach : rIn.denote → ℕ → R_fin.σ.denote → Prop)
    (hExprT : ∀ {Γ' t'} (e : Expr AOps Γ' t'), PE e →
      GenOKT w RAMMacros.none (aEnc ℓ Pt) 35 (compileExpr w E e) (exprLen E e) (exprReq E e)
        (exprExtra E e) e)
    (hExpr : ∀ {Γ' t'} (e : Expr AOps Γ' t'), PE e →
      Computational.Proofs.WordRAM.Compile.ExprCompile.GenOK w RAMMacros.none (aEnc ℓ Pt) 35
        (compileExpr w E e) (exprLen E e) (exprReq E e) (exprExtra E e) e)
    (hQCHT : letI := BR.domCodec; letI := BR.pairCodec;
      ∀ P_wire, (∀ g z y, P_wire ⟨g, z⟩ y → A g z y) →
        QueryCodeOKOnHT (O := AOps) (I := reSampI J f) P_wire w RAMMacros.none (aEnc ℓ Pt) A 35
          (fun _ => True) (reSampQC f qc0))
    (hCan : letI := BR.domCodec; letI := BR.pairCodec;
      ∀ P_wire, QueryCodeCanonOn (O := AOps) (I := reSampI J f) P_wire (fun _ _ => True) qBufW w
        (aEnc ℓ Pt) A 35 (fun _ => True) (reSampQC f qc0))
    (hPEI : CompPE PE R_fin.init) (hPES : CompPE PE R_fin.handle) (hPEF : CompPE PE R_fin.finish)
    (hUI : QueriesIn U R_fin.init) (hUS : QueriesIn U R_fin.handle) (hUF : QueriesIn U R_fin.finish) :
    let hw0 := pos_of_ramWordWindow hWin; let _ := BR.domCodec; let _ := BR.pairCodec
    let EC := reSampEC f (asmExtCodeC (O := AOps) (preReSampAtomicSampCode hsmp w hw0) qc0
      concreteCompMapCfmCode)
    S1HolesX (w := w) (n_red := n_red) (q := q) A E EC R_fin Reach →
    NativeS1HolesOK (w := w) (n_red := n_red) (q := q) A qBufW E EC R_fin Reach := by
  intro hw0 _ _ EC hHolesX P_wire hPA x
  dsimp only [EC] at hHolesX ⊢; rw [hEC] at hHolesX ⊢
  let sc := atomicSampCodeR (I := reSampI J f) w hw0 hsmpR
  let qc_rs := reSampQC f qc0
  have hSampOK : SampCodeOK (O := AOps) (I := reSampI J f) w RAMMacros.none (aEnc ℓ Pt) A 35 sc := by
    rw [← sEnc_eq_aEnc ℓ Pt]
    exact atomicSampCodeR_ok35' (I := reSampI J f) (qc := BR.domCodec) (ac := BR.pairCodec) A hWin.1 hsmpR
  have mk := fun {Γ' t'} (cm : Comp AOps (reSampI J f) Γ' t') (hP : CompPE PE cm) (hU : QueriesIn U cm)
      {X : Env Γ' → ℕ} (hX : CompXB A E (asmExtCodeC sc qc_rs concreteCompMapCfmCode) cm X) =>
    (⟨asmCompileComp_of_exprPE_HT P_wire E sc qc_rs concreteCompMapCfmCode U hExprT
        (sessAtomicSampCodeR_ok35HT (hw0 := hw0) hWin.1 RAMMacros.none P_wire A hsmpR)
        (fun g _ => hQCHT P_wire hPA g trivial) (concreteCompMapCfmCode_okHT P_wire le_rfl)
        (by decide) hX hP hU,
      asmCompileComp_of_exprPE_canon E sc qc_rs U hExpr hSampOK
        (fun g _ => hCan P_wire g trivial) le_rfl hX hP hU⟩ :
      S1CompOK (w := w) P_wire A qBufW E (asmExtCodeC sc qc_rs concreteCompMapCfmCode) cm X)
  obtain ⟨⟨XI, hXI, hXI_le⟩, ⟨XS, hXS, hXS_le⟩, ⟨XF, hXF, hXF_le⟩⟩ := hHolesX x
  exact ⟨⟨XI, hXI, hXI_le, mk _ hPEI hUI hXI⟩, ⟨XS, hXS, hXS_le, mk _ hPES hUS hXS⟩,
    ⟨XF, hXF, hXF_le, mk _ hPEF hUF hXF⟩⟩

omit [BitCodec Pt] in
private theorem s1_dropReSamp_cost [SampleableType Pt] {ι' : Type} {T' : OracleSpec ι'}
    {J : Iface (atomicSig ℓ Pt) T'}
    (f : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn (withBaseSmp J))
    {Γ' t'} (c : Comp AOps (withAtomicSmp J) Γ' t') (hno : noSamp isSamplePt c = true) :
    (reSampC f (dropSamplePtC c hno)).cost ≤ c.cost := by
  rw [cost_reSampC]; exact (dropSamplePtC_cost c hno).le

private theorem s1_base_gameEq [SampleableType Pt] (hw0 : 0 < w)
    {Γ' t'} (cm : Comp AOps (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) Γ' t') :
    (reSampC (BaseF hw0) (dropSamplePtC
      (liftC (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) cm)
      (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) cm))).queries (I := reSampI BaseI (BaseF hw0))
      (wBaseGameTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam)) (fun _ => 0) = cm.queries (fun _ => 1) (fun _ => 0) := by
  refine (queries_reSampC _ _ (fun _ => 0) _).trans
    ((dropSamplePtC_queries (J := sessPtIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)) _ _ _).trans ?_)
  have hwG : wBaseGameTag (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) =
      wBaseQ _ (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) (fun _ => 1) := by
    funext g; rcases g with _ | (_ | _) <;> rfl
  rw [hwG]; exact liftC_queries_wBaseQ_eq _ _ _ _ (fun _ => 1) cm

private theorem s1_spqr_exprOK (hWin : RAMWordWindow w) {Γ' t'} (e : Expr AOps Γ' t')
    (he : ExprOps (sessLiftOpPred (fun o => pureOkOpB o = true)) e) :
    let E := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
    Computational.Proofs.WordRAM.Compile.ExprCompile.GenOK w RAMMacros.none (aEnc ℓ Pt) 35
      (compileExpr w E e) (exprLen E e) (exprReq E e) (exprExtra E e) e :=
  compileExpr_sessSpqrExtCode_ok (M := RAMMacros.none) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hWin.1 (by decide)
    (by have := hWin.2; omega) (atomicSpqrStateSplitTbl ℓ Pt w)
    (atomicSpqrStateSplitTbl_OK ℓ Pt w 35 hWin.1)
    (atomicSpqrStateSplitTbl_covers_spqrStateSplit ℓ Pt w) e he

omit [BitCodec Pt] in
private theorem s1_unquery_prim_le {ι_j : Type} {T_j : OracleSpec ι_j}
    {J : Iface (atomicSig ℓ Pt) (unifSpec + T_j)} (f : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn J)
    (ptEqTag? : (g : (reSampI J f).Tag) → Option (PtEqTagWit ((reSampI J f).dom g) ((reSampI J f).cod g)))
    (w1 w2 : (reSampI J f).Tag → ℕ)
    (hle : ∀ g, (ptEqTag? g).isNone = true → w1 g ≤ w2 g)
    (h0 : ∀ g hp, ptEqTag? g = some hp → w2 g = 0)
    {Γ' t'} (c : Comp AOps J Γ' t') :
    (unqueryPtEqC (J := reSampI J f) ptEqTag? (reSampC f c)).queries (I := reSampI J f) w1 (fun _ => 0) ≤
      c.queries (I := J) w2 (fun _ => 0) := by
  have h1 := queries_le_of_queriesIn (U := fun g => (ptEqTag? g).isNone = true) hle
    (unqueryPtEqC (J := reSampI J f) ptEqTag? (reSampC f c)) (queriesIn_unqueryPtEqC ptEqTag? _)
  rw [unqueryPtEqC_queries_eq_of_zero ptEqTag? w2 h0] at h1
  exact h1.trans_eq (queries_reSampC f w2 (fun _ => 0) c)

/-! ## §4. Public Four-Regime Phase Closers & Outer-Coin Extra-Word Discharger -/

section PublicS1Core

variable {qOut : ℕ} {ansSess : (SessG ℓ).Domain → ℕ}
  [SampleableType Pt]
  {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]

local notation "BaseWt" hWin:arg bPrim:arg => fun q' =>
  wtStageExtra (G := PtPrfG Pt) w bPrim 512
    (Computational.Proofs.ReductionDsl.OpQuery.WireBij.toQ
      (BaseBR (pos_of_ramWordWindow hWin)) (Sigma.fst q') (Sigma.snd q'))
local notation "CoinWt" hWin:arg bPrim:arg => fun q' =>
  primCallWords w bPrim
    (Computational.Proofs.ReductionDsl.OpQuery.WireBij.toQ
      (CoinBR (pos_of_ramWordWindow hWin)) (Sigma.fst q') (Sigma.snd q')) - 512

private theorem s1_base_qcode_can (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hw0 : 0 < w) (hCapFit : Fits w (64 * ℓ + 2 ^ 26)) :
    let BR := BaseBR hw0; let _ := BR.domCodec; let _ := BR.pairCodec
    let qc := reSampQC (BaseF hw0) (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
    (∀ P_wire, (∀ g z y, P_wire ⟨g, z⟩ y → BaseA g z y) →
      QueryCodeOKOnHT (O := AOps) (I := reSampI BaseI (BaseF hw0)) P_wire w RAMMacros.none
        (aEnc ℓ Pt) BaseA 35 (fun _ => True) qc) ∧
    (∀ P_wire, QueryCodeCanonOn (O := AOps) (I := reSampI BaseI (BaseF hw0)) P_wire (fun _ _ => True)
      (stageQBufOKWhere (sessPrimSpec ℓ Pt) (PtPrfG Pt) sessQueryMaxPtPrf (fun _ => True))
      w (aEnc ℓ Pt) BaseA 35 (fun _ => True) qc) := by
  obtain ⟨hPtLe, hPtEq⟩ := ptBitsOf_spec hPtFixed
  exact ⟨fun P_wire hPA => sessBasePtPrfQueryCodeTight_okOnHT ℓ Pt hLaw hPtEq C K Dh encPt encT decT lam
      hw0 hCapFit RAMMacros.none P_wire hPA,
    fun P_wire => sessBasePtPrfQueryCodeTight_canonOn ℓ Pt hLaw hPtEq C K Dh encPt encT decT lam
      (Bmul := 35) hw0 hCapFit P_wire (fun _ _ => True) _
      (fun g z _ => stageQBufOKWhere_true_iff.2 (stageQBufOK_of_sessBasePtPrf hw0 hPtEq hPtLe g z))⟩

private theorem s1_coin_qcode_can (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hw0 : 0 < w) (hCapFit : Fits w (64 * ℓ + 2 ^ 26)) :
    let BR := CoinBR hw0; let _ := BR.domCodec; let _ := BR.pairCodec
    let qc := reSampQC (CoinF hw0) (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
    (∀ P_wire, (∀ g z y, P_wire ⟨g, z⟩ y → CoinA g z y) →
      QueryCodeOKOnHT (O := AOps) (I := reSampI CoinI (CoinF hw0)) P_wire w RAMMacros.none
        (aEnc ℓ Pt) CoinA 35 (fun _ => True) qc) ∧
    (∀ P_wire, QueryCodeCanonOn (O := AOps) (I := reSampI CoinI (CoinF hw0)) P_wire (fun _ _ => True)
      (fun rawLen qbs => ∃ pq : (sessPrimSpec ℓ Pt).Domain, qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
      w (aEnc ℓ Pt) CoinA 35 (fun _ => True) qc) := by
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtFixed
  exact ⟨fun P_wire hPA => sessCoinBaseQueryCodeTight_okOnHT ℓ Pt hLaw hPtEq C K Dh encPt encT decT lam
      hw0 hCapFit RAMMacros.none P_wire hPA,
    fun P_wire => sessCoinBaseQueryCodeTight_canonOn ℓ Pt hLaw hPtEq C K Dh encPt encT decT lam
      (Bmul := 35) hw0 hCapFit P_wire (fun _ _ => True) _
      (fun g z _ => by obtain ⟨pq, h1, h2⟩ := coinQBufOK_of_sessCoinBase hw0 g z; exact ⟨pq, h1, h2.symm⟩)⟩

public section

variable [Inhabited Pt] (hLaw : LawfulBitCodec Pt)
  (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
  (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
  (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
  (hAnsSess : ∀ gq, sessGameAnsBudget ℓ qep gq ≤ ansSess gq)
  (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
  (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
  (hrIn : SpkFlatInputTy2048 ℓ w n_red Pt rIn)

include hPtFixed hℓ hAnsSess hWRAM hrIn in
theorem sessBaseTight_s1Phases_budget
    (R : CostedReduction AOps (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ)
      (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hOps : RedOps (fun o => sessOkOpB o = true) R) (hSize : R.size ≤ 2 ^ 25)
    (hcInit : R.init.cost ≤ 2 ^ 29 * (q + 1)) (hcStep : R.handle.cost ≤ 2 ^ 29 * (q + 1))
    (hcFin : R.finish.cost ≤ 2 ^ 22 * (q + 1))
    (hRun : SessBaseTightRuntimeBounds n_red q hLaw hWin R)
    (hqPrimTot : (BaseLift R).totalQueries
      (wOpSamp (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt))) (fun _ => 0) q ≤ c_map)
    (hqGameI : R.init.queries (fun _ => 1) (fun _ => 0) ≤ 4)
    (hqGameS : R.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2)
    (hQFin0 : (BaseLift R).finish.queries (fun _ => 1) (fun _ => 0) = 0)
    (hqGameTot : R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ qOut)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbPrimNE : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim)
    (hbPrimCap : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1) {wExI wExS : ℕ}
    (hwExTot : wExI + q * wExS ≤ 64 * c_map + 4 * (q + 1) * (n_red + 1))
    (hwEx : S1ExtraWordsOK (reSampR (BaseF (pos_of_ramWordWindow hWin)) (BaseLift R)) BaseA
      (BaseWt hWin bPrim) hRun.Reach n_red q wExI wExS) :
    let hw0 := pos_of_ramWordWindow hWin
    let T_ram := compileSessBaseAdv (rIn := rIn) (aIn := .unit) (extractPtPrfBaseWireBij ℓ Pt) w
      (mkSpkSessBaseParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n_red q R) R
    S1Adv1Goal ℓ w n_red q qOut c_map ansSess Pt primImpl rIn bPrim T_ram := by
  intro hw0 T_ram
  have hw64 := hWin.1; have hw192 := hWin.2; obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtFixed
  have hCapFit := s1_capFit hWin hℓ hWRAM
  let f := BaseF hw0; let BR := BaseBR hw0; let _ := BR.domCodec; let _ := BR.pairCodec
  let J_rs := reSampI BaseI f; let A : AnsPred J_rs := BaseA
  let E := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
  let qc0 := sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0
  let EC₀ := asmExtCodeC (O := AOps) (preReSampAtomicSampCode rfl w hw0) qc0 concreteCompMapCfmCode
  let R_base := BaseLift R; let R_rs := reSampR f R_base
  have hSizeHB : 516 + 1024 * R.size ≤ spkSessHB n_red := by unfold spkSessHB; linarith
  have hPrimEq : ∀ {Γ' t'} (cm : Comp AOps BaseI Γ' t'),
      (reSampC f cm).queries (I := J_rs) wBasePrimTag (fun _ => 0) =
        cm.queries (I := BaseI) (wOpSamp _ (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
          (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt))) (fun _ => 0) := fun cm =>
    (queries_reSampC f (wBasePrimTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam)) (fun _ => 0) cm).trans
      (by congr 1; funext g; rcases g with _ | (_ | _) <;> rfl)
  have hLay : ∀ {Γ' t'} (cm : Comp AOps (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) Γ' t'),
      cm.size ≤ R.size →
      LayoutOK spkSessFB (spkSessHB n_red) spkSessDst (compReq E (reSampEC f EC₀)
        (reSampC f (dropSamplePtC (liftC _ _ _ _ cm) (noSamplePt_sessPt_liftC _ _ _ _ _ _ _ _ _ cm)))) := fun cm hcm => by
    dsimp only [E, EC₀]; rw [compReq_reSampC]
    exact spkSess_lay_ok_s1 (sessBasePtPrf_tight_compReq_le hw64 _) hcm hSizeHB
  refine nativeRC_sessAdv1_s1Phases_budget hPtFixed hWin hℓ hAnsSess hWRAM primImpl hrIn E R_rs
    T_ram hRun.Reach bPrim hbPrimNE hbPrimCap hwExTot
    ⟨⟨by change compileRedB 35 w E EC₀ R_base _ = _
         rw [compileRedB_reSampR f, nativeRC_reSampR_eq f E EC₀ R_base]; rfl,
        sessBasePtPrf_tight_redGenOK1 hLaw hPtEq hw64 hw192 hCapFit R hOps, ?_,
        hLay R.init (by dsimp only [CostedReduction.size]; omega),
        hLay R.handle (by dsimp only [CostedReduction.size]; omega),
        hLay R.finish (by dsimp only [CostedReduction.size]; omega),
        ((s1_dropReSamp_cost f _ _).trans (liftC_cost_le atomicSessionOps_cost_pos s1_postLe_base R.init)).trans (by omega),
        ((s1_dropReSamp_cost f _ _).trans (liftC_cost_le atomicSessionOps_cost_pos s1_postLe_base R.handle)).trans (by omega),
        ((s1_dropReSamp_cost f _ _).trans (liftC_cost_le atomicSessionOps_cost_pos s1_postLe_base R.finish)).trans (by omega),
        hRun.smR, fun _ _ _ _ _ _ _ _ _ _ => trivial,
        hRun.fitsInit, hRun.fitsStep, hRun.fitsFin, hRun.reachInit, hRun.reachStep⟩,
      (Nat.add_le_add (hPrimEq R_base.init).le (Nat.mul_le_mul_left q (hPrimEq R_base.handle).le)).trans
        ((Nat.le_add_right _ _).trans hqPrimTot),
      (Nat.add_le_add (s1_base_gameEq hw0 R.init).le (Nat.mul_le_mul_left q (s1_base_gameEq hw0 R.handle).le)).trans
        ((Nat.le_add_right _ _).trans hqGameTot),
      (s1_base_gameEq hw0 R.init).le.trans hqGameI, (s1_base_gameEq hw0 R.handle).le.trans hqGameS,
      (queries_reSampC f (fun _ => 1) (fun _ => 0) R_base.finish).trans hQFin0, hwEx.1, hwEx.2⟩
  have hROps := reSamp_liftSessBaseRedPt_redOps_spqrSplit f hOps
  obtain ⟨hQCHT, hCan⟩ := s1_base_qcode_can hLaw hPtFixed hw0 hCapFit
  exact s1_holes_reSamp rfl f BR hWin rfl A _ E qc0 (reSampEC_sessBase_eq w hw0 qc0) _ (fun _ => True)
    R_rs hRun.Reach (fun e' he' => sessSpqrExtCode_genOKT_35 hWin RAMMacros.none e' he')
    (s1_spqr_exprOK hWin) hQCHT hCan
    (compPE_of_compOps _ hROps.1) (compPE_of_compOps _ hROps.2.1) (compPE_of_compOps _ hROps.2.2)
    (queriesIn_true_s1 _) (queriesIn_true_s1 _) (queriesIn_true_s1 _)
    (fun x => (hRun.hio x).holesX (spkSessHB n_red) (spkSessDelta ℓ q n_red))

include hPtFixed hℓ hAnsSess hWRAM hrIn in
theorem hop2PtPrf_s1Phases_budget
    (R : CostedReduction AOps (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ)
      (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hOps : RedOps (fun o => sessOkOpB o = true) R) (hSize : R.size ≤ 2 ^ 25)
    (hcInit : R.init.cost ≤ 2 ^ 29 * (q + 1)) (hcStep : R.handle.cost ≤ 2 ^ 29 * (q + 1))
    (hcFin : R.finish.cost ≤ 2 ^ 22 * (q + 1))
    (hRun : Hop2BaseRuntimeBounds n_red q hLaw hPt768 hWin R)
    (hqPrimTot : (BaseLift R).totalQueries
      (wOpSampNonPtEq (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt))) (fun _ => 0) q ≤ c_map)
    (hqGameI : R.init.queries (fun _ => 1) (fun _ => 0) ≤ 4)
    (hqGameS : R.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2)
    (hQFin0 : (unqueryPtEqR (J := reSampI _ (BaseF (pos_of_ramWordWindow hWin))) ptEqTagBase?
      (reSampR (BaseF (pos_of_ramWordWindow hWin)) (BaseLift R))).finish.queries (fun _ => 1) (fun _ => 0) = 0)
    (hqGameTot : R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ qOut)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbPrimNE : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim)
    (hbPrimCap : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1) {wExI wExS : ℕ}
    (hwExTot : wExI + q * wExS ≤ 64 * c_map + 4 * (q + 1) * (n_red + 1))
    (hwEx : S1ExtraWordsOK
      (unqueryPtEqR (J := reSampI _ (BaseF (pos_of_ramWordWindow hWin))) ptEqTagBase?
        (reSampR (BaseF (pos_of_ramWordWindow hWin)) (BaseLift R)))
      BaseA (BaseWt hWin bPrim) hRun.Reach n_red q wExI wExS) :
    let hw0 := pos_of_ramWordWindow hWin
    let T_ram := compileSessBaseAdv (rIn := rIn) (aIn := .unit) (extractPtPrfBaseWireBij ℓ Pt) w
      (mkHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n_red q R) R
    S1Adv1Goal ℓ w n_red q qOut c_map ansSess Pt primImpl rIn bPrim T_ram := by
  intro hw0 T_ram
  have hw64 := hWin.1; have hw192 := hWin.2; obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtFixed
  have hCapFit := s1_capFit hWin hℓ hWRAM
  let f := BaseF hw0; let BR := BaseBR hw0; let _ := BR.domCodec; let _ := BR.pairCodec
  let J_rs := reSampI BaseI f; let A : AnsPred J_rs := BaseA
  let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
  let R_base := BaseLift R; let R_rs := reSampR f R_base
  let R_uq := unqueryPtEqR (J := J_rs) ptEqTagBase? R_rs
  have hSizeHB : 516 + 1024 * R.size ≤ spkSessHB n_red := by unfold spkSessHB; linarith
  have hCost60 : ∀ {Γ' t'} (cm : Comp AOps (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) Γ' t'),
      (unqueryPtEqC (J := J_rs) ptEqTagBase? (reSampC f (dropSamplePtC (liftC _ _ _ _ cm)
        (noSamplePt_sessPt_liftC _ _ _ _ _ _ _ _ _ cm)))).cost ≤ 60 * cm.cost := fun cm =>
    ((cost_unqueryPtEqC_bounds (J := J_rs) ptEqTagBase? ptEqTagBase?_qCost _).2.trans
      (Nat.mul_le_mul_left 3 ((s1_dropReSamp_cost f _ (noSamplePt_sessPt_liftC _ _ _ _ _ _ _ _ _ cm)).trans
        (liftC_cost_le atomicSessionOps_cost_pos s1_postLe_base cm)))).trans_eq (Nat.mul_assoc 3 20 cm.cost).symm
  let wNP := wOpSampNonPtEq (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
    (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
    (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
    (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt))
  have hPrimUqLe := fun {Γ' t'} (cm : Comp AOps BaseI Γ' t') =>
    s1_unquery_prim_le f ptEqTagBase? wBasePrimTag wNP
      (fun g hg => by
        rcases g with ⟨(((p | _) | o) | _) | _, _⟩ | (_ | _) <;>
          first | exact le_rfl | (cases o <;> first | exact le_rfl | exact Bool.noConfusion hg))
      (by rintro (⟨(((p | _) | o) | _) | _, _⟩ | _) _ hg <;> first | cases hg | (cases o <;> cases hg; rfl)) cm
  have hGameUqEq : ∀ {Γ' t'} (cm : Comp AOps (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) Γ' t'),
      (unqueryPtEqC (J := J_rs) ptEqTagBase? (reSampC f (dropSamplePtC (liftC _ _ _ _ cm)
        (noSamplePt_sessPt_liftC _ _ _ _ _ _ _ _ _ cm)))).queries (I := J_rs) wBaseGameTag (fun _ => 0) =
      cm.queries (fun _ => 1) (fun _ => 0) := fun cm =>
    (unqueryPtEqC_queries_eq_of_zero (J := J_rs) ptEqTagBase? wBaseGameTag (by
      rintro (⟨(((p | _) | o) | _) | _, _⟩ | _) _ hg <;> first | cases hg | (cases o <;> cases hg; rfl)) _).trans
      (s1_base_gameEq hw0 cm)
  refine nativeRC_sessAdv1_s1Phases_budget hPtFixed hWin hℓ hAnsSess hWRAM primImpl hrIn E R_uq
    T_ram hRun.Reach bPrim hbPrimNE hbPrimCap hwExTot
    ⟨⟨compileSessBaseAdv_hop2_eq (n := n_red) (q := q) hw0 R,
        hop2PtPrf_tight_redGenOK1 hLaw hPtEq hw64 hw192 hCapFit R hOps, ?_,
        spkSess_lay_ok_s1 (hop2PtPrf_compReq_le hw64 R.init) (by dsimp only [CostedReduction.size]; omega) hSizeHB,
        spkSess_lay_ok_s1 (hop2PtPrf_compReq_le hw64 R.handle) (by dsimp only [CostedReduction.size]; omega) hSizeHB,
        spkSess_lay_ok_s1 (hop2PtPrf_compReq_le hw64 R.finish) (by dsimp only [CostedReduction.size]; omega) hSizeHB,
        (hCost60 R.init).trans (Nat.mul_le_mul_left 60 hcInit),
        (hCost60 R.handle).trans (Nat.mul_le_mul_left 60 hcStep),
        (hCost60 R.finish).trans (Nat.mul_le_mul_left 60 hcFin),
        hRun.smR, fun _ _ _ _ _ _ _ _ _ _ => trivial,
        hRun.fitsInit, hRun.fitsStep, hRun.fitsFin, hRun.reachInit, hRun.reachStep⟩,
      (Nat.add_le_add (hPrimUqLe R_base.init) (Nat.mul_le_mul_left q (hPrimUqLe R_base.handle))).trans
        ((Nat.le_add_right _ _).trans hqPrimTot),
      (Nat.add_le_add (hGameUqEq R.init).le (Nat.mul_le_mul_left q (hGameUqEq R.handle).le)).trans
        ((Nat.le_add_right _ _).trans hqGameTot),
      (hGameUqEq R.init).le.trans hqGameI, (hGameUqEq R.handle).le.trans hqGameS, hQFin0, hwEx.1, hwEx.2⟩
  have hROps := reSamp_liftSessBaseRedPt_redOps_spqrSplit f hOps
  let qc0 := sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0
  obtain ⟨hQCHT, hCan⟩ := s1_base_qcode_can hLaw hPtFixed hw0 hCapFit
  exact s1_holes_reSamp rfl f BR hWin rfl A _ E qc0 (reSampEC_sessBase_eq w hw0 qc0) _
    (fun g => (ptEqTagBase? g).isNone = true) R_uq hRun.Reach
    (fun e' he' => compileExpr_hop2ExtCode_okT hLaw hWin e' he')
    (fun e' he' => compileExpr_hop2ExtCode_ok hLaw hw64 (by omega) e' he') hQCHT hCan
    (compPE_unqueryPtEqC _ hROps.1) (compPE_unqueryPtEqC _ hROps.2.1)
    (compPE_unqueryPtEqC _ hROps.2.2) (queriesIn_unqueryPtEqC _ _)
    (queriesIn_unqueryPtEqC _ _) (queriesIn_unqueryPtEqC _ _)
    (fun x => (hRun.hio x).holesX (spkSessHB n_red) (spkSessDelta ℓ q n_red))

include hPtFixed hℓ hAnsSess hWRAM hrIn in
theorem sessCoinTight_s1Phases_budget
    (R : CostedReduction AOps (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool)
    (hOps : RedOps (fun o => sessOkOpB o = true) R) (hSize : R.size ≤ 2 ^ 25)
    (hcInit : R.init.cost ≤ 2 ^ 29 * (q + 1)) (hcStep : R.handle.cost ≤ 2 ^ 29 * (q + 1))
    (hcFin : R.finish.cost ≤ 2 ^ 22 * (q + 1))
    (ansPredIn : (gq : (SessG ℓ).Domain) → (SessG ℓ).Range gq → Prop)
    (hRun : SessCoinTightRuntimeBounds n_red q hLaw hWin R)
    (hAnsPred : ∀ x fuel gq s, fuel < q → (BitCodec.encode gq).length ≤ n_red →
      hRun.Reach x (fuel + 1) s → ValFitsW w (aEnc ℓ Pt) R.σ s →
      ∀ v ∈ gsupp (reSampI _ (CoinF (pos_of_ramWordWindow hWin))) CoinA
        (wireEval (reSampR (CoinF (pos_of_ramWordWindow hWin)) (CoinLift R)).handle
          (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))),
      ansPredIn gq ((e2eSessionCodec ℓ Pt).rdec gq v.1))
    (hqPrimTot : (CoinLift R).totalQueries
      (wOpSamp (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt)) (fun _ => 0) q ≤ c_map)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbPrimNE : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim)
    (hbPrimCap : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1) {wExI wExS wExF : ℕ}
    (hwExTot : wExI + q * wExS + wExF ≤ 64 * c_map + 4 * (q + 1) * (n_red + 1))
    (hwEx : S1ExtraWordsOK (reSampR (CoinF (pos_of_ramWordWindow hWin)) (CoinLift R)) CoinA
      (CoinWt hWin bPrim) hRun.Reach n_red q wExI wExS)
    (hwExF : ∀ x k s b, k ≤ q → hRun.Reach x k s →
      WCost (fun q' y => CoinA q'.1 q'.2 y) (CoinWt hWin bPrim)
        (wireEval (reSampR (CoinF (pos_of_ramWordWindow hWin)) (CoinLift R)).finish
          (.cons s (.cons b .nil))) wExF) :
    let hw0 := pos_of_ramWordWindow hWin
    let T_ram := compileSessCoinBase (rIn := rIn) (aIn := .unit) w
      (mkSpkSessCoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n_red q R) R
    S1Coin1Goal ℓ w n_red q c_map ansSess Pt rIn ansPredIn bPrim T_ram := by
  intro hw0 T_ram
  have hw64 := hWin.1; have hw192 := hWin.2; obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtFixed
  have hCapFit := s1_capFit hWin hℓ hWRAM
  let f := CoinF hw0; let BR := CoinBR hw0; let _ := BR.domCodec; let _ := BR.pairCodec
  let J_rs := reSampI CoinI f; let A : AnsPred J_rs := CoinA
  let E := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
  let qc0 := sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0
  let EC₀ := asmExtCodeC (O := AOps) (preReSampAtomicSampCode rfl w hw0) qc0 concreteCompMapCfmCode
  let R_base := CoinLift R; let R_rs := reSampR f R_base
  have hSizeHB : 516 + 1024 * R.size ≤ spkSessHB n_red := by unfold spkSessHB; linarith
  have hPrimEq : ∀ {Γ' t'} (cm : Comp AOps CoinI Γ' t'),
      (reSampC f cm).queries (fun _ => 1) (fun _ => 0) =
        cm.queries (I := CoinI) (wOpSamp (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
          (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt)) (fun _ => 0) := fun cm =>
    (queries_reSampC f (fun _ => 1) (fun _ => 0) cm).trans
      (by congr 1; funext g; rcases g with _ | (_ | g₀) <;> first | rfl | contradiction)
  have hLay : ∀ {Γ' t'} (cm : Comp AOps (coinOnlyIface ℓ Pt) Γ' t'), cm.size ≤ R.size →
      LayoutOK spkSessFB (spkSessHB n_red) spkSessDst (compReq E (reSampEC f EC₀)
        (reSampC f (dropSamplePtC (liftC _ _ _ _ cm) (noSamplePt_sessCoinPt_liftC _ _ _ _ _ _ _ cm)))) := fun cm hcm => by
    dsimp only [E, EC₀]; rw [compReq_reSampC]
    exact spkSess_lay_ok_s1 (sessCoinBase_tight_compReq_le hw64 _) hcm hSizeHB
  refine nativeRC_sessCoin1_s1Phases_budget hPtFixed hWin hℓ hAnsSess hWRAM hrIn ansPredIn E R_rs
    T_ram hRun.Reach bPrim hbPrimNE hbPrimCap hwExTot
    ⟨⟨by change compileRedB 35 w E EC₀ R_base _ = _
         rw [compileRedB_reSampR f, nativeRC_reSampR_eq f E EC₀ R_base]; rfl,
        sessCoinBase_tight_redGenOK1 hLaw hPtEq hw64 hw192 hCapFit R hOps, ?_,
        hLay R.init (by dsimp only [CostedReduction.size]; omega),
        hLay R.handle (by dsimp only [CostedReduction.size]; omega),
        hLay R.finish (by dsimp only [CostedReduction.size]; omega),
        ((s1_dropReSamp_cost f _ _).trans (liftC_cost_le atomicSessionOps_cost_pos (postLe_sessTblC ℓ Pt C K Dh encPt encT decT lam) R.init)).trans (by omega),
        ((s1_dropReSamp_cost f _ _).trans (liftC_cost_le atomicSessionOps_cost_pos (postLe_sessTblC ℓ Pt C K Dh encPt encT decT lam) R.handle)).trans (by omega),
        ((s1_dropReSamp_cost f _ _).trans (liftC_cost_le atomicSessionOps_cost_pos (postLe_sessTblC ℓ Pt C K Dh encPt encT decT lam) R.finish)).trans (by omega),
        hRun.smR, hAnsPred,
        hRun.fitsInit, hRun.fitsStep, hRun.fitsFin, hRun.reachInit, hRun.reachStep⟩,
      (Nat.add_le_add (Nat.add_le_add (hPrimEq R_base.init).le (Nat.mul_le_mul_left q (hPrimEq R_base.handle).le))
        (hPrimEq R_base.finish).le).trans hqPrimTot, hwEx.1, hwEx.2, hwExF⟩
  have hROps := reSamp_liftSessCoinBaseRed_redOps_spqrSplit f hOps
  obtain ⟨hQCHT, hCan⟩ := s1_coin_qcode_can hLaw hPtFixed hw0 hCapFit
  exact s1_holes_reSamp rfl f BR hWin rfl A _ E qc0 (reSampEC_sessCoinBase_eq w hw0 qc0) _ (fun _ => True)
    R_rs hRun.Reach (fun e' he' => sessSpqrExtCode_genOKT_35 hWin RAMMacros.none e' he')
    (s1_spqr_exprOK hWin) hQCHT hCan
    (compPE_of_compOps _ hROps.1) (compPE_of_compOps _ hROps.2.1) (compPE_of_compOps _ hROps.2.2)
    (queriesIn_true_s1 _) (queriesIn_true_s1 _) (queriesIn_true_s1 _)
    (fun x => (hRun.hio x).holesX (spkSessHB n_red) (spkSessDelta ℓ q n_red))

include hPtFixed hℓ hAnsSess hWRAM hrIn in
theorem hop2Coin_s1Phases_budget
    (R : CostedReduction AOps (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool)
    (hOps : RedOps (fun o => sessOkOpB o = true) R) (hSize : R.size ≤ 2 ^ 25)
    (hcInit : R.init.cost ≤ 2 ^ 29 * (q + 1)) (hcStep : R.handle.cost ≤ 2 ^ 29 * (q + 1))
    (hcFin : R.finish.cost ≤ 2 ^ 22 * (q + 1))
    (hRun : Hop2CoinRuntimeBounds n_red q hLaw hPt768 hWin R)
    (hqPrimTot : (CoinLift R).totalQueries
      (wOpSampNonPtEq (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt)) (fun _ => 0) q ≤ c_map)
    (hQFin0 : (unqueryPtEqR (J := reSampI _ (CoinF (pos_of_ramWordWindow hWin))) ptEqTagCoin?
      (reSampR (CoinF (pos_of_ramWordWindow hWin)) (CoinLift R))).finish.queries (fun _ => 1) (fun _ => 0) = 0)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbPrimNE : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim)
    (hbPrimCap : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1) {wExI wExS : ℕ}
    (hwExTot : wExI + q * wExS ≤ 64 * c_map + 4 * (q + 1) * (n_red + 1))
    (hwEx : S1ExtraWordsOK
      (unqueryPtEqR (J := reSampI _ (CoinF (pos_of_ramWordWindow hWin))) ptEqTagCoin?
        (reSampR (CoinF (pos_of_ramWordWindow hWin)) (CoinLift R)))
      CoinA (CoinWt hWin bPrim) hRun.Reach n_red q wExI wExS) :
    let hw0 := pos_of_ramWordWindow hWin
    let T_ram := compileSessCoinBase (rIn := rIn) (aIn := .unit) w
      (mkHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n_red q R) R
    S1Coin1Goal ℓ w n_red q c_map ansSess Pt rIn (fun _ _ => True) bPrim T_ram := by
  intro hw0 T_ram
  have hw64 := hWin.1; have hw192 := hWin.2; obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtFixed
  have hCapFit := s1_capFit hWin hℓ hWRAM
  let f := CoinF hw0; let BR := CoinBR hw0; let _ := BR.domCodec; let _ := BR.pairCodec
  let J_rs := reSampI CoinI f; let A : AnsPred J_rs := CoinA
  let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
  let R_base := CoinLift R; let R_rs := reSampR f R_base
  let R_uq := unqueryPtEqR (J := J_rs) ptEqTagCoin? R_rs
  have hSizeHB : 516 + 1024 * R.size ≤ spkSessHB n_red := by unfold spkSessHB; linarith
  have hCost60 : ∀ {Γ' t'} (cm : Comp AOps (coinOnlyIface ℓ Pt) Γ' t'),
      (unqueryPtEqC (J := J_rs) ptEqTagCoin? (reSampC f (dropSamplePtC (liftC _ _ _ _ cm)
        (noSamplePt_sessCoinPt_liftC _ _ _ _ _ _ _ cm)))).cost ≤ 60 * cm.cost := fun cm =>
    ((cost_unqueryPtEqC_bounds (J := J_rs) ptEqTagCoin? ptEqTagCoin?_qCost _).2.trans
      (Nat.mul_le_mul_left 3 ((s1_dropReSamp_cost f _ (noSamplePt_sessCoinPt_liftC _ _ _ _ _ _ _ cm)).trans
        (liftC_cost_le atomicSessionOps_cost_pos (postLe_sessTblC ℓ Pt C K Dh encPt encT decT lam) cm)))).trans_eq
      (Nat.mul_assoc 3 20 cm.cost).symm
  let wNP := wOpSampNonPtEq (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
    (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt)
  have hPrimUqLe := fun {Γ' t'} (cm : Comp AOps CoinI Γ' t') =>
    s1_unquery_prim_le f ptEqTagCoin? (fun _ => 1) wNP
      (fun g hg => by
        rcases g with ⟨(((p | _) | o) | _) | _, _⟩ | (_ | g₀) <;>
          first | exact le_rfl | contradiction | (cases o <;> first | exact le_rfl | exact Bool.noConfusion hg))
      (by rintro (⟨(((p | _) | o) | _) | _, _⟩ | _) _ hg <;> first | cases hg | (cases o <;> cases hg; rfl)) cm
  refine nativeRC_sessCoin1_s1Phases_budget hPtFixed hWin hℓ hAnsSess hWRAM hrIn (fun _ _ => True)
    E R_uq T_ram hRun.Reach bPrim hbPrimNE hbPrimCap (wExF := 0) (by omega)
    ⟨⟨compileSessCoinBase_hop2_eq (n := n_red) (q := q) hw0 R,
        hop2Coin_tight_redGenOK1 hLaw hPtEq hw64 hw192 hCapFit R hOps, ?_,
        spkSess_lay_ok_s1 (hop2Coin_compReq_le hw64 R.init) (by dsimp only [CostedReduction.size]; omega) hSizeHB,
        spkSess_lay_ok_s1 (hop2Coin_compReq_le hw64 R.handle) (by dsimp only [CostedReduction.size]; omega) hSizeHB,
        spkSess_lay_ok_s1 (hop2Coin_compReq_le hw64 R.finish) (by dsimp only [CostedReduction.size]; omega) hSizeHB,
        (hCost60 R.init).trans (Nat.mul_le_mul_left 60 hcInit),
        (hCost60 R.handle).trans (Nat.mul_le_mul_left 60 hcStep),
        (hCost60 R.finish).trans (Nat.mul_le_mul_left 60 hcFin),
        hRun.smR, fun _ _ _ _ _ _ _ _ _ _ => trivial,
        hRun.fitsInit, hRun.fitsStep, hRun.fitsFin, hRun.reachInit, hRun.reachStep⟩,
      by rw [hQFin0, Nat.add_zero]
         exact (Nat.add_le_add (hPrimUqLe R_base.init) (Nat.mul_le_mul_left q (hPrimUqLe R_base.handle))).trans
           ((Nat.le_add_right _ _).trans hqPrimTot),
      hwEx.1, hwEx.2, fun _ _ s b _ _ => wCost_zero_of_queries_zero R_uq.finish hQFin0 (.cons s (.cons b .nil)) _⟩
  have hROps := reSamp_liftSessCoinBaseRed_redOps_spqrSplit f hOps
  let qc0 := sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0
  obtain ⟨hQCHT, hCan⟩ := s1_coin_qcode_can hLaw hPtFixed hw0 hCapFit
  exact s1_holes_reSamp rfl f BR hWin rfl A _ E qc0 (reSampEC_sessCoinBase_eq w hw0 qc0) _
    (fun g => (ptEqTagCoin? g).isNone = true) R_uq hRun.Reach
    (fun e' he' => compileExpr_hop2ExtCode_okT hLaw hWin e' he')
    (fun e' he' => compileExpr_hop2ExtCode_ok hLaw hw64 (by omega) e' he') hQCHT hCan
    (compPE_unqueryPtEqC _ hROps.1) (compPE_unqueryPtEqC _ hROps.2.1)
    (compPE_unqueryPtEqC _ hROps.2.2) (queriesIn_unqueryPtEqC _ _)
    (queriesIn_unqueryPtEqC _ _) (queriesIn_unqueryPtEqC _ _)
    (fun x => (hRun.hio x).holesX (spkSessHB n_red) (spkSessDelta ℓ q n_red))

omit [Inhabited Pt] [BitCodec rIn.denote] in
include hℓ in
theorem sessCoinTight_extraWords_of_runtime
    (R : CostedReduction AOps (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool)
    (hRun : SessCoinTightRuntimeBounds n_red q hLaw hWin R)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) (hbPrimHi : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1) :
    let R_rs := reSampR (CoinF (pos_of_ramWordWindow hWin)) (CoinLift R)
    ∃ wExI wExS wExF : ℕ,
      wExI + q * wExS + wExF ≤ 64 * ratchetCostBudgetN q (qep + 1) + 4 * (q + 1) * (n_red + 1) ∧
      S1ExtraWordsOK R_rs CoinA (CoinWt hWin bPrim) hRun.Reach n_red q wExI wExS ∧
      (∀ x k s b, k ≤ q → hRun.Reach x k s →
        WCost (fun q' y => CoinA q'.1 q'.2 y) (CoinWt hWin bPrim)
          (wireEval R_rs.finish (.cons s (.cons b .nil))) wExF) := by
  intro R_rs
  let hw0 := pos_of_ramWordWindow hWin
  let K_dyn := sessCoinBaseTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1
  have hXQ := mul_1024_primExtra_le_coinTight_XQ (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hWin.1 hw0 hbPrimHi
  have hEC := reSampEC_sessCoinBase_eq (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0
    (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
  let E := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
  let EC := reSampEC (CoinF hw0) (asmExtCodeC (O := AOps) (preReSampAtomicSampCode rfl w hw0)
    (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) concreteCompMapCfmCode)
  have hXQ' : ∀ g (_ : True) z,
      1024 * (primCallWords w bPrim ((CoinBR hw0).toQ g z) - 512) ≤ EC.queryX g z :=
    fun g _ z => (hXQ g z).trans ((Nat.le_add_right _ 6).trans_eq (by dsimp only [EC]; rw [hEC]; rfl))
  obtain ⟨XI, hXI, hbI⟩ := K_dyn.xVD R_rs.init
  obtain ⟨XS, hXS, hbS⟩ := K_dyn.xVD R_rs.handle
  obtain ⟨XF, hXF, hbF⟩ := K_dyn.xVD R_rs.finish
  have hSum : spkSessXI ℓ q n_red / 1024 + q * (spkSessXS ℓ q n_red / 1024) +
      spkSessXF ℓ q n_red / 1024 ≤ 64 * ratchetCostBudgetN q (qep + 1) + 4 * (q + 1) * (n_red + 1) := by
    have hℓ' : ℓ ≤ 1000000 := by norm_num at hℓ; omega
    have hJumps : maxForwardJumps = 25000 := rfl
    have hRatch : 102400000 * (q + 1) ^ 2 ≤ ratchetCostBudgetN q (qep + 1) := by
      unfold ratchetCostBudgetN; rw [hJumps]; norm_num; nlinarith [Nat.zero_le (Nat.log 2 (qep + 1))]
    have hXI' : spkSessXI ℓ q n_red / 1024 ≤ n_red + 128000000 + 268435456 * (q + 1) := by unfold spkSessXI; norm_num; omega
    have hXS' : spkSessXS ℓ q n_red / 1024 ≤ n_red + 128000000 + 536870912 * (q + 1) := by unfold spkSessXS; norm_num; omega
    have hXF' : spkSessXF ℓ q n_red / 1024 ≤ n_red + 128000000 + 4194304 * (q + 1) := by unfold spkSessXF; norm_num; omega
    have hqXS := Nat.mul_le_mul_left q hXS'; nlinarith
  let wt := fun q' : (wireSpec (reSampI CoinI (CoinF hw0))).Domain =>
    primCallWords w bPrim ((CoinBR hw0).toQ q'.1 q'.2) - 512
  let mkW := fun {Γ' t'} (cm : Comp AOps (reSampI CoinI (CoinF hw0)) Γ' t') {X : Env Γ' → ℕ}
      (hX : CompXB (I := reSampI CoinI (CoinF hw0)) CoinA E EC cm X) {ρ : Env Γ'} {B : ℕ} (hB : X ρ ≤ B) =>
    wCost_mono_rem (wCost_of_compXB_div (Uq := fun _ => True) (wt := wt) (by decide : 0 < 1024)
      hXQ' hX (queriesIn_true_s1 cm) ρ) (Nat.div_le_div_right hB)
  exact ⟨spkSessXI ℓ q n_red / 1024, spkSessXS ℓ q n_red / 1024, spkSessXF ℓ q n_red / 1024, hSum,
    ⟨fun x => mkW R_rs.init hXI ((hbI _ (hRun.hio x).sitesInit).trans (hRun.hio x).dynInit),
     fun x k gq s hk hgq hR => mkW R_rs.handle hXS
       ((hbS _ ((hRun.hio x).sitesStep k gq s hk hgq hR)).trans ((hRun.hio x).dynStep k gq s hk hgq hR))⟩,
    fun x k s b hk hR => mkW R_rs.finish hXF
      ((hbF _ ((hRun.hio x).sitesFin k s b hk hR)).trans ((hRun.hio x).dynFin k s b hk hR))⟩

end

end PublicS1Core

end PrivateS1Core

end PhaseReducers

end Computational.Proofs.WordRAM.Session.BankedRegimeS1Core
