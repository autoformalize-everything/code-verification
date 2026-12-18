/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import ptBitsOf appears in exported theorem types
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight  -- proof-setup: allow-public-import dynOuterCoinCompiledTight / dynSessionRAMRedsTight / dynSpkCompiledRedsTight appear in exported theorem types
public import Computational.Proofs.WordRAM.Session.TightAdviceBudget  -- proof-setup: allow-public-import Red1StaticCap / SessChainBudget appear in exported theorem types
public import Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy  -- proof-setup: allow-public-import Red1CoinCap / Red1RelocCap appear in exported theorem types
public import Computational.Proofs.WordRAM.Session.TightAdviceRelocPolicy  -- proof-setup: allow-public-import relocTightPolicy / sessRelocBudget_tight33 appear in exported theorem types
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog
import Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgStep
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub
import Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init
import Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Prog
import Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Step
import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
import Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs
import Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs
import Computational.Proofs.Game.PromotedCostedReds.UniformStartDistinguisherProg
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryPad
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.Auto.AstMetric
import Computational.Proofs.WordRAM.Compile.Auto.AstTactic
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeComp
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.DescBits
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.UnifSamp
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.CoinUniformStartSessStaticOK
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.DynSpkRegimeStaticOK
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps
import Computational.Proofs.WordRAM.Session.SessCapTagEntry
import Computational.Proofs.WordRAM.Session.SessCoinCapsLib
import Computational.Proofs.WordRAM.Session.SessCoinCapsOps
import Computational.Proofs.WordRAM.Session.SessCoinQueryCaps
import Computational.Proofs.WordRAM.Session.SessCoinQueryClamp
import Computational.Proofs.WordRAM.Session.SessPtPrfQueryCaps
import Computational.Proofs.WordRAM.Session.SpkCompile
import Computational.Proofs.WordRAM.Session.SpkEpoch0SessStaticOK
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit
import Computational.Proofs.WordRAM.Session.SpkLeakUSim
import Computational.Proofs.WordRAM.Session.SpkOuterCoinCapRedOps
import Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps
import Computational.Proofs.WordRAM.Session.SpkSessCodec
import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import Computational.Proofs.WordRAM.Session.SpkSessQuery
import Computational.Proofs.WordRAM.Session.SpkWidthCapOps
import Computational.Proofs.WordRAM.Session.DynSpkRegimeTightFig8Core
import Computational.Proofs.WordRAM.Session.TightAdviceCore
import Computational.Proofs.WordRAM.Session.TightAdviceMacro
import Computational.Proofs.WordRAM.Session.TightAdviceQC
import Computational.Proofs.WordRAM.Session.TightAdviceSharp
import Computational.Proofs.WordRAM.Session.TightAdviceSitesCore
import Computational.Proofs.WordRAM.Session.TightAdviceWeight
meta import Lean
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# Unified Sharp SPK & Epoch0 Static / Relocation Advice Caps (`DynSpkRegimeTightSpk`)

**Not trusted** (`Computational/Proofs/` only, `std3` axioms only).
Consolidates the sharp SPK query-code `QueryLBy` bounds and all sharp static / `2 ^ 33` caps for
`epoch0Red`, `uniformStartRed`, `spkLeakRed`, `spkLeakRedU`, `hop2PrgRedK`, and `hop2PrfRedK`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes spkSwapHybridCount v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.Costed (smQT)
open CryptoVerification.E2E.RAM (PtPrfG SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow natToBits)
open ReductionDsl (AtomicCurveCheckOp AtomicGroupOp AtomicSpqrKemOp AtomicSymOp B Comp
  CostedReduction Expr GameCodec Iface Ops PtT Sig Ty Var atomicSamplers
  atomicSessionOps atomicSig bits coinOnlyIface e2eSessionCodec extractPtPrfBaseIface
  extractPtPrfIface)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.DynSpkRegimeTightSpk

open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (eLet)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (initFixedSpkBobE initFixedSpkGsE)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (atomicDraw256 liftCompCoins
  liftExpr liftTy renComp renExpr wk1Comp wk1Expr)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog (epoch0DistinguisherProgHalted
  epoch0DistinguisherProgHaltedReal)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step (epoch0HaltedFinishE
  epoch0OracleStepTrackC)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg (hop2GameTrackRed
  spkHop2PrfProgHaltedReal spkHop2PrfProgHaltedTier1 spkHop2PrgProgHaltedReal
  spkHop2PrgProgHaltedTier1)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step (hop2InitBodyTrackC
  hop2InitPrfTrackC hop2StepTrackC hstMk)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg (spkLeakRedHaltedTier1
  spkLeakRedRInProgHaltedReal)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgStep (spkStepHaltedC)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub (spkInitHaltedC)
open Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Prog
  (uniformStartHaltedFinishE uniformStartRedHalted uniformStartRedHaltedReal)
open Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Step (r1OracleStepTrackC)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (idKeyLitE idKeyPairLitE)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs (compCoinToPrf draw256Coin
  drawBoolCoin hop2InitAliceE2EE hop2InitGsE2EE prfOracleMode prgCoinMode stMk)
open Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs (spkInitAliceE2EE
  spkInitGsE2EE)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed liftRed qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (coinEmb primEmbR)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.none' OpQTbl.sum curveTbl fig8Tbl fsTbl
  grpTbl ptDecTbl ptEncTbl sessTbl sessTblL spqrTbl symTbl)
open Computational.Proofs.SessionCostedHalt (qepClamp)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (AstCostSpec astCompM astCompM_renameM_le
  astExprM astExprM_renameM_le macroLenSpec metric_bool_casesOn_le metric_cond_le metric_dite_le
  metric_ite_le metric_option_casesOn_le metric_sum_casesOn_le nat_add1_le nat_add2_le nat_add3_le
  opWSpec)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes exprLitW)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtWC)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExtWOp RedOps compOpW exprOpW)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (wire_lt_two_pow_of_ramWidthOK)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR ExtRC compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.DescBits (bits_mono)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCode asmExtCodeC asmExtRC
  asmExtWC concreteCompMapCfmCode concreteCompMapCfmCode_R concreteCompMapCfmCode_W)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queriesIn_reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_L atomicSampCodeR_W)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Native.SessQuerySer (curveOpDomSer extractPtPrfChalSer
  grpOpDomSer ptDecDomSer ptEncDomSer regQ_ge13 samplePtDomSer sessOpTagBits sessOpTagBits_eq
  spqrFlatOpDomSer symOpDomSer)
open Computational.Proofs.WordRAM.Session.CoinUniformStartSessStaticOK
  (dynUniformStartRed_size_le_tight)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT defaultIdKey dynExtOps dynIdKeyE
  dynInTy elimDynComp instDynComp instDynExpr instDynExpr_liftStaticE liftStaticC liftStaticE
  pureOpLiftSession)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynHop2PrfRedKTier1 dynHop2PrgRedKTier1
  dynPatchInitOnlyRed dynSpkLeakRedTier1 elimDynInitOnlyRed
  instDynExpr_patchIdsInExpr_of_noIdPairLet mkInitOnlyDynRed patchIdPairBound patchIdPairExpr
  patchIdPairFst patchIdsInComp patchIdsInExpr)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynHop2CoinParamsTight
  dynHop2PtPrfParamsTight dynOuterCoinCompiledTight dynOuterCoinParamsTight
  dynSessionRAMRedsTight dynSpkCompiledRedsTight)
open Computational.Proofs.WordRAM.Session.DynSpkRegimeStaticOK (compLitW_liftSessBasePt_le
  compNodes_liftSessBasePt_le dynHop2PrfRedKTier1_size_le_tight dynHop2PrgRedKTier1_size_le_tight
  hop2Coin_compReq_le_nodes hop2Prf_desLen_rIn_le hop2Prg_desLen_rIn_le hop2PtPrf_compReq_le_nodes
  reSamp_liftSessBaseRedPt_queriesIn_small spkSess_nativeRC_pcCaps)
open Computational.Proofs.WordRAM.Session.TightAdviceRelocPolicy (relocTightPolicy
  sessRelocBudget_tight33)
open Computational.Proofs.WordRAM.Session.TightAdviceSitesCore (codecCodeNoQHM_sessGameCodecCode
  compileRedB_sites_gen extNoQHM_sessSpqrExtCode noQHM_atomicSpqrStateSplitTbl noQHM_finishPCN
  noQHM_handlePCN noQHM_initPCN red1RelocCap_relocTight_of_static_and_lenRatio
  sampNoQHM_preReSampAtomicSampCode sessCoinBaseQueryCodeTight_qhLe)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (sessPureExtCode_extR)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (aSortDesLen clampQueryCode flatSerLen
  nativeRC_pcCaps navLen navStepsLen prefixedFlatSer_len_eq sLayPtPlainLen)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (compileRedB_reSampR liftSessBaseRed
  liftSessCoinBaseRed ptStbl ptStblC reSampEC sessBaseIface sessBaseReSampFn sessCoinBaseIface
  sessCoinBaseReSampFn sessCoinPtIface sessPtIface sessTblC withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessSpqrExtCode)
open Computational.Proofs.WordRAM.Session.SessCapTagEntry (mkCapTagEntry_lQ sessDomSer_len_eq'
  sessOpTagBits_len_le_of_small spqrChainAddEpochDomSer_len_eq spqrChainAddEpoch_cod_plainLen)
open Computational.Proofs.WordRAM.Session.SessCoinCapsLib (compLitW_le_four_size
  compLitW_liftSessCoinBase_finish_le compLitW_liftSessCoinBase_handle_le
  compLitW_liftSessCoinBase_init_le compNodes_liftSessCoinBase_finish_le
  compNodes_liftSessCoinBase_handle_le compNodes_liftSessCoinBase_init_le)
open Computational.Proofs.WordRAM.Session.SessCoinCapsOps (redOps_sessSmallHmacOpB_of_spkCapOpB)
open Computational.Proofs.WordRAM.Session.SessCoinQueryCaps (coinSmallTag ptSmallTag
  sessCoinBaseQueryCodeTight_clamp_queryW)
open Computational.Proofs.WordRAM.Session.SessCoinQueryClamp (compReq_reSampAsm_clamp_eq
  compileComp_reSampAsm_clamp_eq compileRedB_reSampAsm_clamp_eq hop2Coin_redQueriesIn_small
  liftSessCoinBaseRed_queriesIn_small queriesIn_unqueryPtEqC_of)
open Computational.Proofs.WordRAM.Session.SessPtPrfQueryCaps
  (sessBasePtPrfQueryCodeTight_clamp_queryW)
open Computational.Proofs.WordRAM.Session.SpkCompile (compilePureRestAdv compileSessBaseAdv
  compileSessCoinBase extractPtPrfBaseWireBij)
open Computational.Proofs.WordRAM.Session.SpkEpoch0SessStaticOK (compileSessCoinBase_spk_eq
  dynEpoch0Red_size_le_tight dynSpkLeakRedTier1_size_le_tight epoch0_desLen_rIn_le
  flatPtCodecCode_small flatPt_desLen_PtT flatPt_desLen_bool flatPt_desLen_unit flatPt_serLen_bool
  flatPt_serLen_bv256 preReSampAtomicSampCode_sessRest_L preReSampAtomicSampCode_sessRest_W
  spkCoin_compReq_le_nodes spkLeakPt_compReq_le_nodes spkPureRestQueryCode_queryW)
open Computational.Proofs.WordRAM.Session.SpkExtCode (finishPCN handlePCN initPCN nativeRC
  preReSampAtomicSampCode reSampEC_sessBase_eq reSampEC_sessCoinBase_eq sessPureExtCode
  v1SessionRedsHaltedClamped_epoch0Red v1SessionRedsHaltedClamped_uniformStartRed)
open Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit (compNodes_unqueryPtEqC_le
  compileSessBaseAdv_hop2_eq compileSessCoinBase_hop2_eq hop2ExtCode mkHop2CoinParamsTight
  mkHop2PtPrfParamsTight ptEqTagBase? ptEqTagCoin? unqueryPtEqR)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (liftRestRed_spkLeakU_eq spkLeakRedUParams
  spkLeakUCap spkLeakUPreReSampProg spkPhaseSlack spkPureRestQueryCode)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinCapRedOps (dynEpoch0Red_capOps
  dynUniformStartRed_capOps hop2Prf_widthCapOps hop2Prg_widthCapOps spkLeak_widthCapOps)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps (session_q_and_bits_bounds)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (sessGameCodecCode)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (mkSpkSessBaseParamsTight
  mkSpkSessCoinParamsTight sessBasePtPrfQueryCodeTight sessCoinBaseQueryCodeTight)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (compNodes_le_size nativeRC_reSampR_eq
  spkSessDst spkSessFB spkSessHB spkSessTD spkSessTS spkSessXF spkSessXI spkSessXS)
open Computational.Proofs.WordRAM.Session.SpkWidthCapOps (spkCapOpB)
open Computational.Proofs.WordRAM.Session.DynSpkRegimeTightFig8Core (addSpec astCompM_liftCompCoins
  astCompM_renComp astCompM_wk1Comp astExprM_liftExpr astExprM_renExpr astExprM_wk1Expr
  cWeightForm_eq_ast cWeightSpec compLitW_eq_ast liftE2ESpec litWSpec scaleSpec zipSpec)
open Computational.Proofs.WordRAM.Session.TightAdviceBudget (Red1StaticCap SessChainBudget)
open Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy (Red1CoinCap Red1RelocCap
  SessRelocBudget)
open Computational.Proofs.WordRAM.Session.TightAdviceCore (ExtCodeCLBy ExtOpLen QueryLBy
  asmExtCodeC_extCodeCLBy compLen_le_tightCompLen compLitW_elimDynComp_eq' compLitW_renameM'
  compLitW_unqueryPtEqC_eq compOpW_dropSamplePtC_pt compOpW_liftC_le compOpW_mono compOpW_reSampC
  compOpW_renameM compOpW_unqueryPtEqC_eq compileRedB_tight_cap hop2ExtCode_extOpLen
  hop2ExtCode_extWOp_tight hop2OpLenTight liftCompLen liftExprLen liftExprLen_of_qFree
  sessOpLenTight sessOpWTight sessPureExtCode_extOpLen sessPureExtCode_extWOp_tight
  sessSpqrSplit_extOpLen sessSpqrSplit_extWOp_tight tightCompLen tightCompLen_dropSamplePtC_pt
  tightCompLen_liftC_le tightCompLen_reSampC tightCompLen_unqueryPtEqC_le tightExprLen)
open Computational.Proofs.WordRAM.Session.TightAdviceMacro (liftCompLen_renameM macroCompLen
  macroCompLen_mono)
open Computational.Proofs.WordRAM.Session.TightAdviceQC (sessTbl_postLen6 sessTbl_postOpW0
  spkPureRestQueryCode_queryLBy)
open Computational.Proofs.WordRAM.Session.TightAdviceSharp (compOpW_elimDynComp_le_sharp_instDyn
  liftCompLen_elimDynComp_le_sharp_instDyn pureOpLenTight_add12_le_sharp sessGrpTagLenSharp
  sessOpWTight_le_sharp sessSpqrTagLenSharp sessSymTagLenSharp sharpCW sharpOpMacroLDyn
  sharpOpWCap sharpSampM)
open Computational.Proofs.WordRAM.Session.TightAdviceWeight (cWeight liftCompLen_le_macroCompLen
  liftOpMacroL liftQueryMacroL liftSampMacroL)

/-! ## §1. Sharp SPK Per-Tag `QueryLBy` Engine -/

section SharpSpkQueryLBy

private theorem flatMap_two_length : ∀ bs : List Bool,
    (bs.flatMap fun b => [true, b]).length = 2 * bs.length
  | [] => rfl
  | _ :: bs => by
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons,
        flatMap_two_length bs]; omega

private theorem natToBits_len_le : ∀ k n : ℕ, n < 2 ^ k → (natToBits n).length ≤ k
  | _, 0, _ => by simp [natToBits]
  | 0, _ + 1, h => by omega
  | k + 1, n + 1, h => by
      rw [natToBits, List.length_cons]
      have hdiv : (n + 1) / 2 < 2 ^ k := by rw [Nat.pow_succ] at h; omega
      exact Nat.succ_le_succ (natToBits_len_le k ((n + 1) / 2) hdiv)

private theorem encode_nat_len_le {n k : ℕ} (h : n < 2 ^ k) :
    (BitCodec.encode n).length ≤ 2 * k + 2 := by
  change (((natToBits n).flatMap fun b => [true, b]) ++ [false, false]).length ≤ 2 * k + 2
  rw [List.length_append, flatMap_two_length]
  have := natToBits_len_le k n h; simp only [List.length_cons, List.length_nil]; omega

private theorem encode_pair_len_le {a b ka kb : ℕ} (ha : a < 2 ^ ka) (hb : b < 2 ^ kb) :
    (BitCodec.encode a ++ BitCodec.encode b).length ≤ 2 * ka + 2 * kb + 4 := by
  rw [List.length_append]; have := encode_nat_len_le ha; have := encode_nat_len_le hb; omega

private theorem sessOpTagBits_hmac_small (w : ℕ+) (hw : w.val < 1024) :
    (sessOpTagBits (.sym (.hmacSha256Op w))).length ≤ 26 := by
  rw [sessOpTagBits_eq]
  change (BitCodec.encode (0 : Nat) ++ (BitCodec.encode (0 : Nat) ++ BitCodec.encode w.val)).length ≤ 26
  rw [List.length_append, List.length_append]
  have := encode_nat_len_le (n := 0) (k := 0) (by decide)
  have := encode_nat_len_le (n := w.val) (k := 10) (by omega); omega

private theorem sessOpTagBits_ptEnc_le6 : (sessOpTagBits .ptEnc).length ≤ 6 :=
  sessOpTagBits_eq .ptEnc ▸ encode_nat_len_le (n := 3) (k := 2) (by decide)

private theorem sessOpTagBits_ptDec_le8 : (sessOpTagBits .ptDec).length ≤ 8 :=
  sessOpTagBits_eq .ptDec ▸ encode_nat_len_le (n := 4) (k := 3) (by decide)

private theorem sessOpTagBits_samplePt_le8 : (sessOpTagBits .samplePt).length ≤ 8 :=
  sessOpTagBits_eq .samplePt ▸ encode_nat_len_le (n := 6) (k := 3) (by decide)

private theorem sessOpTagBits_curve_le12 (o : AtomicCurveCheckOp) :
    (sessOpTagBits (.curve o)).length ≤ 12 := by
  rw [sessOpTagBits_eq]
  cases o <;> exact encode_pair_len_le (a := 5) (ka := 3) (kb := 1) (by decide) (by decide)

private theorem sessOpTagBits_sym_sharp (o : AtomicSymOp) (hne : ∀ w, o ≠ .hmacSha256Op w) :
    (sessOpTagBits (.sym o)).length ≤ match o with
      | .sessionKeyPairGen => 6
      | .sessionRootCreateChain | .chainStep => 8
      | .deriveMsgKeys | .aes256CbcEnc | .aes256CbcDec | .signalMsgEncode => 10
      | _ => 12 := by
  rw [sessOpTagBits_eq]; cases o with
  | hmacSha256Op w => exact absurd rfl (hne w)
  | sessionKeyPairGen => exact encode_pair_len_le (a := 0) (ka := 0) (kb := 1) (by decide) (by decide)
  | sessionRootCreateChain | chainStep =>
      exact encode_pair_len_le (a := 0) (ka := 0) (kb := 2) (by decide) (by decide)
  | deriveMsgKeys | aes256CbcEnc | aes256CbcDec | signalMsgEncode =>
      exact encode_pair_len_le (a := 0) (ka := 0) (kb := 3) (by decide) (by decide)
  | signalMsgVerifyMac | aes256EncBlock | aes256DecBlock =>
      exact encode_pair_len_le (a := 0) (ka := 0) (kb := 4) (by decide) (by decide)

private theorem sessOpTagBits_grp_sharp (o : AtomicGroupOp) :
    (sessOpTagBits (.grp o)).length ≤ match o with
      | .ptBase => 6 | .ptLam => 8 | .ptDh | .ptIsZero => 10 | _ => 12 := by
  rw [sessOpTagBits_eq]; cases o with
  | ptBase => exact encode_pair_len_le (a := 1) (ka := 1) (kb := 0) (by decide) (by decide)
  | ptLam => exact encode_pair_len_le (a := 1) (ka := 1) (kb := 1) (by decide) (by decide)
  | ptDh | ptIsZero => exact encode_pair_len_le (a := 1) (ka := 1) (kb := 2) (by decide) (by decide)
  | ptEq | ptEncBytes | extractPrfTag | rootExpandPrg =>
      exact encode_pair_len_le (a := 1) (ka := 1) (kb := 3) (by decide) (by decide)

private theorem sessOpTagBits_spqr_sharp (o : AtomicSpqrKemOp) :
    (sessOpTagBits (.spqr o)).length ≤ match o with
      | .spqrV1InitOp => 8 | .spqrNegotiateInit => 10 | .spqrBraidSend | .spqrBraidRecv => 12
      | .spqrChainFromVn | .spqrChainAddEpoch | .spqrChainNextKey | .kem768FromSeed => 14
      | _ => 16 := by
  rw [sessOpTagBits_eq]; cases o with
  | spqrV1InitOp => exact encode_pair_len_le (a := 2) (ka := 2) (kb := 0) (by decide) (by decide)
  | spqrNegotiateInit => exact encode_pair_len_le (a := 2) (ka := 2) (kb := 1) (by decide) (by decide)
  | spqrBraidSend | spqrBraidRecv =>
      exact encode_pair_len_le (a := 2) (ka := 2) (kb := 2) (by decide) (by decide)
  | spqrChainFromVn | spqrChainAddEpoch | spqrChainNextKey | kem768FromSeed =>
      exact encode_pair_len_le (a := 2) (ka := 2) (kb := 3) (by decide) (by decide)
  | kem768Encaps1 | kem768Encaps2 | kem768Decaps | kem768ValidPk =>
      exact encode_pair_len_le (a := 2) (ka := 2) (kb := 4) (by decide) (by decide)

private theorem bits_succ_le (q : ℕ) : bits (q + 1) ≤ bits q + 1 := by
  by_cases hq0 : q = 0
  · subst hq0; decide
  · have h1 : bits (q + 1) ≤ bits (2 * q) := bits_mono (by omega)
    have h2 : bits (2 * q) = bits q + 1 := by
      unfold bits; rw [Nat.mul_comm, Nat.log_mul_base (by decide) hq0]
    omega

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

private def sessPtTagLenSharp :
    (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)).Tag → ℕ
  | .inl ⟨.inl (.inl (.inl (.inr (.inl _)))), _⟩ => 200
  | .inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩ => sessSymTagLenSharp o
  | .inl ⟨.inl (.inl (.inr o)), _⟩ => sessGrpTagLenSharp o
  | .inl ⟨.inl (.inr (.inl _)), _⟩ => 250
  | .inl ⟨.inl (.inr (.inr _)), _⟩ => 300
  | .inl ⟨.inr o, _⟩ => sessSpqrTagLenSharp o
  | .inr (.inl _) => 200
  | .inr (.inr _) => 250
  | _ => 1100

private def sessCoinTagLenSharp :
    (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).Tag → ℕ
  | .inl ⟨.inl (.inl (.inl (.inr (.inl _)))), _⟩ => 200
  | .inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩ => sessSymTagLenSharp o
  | .inl ⟨.inl (.inl (.inr o)), _⟩ => sessGrpTagLenSharp o
  | .inl ⟨.inl (.inr (.inl _)), _⟩ => 250
  | .inl ⟨.inl (.inr (.inr _)), _⟩ => 300
  | .inl ⟨.inr o, _⟩ => sessSpqrTagLenSharp o
  | .inr (.inl _) => 200
  | .inr (.inr g₀) => g₀.elim
  | _ => 1100

local macro "close_spk_qentry" qc:ident "," tagL:ident "," if1:ident "," if2:ident ","
    domS:ident "," wv:ident "," pre:term "," sop:term "," htag:ident : tactic =>
  `(tactic| (
    try dsimp only [$qc:ident, $tagL:ident, sessSymTagLenSharp, sessGrpTagLenSharp, sessSpqrTagLenSharp]
    erw [mkCapTagEntry_lQ]; dsimp only [$domS:ident]
    erw [sessDomSer_len_eq' $wv $pre $sop rfl]; rw [List.length_append]
    dsimp only [$if1:ident, $if2:ident, withBaseSmp, withOpQ, Sum.elim, Option.get,
      Option.map, sessTblC, sessTblL, sessTbl, fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none',
      ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl, spqrTbl, ReductionDsl.AtomicUnifBase.sort,
      sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen, HAppend.hAppend,
      Append.append, List.append, List.length]
    generalize (sessOpTagBits _).length = tl at $htag:ident ⊢
    try dsimp only at $htag:ident
    omega))

local macro "prove_spk_queryLBy_sharp" qc:ident "," tagL:ident "," smallTag:ident ","
    if1:ident "," if2:ident "," wv:ident "," pre:term "," g0:ident "," chalTac:tactic : tactic =>
  `(tactic| (
    refine QueryLBy.clampQueryCode $smallTag (fun g hs => by
      rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | $g0:ident)
      · exact nomatch h
      · have htag := sessOpTagBits_ptEnc_le6
        close_spk_qentry $qc, $tagL, $if1, $if2, ptEncDomSer, $wv, $pre, .ptEnc, htag
      · by_cases hH : ∃ w_tag, o = .hmacSha256Op w_tag
        · rcases hH with ⟨w_tag, hEq⟩; subst hEq
          by_cases hw1024 : w_tag.val < 1024
          · have htag := sessOpTagBits_hmac_small w_tag hw1024
            dsimp only [$qc:ident, $tagL:ident, sessSymTagLenSharp]; simp only [hw1024, ↓reduceIte]
            close_spk_qentry $qc, $tagL, $if1, $if2, symOpDomSer, $wv, $pre, (.sym (.hmacSha256Op w_tag)), htag
          · have htag := sessOpTagBits_len_le_of_small (.sym (.hmacSha256Op w_tag)) hs
            dsimp only [$qc:ident, $tagL:ident, sessSymTagLenSharp]; simp only [hw1024, ↓reduceIte]
            close_spk_qentry $qc, $tagL, $if1, $if2, symOpDomSer, $wv, $pre, (.sym (.hmacSha256Op w_tag)), htag
        · have htag := sessOpTagBits_sym_sharp o (fun w hw => hH ⟨w, hw⟩)
          cases o with
          | hmacSha256Op w_tag => exact absurd ⟨w_tag, rfl⟩ hH
          | _ => close_spk_qentry $qc, $tagL, $if1, $if2, symOpDomSer, $wv, $pre, (.sym _), htag
      · have htag := sessOpTagBits_grp_sharp o
        cases o <;> close_spk_qentry $qc, $tagL, $if1, $if2, grpOpDomSer, $wv, $pre, (.grp _), htag
      · have htag := sessOpTagBits_ptDec_le8
        close_spk_qentry $qc, $tagL, $if1, $if2, ptDecDomSer, $wv, $pre, .ptDec, htag
      · have htag := sessOpTagBits_curve_le12 o
        cases o <;> close_spk_qentry $qc, $tagL, $if1, $if2, curveOpDomSer, $wv, $pre, (.curve _), htag
      · have htag := sessOpTagBits_spqr_sharp o; dsimp only [$qc:ident]; split_ifs with ho
        · cases o <;> (
            first
            | exact Bool.noConfusion ho
            | close_spk_qentry $qc, $tagL, $if1, $if2, spqrFlatOpDomSer, $wv, $pre, (.spqr _), htag)
        · cases o <;> (
            first
            | exact absurd rfl ho
            | (have hcod : sLayPtPlainLen _ = 1205 := spqrChainAddEpoch_cod_plainLen (ℓ := ℓ) (Pt := Pt)
               dsimp only [$tagL:ident, sessSpqrTagLenSharp]; erw [mkCapTagEntry_lQ]
               dsimp only [$if1:ident, $if2:ident, withBaseSmp, withOpQ, Sum.elim, Option.get,
                 Option.map, sessTblC, sessTblL, sessTbl, fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none',
                 spqrTbl]
               rw [spqrChainAddEpochDomSer_len_eq, hcod]
               generalize (sessOpTagBits (.spqr .spqrChainAddEpoch)).length = tl at htag ⊢
               dsimp only [List.length] at htag ⊢; omega))
      · rcases s with _ | _ | (_ | _ | _ | _)
        · exact nomatch h
        · exact nomatch h
        · exact nomatch h
        · exact nomatch h
        · exact nomatch h
        · have htag := sessOpTagBits_samplePt_le8
          close_spk_qentry $qc, $tagL, $if1, $if2, samplePtDomSer, $wv, $pre, .samplePt, htag
      · $chalTac:tactic) (fun g => by
        rcases g with ⟨(((_ | (⟨⟩ | o)) | o) | (⟨⟩ | _)) | o, h⟩ | (⟨_, _⟩ | g₀)
        · exact nomatch h
        · dsimp only [$tagL:ident]; omega
        · cases o <;> (dsimp only [$tagL:ident, sessSymTagLenSharp]; (try split_ifs) <;> omega)
        · cases o <;> (dsimp only [$tagL:ident, sessGrpTagLenSharp]; omega)
        · dsimp only [$tagL:ident]; omega
        · dsimp only [$tagL:ident]; omega
        · cases o <;> (dsimp only [$tagL:ident, sessSpqrTagLenSharp]; omega)
        · dsimp only [$tagL:ident]; omega
        · first | exact Empty.elim g₀ | (dsimp only [$tagL:ident]; omega))))

private theorem sessBasePtPrfQueryCodeTight_clamp_queryLBy_sharp {w : ℕ} [BitCodec Pt] (hw0 : 0 < w) :
    QueryLBy sessPtTagLenSharp (clampQueryCode ptSmallTag
      (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)) := by
  prove_spk_queryLBy_sharp sessBasePtPrfQueryCodeTight, sessPtTagLenSharp, ptSmallTag,
    sessBaseIface, sessPtIface, w, [false], g₀,
    (cases g₀
     have hdom : (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]).len =
         12 * ([true] : List Bool).length + flatSerLen (PtT (ℓ := ℓ) (Pt := Pt)) [] :=
       prefixedFlatSer_len_eq regQ_ge13 [true] (PtT (ℓ := ℓ) (Pt := Pt)) rfl
     dsimp only [sessBasePtPrfQueryCodeTight, sessPtTagLenSharp]; erw [mkCapTagEntry_lQ, hdom]
     dsimp only [sessBaseIface, sessPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get, Option.map,
       sessTblC, sessTblL, sessTbl, fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, symTbl,
       grpTbl, ptDecTbl, curveTbl, spqrTbl, ReductionDsl.AtomicUnifBase.sort, sLayPtPlainLen,
       aSortDesLen, flatSerLen, navLen, navStepsLen, HAppend.hAppend, Append.append, List.append,
       List.length]; omega)

private theorem sessCoinBaseQueryCodeTight_clamp_queryLBy_sharp {w : ℕ} [BitCodec Pt] (hw0 : 0 < w) :
    QueryLBy sessCoinTagLenSharp (clampQueryCode coinSmallTag
      (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)) := by
  prove_spk_queryLBy_sharp sessCoinBaseQueryCodeTight, sessCoinTagLenSharp, coinSmallTag,
    sessCoinBaseIface, sessCoinPtIface, w, [], g₀, (exact nomatch g₀)

local macro "close_liftOpMacroL_sharp" op:ident : tactic =>
  `(tactic| (
    rcases $op:ident with ((((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o)
    · exact pureOpLenTight_add12_le_sharp p
    all_goals first | exact le_rfl | (cases o <;> exact le_rfl)))

private theorem liftOpMacroL_sessPt_sharp_le (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) :
    liftOpMacroL (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam) sessOpLenTight
        (fun g => sessPtTagLenSharp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (.inl g)) o ≤
      sharpOpMacroLDyn o := by close_liftOpMacroL_sharp o

private theorem liftOpMacroL_sessCoin_sharp_le (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) :
    liftOpMacroL (sessTblC ℓ Pt C K Dh encPt encT decT lam) sessOpLenTight
        (fun g => sessCoinTagLenSharp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (.inl g)) o ≤
      sharpOpMacroLDyn o := by close_liftOpMacroL_sharp o

private theorem liftSampMacroL_ptStblPt_sharp_le
    (s : (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)).smp.Samp) :
    liftSampMacroL (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) 75
        (fun s' => sessPtTagLenSharp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (.inr (.inl s'))) s ≤
      sharpSampM s := by rcases s with _ | _ | (_ | _ | _ | _) <;> exact le_rfl

private theorem liftSampMacroL_ptStblCoin_sharp_le (s : (coinOnlyIface ℓ Pt).smp.Samp) :
    liftSampMacroL (ptStblC ℓ Pt) 75
        (fun s' => sessCoinTagLenSharp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (.inr (.inl s'))) s ≤
      sharpSampM s := by rcases s with _ | _ | (_ | _ | _ | _) <;> exact le_rfl

private theorem sessCoinTagLenSharp_ptEq_ge_48
    (g : (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).Tag)
    (hg : (ptEqTagCoin? (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) g).isSome = true) :
    48 ≤ sessCoinTagLenSharp g := by
  rcases g with ⟨(((_ | (⟨⟩ | _)) | o) | (⟨⟩ | _)) | _, h⟩ | (⟨_, _⟩ | g₀)
  · exact nomatch h
  · exact Bool.noConfusion hg
  · exact Bool.noConfusion hg
  · cases o <;> first | exact Bool.noConfusion hg | (dsimp only [sessCoinTagLenSharp, sessGrpTagLenSharp]; omega)
  all_goals first | exact nomatch g₀ | exact Bool.noConfusion hg

private theorem sessPtTagLenSharp_ptEq_ge_48
    (g : (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)).Tag)
    (hg : (ptEqTagBase? (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) g).isSome = true) :
    48 ≤ sessPtTagLenSharp g := by
  rcases g with ⟨(((_ | (⟨⟩ | _)) | o) | (⟨⟩ | _)) | _, h⟩ | (⟨_, _⟩ | ⟨⟩)
  · exact nomatch h
  · exact Bool.noConfusion hg
  · exact Bool.noConfusion hg
  · cases o <;> first | exact Bool.noConfusion hg | (dsimp only [sessPtTagLenSharp, sessGrpTagLenSharp]; omega)
  all_goals exact Bool.noConfusion hg

end SharpSpkQueryLBy

/-! ## §2. Unified Sharp Closers (`spkSess_sharp_core`, `spkPtPrf_sharp_of`, `spkCoin_sharp_of`) -/

section GenericSpkSharp

private theorem tightExprLen_congr_of_qFree {S : Sig} {O : Ops S} {ι' : Type}
    {T' : OracleSpec ι'} (tbl : OpQTbl O T') {opL₁ opL₂ : O.Op → ℕ}
    (h : ∀ o, (tbl o).isSome = false → opL₁ o = opL₂ o) {Γ t} (e : Expr O Γ t) :
    qFree tbl e = true → tightExprLen opL₁ e = tightExprLen opL₂ e := by
  induction e with
  | op o _ ih =>
      intro hq; simp only [qFree, Bool.and_eq_true, Bool.not_eq_true'] at hq
      dsimp only [tightExprLen]; rw [h o hq.1, ih hq.2]
  | _ => intro hq; simp only [qFree, Bool.and_eq_true] at hq; simp_all only [tightExprLen]

private theorem liftExprLen_congr {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') {opL₁ opL₂ : O.Op → ℕ}
    (qL_op : {o : O.Op // (tbl o).isSome = true} → ℕ)
    (h : ∀ o, (tbl o).isSome = false → opL₁ o = opL₂ o) {Γ t} (e : Expr O Γ t) :
    liftExprLen tbl opL₁ qL_op e = liftExprLen tbl opL₂ qL_op e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ ih =>
      conv_lhs => unfold liftExprLen
      conv_rhs => unfold liftExprLen
      split_ifs with hq
      · exact tightExprLen_congr_of_qFree tbl h _ hq
      · by_cases hs : (tbl o).isSome = true
        · simp only [hs, ↓reduceDIte, ih]
        · have hf := Bool.eq_false_iff.mpr hs
          simp only [hf, Bool.false_eq_true, ↓reduceDIte, h o hf, ih]
  | _ =>
      conv_lhs => unfold liftExprLen
      conv_rhs => unfold liftExprLen
      split_ifs with hq
      · exact tightExprLen_congr_of_qFree tbl h _ hq
      · simp_all only

private theorem liftCompLen_congr {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') {opL₁ opL₂ : O.Op → ℕ} (sL : ℕ)
    (qL : (withOpQ I E tbl stbl).Tag → ℕ)
    (h : ∀ o, (tbl o).isSome = false → opL₁ o = opL₂ o) {Γ t} (c : Comp O I Γ t) :
    liftCompLen I E tbl stbl opL₁ sL qL c = liftCompLen I E tbl stbl opL₂ sL qL c := by
  induction c <;> simp only [liftCompLen, liftExprLen_congr tbl _ h, *]

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "PtBaseI" => withAtomicSmp (extractPtPrfBaseIface ℓ Pt)

private theorem hop2OpLenTight_eq_sess_of_unmapped {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') (o : (AOps).Op)
    (h : (sessTbl ℓ Pt pe C K Dh encPt encT decT lam o).isSome = false) :
    hop2OpLenTight o = sessOpLenTight o := by
  rcases o with ((((p | o') | o') | (o' | o')) | o')
  · rfl
  all_goals first | exact Bool.noConfusion h | (cases o' <;> exact Bool.noConfusion h)

omit [DecidableEq Pt] [Zero Pt] in
private theorem cWeight_compCoinToPrf [SampleableType Pt] {O : Ops ASig}
    (opM opW : O.Op → ℕ) (sW : (atomicSamplers ℓ Pt).Samp → ℕ)
    (qW : (extractPtPrfIface ℓ Pt).Tag → ℕ) {Γ t} (c : Comp O (coinOnlyIface ℓ Pt) Γ t) :
    cWeight opM opW sW qW (compCoinToPrf c) = cWeight opM opW sW Empty.elim c := by
  induction c with
  | query g _ => exact g.elim
  | _ => simp only [compCoinToPrf, cWeight, macroCompLen, compOpW] at *; try omega

private theorem exprLitW_instDynExpr_eq (idA idB : IdentityKey) {Γ t}
    (e : Expr (dynExtOps AOps) Γ t) :
    exprLitW (instDynExpr (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB e) =
      exprLitW e := by
  induction e with
  | op o _ ih => rcases o with _ | ((_ | _) | (_ | _)) <;> exact ih
  | _ => simp only [instDynExpr, exprLitW, *]

private theorem compLitW_instDynComp_eq {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (idA idB : IdentityKey) {Γ t} (c : Comp (dynExtOps AOps) I Γ t) :
    compLitW (instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB c) =
      compLitW c := by
  induction c <;> simp only [instDynComp, compLitW, exprLitW_instDynExpr_eq, *]

private theorem dynPatchInitOnlyRed_compLitW_eq {ι κ : Type} {T : OracleSpec ι}
    {I : Iface ASig T} {G : OracleSpec κ} {Cd : GameCodec ASig G} {rIn aIn aOut out : Ty ASig}
    (R₀ : CostedReduction AOps I G Cd rIn aIn aOut out)
    (hInst : instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
      defaultIdKey defaultIdKey (patchIdsInComp R₀.init) = R₀.init) :
    let R := dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀
    compLitW R.init + compLitW R.handle + compLitW R.finish =
      compLitW R₀.init + compLitW R₀.handle + compLitW R₀.finish := by
  intro R
  have hI : compLitW R.init = compLitW R₀.init := by
    dsimp only [R, dynPatchInitOnlyRed, elimDynInitOnlyRed, mkInitOnlyDynRed, compLitW,
      exprLitW, Expr.v0, Expr.v1]
    rw [compLitW_renameM',
      compLitW_elimDynComp_eq' (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
        (fun _ => rfl) (fun _ => rfl),
      ← compLitW_instDynComp_eq defaultIdKey defaultIdKey (patchIdsInComp R₀.init), hInst]; omega
  change compLitW R.init + compLitW R₀.handle + compLitW R₀.finish = _; omega

/-- Unified sharp bridge from `dynPatchInitOnlyRed` into `sharpCW` of `R₀` (covers `epoch0`,
`uniformStart`, `spkLeak`, `hop2Prg`, and `hop2Prf`). -/
private theorem dynPatchInitOnlyRed_sharpWeight_le [SampleableType Pt] (hℓ : ℓ < 10 ^ 6)
    {ι ι' κ : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I : Iface ASig T} {E : TEmbed T T'} {pe : TEmbed (sessPrimSpec ℓ Pt) T'}
    {stbl : SampQTbl I T'} {G : OracleSpec κ} {Cd : GameCodec ASig G}
    {rIn aIn aOut out : Ty ASig} (hop2 : Bool)
    (qL : (withOpQ I E (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) stbl).Tag → ℕ)
    (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ)
    (hqOp : ∀ o, liftOpMacroL (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) sessOpLenTight
        (fun g => qL (.inl g)) o ≤ sharpOpMacroLDyn o)
    (hsW : ∀ s, liftSampMacroL stbl 75 (fun s' => qL (.inr (.inl s'))) s ≤ sW s)
    (hqW : ∀ g, liftQueryMacroL (fun g' => qL (.inr (.inr g'))) g ≤ qW g)
    (R₀ : CostedReduction AOps I G Cd rIn aIn aOut out)
    (hInst : instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
      defaultIdKey defaultIdKey (patchIdsInComp R₀.init) = R₀.init) :
    let R := dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀
    let opL : (AOps).Op → ℕ := if hop2 then hop2OpLenTight else sessOpLenTight
    let tbl := sessTbl ℓ Pt pe C K Dh encPt encT decT lam
    434 * (liftCompLen I E tbl stbl opL 75 qL R.init +
        liftCompLen I E tbl stbl opL 75 qL R.handle +
        liftCompLen I E tbl stbl opL 75 qL R.finish) +
      (compOpW (sessOpWTight ℓ) R.init + compOpW (sessOpWTight ℓ) R.handle +
        compOpW (sessOpWTight ℓ) R.finish) ≤
      sharpCW sW qW R₀.init + sharpCW sW qW R₀.handle + sharpCW sW qW R₀.finish + 20000 := by
  intro R opL tbl
  have hOpEq : ∀ o, (tbl o).isSome = false → opL o = sessOpLenTight o := fun o ho => by
    cases hop2 with | false => rfl | true => exact hop2OpLenTight_eq_sess_of_unmapped pe o ho
  have hConI := liftCompLen_congr I E tbl stbl 75 qL hOpEq R.init
  have hConS := liftCompLen_congr I E tbl stbl 75 qL hOpEq R.handle
  have hConF := liftCompLen_congr I E tbl stbl 75 qL hOpEq R.finish
  have hLI : liftCompLen I E tbl stbl sessOpLenTight 75 qL R.init ≤
      macroCompLen sharpOpMacroLDyn sW qW R₀.init + 42 := by
    dsimp only [R, dynPatchInitOnlyRed, elimDynInitOnlyRed, mkInitOnlyDynRed, liftCompLen]
    rw [liftCompLen_renameM,
      liftExprLen_of_qFree _ _ _ (.fst (.v0 : Expr _ [dynInTy rIn] _)) rfl,
      liftExprLen_of_qFree _ _ _ (.snd (.v1 : Expr _ [IdsT ℓ Pt, dynInTy rIn] _)) rfl]
    have hElim := liftCompLen_elimDynComp_le_sharp_instDyn I E pe stbl 75 qL sW qW
      hqOp hsW hqW defaultIdKey defaultIdKey (patchIdsInComp R₀.init)
    rw [hInst] at hElim
    change tightExprLen sessOpLenTight (.fst .v0) + (tightExprLen sessOpLenTight (.snd .v1) +
      liftCompLen I E tbl stbl sessOpLenTight 75 qL
        (elimDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
          (patchIdsInComp R₀.init)) + 6) + 6 ≤ _
    dsimp only [tightExprLen, Expr.v0, Expr.v1, tbl]; omega
  have hLS := (liftCompLen_le_macroCompLen I E tbl stbl sessOpLenTight 75 qL R₀.handle).trans
    (macroCompLen_mono hqOp hsW hqW R₀.handle)
  have hLF := (liftCompLen_le_macroCompLen I E tbl stbl sessOpLenTight 75 qL R₀.finish).trans
    (macroCompLen_mono hqOp hsW hqW R₀.finish)
  have hWI : compOpW (sessOpWTight ℓ) R.init ≤ compOpW sharpOpWCap R₀.init := by
    refine (compOpW_mono (sessOpWTight_le_sharp hℓ) R.init).trans ?_
    dsimp only [R, dynPatchInitOnlyRed, elimDynInitOnlyRed, mkInitOnlyDynRed, compOpW, exprOpW,
      Expr.v0, Expr.v1]; rw [compOpW_renameM]
    have hElim := compOpW_elimDynComp_le_sharp_instDyn (I := I) defaultIdKey defaultIdKey
      (patchIdsInComp R₀.init)
    rw [hInst] at hElim; omega
  have hWS := compOpW_mono (sessOpWTight_le_sharp hℓ) R₀.handle
  have hWF := compOpW_mono (sessOpWTight_le_sharp hℓ) R₀.finish
  rw [hConI, hConS, hConF]
  dsimp only [R, dynPatchInitOnlyRed, elimDynInitOnlyRed, mkInitOnlyDynRed, sharpCW, cWeight] at hLI hWI ⊢
  omega

/-- Unified sharp static cap closer for all 5 compiled SPK / Epoch0 session reductions. -/
private theorem spkSess_sharp_core {w n q capB capL M L_lit : ℕ} [BitCodec Pt]
    [SampleableType Pt] (hWin : RAMWordWindow w) (hn : n < 2 ^ 192) (hℓ : ℓ < 10 ^ 6)
    (hPt : ptBitsOf Pt ≤ 512) (hw0 : 0 < w)
    {ι : Type} {T : OracleSpec ι} {I_mid : Iface ASig T} {rIn : Ty ASig} [BitCodec rIn.denote]
    (f : SampFn I_mid) (smallTag : I_mid.Tag → Bool) (sc : SampCode I_mid) (qc : QueryCode I_mid)
    (E : ExtCode AOps)
    (R_run : CostedReduction AOps (reSampI I_mid f) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool)
    (hU : RedQueriesIn (I := reSampI I_mid f) (fun g => smallTag g = true) R_run)
    (hEW : ExtWOp (2 ^ 192 + 2 ^ 37) (sessOpWTight ℓ) E)
    (hECW : ExtWC (2 ^ 192 + 2 ^ 37)
      (reSampEC (O := AOps) f (asmExtCodeC sc (clampQueryCode smallTag qc) concreteCompMapCfmCode)))
    (hrIn : (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)).desLen rIn ≤ 1500)
    (hLenOpW : 434 * (
        compLen E (reSampEC f (asmExtCodeC sc (clampQueryCode smallTag qc) concreteCompMapCfmCode)) R_run.init +
        compLen E (reSampEC f (asmExtCodeC sc (clampQueryCode smallTag qc) concreteCompMapCfmCode)) R_run.handle +
        compLen E (reSampEC f (asmExtCodeC sc (clampQueryCode smallTag qc) concreteCompMapCfmCode)) R_run.finish) +
      (compOpW (sessOpWTight ℓ) R_run.init + compOpW (sessOpWTight ℓ) R_run.handle +
        compOpW (sessOpWTight ℓ) R_run.finish) ≤ M)
    (hLit : compLitW R_run.init + compLitW R_run.handle + compLitW R_run.finish ≤ 3 * L_lit)
    (hNodes : compNodes R_run.init + compNodes R_run.handle + compNodes R_run.finish ≤ 2 * 32 * 7759816)
    (hReqI : compReq E (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) R_run.init ≤ 16 * compNodes R_run.init)
    (hReqS : compReq E (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) R_run.handle ≤ 16 * compNodes R_run.handle)
    (hReqF : compReq E (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) R_run.finish ≤ 16 * compNodes R_run.finish)
    (hCapL : 4803 + M / 434 ≤ capL) (hCapB : 2085708 + M + 3 * L_lit ≤ capB) (hMN : M ≤ 10 ^ 12) :
    Red1StaticCap capB capL (compileRedB 35 w E
      (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) R_run
      (nativeRC E (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) R_run
        (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ))
        spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n))) := by
  have hP192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
  have hwN : w ≤ 2 ^ 192 + 2 ^ 37 := by have : w < 2 ^ w := Nat.lt_two_pow_self; omega
  let EC := reSampEC (O := AOps) f (asmExtCodeC sc qc concreteCompMapCfmCode)
  let ECc := reSampEC (O := AOps) f (asmExtCodeC sc (clampQueryCode smallTag qc) concreteCompMapCfmCode)
  have hLenOpW' : 434 * (compLen E ECc R_run.init + compLen E ECc R_run.handle +
      compLen E ECc R_run.finish) + (compOpW (sessOpWTight ℓ) R_run.init +
      compOpW (sessOpWTight ℓ) R_run.handle + compOpW (sessOpWTight ℓ) R_run.finish) ≤ M := hLenOpW
  have cI := (compileComp_reSampAsm_clamp_eq w f smallTag sc qc concreteCompMapCfmCode E R_run.init hU.init).1
  have cS := (compileComp_reSampAsm_clamp_eq w f smallTag sc qc concreteCompMapCfmCode E R_run.handle hU.handle).1
  have cF := (compileComp_reSampAsm_clamp_eq w f smallTag sc qc concreteCompMapCfmCode E R_run.finish hU.finish).1
  have hpc := spkSess_nativeRC_pcCaps (N := 2 ^ 192 + 2 ^ 37) (HB := spkSessHB n)
    (dst := spkSessDst) (xI := spkSessXI ℓ q n) (xS := spkSessXS ℓ q n) (xF := spkSessXF ℓ q n)
    hw0 (by omega) hwN (by omega) (by omega) (by omega)
    (by unfold spkSessFB; omega) (by unfold spkSessHB; omega) (by unfold spkSessDst; omega)
    E EC R_run hrIn (by rw [cI]; change compLen E ECc _ + 1600 ≤ _; omega)
    (by rw [cS]; change compLen E ECc _ + 1600 ≤ _; omega)
    (by rw [cF]; change compLen E ECc _ + 1600 ≤ _; omega)
  rw [compileRedB_reSampAsm_clamp_eq 35 w f smallTag sc qc concreteCompMapCfmCode E R_run _ hU]
  have hReq :
      (nativeRC E EC R_run (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ))
          spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n)
          (spkSessXF ℓ q n)).init.dst + compReq E ECc R_run.init ≤ 2 ^ 192 + 2 ^ 37 ∧
      (nativeRC E EC R_run (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ))
          spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n)
          (spkSessXF ℓ q n)).step.dst + compReq E ECc R_run.handle ≤ 2 ^ 192 + 2 ^ 37 ∧
      (nativeRC E EC R_run (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ))
          spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n)
          (spkSessXF ℓ q n)).fin.dst + compReq E ECc R_run.finish ≤ 2 ^ 192 + 2 ^ 37 := by
    refine ⟨?_, ?_, ?_⟩ <;> (
      dsimp only [ECc, EC, nativeRC, initPCN, handlePCN, finishPCN]
      rw [← compReq_reSampAsm_clamp_eq]; unfold spkSessDst; omega)
  refine compileRedB_tight_cap (N := 2 ^ 192 + 2 ^ 37) (cP := 1600)
    (Lbody := compLen E ECc R_run.init + compLen E ECc R_run.handle + compLen E ECc R_run.finish)
    (Wtot := (compLitW R_run.init + compLitW R_run.handle + compLitW R_run.finish) +
      (compOpW (sessOpWTight ℓ) R_run.init + compOpW (sessOpWTight ℓ) R_run.handle +
        compOpW (sessOpWTight ℓ) R_run.finish))
    (opW := sessOpWTight ℓ) E ECc R_run _
    (by omega) (by omega) hwN hEW hECW hpc hReq le_rfl le_rfl (by omega) (by omega) (by omega)

/-- Shared `hop2 : Bool` dispatch for both `PtPrf` and `Coin` sharp SPK/Epoch0 caps. -/
private theorem spkHop2_dispatch {w n q capB capL M L_lit : ℕ} [BitCodec Pt] [SampleableType Pt]
    (hop2 : Bool) (hWin : RAMWordWindow w) (hn : n < 2 ^ 192) (hℓ : ℓ < 10 ^ 6)
    (hPt : ptBitsOf Pt ≤ 512) (hw0 : 0 < w)
    {ι : Type} {T : OracleSpec ι} {I_mid : Iface ASig T} {rIn : Ty ASig} [BitCodec rIn.denote]
    (f : SampFn I_mid) (smallTag : I_mid.Tag → Bool) (tagLen : I_mid.Tag → ℕ)
    (eqTag? : (g : (reSampI I_mid f).Tag) →
      Option (SpkHop2PtEqKit.PtEqTagWit ((reSampI I_mid f).dom g) ((reSampI I_mid f).cod g)))
    (hEqTag : ∀ g, (eqTag? g).isSome = true → 48 ≤ tagLen g)
    (sc : SampCode I_mid) (qc : QueryCode I_mid)
    (Rl : CostedReduction AOps (reSampI I_mid f) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool)
    (hECW : ExtWC (2 ^ 192 + 2 ^ 37)
      (reSampEC (O := AOps) f (asmExtCodeC sc (clampQueryCode smallTag qc) concreteCompMapCfmCode)))
    (hECL : ExtCodeCLBy (I := reSampI I_mid f) 75 tagLen
      (reSampEC (O := AOps) f (asmExtCodeC sc (clampQueryCode smallTag qc) concreteCompMapCfmCode)))
    (hrIn : (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)).desLen rIn ≤ 1500)
    (hL : let opL := if hop2 then hop2OpLenTight else sessOpLenTight
      434 * (tightCompLen (I := reSampI I_mid f) opL 75 tagLen Rl.init +
        tightCompLen (I := reSampI I_mid f) opL 75 tagLen Rl.handle +
        tightCompLen (I := reSampI I_mid f) opL 75 tagLen Rl.finish) +
      (compOpW (sessOpWTight ℓ) Rl.init + compOpW (sessOpWTight ℓ) Rl.handle +
        compOpW (sessOpWTight ℓ) Rl.finish) ≤ M)
    (hLit : compLitW Rl.init + compLitW Rl.handle + compLitW Rl.finish ≤ 3 * L_lit)
    (hNodes : compNodes Rl.init + compNodes Rl.handle + compNodes Rl.finish ≤ 32 * 7759816)
    (hU : RedQueriesIn (I := reSampI I_mid f) (fun g => smallTag g = true)
      (if hop2 then unqueryPtEqR (J := reSampI I_mid f) eqTag? Rl else Rl))
    (hReq : let E := if hop2 then hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
        else sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
      let R' := if hop2 then unqueryPtEqR (J := reSampI I_mid f) eqTag? Rl else Rl
      let EC := reSampEC (O := AOps) f (asmExtCodeC sc qc concreteCompMapCfmCode)
      compReq E EC R'.init ≤ 16 * compNodes R'.init ∧
      compReq E EC R'.handle ≤ 16 * compNodes R'.handle ∧
      compReq E EC R'.finish ≤ 16 * compNodes R'.finish)
    (hCapL : 4803 + M / 434 ≤ capL) (hCapB : 2085708 + M + 3 * L_lit ≤ capB) (hMN : M ≤ 10 ^ 12) :
    let E := if hop2 then hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
      else sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
    let R' := if hop2 then unqueryPtEqR (J := reSampI I_mid f) eqTag? Rl else Rl
    let EC := reSampEC (O := AOps) f (asmExtCodeC sc qc concreteCompMapCfmCode)
    Red1StaticCap capB capL (compileRedB 35 w E EC R'
      (nativeRC E EC R' (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ))
        spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n))) := by
  have hw64 : 64 ≤ w := hWin.1
  have hwN : w ≤ 2 ^ 192 + 2 ^ 37 := by have : w < 2 ^ w := Nat.lt_two_pow_self; have := hWin.2; omega
  cases hop2 with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hL hU hReq ⊢
      let E := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
      have hEL := sessSpqrSplit_extOpLen (ℓ := ℓ) C K Dh encPt encT decT lam hw64
      have hEW := sessSpqrSplit_extWOp_tight (ℓ := ℓ) C K Dh encPt encT decT lam hw64 (by omega) hwN
      have hCI := compLen_le_tightCompLen hEL hECL Rl.init
      have hCS := compLen_le_tightCompLen hEL hECL Rl.handle
      have hCF := compLen_le_tightCompLen hEL hECL Rl.finish
      exact spkSess_sharp_core hWin hn hℓ hPt hw0 f smallTag sc qc E Rl hU hEW hECW hrIn
        (by dsimp only [E] at hCI hCS hCF ⊢; omega) hLit (by omega) hReq.1 hReq.2.1 hReq.2.2 hCapL hCapB hMN
  | true =>
      simp only [↓reduceIte] at hL hU hReq ⊢
      let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
      let Ruq := unqueryPtEqR (J := reSampI I_mid f) eqTag? Rl
      have hEL := hop2ExtCode_extOpLen (ℓ := ℓ) C K Dh encPt encT decT lam hw64
      have hEW := hop2ExtCode_extWOp_tight (ℓ := ℓ) C K Dh encPt encT decT lam hw64 (by omega) hwN
      have hCI := (compLen_le_tightCompLen hEL hECL Ruq.init).trans
        (tightCompLen_unqueryPtEqC_le (J := reSampI I_mid f) eqTag? hEqTag Rl.init)
      have hCS := (compLen_le_tightCompLen hEL hECL Ruq.handle).trans
        (tightCompLen_unqueryPtEqC_le (J := reSampI I_mid f) eqTag? hEqTag Rl.handle)
      have hCF := (compLen_le_tightCompLen hEL hECL Ruq.finish).trans
        (tightCompLen_unqueryPtEqC_le (J := reSampI I_mid f) eqTag? hEqTag Rl.finish)
      have hWI := compOpW_unqueryPtEqC_eq (J := reSampI I_mid f) eqTag? Rl.init
      have hWS := compOpW_unqueryPtEqC_eq (J := reSampI I_mid f) eqTag? Rl.handle
      have hWF := compOpW_unqueryPtEqC_eq (J := reSampI I_mid f) eqTag? Rl.finish
      have hNI := compNodes_unqueryPtEqC_le (J := reSampI I_mid f) eqTag? Rl.init
      have hNS := compNodes_unqueryPtEqC_le (J := reSampI I_mid f) eqTag? Rl.handle
      have hNF := compNodes_unqueryPtEqC_le (J := reSampI I_mid f) eqTag? Rl.finish
      have hLiI := compLitW_unqueryPtEqC_eq (J := reSampI I_mid f) eqTag? Rl.init
      have hLiS := compLitW_unqueryPtEqC_eq (J := reSampI I_mid f) eqTag? Rl.handle
      have hLiF := compLitW_unqueryPtEqC_eq (J := reSampI I_mid f) eqTag? Rl.finish
      exact spkSess_sharp_core hWin hn hℓ hPt hw0 f smallTag sc qc E Ruq hU hEW hECW hrIn
        (by dsimp only [E, Ruq, unqueryPtEqR] at hCI hCS hCF hWI hWS hWF hL ⊢; omega)
        (by dsimp only [Ruq, unqueryPtEqR] at hLiI hLiS hLiF hLit ⊢; omega)
        (by dsimp only [Ruq, unqueryPtEqR] at hNI hNS hNF hNodes ⊢; omega)
        hReq.1 hReq.2.1 hReq.2.2 hCapL hCapB hMN

local macro "spk_sharp_lift_lw" hL:ident "," hW:ident "," opL:ident "," tagL:ident ","
    Rl:ident "," Rb:ident "," R:ident "," liftDef:ident "," f:ident "," ib:term ","
    emb:term "," tbl:term "," stbl:term "," hPostL:ident "," hPostW:ident : tactic =>
  `(tactic| (
    have $hL : tightCompLen (I := reSampI _ $f) $opL 75 $tagL ($Rl).init ≤
          liftCompLen $ib $emb $tbl $stbl $opL 75 $tagL ($R).init ∧
        tightCompLen (I := reSampI _ $f) $opL 75 $tagL ($Rl).handle ≤
          liftCompLen $ib $emb $tbl $stbl $opL 75 $tagL ($R).handle ∧
        tightCompLen (I := reSampI _ $f) $opL 75 $tagL ($Rl).finish ≤
          liftCompLen $ib $emb $tbl $stbl $opL 75 $tagL ($R).finish := by
      refine ⟨?_, ?_, ?_⟩ <;> (
        dsimp only [$Rl:ident, $Rb:ident, reSampR, $liftDef:ident, liftRed]
        exact le_of_eq_of_le (tightCompLen_reSampC $f $opL 75 $tagL _)
          (le_of_eq_of_le (tightCompLen_dropSamplePtC_pt (J := withOpQ $ib $emb $tbl $stbl)
            $opL 75 $tagL _ _) (tightCompLen_liftC_le _ $emb _ _ _ _ _ $hPostL _)))
    have $hW : compOpW (sessOpWTight ℓ) ($Rl).init ≤ compOpW (sessOpWTight ℓ) ($R).init ∧
        compOpW (sessOpWTight ℓ) ($Rl).handle ≤ compOpW (sessOpWTight ℓ) ($R).handle ∧
        compOpW (sessOpWTight ℓ) ($Rl).finish ≤ compOpW (sessOpWTight ℓ) ($R).finish := by
      refine ⟨?_, ?_, ?_⟩ <;> (
        dsimp only [$Rl:ident, $Rb:ident, reSampR, $liftDef:ident, liftRed]
        exact le_of_eq_of_le (compOpW_reSampC $f (sessOpWTight ℓ) _)
          (le_of_eq_of_le (compOpW_dropSamplePtC_pt (J := withOpQ $ib $emb $tbl $stbl)
            (sessOpWTight ℓ) _ _) (compOpW_liftC_le _ _ _ _ _ $hPostW _)))))

/-- Unified sharp static cap closer for both PtPrf-base reductions (`hop2 = false`: `spkLeakRed`;
`hop2 = true`: `hop2PrfRedK`). -/
private theorem spkPtPrf_sharp_of {w n q capB capL M L_lit : ℕ} [BitCodec Pt] [SampleableType Pt]
    (hop2 : Bool) (hWin : RAMWordWindow w) (hn : n < 2 ^ 192) (hℓ : ℓ < 10 ^ 6)
    (hPt : ptBitsOf Pt ≤ 512) (hw0 : 0 < w) {rIn : Ty ASig} [BitCodec rIn.denote]
    (R : CostedReduction AOps PtBaseI (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hRO : RedOps (fun o => spkCapOpB o = true) R) (hSz : R.size ≤ 7759816)
    (hrIn : (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)).desLen rIn ≤ 1500)
    (hM : let opL := if hop2 then hop2OpLenTight else sessOpLenTight
      let Lf := fun {Γ t} (c : Comp AOps PtBaseI Γ t) =>
        liftCompLen PtBaseI (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
          (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) opL 75 sessPtTagLenSharp c
      434 * (Lf R.init + Lf R.handle + Lf R.finish) +
      (compOpW (sessOpWTight ℓ) R.init + compOpW (sessOpWTight ℓ) R.handle +
        compOpW (sessOpWTight ℓ) R.finish) ≤ M)
    (hLit : compLitW R.init + compLitW R.handle + compLitW R.finish ≤ L_lit)
    (hCapL : 4803 + M / 434 ≤ capL) (hCapB : 2085708 + M + 3 * L_lit ≤ capB) (hMN : M ≤ 10 ^ 12) :
    Red1StaticCap capB capL (compileSessBaseAdv (extractPtPrfBaseWireBij ℓ Pt) w
      (if hop2 then mkHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R
        else mkSpkSessBaseParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R) := by
  have hw64 : 64 ≤ w := hWin.1
  have hP192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
  have hwN : w ≤ 2 ^ 192 + 2 ^ 37 := by have : w < 2 ^ w := Nat.lt_two_pow_self; omega
  have hcap : wordCap w ≤ 2 ^ 192 + 2 ^ 37 := by unfold wordCap; omega
  let opL : (AOps).Op → ℕ := if hop2 then hop2OpLenTight else sessOpLenTight
  let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w hw0
  let qc := sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0
  let sc := preReSampAtomicSampCode (J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt)) rfl w hw0
  let Rb := liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) R
  let Rl := reSampR f Rb
  have hQW := sessBasePtPrfQueryCodeTight_clamp_queryW (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
    (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 hwN
    (by omega) (by omega) (by omega) (by omega)
  have hECW : ExtWC (2 ^ 192 + 2 ^ 37) (reSampEC (O := AOps) f (asmExtCodeC sc (clampQueryCode ptSmallTag qc)
      concreteCompMapCfmCode)) := by
    rw [reSampEC_sessBase_eq w hw0 (clampQueryCode ptSmallTag qc)]
    exact asmExtWC _ _ _ (by omega) (atomicSampCodeR_W hw0 (by omega) hcap (by omega))
      ⟨hQW.primW⟩ (concreteCompMapCfmCode_W (by omega))
  have hECL : ExtCodeCLBy (I := reSampI _ f) 75 sessPtTagLenSharp
      (reSampEC (O := AOps) f (asmExtCodeC sc (clampQueryCode ptSmallTag qc) concreteCompMapCfmCode)) := by
    rw [reSampEC_sessBase_eq w hw0 (clampQueryCode ptSmallTag qc)]
    exact asmExtCodeC_extCodeCLBy _ _ (atomicSampCodeR_L (by omega) le_rfl)
      ((sessBasePtPrfQueryCodeTight_clamp_queryLBy_sharp hw0).reSampQC f)
  have hPostL := sessTbl_postLen6 (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (TEmbed.primL (sessPrimSpec ℓ Pt) (PtPrfG Pt)) opL
  have hPostW := sessTbl_postOpW0 (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (TEmbed.primL (sessPrimSpec ℓ Pt) (PtPrfG Pt)) (sessOpWTight ℓ)
  spk_sharp_lift_lw hL, hW, opL, sessPtTagLenSharp, Rl, Rb, R, liftSessBaseRed, f,
    PtBaseI, (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)),
    (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam),
    (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)), hPostL, hPostW
  have hSzE : R.size = R.init.size + R.handle.size + R.finish.size := rfl
  obtain ⟨_, _, _⟩ := compNodes_liftSessBasePt_le f R
  obtain ⟨_, _, _⟩ := compLitW_liftSessBasePt_le f R
  have := compNodes_le_size R.init; have := compNodes_le_size R.handle; have := compNodes_le_size R.finish
  have hU0 := reSamp_liftSessBaseRedPt_queriesIn_small f hRO
  have hMain := spkHop2_dispatch (q := q) hop2 hWin hn hℓ hPt hw0 f ptSmallTag sessPtTagLenSharp
    ptEqTagBase? sessPtTagLenSharp_ptEq_ge_48 sc qc Rl hECW hECL hrIn
    (by dsimp only [opL] at hL hM ⊢; omega)
    (by dsimp only [Rl, Rb]; omega) (by dsimp only [Rl, Rb]; omega)
    (by cases hop2 with
      | false => exact hU0
      | true => exact ⟨queriesIn_unqueryPtEqC_of (J := reSampI _ f) ptEqTagBase? _ hU0.init,
          queriesIn_unqueryPtEqC_of (J := reSampI _ f) ptEqTagBase? _ hU0.handle,
          queriesIn_unqueryPtEqC_of (J := reSampI _ f) ptEqTagBase? _ hU0.finish⟩)
    (by cases hop2 with
      | false => exact ⟨spkLeakPt_compReq_le_nodes hw64 hw0 Rb.init,
          spkLeakPt_compReq_le_nodes hw64 hw0 Rb.handle, spkLeakPt_compReq_le_nodes hw64 hw0 Rb.finish⟩
      | true => exact ⟨hop2PtPrf_compReq_le_nodes hw64 hw0 Rb.init,
          hop2PtPrf_compReq_le_nodes hw64 hw0 Rb.handle, hop2PtPrf_compReq_le_nodes hw64 hw0 Rb.finish⟩)
    hCapL hCapB hMN
  cases hop2 with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hMain ⊢
      have hEq : compileSessBaseAdv (extractPtPrfBaseWireBij ℓ Pt) w
            (mkSpkSessBaseParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R =
          compileRedB 35 w (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w))
            (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) Rl
            (nativeRC (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w))
              (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) Rl
              (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ))
              spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n)
              (spkSessXF ℓ q n)) := by
        rw [compileRedB_reSampR f 35 w _ (asmExtCodeC sc qc concreteCompMapCfmCode) Rb,
          nativeRC_reSampR_eq f _ (asmExtCodeC sc qc concreteCompMapCfmCode) Rb]; rfl
      exact hEq ▸ hMain
  | true =>
      simp only [↓reduceIte] at hMain ⊢; rw [compileSessBaseAdv_hop2_eq hw0 R]; exact hMain

/-- Unified sharp static cap closer for all three coin-base reductions (`hop2 = false`: `epoch0Red`
& `uniformStartRed`; `hop2 = true`: `hop2PrgRedK`). -/
private theorem spkCoin_sharp_of {w n q capB capL M L_lit : ℕ} [BitCodec Pt] [SampleableType Pt]
    (hop2 : Bool) (hWin : RAMWordWindow w) (hn : n < 2 ^ 192) (hℓ : ℓ < 10 ^ 6)
    (hPt : ptBitsOf Pt ≤ 512) (hw0 : 0 < w) {rIn : Ty ASig} [BitCodec rIn.denote]
    (R : CostedReduction AOps (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool)
    (hRO : RedOps (fun o => spkCapOpB o = true) R) (hSz : R.size ≤ 7758016)
    (hrIn : (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)).desLen rIn ≤ 1500)
    (hM : let opL := if hop2 then hop2OpLenTight else sessOpLenTight
      let Lf := fun {Γ t} (c : Comp AOps (coinOnlyIface ℓ Pt) Γ t) =>
        liftCompLen (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
          (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) opL 75 sessCoinTagLenSharp c
      434 * (Lf R.init + Lf R.handle + Lf R.finish) +
      (compOpW (sessOpWTight ℓ) R.init + compOpW (sessOpWTight ℓ) R.handle +
        compOpW (sessOpWTight ℓ) R.finish) ≤ M)
    (hLit : compLitW R.init + compLitW R.handle + compLitW R.finish ≤ L_lit)
    (hCapL : 4803 + M / 434 ≤ capL) (hCapB : 2085708 + M + 3 * L_lit ≤ capB) (hMN : M ≤ 10 ^ 12) :
    Red1StaticCap capB capL (compileSessCoinBase w
      (if hop2 then mkHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R
        else mkSpkSessCoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R) := by
  have hw64 : 64 ≤ w := hWin.1
  have hP192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
  have hwN : w ≤ 2 ^ 192 + 2 ^ 37 := by have : w < 2 ^ w := Nat.lt_two_pow_self; omega
  have hcap : wordCap w ≤ 2 ^ 192 + 2 ^ 37 := by unfold wordCap; omega
  let opL : (AOps).Op → ℕ := if hop2 then hop2OpLenTight else sessOpLenTight
  let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
  let qc := sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0
  let sc := preReSampAtomicSampCode (J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) rfl w hw0
  let Rb := liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R
  let Rl := reSampR f Rb
  have hQW := sessCoinBaseQueryCodeTight_clamp_queryW (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
    (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hECW : ExtWC (2 ^ 192 + 2 ^ 37) (reSampEC (O := AOps) f (asmExtCodeC sc (clampQueryCode coinSmallTag qc)
      concreteCompMapCfmCode)) := by
    rw [reSampEC_sessCoinBase_eq w hw0 (clampQueryCode coinSmallTag qc)]
    exact asmExtWC _ _ _ (by omega) (atomicSampCodeR_W hw0 (by omega) hcap (by omega))
      ⟨hQW.primW⟩ (concreteCompMapCfmCode_W (by omega))
  have hECL : ExtCodeCLBy (I := reSampI _ f) 75 sessCoinTagLenSharp
      (reSampEC (O := AOps) f (asmExtCodeC sc (clampQueryCode coinSmallTag qc) concreteCompMapCfmCode)) := by
    rw [reSampEC_sessCoinBase_eq w hw0 (clampQueryCode coinSmallTag qc)]
    exact asmExtCodeC_extCodeCLBy _ _ (atomicSampCodeR_L (by omega) le_rfl)
      ((sessCoinBaseQueryCodeTight_clamp_queryLBy_sharp hw0).reSampQC f)
  have hPostL := sessTbl_postLen6 (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (primEmbR (sessPrimSpec ℓ Pt)) opL
  have hPostW := sessTbl_postOpW0 (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (primEmbR (sessPrimSpec ℓ Pt)) (sessOpWTight ℓ)
  spk_sharp_lift_lw hL, hW, opL, sessCoinTagLenSharp, Rl, Rb, R, liftSessCoinBaseRed, f,
    (coinOnlyIface ℓ Pt), (coinEmb (sessPrimSpec ℓ Pt)),
    (sessTblC ℓ Pt C K Dh encPt encT decT lam), (ptStblC ℓ Pt), hPostL, hPostW
  have hSzE : R.size = R.init.size + R.handle.size + R.finish.size := rfl
  have := compNodes_liftSessCoinBase_init_le f R; have := compNodes_liftSessCoinBase_handle_le f R
  have := compNodes_liftSessCoinBase_finish_le f R; have := compNodes_le_size R.init
  have := compNodes_le_size R.handle; have := compNodes_le_size R.finish
  have := compLitW_liftSessCoinBase_init_le f R; have := compLitW_liftSessCoinBase_handle_le f R
  have := compLitW_liftSessCoinBase_finish_le f R
  have hMain := spkHop2_dispatch (q := q) hop2 hWin hn hℓ hPt hw0 f coinSmallTag sessCoinTagLenSharp
    ptEqTagCoin? sessCoinTagLenSharp_ptEq_ge_48 sc qc Rl hECW hECL hrIn
    (by dsimp only [opL] at hL hM ⊢; omega)
    (by dsimp only [Rl, Rb] at *; omega) (by dsimp only [Rl, Rb] at *; omega)
    (by cases hop2 with
      | false =>
          have hb := liftSessCoinBaseRed_queriesIn_small (redOps_sessSmallHmacOpB_of_spkCapOpB hRO)
          exact ⟨(queriesIn_reSampC f _ _).mpr hb.init, (queriesIn_reSampC f _ _).mpr hb.handle,
            (queriesIn_reSampC f _ _).mpr hb.finish⟩
      | true => exact hop2Coin_redQueriesIn_small f ptEqTagCoin? hRO)
    (by cases hop2 with
      | false => exact ⟨spkCoin_compReq_le_nodes hw64 hw0 Rb.init,
          spkCoin_compReq_le_nodes hw64 hw0 Rb.handle, spkCoin_compReq_le_nodes hw64 hw0 Rb.finish⟩
      | true => exact ⟨hop2Coin_compReq_le_nodes hw64 hw0 Rb.init,
          hop2Coin_compReq_le_nodes hw64 hw0 Rb.handle, hop2Coin_compReq_le_nodes hw64 hw0 Rb.finish⟩)
    hCapL hCapB hMN
  cases hop2 with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at hMain ⊢; rw [compileSessCoinBase_spk_eq hw0 R]; exact hMain
  | true => simp only [↓reduceIte] at hMain ⊢; rw [compileSessCoinBase_hop2_eq hw0 R]; exact hMain

end GenericSpkSharp

/-! ## §2b. Fast Zero-`brecOn` / `letE`-Hoisted AST Tactic & Flattened `cWeightSpec` -/

section FastAstSpk

private theorem nat_nle_of_ble {a b : Nat} (h : Nat.ble a b = true) : Nat.le a b := Nat.le_of_ble_eq_true h
private theorem nat_nle_trans {a b c : Nat} (h1 : Nat.le a b) (h2 : Nat.le b c) : Nat.le a c := Nat.le_trans h1 h2
private theorem nat_nle_add {a b c d : Nat} (h1 : Nat.le a b) (h2 : Nat.le c d) : Nat.le (Nat.add a c) (Nat.add b d) := Nat.add_le_add h1 h2
private theorem nat_nle_add_right {a b : Nat} (h : Nat.le a b) (c : Nat) : Nat.le (Nat.add a c) (Nat.add b c) := Nat.add_le_add_right h c
private theorem nat_nle_zero_add (a : Nat) : Nat.le (Nat.add 0 a) a := Nat.le_of_eq (Nat.zero_add a)
private theorem nat_nle_add_zero (a : Nat) : Nat.le (Nat.add a 0) a := Nat.le_of_eq (Nat.add_zero a)

section FastAstLemmas
variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

private theorem astExprM_var_nle {sp : AstCostSpec S O I} {Γ t} (v : Var Γ t) {n} (h : Nat.le sp.cVar n) : Nat.le (astExprM sp (.var v)) n := h
private theorem astExprM_unit_nle {sp : AstCostSpec S O I} {Γ} {n} (h : Nat.le sp.cUnit n) : Nat.le (astExprM sp (.unit (O := O) (Γ := Γ))) n := h
private theorem astExprM_bool_nle {sp : AstCostSpec S O I} {Γ} (b : Bool) {n} (h : Nat.le sp.cBool n) : Nat.le (astExprM sp (.bool (O := O) (Γ := Γ) b)) n := h
private theorem astExprM_nat_nle {sp : AstCostSpec S O I} {Γ} (k : Nat) {n} (h : Nat.le (sp.cNat k) n) : Nat.le (astExprM sp (.nat (O := O) (Γ := Γ) k)) n := h
private theorem astExprM_none_nle {sp : AstCostSpec S O I} {Γ t} {n} (h : Nat.le sp.cNone n) : Nat.le (astExprM sp (.none (O := O) (Γ := Γ) (t := t))) n := h
private theorem astExprM_nil_nle {sp : AstCostSpec S O I} {Γ t} {n} (h : Nat.le sp.cNil n) : Nat.le (astExprM sp (.nil (O := O) (Γ := Γ) (t := t))) n := h
private theorem astExprM_op_nle {sp : AstCostSpec S O I} {Γ} (o : O.Op) (a : Expr O Γ (O.dom o)) {nc na n} (hc : Nat.le (sp.cOp o) nc) (ha : Nat.le (astExprM sp a) na) (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp (.op o a)) n := nat_add1_le hc ha hs
private theorem astExprM_not_nle {sp : AstCostSpec S O I} {Γ} (a : Expr O Γ .bool) {nc na n} (hc : Nat.le sp.cNot nc) (ha : Nat.le (astExprM sp a) na) (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp (.not a)) n := nat_add1_le hc ha hs
private theorem astExprM_fst_nle {sp : AstCostSpec S O I} {Γ t u} (a : Expr O Γ (.prod t u)) {nc na n} (hc : Nat.le sp.cFst nc) (ha : Nat.le (astExprM sp a) na) (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp (.fst a)) n := nat_add1_le hc ha hs
private theorem astExprM_snd_nle {sp : AstCostSpec S O I} {Γ t u} (a : Expr O Γ (.prod t u)) {nc na n} (hc : Nat.le sp.cSnd nc) (ha : Nat.le (astExprM sp a) na) (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp (.snd a)) n := nat_add1_le hc ha hs
private theorem astExprM_inl_nle {sp : AstCostSpec S O I} {Γ t u} (a : Expr O Γ t) {nc na n} (hc : Nat.le sp.cInl nc) (ha : Nat.le (astExprM sp a) na) (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp (.inl (u := u) a)) n := nat_add1_le hc ha hs
private theorem astExprM_inr_nle {sp : AstCostSpec S O I} {Γ t u} (a : Expr O Γ u) {nc na n} (hc : Nat.le sp.cInr nc) (ha : Nat.le (astExprM sp a) na) (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp (.inr (t := t) a)) n := nat_add1_le hc ha hs
private theorem astExprM_some_nle {sp : AstCostSpec S O I} {Γ t} (a : Expr O Γ t) {nc na n} (hc : Nat.le sp.cSome nc) (ha : Nat.le (astExprM sp a) na) (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp (.some a)) n := nat_add1_le hc ha hs
private theorem astExprM_len_nle {sp : AstCostSpec S O I} {Γ t} (a : Expr O Γ (.list t)) {nc na n} (hc : Nat.le sp.cLen nc) (ha : Nat.le (astExprM sp a) na) (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp (.len a)) n := nat_add1_le hc ha hs
private theorem astExprM_tconst_nle {sp : AstCostSpec S O I} {Γ t} (a : Expr O Γ t) {nc na n} (hc : Nat.le sp.cTconst nc) (ha : Nat.le (astExprM sp a) na) (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp (.tconst a)) n := nat_add1_le hc ha hs
private theorem astExprM_mulK_nle {sp : AstCostSpec S O I} {Γ} (k : Nat) (a : Expr O Γ .nat) {nc na n} (hc : Nat.le (sp.cMulK k) nc) (ha : Nat.le (astExprM sp a) na) (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp (.mulK k a)) n := nat_add1_le hc ha hs
private theorem astExprM_divK_nle {sp : AstCostSpec S O I} {Γ} (k : Nat) (a : Expr O Γ .nat) {nc na n} (hc : Nat.le (sp.cDivK k) nc) (ha : Nat.le (astExprM sp a) na) (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp (.divK k a)) n := nat_add1_le hc ha hs
private theorem astExprM_modK_nle {sp : AstCostSpec S O I} {Γ} (k : Nat) (a : Expr O Γ .nat) {nc na n} (hc : Nat.le (sp.cModK k) nc) (ha : Nat.le (astExprM sp a) na) (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp (.modK k a)) n := nat_add1_le hc ha hs
private theorem astExprM_add_nle {sp : AstCostSpec S O I} {Γ} (a b : Expr O Γ .nat) {nc na nb n} (hc : Nat.le sp.cAdd nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.add a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_sub_nle {sp : AstCostSpec S O I} {Γ} (a b : Expr O Γ .nat) {nc na nb n} (hc : Nat.le sp.cSub nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.sub a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_lt_nle {sp : AstCostSpec S O I} {Γ} (a b : Expr O Γ .nat) {nc na nb n} (hc : Nat.le sp.cLt nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.lt a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_eqN_nle {sp : AstCostSpec S O I} {Γ} (a b : Expr O Γ .nat) {nc na nb n} (hc : Nat.le sp.cEqN nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.eqN a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_and_nle {sp : AstCostSpec S O I} {Γ} (a b : Expr O Γ .bool) {nc na nb n} (hc : Nat.le sp.cAnd nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.and a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_pair_nle {sp : AstCostSpec S O I} {Γ t u} (a : Expr O Γ t) (b : Expr O Γ u) {nc na nb n} (hc : Nat.le sp.cPair nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.pair a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_cons_nle {sp : AstCostSpec S O I} {Γ t} (a : Expr O Γ t) (b : Expr O Γ (.list t)) {nc na nb n} (hc : Nat.le sp.cCons nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.cons a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_take_nle {sp : AstCostSpec S O I} {Γ t} (a : Expr O Γ .nat) (b : Expr O Γ (.list t)) {nc na nb n} (hc : Nat.le sp.cTake nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.take a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_tget_nle {sp : AstCostSpec S O I} {Γ t} (a : Expr O Γ (.tbl t)) (b : Expr O Γ .nat) {nc na nb n} (hc : Nat.le sp.cTget nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.tget a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_letE_nle {sp : AstCostSpec S O I} {Γ t u} (a : Expr O Γ t) (b : Expr O (t :: Γ) u) {nc na nb n} (hc : Nat.le sp.cLetE nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.letE a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_appendL_nle {sp : AstCostSpec S O I} {Γ t} (k : Nat) (a b : Expr O Γ (.list t)) {nc na nb n} (hc : Nat.le (sp.cAppendL k) nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.appendL k a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_findB_nle {sp : AstCostSpec S O I} {Γ t} (k : Nat) (a : Expr O Γ (.list t)) (b : Expr O (t :: Γ) .bool) {nc na nb n} (hc : Nat.le (sp.cFindB k) nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.findB k a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_anyB_nle {sp : AstCostSpec S O I} {Γ t} (k : Nat) (a : Expr O Γ (.list t)) (b : Expr O (t :: Γ) .bool) {nc na nb n} (hc : Nat.le (sp.cAnyB k) nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.anyB k a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_mapB_nle {sp : AstCostSpec S O I} {Γ t u} (k : Nat) (a : Expr O Γ (.list t)) (b : Expr O (t :: Γ) u) {nc na nb n} (hc : Nat.le (sp.cMapB k) nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.mapB k a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_ite_nle {sp : AstCostSpec S O I} {Γ t} (a : Expr O Γ .bool) (b c : Expr O Γ t) {nc na nb nd n} (hc : Nat.le sp.cIte nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hd : Nat.le (astExprM sp c) nd) (hs : Nat.le (Nat.add (Nat.add (Nat.add nc na) nb) nd) n) : Nat.le (astExprM sp (.ite a b c)) n := nat_add3_le hc ha hb hd hs
private theorem astExprM_caseOpt_nle {sp : AstCostSpec S O I} {Γ t u} (a : Expr O Γ (.opt t)) (b : Expr O Γ u) (c : Expr O (t :: Γ) u) {nc na nb nd n} (hc : Nat.le sp.cCaseOpt nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hd : Nat.le (astExprM sp c) nd) (hs : Nat.le (Nat.add (Nat.add (Nat.add nc na) nb) nd) n) : Nat.le (astExprM sp (.caseOpt a b c)) n := nat_add3_le hc ha hb hd hs
private theorem astExprM_caseSum_nle {sp : AstCostSpec S O I} {Γ t₁ t₂ u} (a : Expr O Γ (.sum t₁ t₂)) (b : Expr O (t₁ :: Γ) u) (c : Expr O (t₂ :: Γ) u) {nc na nb nd n} (hc : Nat.le sp.cCaseSum nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hd : Nat.le (astExprM sp c) nd) (hs : Nat.le (Nat.add (Nat.add (Nat.add nc na) nb) nd) n) : Nat.le (astExprM sp (.caseSum a b c)) n := nat_add3_le hc ha hb hd hs
private theorem astExprM_tset_nle {sp : AstCostSpec S O I} {Γ t} (a : Expr O Γ (.tbl t)) (b : Expr O Γ .nat) (c : Expr O Γ t) {nc na nb nd n} (hc : Nat.le sp.cTset nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hd : Nat.le (astExprM sp c) nd) (hs : Nat.le (Nat.add (Nat.add (Nat.add nc na) nb) nd) n) : Nat.le (astExprM sp (.tset a b c)) n := nat_add3_le hc ha hb hd hs
private theorem astExprM_foldrB_nle {sp : AstCostSpec S O I} {Γ t u} (k : Nat) (a : Expr O Γ (.list t)) (b : Expr O Γ u) (c : Expr O (t :: u :: Γ) u) {nc na nb nd n} (hc : Nat.le (sp.cFoldrB k) nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hd : Nat.le (astExprM sp c) nd) (hs : Nat.le (Nat.add (Nat.add (Nat.add nc na) nb) nd) n) : Nat.le (astExprM sp (.foldrB k a b c)) n := nat_add3_le hc ha hb hd hs

private theorem astCompM_ret_nle {sp : AstCostSpec S O I} {Γ t} (e : Expr O Γ t) {nc ne n} (hc : Nat.le sp.cRet nc) (he : Nat.le (astExprM sp e) ne) (hs : Nat.le (Nat.add nc ne) n) : Nat.le (astCompM sp (.ret e)) n := nat_add1_le hc he hs
private theorem astCompM_sample_nle {sp : AstCostSpec S O I} {Γ} (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s)) {nc ne n} (hc : Nat.le (sp.cSample s) nc) (he : Nat.le (astExprM sp e) ne) (hs : Nat.le (Nat.add nc ne) n) : Nat.le (astCompM sp (.sample s e)) n := nat_add1_le hc he hs
private theorem astCompM_query_nle {sp : AstCostSpec S O I} {Γ} (g : I.Tag) (e : Expr O Γ (I.dom g)) {nc ne n} (hc : Nat.le (sp.cQuery g) nc) (he : Nat.le (astExprM sp e) ne) (hs : Nat.le (Nat.add nc ne) n) : Nat.le (astCompM sp (.query g e)) n := nat_add1_le hc he hs
private theorem astCompM_bind_nle {sp : AstCostSpec S O I} {Γ t u} (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u) {nc n1 n2 n} (hc : Nat.le sp.cBind nc) (h1 : Nat.le (astCompM sp c) n1) (h2 : Nat.le (astCompM sp k) n2) (hs : Nat.le (Nat.add (Nat.add nc n1) n2) n) : Nat.le (astCompM sp (.bind c k)) n := nat_add2_le hc h1 h2 hs
private theorem astCompM_ite_nle {sp : AstCostSpec S O I} {Γ t} (e : Expr O Γ .bool) (c1 c2 : Comp O I Γ t) {nc ne n1 n2 n} (hc : Nat.le sp.cCIte nc) (he : Nat.le (astExprM sp e) ne) (h1 : Nat.le (astCompM sp c1) n1) (h2 : Nat.le (astCompM sp c2) n2) (hs : Nat.le (Nat.add (Nat.add (Nat.add nc ne) n1) n2) n) : Nat.le (astCompM sp (.ite e c1 c2)) n := nat_add3_le hc he h1 h2 hs
private theorem astCompM_caseOpt_nle {sp : AstCostSpec S O I} {Γ t u} (e : Expr O Γ (.opt t)) (c1 : Comp O I Γ u) (c2 : Comp O I (t :: Γ) u) {nc ne n1 n2 n} (hc : Nat.le sp.cCCaseOpt nc) (he : Nat.le (astExprM sp e) ne) (h1 : Nat.le (astCompM sp c1) n1) (h2 : Nat.le (astCompM sp c2) n2) (hs : Nat.le (Nat.add (Nat.add (Nat.add nc ne) n1) n2) n) : Nat.le (astCompM sp (.caseOpt e c1 c2)) n := nat_add3_le hc he h1 h2 hs
private theorem astCompM_caseSum_nle {sp : AstCostSpec S O I} {Γ t₁ t₂ u} (e : Expr O Γ (.sum t₁ t₂)) (c1 : Comp O I (t₁ :: Γ) u) (c2 : Comp O I (t₂ :: Γ) u) {nc ne n1 n2 n} (hc : Nat.le sp.cCCaseSum nc) (he : Nat.le (astExprM sp e) ne) (h1 : Nat.le (astCompM sp c1) n1) (h2 : Nat.le (astCompM sp c2) n2) (hs : Nat.le (Nat.add (Nat.add (Nat.add nc ne) n1) n2) n) : Nat.le (astCompM sp (.caseSum e c1 c2)) n := nat_add3_le hc he h1 h2 hs
private theorem astCompM_iter_nle {sp : AstCostSpec S O I} {Γ t} (k : Nat) (e : Expr O Γ t) (b : Comp O I (t :: Γ) t) {nc ne nb n} (hc : Nat.le (sp.cIter k) nc) (he : Nat.le (astExprM sp e) ne) (hb : Nat.le (astCompM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc ne) nb) n) : Nat.le (astCompM sp (.iter k e b)) n := nat_add2_le hc he hb hs
private theorem astCompM_findM_nle {sp : AstCostSpec S O I} {Γ t} (k : Nat) (e : Expr O Γ (.list t)) (b : Comp O I (t :: Γ) .bool) {nc ne nb n} (hc : Nat.le (sp.cFindM k) nc) (he : Nat.le (astExprM sp e) ne) (hb : Nat.le (astCompM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc ne) nb) n) : Nat.le (astCompM sp (.findM k e b)) n := nat_add2_le hc he hb hs
private theorem astCompM_anyM_nle {sp : AstCostSpec S O I} {Γ t} (k : Nat) (e : Expr O Γ (.list t)) (b : Comp O I (t :: Γ) .bool) {nc ne nb n} (hc : Nat.le (sp.cAnyM k) nc) (he : Nat.le (astExprM sp e) ne) (hb : Nat.le (astCompM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc ne) nb) n) : Nat.le (astCompM sp (.anyM k e b)) n := nat_add2_le hc he hb hs
private theorem astCompM_mapM_nle {sp : AstCostSpec S O I} {Γ t u} (k : Nat) (e : Expr O Γ (.list t)) (b : Comp O I (t :: Γ) u) {nc ne nb n} (hc : Nat.le (sp.cMapM k) nc) (he : Nat.le (astExprM sp e) ne) (hb : Nat.le (astCompM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc ne) nb) n) : Nat.le (astCompM sp (.mapM k e b)) n := nat_add2_le hc he hb hs
private theorem astCompM_consumeFirstM_nle {sp : AstCostSpec S O I} {Γ t} (k : Nat) (l : Expr O Γ (.list t)) (p : Comp O I (t :: Γ) .bool) (mk : Expr O (t :: Γ) t) {nc nl np nm n} (hc : Nat.le (sp.cConsumeFirstM k) nc) (hl : Nat.le (astExprM sp l) nl) (hp : Nat.le (astCompM sp p) np) (hm : Nat.le (astExprM sp mk) nm) (hs : Nat.le (Nat.add (Nat.add (Nat.add nc nl) np) nm) n) : Nat.le (astCompM sp (.consumeFirstM k l p mk)) n := nat_add3_le hc hl hp hm hs
private theorem astCompM_foldM_nle {sp : AstCostSpec S O I} {Γ t u} (k : Nat) (l : Expr O Γ (.list t)) (z : Expr O Γ u) (f : Comp O I (t :: u :: Γ) u) {nc nl nz nf n} (hc : Nat.le (sp.cFoldM k) nc) (hl : Nat.le (astExprM sp l) nl) (hz : Nat.le (astExprM sp z) nz) (hf : Nat.le (astCompM sp f) nf) (hs : Nat.le (Nat.add (Nat.add (Nat.add nc nl) nz) nf) n) : Nat.le (astCompM sp (.foldM k l z f)) n := nat_add3_le hc hl hz hf hs

end FastAstLemmas

private def flatCWeightSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (cOpFlat : O.Op → Nat) (cSFlat : I.smp.Samp → Nat) (cQFlat : I.Tag → Nat) : AstCostSpec S O I where
  cVar := 2604; cUnit := 1736; cBool := 1736; cNat := fun _ => 1736; cNone := 1736; cNil := 4774
  cOp := cOpFlat
  cNot := 8680; cFst := 9114; cSnd := 9114; cInl := 12152; cInr := 12152; cSome := 12152
  cLen := 7378; cTconst := 10850; cMulK := fun _ => 8680; cDivK := fun _ => 8680; cModK := fun _ => 8680
  cAdd := 14756; cSub := 14756; cLt := 15190; cEqN := 16926; cAnd := 14756
  cPair := 18228; cCons := 22568; cTake := 18662; cTget := 21700; cLetE := 2604
  cAppendL := fun _ => 26474; cFindB := fun _ => 25606; cAnyB := fun _ => 25606; cMapB := fun _ => 27776
  cIte := 7812; cCaseOpt := 14322; cCaseSum := 22134; cTset := 38192; cFoldrB := fun _ => 78554
  cRet := 0; cBind := 2604; cCIte := 7812; cCCaseOpt := 14322; cCCaseSum := 22134
  cSample := cSFlat; cQuery := cQFlat
  cIter := fun _ => 17360; cFindM := fun _ => 25606; cAnyM := fun _ => 25606; cMapM := fun _ => 27776
  cConsumeFirstM := fun _ => 176204; cFoldM := fun _ => 30814

private theorem cWeightSpec_eq_flat {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (opM opW : O.Op → Nat) (sW : I.smp.Samp → Nat) (qW : I.Tag → Nat)
    (cOpFlat : O.Op → Nat) (cSFlat : I.smp.Samp → Nat) (cQFlat : I.Tag → Nat)
    (hOp : ∀ o, 434 * opM o + opW o = cOpFlat o)
    (hS : ∀ s, 434 * sW s = cSFlat s) (hQ : ∀ g, 434 * qW g = cQFlat g) :
    cWeightSpec I opM opW sW qW = flatCWeightSpec I cOpFlat cSFlat cQFlat := by
  have h1 : (fun o => 434 * opM o + opW o) = cOpFlat := funext hOp
  have h2 : (fun s => 434 * sW s + 0) = cSFlat := funext fun s => by rw [Nat.add_zero, hS]
  have h3 : (fun g => 434 * qW g + 0) = cQFlat := funext fun g => by rw [Nat.add_zero, hQ]
  unfold cWeightSpec addSpec scaleSpec zipSpec macroLenSpec opWSpec flatCWeightSpec
  dsimp only []; rw [h1, h2, h3]

private def sharpPureOpCWBy (f : ReductionDsl.AtomicPureOp → Nat) : ReductionDsl.AtomicPureOp → Nat
  | .bytesLit w _ => if w.val == 66 then 172132 else 52926
  | .pbytesLit _ _ => 52926
  | .pu32Lit _ | .u8Lit _ | .u32Lit _ | .u64Lit _ | .bv128Lit _ | .bv256Lit _ | .bv512Lit _ => 47544
  | p => f p

private def sharpPureOpCW : ReductionDsl.AtomicPureOp → Nat :=
  sharpPureOpCWBy (fun p => 434 * TightAdviceSharp.sharpPureOpMacroLDyn p + TightAdviceSharp.sharpPureOpWCap p)

private def sharpSymOpCW : AtomicSymOp → Nat
  | .sessionKeyPairGen => 114576 | .aes256EncBlock | .aes256DecBlock => 140616
  | .aes256CbcDec => 157976 | .aes256CbcEnc | .sessionRootCreateChain => 166656
  | .chainStep => 170996 | .signalMsgVerifyMac => 197036 | .deriveMsgKeys => 214396
  | .signalMsgEncode => 296856 | .hmacSha256Op w => if w.val < 1024 then 227416 else 474796

private def sharpGrpOpCW : AtomicGroupOp → Nat
  | .ptBase => 84196 | .ptLam => 92876 | .ptIsZero => 110236
  | .ptDh => 131936 | .ptEq => 136276 | _ => 144956

private def sharpSpqrOpCW : AtomicSpqrKemOp → Nat
  | .spqrV1InitOp => 131936 | .kem768ValidPk => 153636
  | .kem768Decaps | .kem768Encaps2 | .spqrNegotiateInit => 197036
  | .spqrChainNextKey | .kem768FromSeed | .kem768Encaps1 | .spqrBraidRecv => 257796
  | .spqrBraidSend => 288176 | .spqrChainFromVn => 713496 | .spqrChainAddEpoch => 1247316

private theorem sharpPureOpCWBy_eq (f : ReductionDsl.AtomicPureOp → Nat)
    (h1 : ∀ bs, f (.bytesLit 66 bs) = 172132)
    (h2 : ∀ (w : ℕ+) bs, w.val ≠ 66 → f (.bytesLit w bs) = 52926)
    (h3 : ∀ w bs, f (.pbytesLit w bs) = 52926)
    (h4 : ∀ k, f (.pu32Lit k) = 47544) (h5 : ∀ v, f (.u8Lit v) = 47544)
    (h6 : ∀ v, f (.u32Lit v) = 47544) (h7 : ∀ v, f (.u64Lit v) = 47544)
    (h8 : ∀ v, f (.bv128Lit v) = 47544) (h9 : ∀ v, f (.bv256Lit v) = 47544)
    (h10 : ∀ v, f (.bv512Lit v) = 47544) (p : ReductionDsl.AtomicPureOp) :
    f p = sharpPureOpCWBy f p := by
  cases p with
  | bytesLit w bs =>
    by_cases h66 : w.val = 66
    · have hw : w = 66 := Subtype.ext h66
      subst hw; exact h1 bs
    · rw [h2 w bs h66]
      have hb : (w.val == 66) = false := beq_false_of_ne h66
      dsimp only [sharpPureOpCWBy]; rw [hb]; rfl
  | pbytesLit w bs => exact h3 w bs
  | pu32Lit k => exact h4 k
  | u8Lit v => exact h5 v
  | u32Lit v => exact h6 v
  | u64Lit v => exact h7 v
  | bv128Lit v => exact h8 v
  | bv256Lit v => exact h9 v
  | bv512Lit v => exact h10 v
  | _ => rfl

private theorem sharpPureOpCW_eq (p : ReductionDsl.AtomicPureOp) :
    434 * TightAdviceSharp.sharpPureOpMacroLDyn p + TightAdviceSharp.sharpPureOpWCap p =
      sharpPureOpCW p :=
  sharpPureOpCWBy_eq
    (fun p => 434 * TightAdviceSharp.sharpPureOpMacroLDyn p + TightAdviceSharp.sharpPureOpWCap p)
    (fun bs => by
      have h1 : TightAdviceSharp.sharpPureOpMacroLDyn (.bytesLit 66 bs) = 348 := rfl
      have h2 : TightAdviceSharp.sharpPureOpWCap (.bytesLit 66 bs) = 21100 := rfl
      rw [h1, h2])
    (fun w bs h66 => by
      have h1 : TightAdviceSharp.sharpPureOpMacroLDyn (.bytesLit w bs) = 106 := by
        unfold TightAdviceSharp.sharpPureOpMacroLDyn; split
        · rename_i heq; injection heq with hw; exact absurd (congrArg Subtype.val hw) h66
        · dsimp only [TightAdviceCore.pureOpLenTight, TightAdviceCore.isCompMFTbl0Op]; rfl
      have h2 : TightAdviceSharp.sharpPureOpWCap (.bytesLit w bs) = 6922 := by
        unfold TightAdviceSharp.sharpPureOpWCap; split
        · rename_i heq; injection heq with hw; exact absurd (congrArg Subtype.val hw) h66
        · dsimp only [TightAdviceCore.pureOpWTight]
      rw [h1, h2])
    (fun _ _ => by dsimp only [TightAdviceSharp.sharpPureOpMacroLDyn, TightAdviceSharp.sharpPureOpWCap,
      TightAdviceCore.pureOpLenTight, TightAdviceCore.pureOpWTight, TightAdviceCore.isCompMFTbl0Op]; rfl)
    (fun _ => by dsimp only [TightAdviceSharp.sharpPureOpMacroLDyn, TightAdviceSharp.sharpPureOpWCap,
      TightAdviceCore.pureOpLenTight, TightAdviceCore.pureOpWTight, TightAdviceCore.isCompMFTbl0Op]; rfl)
    (fun _ => by dsimp only [TightAdviceSharp.sharpPureOpMacroLDyn, TightAdviceSharp.sharpPureOpWCap,
      TightAdviceCore.pureOpLenTight, TightAdviceCore.pureOpWTight, TightAdviceCore.isCompMFTbl0Op]; rfl)
    (fun _ => by dsimp only [TightAdviceSharp.sharpPureOpMacroLDyn, TightAdviceSharp.sharpPureOpWCap,
      TightAdviceCore.pureOpLenTight, TightAdviceCore.pureOpWTight, TightAdviceCore.isCompMFTbl0Op]; rfl)
    (fun _ => by dsimp only [TightAdviceSharp.sharpPureOpMacroLDyn, TightAdviceSharp.sharpPureOpWCap,
      TightAdviceCore.pureOpLenTight, TightAdviceCore.pureOpWTight, TightAdviceCore.isCompMFTbl0Op]; rfl)
    (fun _ => by dsimp only [TightAdviceSharp.sharpPureOpMacroLDyn, TightAdviceSharp.sharpPureOpWCap,
      TightAdviceCore.pureOpLenTight, TightAdviceCore.pureOpWTight, TightAdviceCore.isCompMFTbl0Op]; rfl)
    (fun _ => by dsimp only [TightAdviceSharp.sharpPureOpMacroLDyn, TightAdviceSharp.sharpPureOpWCap,
      TightAdviceCore.pureOpLenTight, TightAdviceCore.pureOpWTight, TightAdviceCore.isCompMFTbl0Op]; rfl)
    (fun _ => by dsimp only [TightAdviceSharp.sharpPureOpMacroLDyn, TightAdviceSharp.sharpPureOpWCap,
      TightAdviceCore.pureOpLenTight, TightAdviceCore.pureOpWTight, TightAdviceCore.isCompMFTbl0Op]; rfl)
    p

private theorem sharpSymOpCW_eq (o : AtomicSymOp) :
    434 * (sessSymTagLenSharp o + 24) + 0 = sharpSymOpCW o := by
  cases o with
  | hmacSha256Op w => dsimp only [sharpSymOpCW, sessSymTagLenSharp]; split <;> rfl
  | _ => dsimp only [sharpSymOpCW, sessSymTagLenSharp]

private theorem sharpGrpOpCW_eq (o : AtomicGroupOp) :
    434 * (sessGrpTagLenSharp o + 24) + 0 = sharpGrpOpCW o := by
  cases o <;> dsimp only [sharpGrpOpCW, sessGrpTagLenSharp]

private theorem sharpSpqrOpCW_eq (o : AtomicSpqrKemOp) :
    434 * (sessSpqrTagLenSharp o + 24) + 0 = sharpSpqrOpCW o := by
  cases o <;> dsimp only [sharpSpqrOpCW, sessSpqrTagLenSharp]

private theorem cw_c224 : 434 * 224 + 0 = 97216 := rfl
private theorem cw_c274 : 434 * 274 + 0 = 118916 := rfl
private theorem cw_c324 : 434 * 324 + 0 = 140616 := rfl
private theorem cw_s212 : 434 * 212 = 92008 := rfl
private theorem cw_s87 : 434 * 87 = 37758 := rfl
private theorem cw_pt262 : 434 * (250 + 12) = 113708 := rfl

section FastAstMeta
open Lean Meta Elab Tactic
open Compile.Auto.AstTactic (AstM MetricKind canHoist combineMax2 decKnownBool? evalNat?
  exprCtorMeta? hoistProof initAstState mkLeRefl natLit? normForOmega parseMetricApp unfoldHeadOne?
  whnfNatLit? withBranchArity withLatestCtx)

private meta def wrapHoistedLet (hoisted : Array (FVarId × Name × Lean.Expr × Lean.Expr)) (body : Lean.Expr) : Lean.Expr :=
  if hoisted.isEmpty then body
  else Id.run do
    let allFVars := hoisted.map fun (fvId, _, _, _) => mkFVar fvId
    let mut acc := body.abstract allFVars
    let n := hoisted.size
    for idx in [:n] do
      let k := n - 1 - idx; let (_, nm, prop, prf) := hoisted[k]!
      acc := Lean.Expr.letE nm prop (prf.abstractRange k allFVars) acc true
    return acc

private meta def mkNleProp (a b : Lean.Expr) : Lean.Expr := mkApp2 (mkConst ``Nat.le) a b
private meta def mkNleBle (a b : Nat) : Lean.Expr :=
  mkApp3 (mkConst ``nat_nle_of_ble) (mkRawNatLit a) (mkRawNatLit b)
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
private meta def mkNAdd (a b : Lean.Expr) : Lean.Expr := mkApp2 (mkConst ``Nat.add) a b

private meta def combineNAdd2 (e1 e2 : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  match natLit? e1, natLit? e2 with
  | some n1, some n2 => let s := mkRawNatLit (n1 + n2); return (s, mkLeRefl s)
  | some 0, none => return (e2, mkApp (mkConst ``nat_nle_zero_add) e2)
  | none, some 0 => return (e1, mkApp (mkConst ``nat_nle_add_zero) e1)
  | _, _ => let s := mkNAdd e1 e2; return (s, mkLeRefl s)

private meta def combineNAdd3 (c a b : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  match natLit? c, natLit? a, natLit? b with
  | some nc, some na, some nb => let s := mkRawNatLit (nc + na + nb); return (s, mkLeRefl s)
  | _, _, _ =>
      let (ab, hab) ← combineNAdd2 c a; let (res, hres) ← combineNAdd2 ab b
      return (res, mkAppN (mkConst ``nat_nle_trans) #[mkNAdd (mkNAdd c a) b, mkNAdd ab b, res,
        mkAppN (mkConst ``nat_nle_add_right) #[mkNAdd c a, ab, hab, b], hres])

private meta def combineNAdd4 (c a b d : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  match natLit? c, natLit? a, natLit? b, natLit? d with
  | some nc, some na, some nb, some nd => let s := mkRawNatLit (nc + na + nb + nd); return (s, mkLeRefl s)
  | _, _, _, _ =>
      let (cab, hcab) ← combineNAdd3 c a b; let (res, hres) ← combineNAdd2 cab d
      return (res, mkAppN (mkConst ``nat_nle_trans) #[mkNAdd (mkNAdd (mkNAdd c a) b) d, mkNAdd cab d, res,
        mkAppN (mkConst ``nat_nle_add_right) #[mkNAdd (mkNAdd c a) b, cab, hcab, d], hres])

private meta def evalSpecFieldFast (sp : Lean.Expr) (projName : Name) (extraArg? : Option Lean.Expr := none) :
    AstM (Lean.Expr × Lean.Expr) := do
  let base ← mkAppM projName #[sp]
  let cExpr := match extraArg? with | some a => mkApp base a | none => base
  if let some hit := (← get).costMemo.get? cExpr then return hit
  if let some hit := (← get).localBounds.get? cExpr then
    modify fun s => { s with costMemo := s.costMemo.insert cExpr hit }; return hit
  let mkLit (n : Nat) : AstM (Lean.Expr × Lean.Expr) := do
    let l := mkRawNatLit n
    if (projName == ``AstCostSpec.cOp || projName == ``AstCostSpec.cNat ||
        projName == ``AstCostSpec.cSample || projName == ``AstCostSpec.cQuery) && (← canHoist cExpr) then
      let fv ← hoistProof (mkNleProp cExpr l) (mkLeRefl l)
      return (l, fv)
    return (l, mkLeRefl l)
  let res ← do
    if let some n ← evalNat? cExpr then mkLit n
    else
      let projHit? ← match cExpr with
        | .app projFn arg => do
            let projW ← withTransparency .default (whnf projFn)
            let wProj := (mkApp projW arg).headBeta
            pure ((← get).localBounds.get? wProj)
        | _ => pure none
      if let some hit := projHit? then pure hit
      else
        let w ← withTransparency .default (whnf cExpr)
        if let some n := natLit? w then mkLit n
        else if let some hit := (← get).localBounds.get? w then pure hit
        else
          try
            let (r, _) ← dsimp w (← Simp.mkContext)
            if let some n := natLit? r then mkLit n
            else if let some hit := (← get).localBounds.get? r then pure hit
            else pure (r, mkLeRefl r)
          catch _ => pure (w, mkLeRefl w)
  modify fun s => { s with costMemo := s.costMemo.insert cExpr res }
  return res

private meta def exprMCtorLem? : Name → Option Name
  | ``ReductionDsl.Expr.op => some ``astExprM_op_nle | ``ReductionDsl.Expr.not => some ``astExprM_not_nle
  | ``ReductionDsl.Expr.fst => some ``astExprM_fst_nle | ``ReductionDsl.Expr.snd => some ``astExprM_snd_nle
  | ``ReductionDsl.Expr.inl => some ``astExprM_inl_nle | ``ReductionDsl.Expr.inr => some ``astExprM_inr_nle
  | ``ReductionDsl.Expr.some => some ``astExprM_some_nle | ``ReductionDsl.Expr.len => some ``astExprM_len_nle
  | ``ReductionDsl.Expr.tconst => some ``astExprM_tconst_nle | ``ReductionDsl.Expr.mulK => some ``astExprM_mulK_nle
  | ``ReductionDsl.Expr.divK => some ``astExprM_divK_nle | ``ReductionDsl.Expr.modK => some ``astExprM_modK_nle
  | ``ReductionDsl.Expr.add => some ``astExprM_add_nle | ``ReductionDsl.Expr.sub => some ``astExprM_sub_nle
  | ``ReductionDsl.Expr.lt => some ``astExprM_lt_nle | ``ReductionDsl.Expr.eqN => some ``astExprM_eqN_nle
  | ``ReductionDsl.Expr.and => some ``astExprM_and_nle | ``ReductionDsl.Expr.pair => some ``astExprM_pair_nle
  | ``ReductionDsl.Expr.cons => some ``astExprM_cons_nle | ``ReductionDsl.Expr.take => some ``astExprM_take_nle
  | ``ReductionDsl.Expr.tget => some ``astExprM_tget_nle | ``ReductionDsl.Expr.letE => some ``astExprM_letE_nle
  | ``ReductionDsl.Expr.appendL => some ``astExprM_appendL_nle | ``ReductionDsl.Expr.findB => some ``astExprM_findB_nle
  | ``ReductionDsl.Expr.anyB => some ``astExprM_anyB_nle | ``ReductionDsl.Expr.mapB => some ``astExprM_mapB_nle
  | ``ReductionDsl.Expr.ite => some ``astExprM_ite_nle | ``ReductionDsl.Expr.caseOpt => some ``astExprM_caseOpt_nle
  | ``ReductionDsl.Expr.caseSum => some ``astExprM_caseSum_nle | ``ReductionDsl.Expr.tset => some ``astExprM_tset_nle
  | ``ReductionDsl.Expr.foldrB => some ``astExprM_foldrB_nle | _ => none

private meta def getIndElimInfo?' (nm : Name) (args : Array Lean.Expr) :
    MetaM (Option (InductiveVal × Bool × Nat × Nat × Nat × Nat)) := do
  let sfx := nm.getString!
  if sfx != "casesOn" && sfx != "rec" then return none
  let isRec := sfx == "rec"
  let some (.inductInfo indInfo) := (← getEnv).find? nm.getPrefix | return none
  let numParams := indInfo.numParams; let numMinors := indInfo.ctors.length
  if (!isRec || !indInfo.isRec) && indInfo.numIndices == 0 && numMinors ≥ 1 &&
      args.size == numParams + 1 + numMinors + 1 then
    return some (indInfo, isRec, numParams, numMinors,
      if isRec then numParams + 1 + numMinors else numParams + 1,
      if isRec then numParams + 1 else numParams + 2)
  return none

private meta def mkIndElimProof' (fn : Lean.Expr) (nm : Name) (args : Array Lean.Expr)
    (isRec : Bool) (numParams majorIdx : Nat) (motive : Lean.Expr) (prfMinors : Array Lean.Expr) : Lean.Expr :=
  let lvls := fn.constLevels!
  let lvlsProp := if lvls.isEmpty then lvls else Level.zero :: lvls.tail!
  mkAppN (mkConst nm lvlsProp) ((args[:numParams].toArray).push motive ++
    if isRec then prfMinors.push args[majorIdx]! else #[args[majorIdx]!] ++ prfMinors)

private meta def abstractFVars' (fvs : Array (FVarId × Name × Lean.Expr)) (e : Lean.Expr) : Lean.Expr :=
  fvs.reverse.foldl (init := e) fun acc (fvId, bName, bTy) => Lean.Expr.lam bName bTy (acc.abstract #[mkFVar fvId]) .default

private meta def mkDirectExpr (lvls : List Level) (lem : Name) (hdr : Array Lean.Expr) (sp : Lean.Expr) (ctorArgs natArgs prfArgs : Array Lean.Expr) : Lean.Expr :=
  mkAppN (mkConst lem lvls) (hdr[:5].toArray ++ #[sp] ++ ctorArgs[2:].toArray ++ natArgs ++ prfArgs)
private meta def mkDirectComp (lvls : List Level) (lem : Name) (hdr : Array Lean.Expr) (sp : Lean.Expr) (ctorArgs natArgs prfArgs : Array Lean.Expr) : Lean.Expr :=
  mkAppN (mkConst lem lvls) (hdr[:5].toArray ++ #[sp] ++ ctorArgs[5:].toArray ++ natArgs ++ prfArgs)

private meta partial def fastSynthMetric (lvls : List Level) (k : MetricKind) (ast : Lean.Expr) :
    AstM (Lean.Expr × Lean.Expr) := withLatestCtx do
  modify fun s => { s with visitCount := s.visitCount + 1 }
  let ast := ast.consumeMData; let key := k.memoKey ast
  if let some hit := (← get).memo.get? key then return hit
  if !(← get).localBounds.isEmpty then
    if let some hit := (← get).localBounds.get? (← k.mkAppOn ast) then return hit
  if let some headNm := ast.getAppFn.constName? then
    if let some cands := (← get).localPolyBounds.get? headNm then
      let mApp ← k.mkAppOn ast
      for (hypExpr, isEq) in cands do
        let saved ← Meta.saveState
        let matched? ← do
          let (mvars, _, body) ← forallMetaTelescopeReducing (← inferType hypExpr)
          let (lhs, rhs) := if isEq then (body.getArg! 1, body.getArg! 2) else (body.getArg! 2, body.getArg! 3)
          if ← withTransparency .reducible (isDefEq lhs mApp) then
            if ← mvars.allM (·.mvarId!.isAssigned) then
              let prf0 ← instantiateMVars (mkAppN hypExpr mvars)
              let prf ← if isEq then mkAppM ``Nat.le_of_eq #[prf0] else pure prf0
              pure (some (← instantiateMVars rhs, prf))
            else pure none
          else pure none
        if let some (rhs', prf) := matched? then
          let rFn := rhs'.getAppFn; let rArgs := rhs'.getAppArgs
          let sub? : Option (MetricKind × Lean.Expr) :=
            if rArgs.size ≥ 9 then
              let h := rArgs[0:5].toArray; let sp := rArgs[5]!; let sub := rArgs.back!
              if rFn.isConstOf ``astExprM then some (.exprM h sp, sub)
              else if rFn.isConstOf ``astCompM then some (.compM h sp, sub) else none
            else none
          if let some (kSub, astSub) := sub? then
            let (bSub, prfSub) ← fastSynthMetric rFn.constLevels! kSub astSub
            return ← withLatestCtx do return (bSub, ← mkAppM ``Nat.le_trans #[prf, prfSub])
          return (rhs', prf)
        else saved.restore
  let letParts? : Option (Lean.Expr × Lean.Expr × Lean.Expr) :=
    if ast.isLet then some (ast.letValue!.consumeMData, ast.letType!.consumeMData, ast.letBody!.instantiate1 ast.letValue!)
    else if ast.isAppOfArity ``letFun 4 then
      let val := (ast.getArg! 2).consumeMData; some (val, (ast.getArg! 0).consumeMData, (mkApp (ast.getArg! 3) val).headBeta)
    else none
  if let some (val, valTy, body) := letParts? then
    let vArgs := valTy.getAppArgs
    let valKind? : Option MetricKind ←
      if valTy.isAppOfArity ``ReductionDsl.Expr 4 then pure (if ← withTransparency .reducible (isDefEq vArgs[1]! k.header[1]!) then some k.toExprKind else none)
      else if k.isComp && valTy.isAppOfArity ``ReductionDsl.Comp 7 then
        if (← withTransparency .reducible (isDefEq vArgs[1]! k.header[1]!)) && (← withTransparency .reducible (isDefEq vArgs[4]! k.header[4]!)) then pure (some k) else pure none
      else pure none
    if let some vk := valKind? then
      if ((← get).memo.get? (vk.memoKey val)).isNone && (← canHoist val) then
        let v0 := (← get).visitCount; let (vb, vPrf) ← fastSynthMetric lvls vk val
        if (← get).visitCount - v0 ≥ 16 then
          let fv ← withLatestCtx (do hoistProof (mkNleProp (← vk.mkAppOn val) vb) vPrf)
          modify fun s => { s with memo := s.memo.insert (vk.memoKey val) (vb, fv) }
    return ← fastSynthMetric lvls k body
  let fn := ast.getAppFn; let args := ast.getAppArgs
  if fn.isConstOf ``ReductionDsl.Expr.renameM || fn.isConstOf ``ReductionDsl.Comp.renameM then
    let (rDelta, rFn, inner) := (args[args.size - 4]!, args[args.size - 3]!, args[args.size - 1]!)
    let (b, h) ← fastSynthMetric lvls k inner
    return ← withLatestCtx do
      let pfx := k.header[:5].toArray.map some; let tail := #[none, some rDelta, some rFn, none, some inner, some b, some h]
      let prf ← match k with
        | .exprM _ sp => mkAppOptM ``astExprM_renameM_le (pfx ++ #[some sp] ++ tail)
        | .compM _ sp => mkAppOptM ``astCompM_renameM_le (pfx ++ #[some sp] ++ tail)
        | _ => unreachable!
      return (b, prf)
  if fn.isConstOf ``ite && args.size == 5 then
    match ← decKnownBool? args[2]! with
    | some true => return ← fastSynthMetric lvls k args[3]! | some false => return ← fastSynthMetric lvls k args[4]! | none => pure ()
  if fn.isConstOf ``dite && args.size == 5 then
    if (← decKnownBool? args[2]!).isSome then
      if let some ast' ← unfoldDefinition? ast then
        let ast'' ← withTransparency .default (whnfCore ast')
        if ast'' != ast then return ← fastSynthMetric lvls k ast''
  if fn.isConstOf ``cond && args.size == 4 then
    let cWhnf ← withTransparency .default (whnf args[1]!)
    if cWhnf.isConstOf ``Bool.true then return ← fastSynthMetric lvls k args[2]!
    if cWhnf.isConstOf ``Bool.false then return ← fastSynthMetric lvls k args[3]!
  if fn.isConstOf ``ite || fn.isConstOf ``dite || fn.isConstOf ``cond ||
      (fn.constName?.map (fun n => n.getString! == "casesOn" || n.getString! == "rec") |>.getD false) then
    let astReduced ← withTransparency .default (whnfCore ast)
    if astReduced != ast then return ← fastSynthMetric lvls k astReduced
  let synthBranch2 (lem : Name) (tyPfx midArgs : Array Lean.Expr) (a1 a2 : Lean.Expr) (ar1 ar2 : Nat) : AstM (Lean.Expr × Lean.Expr) := do
    let (b1, h1) ← if ar1 == 0 then fastSynthMetric lvls k a1 else withBranchArity ar1 a1 (fastSynthMetric lvls k)
    let (b2, h2) ← if ar2 == 0 then fastSynthMetric lvls k a2 else withBranchArity ar2 a2 (fastSynthMetric lvls k)
    withLatestCtx do
      let astTy ← inferType ast
      let fLam ← withLocalDeclD `_x astTy fun x => do mkLambdaFVars #[x] (← k.mkAppOn x)
      let (bm, hm1, hm2) ← combineMax2 b1 b2
      return (bm, ← mkAppOptM lem ((tyPfx ++ #[astTy, fLam] ++ midArgs ++ #[a1, a2, b1, b2, bm, h1, h2, hm1, hm2]).map some))
  if fn.isConstOf ``ite && args.size == 5 then return ← synthBranch2 ``metric_ite_le #[] #[args[1]!, args[2]!] args[3]! args[4]! 0 0
  if fn.isConstOf ``dite && args.size == 5 then return ← synthBranch2 ``metric_dite_le #[] #[args[1]!, args[2]!] args[3]! args[4]! 1 1
  if fn.isConstOf ``cond && args.size == 4 then return ← synthBranch2 ``metric_cond_le #[] #[args[1]!] args[2]! args[3]! 0 0
  if fn.isConstOf ``Bool.casesOn && args.size == 4 then
    let mWhnf ← withTransparency .reducible (whnf args[1]!)
    if mWhnf.isConstOf ``Bool.false then return ← fastSynthMetric lvls k args[2]!
    if mWhnf.isConstOf ``Bool.true then return ← fastSynthMetric lvls k args[3]!
    return ← synthBranch2 ``metric_bool_casesOn_le #[] #[args[1]!] args[2]! args[3]! 0 0
  if fn.isConstOf ``Option.casesOn && args.size == 5 then
    let mWhnf ← withTransparency .reducible (whnf args[2]!)
    if mWhnf.isAppOf ``Option.none then return ← fastSynthMetric lvls k args[3]!
    if mWhnf.isAppOfArity ``Option.some 2 then return ← fastSynthMetric lvls k (mkApp args[4]! (mWhnf.getArg! 1)).headBeta
    return ← synthBranch2 ``metric_option_casesOn_le #[args[0]!] #[args[2]!] args[3]! args[4]! 0 1
  if fn.isConstOf ``Sum.casesOn && args.size == 6 then
    return ← synthBranch2 ``metric_sum_casesOn_le #[args[0]!, args[1]!] #[args[3]!] args[4]! args[5]! 1 1
  if let some nm := fn.constName? then
    if let some (indInfo, isRec, numParams, numMinors, majorIdx, minorStart) ← getIndElimInfo?' nm args then
      let major := args[majorIdx]!
      let majorWhnf ← withTransparency .reducible (whnf major)
      if majorWhnf != major then
        let ast' ← withTransparency .default (whnfCore (mkAppN fn (args.set! majorIdx majorWhnf)))
        if ast' != ast then return ← fastSynthMetric lvls k ast'
      let majorTy ← inferType major; let env ← getEnv
      let mut branchRes : Array (Nat × Lean.Expr × Lean.Expr) := #[]
      for i in [:numMinors] do
        let numFields := match env.find? indInfo.ctors[i]! with | some (.ctorInfo ci) => ci.numFields | _ => 0
        let (b, hLam) ← withBranchArity numFields args[minorStart + i]! (fastSynthMetric lvls k)
        branchRes := branchRes.push (numFields, b, hLam)
      return ← withLatestCtx do
        let mut bm := branchRes[0]!.2.1; let mut branchHles : Array Lean.Expr := #[mkLeRefl bm]
        for i in [1:branchRes.size] do
          let (bm', hm1, hm2) ← combineMax2 bm branchRes[i]!.2.1
          if bm' == bm then branchHles := branchHles.push hm2
          else branchHles := (← branchHles.mapM fun hPrev => mkAppM ``Nat.le_trans #[hPrev, hm1]).push hm2
          bm := bm'
        let motive ← withLocalDeclD `_v majorTy fun v => do mkLambdaFVars #[v] (mkNleProp (← k.mkAppOn (mkAppN fn (args.set! majorIdx v))) bm)
        let mut prfMinors : Array Lean.Expr := #[]
        for i in [:branchRes.size] do
          let (numFields, b, hLam) := branchRes[i]!
          let hle := match natLit? b, natLit? bm with | some nb, some nmVal => mkNleBle nb nmVal | _, _ => if b == bm then mkLeRefl b else branchHles[i]!
          let mut cur := hLam; let mut fvs : Array (FVarId × Name × Lean.Expr) := #[]
          for _ in [:numFields] do
            let fvId ← mkFreshFVarId; fvs := fvs.push (fvId, cur.bindingName!, cur.bindingDomain!); cur := cur.bindingBody!.instantiate1 (mkFVar fvId)
          let h' ← withLCtx (fvs.foldl (init := ← getLCtx) fun lc (id, n, t) => lc.mkLocalDecl id n t) (← getLocalInstances) (mkAppM ``Nat.le_trans #[cur, hle])
          prfMinors := prfMinors.push (abstractFVars' fvs h')
        return (bm, mkIndElimProof' fn nm args isRec numParams majorIdx motive prfMinors)
  let sp := k.specForNode; let hdr := k.header
  let evalLeaf (lem projNm : Name) (extraArg? : Option Lean.Expr := none) : AstM (Lean.Expr × Lean.Expr) := do
    let (nc, hc) ← evalSpecFieldFast sp projNm extraArg?; return (nc, mkDirectExpr lvls lem hdr sp args #[nc] #[hc])
  match fn.constName? with
  | some ``ReductionDsl.Expr.var => return ← evalLeaf ``astExprM_var_nle ``AstCostSpec.cVar
  | some ``ReductionDsl.Expr.unit => return ← evalLeaf ``astExprM_unit_nle ``AstCostSpec.cUnit
  | some ``ReductionDsl.Expr.bool => return ← evalLeaf ``astExprM_bool_nle ``AstCostSpec.cBool
  | some ``ReductionDsl.Expr.nat => return ← evalLeaf ``astExprM_nat_nle ``AstCostSpec.cNat (some args.back!)
  | some ``ReductionDsl.Expr.none => return ← evalLeaf ``astExprM_none_nle ``AstCostSpec.cNone
  | some ``ReductionDsl.Expr.nil => return ← evalLeaf ``astExprM_nil_nle ``AstCostSpec.cNil
  | some nm =>
      if let some (projNm, _, extraArg?, children) := exprCtorMeta? nm args then
        let (nc, hc) ← evalSpecFieldFast sp projNm extraArg?; let ek := k.toExprKind
        let some lem := exprMCtorLem? nm | unreachable!
        match children.size with
        | 1 => let (n1, h1) ← fastSynthMetric lvls ek children[0]!; return ← withLatestCtx do
            let (ntot, hs) ← combineNAdd2 nc n1; return (ntot, mkDirectExpr lvls lem hdr sp args #[nc, n1, ntot] #[hc, h1, hs])
        | 2 => let (n1, h1) ← fastSynthMetric lvls ek children[0]!; let (n2, h2) ← fastSynthMetric lvls ek children[1]!; return ← withLatestCtx do
            let (ntot, hs) ← combineNAdd3 nc n1 n2; return (ntot, mkDirectExpr lvls lem hdr sp args #[nc, n1, n2, ntot] #[hc, h1, h2, hs])
        | 3 => let (n1, h1) ← fastSynthMetric lvls ek children[0]!; let (n2, h2) ← fastSynthMetric lvls ek children[1]!; let (n3, h3) ← fastSynthMetric lvls ek children[2]!; return ← withLatestCtx do
            let (ntot, hs) ← combineNAdd4 nc n1 n2 n3; return (ntot, mkDirectExpr lvls lem hdr sp args #[nc, n1, n2, n3, ntot] #[hc, h1, h2, h3, hs])
        | _ => unreachable!
      let a (i : Nat) := args[args.size - i]!
      match nm with
      | ``ReductionDsl.Comp.ret | ``ReductionDsl.Comp.sample | ``ReductionDsl.Comp.query =>
          let (projNm, lemM, extra?) := match nm with
            | ``ReductionDsl.Comp.ret => (``AstCostSpec.cRet, ``astCompM_ret_nle, none)
            | ``ReductionDsl.Comp.sample => (``AstCostSpec.cSample, ``astCompM_sample_nle, some (a 2))
            | _ => (``AstCostSpec.cQuery, ``astCompM_query_nle, some (a 2))
          let (nc, hc) ← evalSpecFieldFast sp projNm extra?; let (ne, he) ← fastSynthMetric lvls k.toExprKind (a 1)
          return ← withLatestCtx do let (ntot, hs) ← combineNAdd2 nc ne; return (ntot, mkDirectComp lvls lemM hdr sp args #[nc, ne, ntot] #[hc, he, hs])
      | ``ReductionDsl.Comp.bind =>
          let (nc, hc) ← evalSpecFieldFast sp ``AstCostSpec.cBind
          let (n1, h1) ← fastSynthMetric lvls k (a 2); let (n2, h2) ← fastSynthMetric lvls k (a 1)
          return ← withLatestCtx do let (ntot, hs) ← combineNAdd3 nc n1 n2; return (ntot, mkDirectComp lvls ``astCompM_bind_nle hdr sp args #[nc, n1, n2, ntot] #[hc, h1, h2, hs])
      | ``ReductionDsl.Comp.ite | ``ReductionDsl.Comp.caseOpt | ``ReductionDsl.Comp.caseSum =>
          let (e, c1, c2) := (a 3, a 2, a 1)
          let (projNm, lemM) := match nm with
            | ``ReductionDsl.Comp.ite => (``AstCostSpec.cCIte, ``astCompM_ite_nle)
            | ``ReductionDsl.Comp.caseOpt => (``AstCostSpec.cCCaseOpt, ``astCompM_caseOpt_nle)
            | _ => (``AstCostSpec.cCCaseSum, ``astCompM_caseSum_nle)
          let (nk, hk) ← evalSpecFieldFast sp projNm; let (ne, he) ← fastSynthMetric lvls k.toExprKind e
          let (n1, h1) ← fastSynthMetric lvls k c1; let (n2, h2) ← fastSynthMetric lvls k c2
          return ← withLatestCtx do let (ntot, hs) ← combineNAdd4 nk ne n1 n2; return (ntot, mkDirectComp lvls lemM hdr sp args #[nk, ne, n1, n2, ntot] #[hk, he, h1, h2, hs])
      | ``ReductionDsl.Comp.iter | ``ReductionDsl.Comp.findM | ``ReductionDsl.Comp.anyM | ``ReductionDsl.Comp.mapM =>
          let (kArg, e, b) := (a 3, a 2, a 1)
          let (projNm, lemM) := match nm with
            | ``ReductionDsl.Comp.iter => (``AstCostSpec.cIter, ``astCompM_iter_nle)
            | ``ReductionDsl.Comp.findM => (``AstCostSpec.cFindM, ``astCompM_findM_nle)
            | ``ReductionDsl.Comp.anyM => (``AstCostSpec.cAnyM, ``astCompM_anyM_nle)
            | _ => (``AstCostSpec.cMapM, ``astCompM_mapM_nle)
          let (nk, hk) ← evalSpecFieldFast sp projNm (some kArg); let (ne, he) ← fastSynthMetric lvls k.toExprKind e
          let (nb, hb) ← fastSynthMetric lvls k b
          return ← withLatestCtx do let (ntot, hs) ← combineNAdd3 nk ne nb; return (ntot, mkDirectComp lvls lemM hdr sp args #[nk, ne, nb, ntot] #[hk, he, hb, hs])
      | ``ReductionDsl.Comp.consumeFirstM | ``ReductionDsl.Comp.foldM =>
          let isCfm := nm == ``ReductionDsl.Comp.consumeFirstM
          let (kArg, l, x2, x3) := (a 4, a 3, a 2, a 1)
          let (projNm, lemM, e2, cArg) :=
            if isCfm then (``AstCostSpec.cConsumeFirstM, ``astCompM_consumeFirstM_nle, x3, x2)
            else (``AstCostSpec.cFoldM, ``astCompM_foldM_nle, x2, x3)
          let (nk, hk) ← evalSpecFieldFast sp projNm (some kArg); let (nl, hl) ← fastSynthMetric lvls k.toExprKind l
          let (ne2, he2) ← fastSynthMetric lvls k.toExprKind e2; let (nc, hc) ← fastSynthMetric lvls k cArg
          return ← withLatestCtx do
            let (ntot, hs) ← if isCfm then combineNAdd4 nk nl nc ne2 else combineNAdd4 nk nl ne2 nc
            let nats := if isCfm then #[nk, nl, nc, ne2, ntot] else #[nk, nl, ne2, nc, ntot]
            let mid := if isCfm then #[hk, hl, hc, he2, hs] else #[hk, hl, he2, hc, hs]
            return (ntot, mkDirectComp lvls lemM hdr sp args nats mid)
      | _ => pure ()
  | none => pure ()
  if let some ast' ← unfoldHeadOne? ast then
    let v0 := (← get).visitCount; let (b, prf) ← fastSynthMetric lvls k ast'
    if (← get).visitCount - v0 ≥ 32 && (← canHoist ast) then
      let fv ← withLatestCtx (do hoistProof (mkNleProp (← k.mkAppOn ast) b) prf)
      modify fun s => { s with memo := s.memo.insert key (b, fv) }; return (b, fv)
    return (b, prf)
  let mApp ← k.mkAppOn ast; return (mApp, mkLeRefl mApp)

private meta partial def fastSynthLhs (lhs : Lean.Expr) : AstM (Lean.Expr × Lean.Expr) := withLatestCtx do
  let lhs := lhs.consumeMData
  if lhs.isAppOfArity ``HAdd.hAdd 6 then
    let (na, ha) ← fastSynthLhs (lhs.getArg! 4); let (nb, hb) ← fastSynthLhs (lhs.getArg! 5)
    return ← withLatestCtx do
      let (ntot, hs) ← combineNAdd2 na nb
      return (ntot, mkAppN (mkConst ``nat_nle_trans) #[mkNAdd (lhs.getArg! 4) (lhs.getArg! 5), mkNAdd na nb, ntot,
        mkAppN (mkConst ``nat_nle_add) #[lhs.getArg! 4, na, lhs.getArg! 5, nb, ha, hb], hs])
  if let some (mk, ast) ← parseMetricApp lhs none then return ← fastSynthMetric lhs.getAppFn.constLevels! mk ast
  if let some n ← whnfNatLit? lhs then let lit := mkRawNatLit n; return (lit, mkLeRefl lit)
  return (lhs, mkLeRefl lhs)

private meta def runFastAst : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let ty0 := (← instantiateMVars (← g.getType)).consumeMData
    let ty ← if ty0.isAppOfArity ``LE.le 4 then pure ty0 else pure (← whnfR ty0).consumeMData
    let (lhs, rhs) := (ty.getArg! 2, ty.getArg! 3)
    let ((b, prf), st) ← (fastSynthLhs lhs).run (← initAstState g)
    let closed ← withLCtx st.hoistLCtx (← getLocalInstances) do
      match (← whnfNatLit? b), (← whnfNatLit? rhs) with
      | some nb, some nr =>
          if nb ≤ nr then
            g.assign (wrapHoistedLet st.hoisted (mkAppN (mkConst ``nat_nle_trans) #[lhs, b, rhs, prf, mkNleBle nb nr]))
            return true
          throwError "fast_ast: bound {nb} > {nr}"
      | _, _ => return false
    if closed then setGoals []; return
    let bNorm ← normForOmega b
    let m ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[bNorm, rhs])
    g.assign (wrapHoistedLet st.hoisted (← withLCtx st.hoistLCtx (← getLocalInstances) (mkAppM ``Nat.le_trans #[prf, m])))
    setGoals [m.mvarId!]; evalTactic (← `(tactic| omega))

end FastAstMeta
end FastAstSpk

local macro "fast_ast" : tactic => `(tactic| run_tac runFastAst)

/-! ## §3. Modular Zero-Heartbeat Sharp Weight & `compLitW` Bounds -/

section SharedSharpWeights

private def ptQWSharp (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    (extractPtPrfIface ℓ Pt).Tag → ℕ :=
  fun g => sessPtTagLenSharp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (.inr (.inr g)) + 12

private def sharpOpCWFlat {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Nat
  | .inl (.inl (.inl (.inl p))) => sharpPureOpCW p
  | .inl (.inl (.inl (.inr (.inl _)))) => 97216
  | .inl (.inl (.inl (.inr (.inr o)))) => sharpSymOpCW o
  | .inl (.inl (.inr o)) => sharpGrpOpCW o
  | .inl (.inr (.inl _)) => 118916
  | .inl (.inr (.inr _)) => 140616
  | .inr o => sharpSpqrOpCW o

private def sharpSampCWFlat {ℓ : ℕ} {Pt : Type} [SampleableType Pt] : (atomicSamplers ℓ Pt).Samp → Nat
  | .base .pt => 92008
  | _ => 37758

private theorem sharpOpCWFlat_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) :
    434 * sharpOpMacroLDyn o + sharpOpWCap o = sharpOpCWFlat C K Dh encPt encT decT lam o := by
  rcases o with (((p | (u | o)) | o) | (u | u)) | o
  · exact sharpPureOpCW_eq p
  · exact cw_c224
  · exact sharpSymOpCW_eq o
  · exact sharpGrpOpCW_eq o
  · exact cw_c274
  · exact cw_c324
  · exact sharpSpqrOpCW_eq o

private theorem sharpSampCWFlat_eq {ℓ : ℕ} {Pt : Type} [SampleableType Pt] (s : (atomicSamplers ℓ Pt).Samp) :
    434 * sharpSampM s = sharpSampCWFlat (ℓ := ℓ) (Pt := Pt) s := by
  cases s with
  | base b => cases b <;> first | exact cw_s212 | exact cw_s87
  | _ => exact cw_s87

private theorem ptQWSharp_flat_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (g : (extractPtPrfIface ℓ Pt).Tag) :
    434 * ptQWSharp ℓ Pt C K Dh encPt encT decT lam g = 113708 := by
  change 434 * (250 + 12) = 113708; exact cw_pt262

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "PLift" => pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
local notation "PtQWS" => ptQWSharp ℓ Pt C K Dh encPt encT decT lam
local notation "FlatCoinSp" => flatCWeightSpec (O := AOps) (coinOnlyIface ℓ Pt)
  (sharpOpCWFlat C K Dh encPt encT decT lam) (sharpSampCWFlat (ℓ := ℓ) (Pt := Pt)) Empty.elim
local notation "FlatPtSp" => flatCWeightSpec (O := AOps) (extractPtPrfIface ℓ Pt)
  (sharpOpCWFlat C K Dh encPt encT decT lam) (sharpSampCWFlat (ℓ := ℓ) (Pt := Pt)) (fun _ => 113708)
local notation "PrgM" => prgCoinMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation "PrfM" => prfOracleMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)

private theorem astCompM_compCoinToPrf_cw
    (opM opW : (AOps).Op → ℕ) (sW : (atomicSamplers ℓ Pt).Samp → ℕ)
    (qW : (extractPtPrfIface ℓ Pt).Tag → ℕ)
    ⦃Γ : List (Ty ASig)⦄ ⦃t : Ty ASig⦄ (c : Comp AOps (coinOnlyIface ℓ Pt) Γ t) :
    astCompM (cWeightSpec (extractPtPrfIface ℓ Pt) opM opW sW qW) (compCoinToPrf c) =
      astCompM (cWeightSpec (coinOnlyIface ℓ Pt) opM opW sW Empty.elim) c := by
  rw [← cWeightForm_eq_ast, ← cWeightForm_eq_ast]; exact cWeight_compCoinToPrf opM opW sW qW c

private theorem astCompM_compCoinToPrf_flatCW
    ⦃Γ : List (Ty ASig)⦄ ⦃t : Ty ASig⦄ (c : Comp AOps (coinOnlyIface ℓ Pt) Γ t) :
    astCompM FlatPtSp (compCoinToPrf c) = astCompM FlatCoinSp c := by
  rw [← cWeightSpec_eq_flat (extractPtPrfIface ℓ Pt) sharpOpMacroLDyn sharpOpWCap sharpSampM PtQWS
      (sharpOpCWFlat C K Dh encPt encT decT lam) (sharpSampCWFlat (ℓ := ℓ) (Pt := Pt)) (fun _ => 113708)
      (sharpOpCWFlat_eq C K Dh encPt encT decT lam) sharpSampCWFlat_eq (ptQWSharp_flat_eq C K Dh encPt encT decT lam),
    ← cWeightSpec_eq_flat (coinOnlyIface ℓ Pt) sharpOpMacroLDyn sharpOpWCap sharpSampM Empty.elim
      (sharpOpCWFlat C K Dh encPt encT decT lam) (sharpSampCWFlat (ℓ := ℓ) (Pt := Pt)) Empty.elim
      (sharpOpCWFlat_eq C K Dh encPt encT decT lam) sharpSampCWFlat_eq (fun g => g.elim)]
  exact astCompM_compCoinToPrf_cw sharpOpMacroLDyn sharpOpWCap sharpSampM PtQWS c

private theorem astCompM_compCoinToPrf_lit
    ⦃Γ : List (Ty ASig)⦄ ⦃t : Ty ASig⦄ (c : Comp AOps (coinOnlyIface ℓ Pt) Γ t) :
    astCompM (litWSpec ASig AOps (extractPtPrfIface ℓ Pt)) (compCoinToPrf c) =
      astCompM (litWSpec ASig AOps (coinOnlyIface ℓ Pt)) c := by
  rw [← compLitW_eq_ast, ← compLitW_eq_ast]
  induction c with | query g _ => exact g.elim | _ => simp only [compCoinToPrf, compLitW, *]

local macro "spk_ast_run" sp:term "," spE:term : tactic =>
  `(tactic| (
    have _ := astExprM_liftExpr (I' := _) rfl $sp
    have _ := astCompM_liftCompCoins (I' := _) rfl $sp
    have _ := astExprM_wk1Expr $sp; have _ := astCompM_wk1Comp $sp
    have _ := astExprM_renExpr $sp; have _ := astCompM_renComp $sp
    have _ := astExprM_renExpr $spE; have _ := astCompM_renComp $spE
    have _ := astExprM_wk1Expr $spE; have _ := astCompM_wk1Comp $spE
    fast_ast))

local macro "hop2_ast_run" sp:term "," spC:term : tactic =>
  `(tactic| (
    have _ := astExprM_liftExpr (I' := _) rfl $sp
    have _ := astCompM_liftCompCoins (I' := _) rfl $sp
    have _ := astExprM_liftExpr (I' := _) rfl $spC
    have _ := astCompM_liftCompCoins (I' := _) rfl $spC
    have _ := astExprM_wk1Expr $sp; have _ := astCompM_wk1Comp $sp
    have _ := astExprM_wk1Expr $spC; have _ := astCompM_wk1Comp $spC
    have _ := astExprM_renExpr $sp; have _ := astCompM_renComp $sp
    have _ := astExprM_renExpr $spC; have _ := astCompM_renComp $spC
    have _ := astExprM_renExpr (liftE2ESpec _ rfl $sp)
    have _ := astCompM_renComp (liftE2ESpec _ rfl $sp)
    have _ := astExprM_renExpr (liftE2ESpec _ rfl $spC)
    have _ := astCompM_renComp (liftE2ESpec _ rfl $spC)
    fast_ast))

local macro "hop2_cw_go" sp:term : tactic =>
  `(tactic| (
    have _ := fun {Δ t} c => astCompM_compCoinToPrf_flatCW (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
      (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Γ := Δ) (t := t) c
    hop2_ast_run $sp, FlatCoinSp))

local macro "hop2_lit_go" sp:term : tactic =>
  `(tactic| (
    let spC := litWSpec ASig AOps (coinOnlyIface ℓ Pt)
    have _ := fun {Δ t} c => astCompM_compCoinToPrf_lit (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
      (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Γ := Δ) (t := t) c
    hop2_ast_run $sp, spC))

/-! ### §3a. Init-Patching Identities -/

local macro "patch_init_tail" idA:ident "," idB:ident : tactic =>
  `(tactic| (
    dsimp only [eLet, idKeyPairLitE, idKeyLitE, liftExpr, renExpr, Expr.v0, Expr.v1,
      Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, wk1Expr, patchIdsInComp, patchIdsInExpr,
      patchIdPairExpr, patchIdPairFst, patchIdPairBound, liftStaticC, liftStaticE, instDynComp,
      instDynExpr, dynIdKeyE]
    repeat rw [instDynExpr_patchIdsInExpr_of_noIdPairLet _ $idA $idB _ rfl]
    repeat rw [instDynExpr_liftStaticE]
    rfl))

private theorem instDynComp_patch_initEpoch0GsTrackC (idA idB : IdentityKey) :
    instDynComp PLift idA idB (patchIdsInComp
      (Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog.initEpoch0GsTrackC
        (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) defaultIdKey defaultIdKey)) =
      Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog.initEpoch0GsTrackC
        (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB := by
  dsimp only [Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog.initEpoch0GsTrackC,
    Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog.initEpoch0GsWithPqrE2EC,
    liftCompCoins, initFixedSpkGsE]
  patch_init_tail idA, idB

private theorem instDynComp_patch_unifInitEpoch0GsTrackC (idA idB : IdentityKey) :
    instDynComp PLift idA idB (patchIdsInComp
      (Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init.initEpoch0GsTrackC
        (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) defaultIdKey defaultIdKey)) =
      Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init.initEpoch0GsTrackC
        (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB := by
  dsimp only [Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init.initEpoch0GsTrackC,
    Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init.initEpoch0GsWithPqrE2EC,
    liftCompCoins, initFixedSpkGsE]
  patch_init_tail idA, idB

private theorem instDynComp_patch_spkInitHaltedC (idA idB : IdentityKey) :
    instDynComp PLift idA idB (patchIdsInComp
      (spkInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam)) =
      spkInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam := by
  dsimp only [spkInitHaltedC, atomicDraw256, liftTy, wk1Expr, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
    Expr.v4, Expr.v5, patchIdsInComp, patchIdsInExpr, patchIdPairExpr, patchIdPairFst,
    patchIdPairBound, liftStaticC, liftStaticE, instDynComp, instDynExpr]
  rw [instDynExpr_patchIdsInExpr_of_noIdPairLet _ idA idB _ rfl]
  dsimp only [spkInitGsE2EE, spkInitAliceE2EE, initFixedSpkBobE]; patch_init_tail idA, idB

private theorem instDynComp_patch_hop2InitBodyTrackC (idA idB : IdentityKey) (k : ℕ) :
    instDynComp PLift idA idB (patchIdsInComp
      (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam k)) =
      hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k := by
  cases k <;> (dsimp only [hop2InitBodyTrackC, drawBoolCoin, draw256Coin, atomicDraw256, liftTy,
    stMk, hstMk, hop2InitGsE2EE, hop2InitAliceE2EE, initFixedSpkBobE]; patch_init_tail idA, idB)

private theorem instDynComp_patch_hop2InitPrfTrackC (idA idB : IdentityKey) (k : ℕ) :
    instDynComp PLift idA idB (patchIdsInComp
      (hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam k)) =
      hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k := by
  cases k <;> (dsimp only [hop2InitPrfTrackC, compCoinToPrf, wk1Comp, renComp, Comp.renameM,
    drawBoolCoin, draw256Coin, atomicDraw256, liftTy, hop2InitBodyTrackC, stMk, hstMk,
    hop2InitGsE2EE, hop2InitAliceE2EE, initFixedSpkBobE]; patch_init_tail idA, idB)

/-! ### §3b. Direct O(|DAG|) `auto_ast` Sharp Weight & `compLitW` Bounds -/

section SharpWeightsExplicit
variable (C K Dh encPt encT decT lam)

private theorem epoch0Init_sharp_cw_le (idA idB : IdentityKey) :
    sharpCW sharpSampM Empty.elim
      (Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog.initEpoch0GsTrackC
        (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB) ≤ 14000000 := by
  dsimp only [sharpCW, cWeight]
  rw [cWeightForm_eq_ast, cWeightSpec_eq_flat (coinOnlyIface ℓ Pt) _ _ _ _
    (sharpOpCWFlat C K Dh encPt encT decT lam) sharpSampCWFlat Empty.elim
    (sharpOpCWFlat_eq C K Dh encPt encT decT lam) sharpSampCWFlat_eq (fun g => g.elim)]
  spk_ast_run FlatCoinSp, (liftE2ESpec (coinOnlyIface ℓ Pt) rfl FlatCoinSp)

private theorem unifInit_sharp_cw_le (idA idB : IdentityKey) :
    sharpCW sharpSampM Empty.elim
      (Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init.initEpoch0GsTrackC
        (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB) ≤ 14000000 := by
  dsimp only [sharpCW, cWeight]
  rw [cWeightForm_eq_ast, cWeightSpec_eq_flat (coinOnlyIface ℓ Pt) _ _ _ _
    (sharpOpCWFlat C K Dh encPt encT decT lam) sharpSampCWFlat Empty.elim
    (sharpOpCWFlat_eq C K Dh encPt encT decT lam) sharpSampCWFlat_eq (fun g => g.elim)]
  spk_ast_run FlatCoinSp, (liftE2ESpec (coinOnlyIface ℓ Pt) rfl FlatCoinSp)

set_option maxRecDepth 4096 in
private theorem epoch0Handle_sharp_cw_le (q Δ qep : ℕ) :
    sharpCW sharpSampM Empty.elim
      (epoch0OracleStepTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q Δ qep
        (Γ := [Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step.epoch0HaltedStTy ℓ Pt,
          liftTy (Pt := Pt) smQT]) .v0 .v1) ≤ 245000000 := by
  dsimp only [sharpCW, cWeight]
  rw [cWeightForm_eq_ast, cWeightSpec_eq_flat (coinOnlyIface ℓ Pt) _ _ _ _
    (sharpOpCWFlat C K Dh encPt encT decT lam) sharpSampCWFlat Empty.elim
    (sharpOpCWFlat_eq C K Dh encPt encT decT lam) sharpSampCWFlat_eq (fun g => g.elim)]
  spk_ast_run FlatCoinSp, (liftE2ESpec (coinOnlyIface ℓ Pt) rfl FlatCoinSp)

set_option maxRecDepth 4096 in
private theorem unifHandle_sharp_cw_le (q Δ qep : ℕ) :
    sharpCW sharpSampM Empty.elim
      (r1OracleStepTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q Δ qep) ≤ 200000000 := by
  dsimp only [sharpCW, cWeight]
  rw [cWeightForm_eq_ast, cWeightSpec_eq_flat (coinOnlyIface ℓ Pt) _ _ _ _
    (sharpOpCWFlat C K Dh encPt encT decT lam) sharpSampCWFlat Empty.elim
    (sharpOpCWFlat_eq C K Dh encPt encT decT lam) sharpSampCWFlat_eq (fun g => g.elim)]
  spk_ast_run FlatCoinSp, (liftE2ESpec (coinOnlyIface ℓ Pt) rfl FlatCoinSp)

set_option maxRecDepth 4096 in
private theorem spkStepHaltedC_sharp_cw_le (q qep : ℕ) :
    sharpCW sharpSampM PtQWS (spkStepHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep) ≤
      318000000 := by
  dsimp only [sharpCW, cWeight]
  rw [cWeightForm_eq_ast, cWeightSpec_eq_flat (extractPtPrfIface ℓ Pt) _ _ _ _
    (sharpOpCWFlat C K Dh encPt encT decT lam) sharpSampCWFlat (fun _ => 113708)
    (sharpOpCWFlat_eq C K Dh encPt encT decT lam) sharpSampCWFlat_eq
    (ptQWSharp_flat_eq C K Dh encPt encT decT lam)]
  spk_ast_run FlatPtSp, (liftE2ESpec (extractPtPrfIface ℓ Pt) rfl FlatPtSp)

set_option maxRecDepth 4096 in
private theorem compLitW_spkStepHaltedC_le {q qep : ℕ}
    (hbq : bits q ≤ 76) (hbc : bits qep ≤ 76) (hbc1 : bits (qep + 1) ≤ 76) :
    compLitW (spkStepHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep) ≤ 18000 := by
  have _ : bits (q + 1) ≤ 77 := (bits_succ_le q).trans (by omega)
  rw [compLitW_eq_ast]; let sp := litWSpec ASig AOps (extractPtPrfIface ℓ Pt)
  spk_ast_run sp, (liftE2ESpec (extractPtPrfIface ℓ Pt) rfl sp)

set_option maxRecDepth 4096 in
private theorem hop2PrgStepTrackC_sharp_cw_le (q qep j : ℕ) :
    sharpCW sharpSampM Empty.elim (hop2StepTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) PrgM q qep j) ≤ 818000000 := by
  dsimp only [sharpCW, cWeight]
  rw [cWeightForm_eq_ast, cWeightSpec_eq_flat (coinOnlyIface ℓ Pt) _ _ _ _
    (sharpOpCWFlat C K Dh encPt encT decT lam) sharpSampCWFlat Empty.elim
    (sharpOpCWFlat_eq C K Dh encPt encT decT lam) sharpSampCWFlat_eq (fun g => g.elim)]
  hop2_cw_go FlatCoinSp

set_option maxRecDepth 4096 in
private theorem compLitW_hop2PrgStepTrackC_le {q qep j : ℕ} (hbq : bits q ≤ 76)
    (hbq1 : bits (q + 1) ≤ 76) (hbc : bits qep ≤ 76) (hbc1 : bits (qep + 1) ≤ 76)
    (hbj : bits j ≤ 5) :
    compLitW (hop2StepTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) PrgM q qep j) ≤ 49000 := by
  have _ : bits (j + 1) ≤ 6 := (bits_succ_le j).trans (by omega)
  rw [compLitW_eq_ast]; hop2_lit_go (litWSpec ASig AOps (coinOnlyIface ℓ Pt))

set_option maxRecDepth 4096 in
private theorem hop2PrfStepTrackC_sharp_cw_le (q qep j : ℕ) :
    sharpCW sharpSampM PtQWS (hop2StepTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) PrfM q qep j) ≤ 818000000 := by
  dsimp only [sharpCW, cWeight]
  rw [cWeightForm_eq_ast, cWeightSpec_eq_flat (extractPtPrfIface ℓ Pt) _ _ _ _
    (sharpOpCWFlat C K Dh encPt encT decT lam) sharpSampCWFlat (fun _ => 113708)
    (sharpOpCWFlat_eq C K Dh encPt encT decT lam) sharpSampCWFlat_eq
    (ptQWSharp_flat_eq C K Dh encPt encT decT lam)]
  hop2_cw_go FlatPtSp

set_option maxRecDepth 4096 in
private theorem compLitW_hop2PrfStepTrackC_le {q qep j : ℕ} (hbq : bits q ≤ 76)
    (hbq1 : bits (q + 1) ≤ 76) (hbc : bits qep ≤ 76) (hbc1 : bits (qep + 1) ≤ 76)
    (hbj : bits j ≤ 5) :
    compLitW (hop2StepTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) PrfM q qep j) ≤ 49000 := by
  have _ : bits (j + 1) ≤ 6 := (bits_succ_le j).trans (by omega)
  rw [compLitW_eq_ast]; hop2_lit_go (litWSpec ASig AOps (extractPtPrfIface ℓ Pt))

end SharpWeightsExplicit
end SharedSharpWeights

/-! ## §4. Exported Sharp Static & `2 ^ 33` Caps for Epoch0 & All 4 SPK Reductions -/

section ExportedSpkAndEpoch0

private theorem coin1_coin33_of_static {b l : ℕ} {Tr : MainSecurity.OracleRAMTransducer}
    (hSt : Red1StaticCap b l Tr) (hb : b ≤ sessRelocBudget_tight33.tierM1_B)
    (hl : b + 10000 * l ≤ sessRelocBudget_tight33.coin1_M1_I) :
    Red1CoinCap sessRelocBudget_tight33.tierM1_B sessRelocBudget_tight33.coin1_M1_I Tr := by
  have := hSt.1; have := hSt.2
  dsimp only [Red1CoinCap, sessRelocBudget_tight33, SessRelocBudget.mkTight33] at hb hl ⊢
  exact ⟨by omega, by omega⟩

private theorem litW_le_four_red_size {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : CostedReduction O I G Cd rIn aIn aOut out) :
    compLitW R.init + compLitW R.handle + compLitW R.finish ≤ 4 * R.size := by
  have := compLitW_le_four_size R.init; have := compLitW_le_four_size R.handle
  have := compLitW_le_four_size R.finish; change _ ≤ 4 * (R.init.size + R.handle.size + R.finish.size)
  omega

variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  (hw0 : 0 < w)
include hWin hW hℓ hPt

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "PLift" => pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
local notation "PtQWS" => ptQWSharp ℓ Pt C K Dh encPt encT decT lam
local notation "B33" => sessRelocBudget_tight33

omit hWin hW hℓ hPt in
private theorem coin1_reloc33_of_nativeRC {b l : ℕ} {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (R : CostedReduction AOps (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hSt : Red1StaticCap b l (compileSessCoinBase w
      (mkSpkSessCoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R))
    (hbCap : b ≤ (B33).tierM1_B)
    (hFit : b + 443 * l + 4929 * (l / 114) + 1409 * (l / 114 + 3) + 243518 ≤ (B33).tierM1_I) :
    Red1RelocCap relocTightPolicy (B33).tierM1_B (B33).tierM1_I
      (compileSessCoinBase w (mkSpkSessCoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R) := by
  dsimp only [compileSessCoinBase, mkSpkSessCoinParamsTight] at hSt ⊢
  let E := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
  let EC := asmExtCodeC (O := AOps) (preReSampAtomicSampCode rfl w hw0)
    (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) concreteCompMapCfmCode
  let Rl := liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R
  let cc := sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)
  have hcc := codecCodeNoQHM_sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)
  have hSites := compileRedB_sites_gen 35 w
    (extNoQHM_sessSpqrExtCode ℓ Pt C K Dh encPt encT decT lam w (noQHM_atomicSpqrStateSplitTbl ℓ Pt w))
    (sampNoQHM_preReSampAtomicSampCode rfl w hw0)
    (sessCoinBaseQueryCodeTight_qhLe ℓ Pt C K Dh encPt encT decT lam w hw0)
    Rl (nativeRC E EC Rl cc spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n)
      (spkSessXF ℓ q n))
    (noQHM_initPCN hcc _ _ _ _ _ _ _ _) (noQHM_handlePCN hcc _ _ _ _ _ _ _)
    (noQHM_finishPCN hcc _ _ _ _ _ _ _)
  exact red1RelocCap_relocTight_of_static_and_lenRatio hSt (by decide) hSites.2.2 hSites.2.1 hbCap hFit

local macro "refine_dyn_patch_coin" hop2:term "," R0:ident "," hInst:ident : tactic =>
  `(tactic| refine (dynPatchInitOnlyRed_sharpWeight_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (I := coinOnlyIface ℓ Pt)
      (E := coinEmb (sessPrimSpec ℓ Pt)) (pe := primEmbR (sessPrimSpec ℓ Pt)) (stbl := ptStblC ℓ Pt)
      hℓ $hop2 sessCoinTagLenSharp sharpSampM Empty.elim liftOpMacroL_sessCoin_sharp_le
      liftSampMacroL_ptStblCoin_sharp_le (fun g => Empty.elim g) $R0 $hInst).trans ?_)

local macro "refine_dyn_patch_pt" hop2:term "," R0:ident "," hInst:ident : tactic =>
  `(tactic| refine (dynPatchInitOnlyRed_sharpWeight_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (I := extractPtPrfIface ℓ Pt)
      (E := TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)) (pe := TEmbed.primL (sessPrimSpec ℓ Pt) (PtPrfG Pt))
      (stbl := ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) hℓ $hop2 sessPtTagLenSharp
      sharpSampM PtQWS liftOpMacroL_sessPt_sharp_le liftSampMacroL_ptStblPt_sharp_le
      (fun _ => le_rfl) $R0 $hInst).trans ?_)

local macro "spk_init_ast_close" iface:term "," sp:term : tactic =>
  `(tactic| (
    let sp0 := $sp
    have _ := astExprM_liftExpr (I' := $iface) rfl sp0
    have _ := astExprM_wk1Expr sp0
    fast_ast))

/-- **Sharp raw static cap** (`360M` bits, `610k` instrs) for `epoch0Red`. -/
theorem epoch0Red_raw_cap :
    Red1StaticCap 360000000 610000
      (dynOuterCoinCompiledTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).epoch0Red := by
  have hn : n < 2 ^ 192 := (wire_lt_two_pow_of_ramWidthOK hW).trans_le (Nat.pow_le_pow_right (by decide) hWin.2)
  have hSz := dynEpoch0Red_size_le_tight hWin hW hℓ C K Dh encPt encT decT lam
  dsimp only [dynOuterCoinCompiledTight, dynOuterCoinParamsTight]
  refine spkCoin_sharp_of (M := 262000000) (L_lit := 31032064) false hWin hn hℓ hPt hw0 _
    (dynEpoch0Red_capOps C K Dh encPt encT decT lam qep q) hSz (epoch0_desLen_rIn_le hw0) ?_
    ((litW_le_four_red_size _).trans (by omega)) (by decide) (by decide) (by decide)
  let R₀ := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).epoch0Red
  have hEqR : R₀ = epoch0DistinguisherProgHaltedReal (Pt := Pt) C K Dh encPt encT decT
      defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) := by
    dsimp only [R₀]; rw [v1SessionRedsHaltedClamped_epoch0Red]; unfold epoch0DistinguisherProgHalted; simp only [hℓ, ↓reduceIte]
  have hInst : instDynComp PLift defaultIdKey defaultIdKey (patchIdsInComp R₀.init) = R₀.init := by
    rw [hEqR]; exact instDynComp_patch_initEpoch0GsTrackC _ _
  refine_dyn_patch_coin false, R₀, hInst
  have hFin : sharpCW (I := coinOnlyIface ℓ Pt) sharpSampM Empty.elim
      (.ret (epoch0HaltedFinishE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q) :
        Comp AOps (coinOnlyIface ℓ Pt)
          [Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step.epoch0HaltedStTy ℓ Pt, .bool] .bool) ≤ 1000000 := by
    dsimp only [sharpCW, cWeight]
    rw [cWeightForm_eq_ast, cWeightSpec_eq_flat (coinOnlyIface ℓ Pt) _ _ _ _
      (sharpOpCWFlat C K Dh encPt encT decT lam) sharpSampCWFlat Empty.elim
      (sharpOpCWFlat_eq C K Dh encPt encT decT lam) sharpSampCWFlat_eq (fun g => g.elim)]
    fast_ast
  have := epoch0Init_sharp_cw_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam defaultIdKey defaultIdKey
  have := epoch0Handle_sharp_cw_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q (2 + 1) (qepClamp qep q)
  rw [hEqR]; dsimp only [epoch0DistinguisherProgHaltedReal]; omega

/-- **Epoch0 1/2 (`epoch0Red`):** `Red1CoinCap tierM1_B coin1_M1_I`. -/
theorem epoch0Red_coin33 :
    Red1CoinCap (B33).tierM1_B (B33).coin1_M1_I
      (dynOuterCoinCompiledTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).epoch0Red :=
  coin1_coin33_of_static (epoch0Red_raw_cap hWin hW hℓ hPt C K Dh encPt encT decT lam hw0)
    (by decide) (by decide)

/-- **Epoch0 1/2 bonus (`epoch0Red`):** `Red1RelocCap relocTightPolicy tierM1_B tierM1_I`. -/
theorem epoch0Red_reloc33 :
    Red1RelocCap relocTightPolicy (B33).tierM1_B (B33).tierM1_I
      (dynOuterCoinCompiledTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).epoch0Red :=
  coin1_reloc33_of_nativeRC C K Dh encPt encT decT lam hw0 _
    (epoch0Red_raw_cap hWin hW hℓ hPt C K Dh encPt encT decT lam hw0) (by decide) (by decide)

/-- **Sharp raw static cap** (`315M` bits, `505k` instrs) for `uniformStartRed`. -/
theorem uniformStartRed_raw_cap :
    Red1StaticCap 315000000 505000
      (dynOuterCoinCompiledTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).uniformStartRed := by
  have hn : n < 2 ^ 192 := (wire_lt_two_pow_of_ramWidthOK hW).trans_le (Nat.pow_le_pow_right (by decide) hWin.2)
  have hSz := (dynUniformStartRed_size_le_tight hWin hW hℓ C K Dh encPt encT decT lam).trans
    (by decide : 1800000 ≤ 7758016)
  dsimp only [dynOuterCoinCompiledTight, dynOuterCoinParamsTight]
  refine spkCoin_sharp_of (M := 216000000) (L_lit := 31032064) false hWin hn hℓ hPt hw0 _
    (dynUniformStartRed_capOps C K Dh encPt encT decT lam qep q) hSz (epoch0_desLen_rIn_le hw0) ?_
    ((litW_le_four_red_size _).trans (by omega)) (by decide) (by decide) (by decide)
  let R₀ := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).uniformStartRed
  have hEqR : R₀ = uniformStartRedHaltedReal (Pt := Pt) C K Dh encPt encT decT
      defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) := by
    dsimp only [R₀]; rw [v1SessionRedsHaltedClamped_uniformStartRed]; unfold uniformStartRedHalted; simp only [hℓ, ↓reduceIte]
  have hInst : instDynComp PLift defaultIdKey defaultIdKey (patchIdsInComp R₀.init) = R₀.init := by
    rw [hEqR]; exact instDynComp_patch_unifInitEpoch0GsTrackC _ _
  refine_dyn_patch_coin false, R₀, hInst
  have hFin : sharpCW (I := coinOnlyIface ℓ Pt) sharpSampM Empty.elim
      (.ret (uniformStartHaltedFinishE C K Dh encPt encT decT lam ℓ) :
        Comp AOps (coinOnlyIface ℓ Pt)
          [Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init.sessionHaltedStTy ℓ Pt, .bool] .bool) ≤ 500000 := by
    dsimp only [sharpCW, cWeight]
    rw [cWeightForm_eq_ast, cWeightSpec_eq_flat (coinOnlyIface ℓ Pt) _ _ _ _
      (sharpOpCWFlat C K Dh encPt encT decT lam) sharpSampCWFlat Empty.elim
      (sharpOpCWFlat_eq C K Dh encPt encT decT lam) sharpSampCWFlat_eq (fun g => g.elim)]
    fast_ast
  have := unifInit_sharp_cw_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam defaultIdKey defaultIdKey
  have := unifHandle_sharp_cw_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q (2 + 1) (qepClamp qep q)
  rw [hEqR]; dsimp only [uniformStartRedHaltedReal]; omega

/-- **Epoch0 2/2 (`uniformStartRed`):** `Red1CoinCap tierM1_B coin1_M1_I`. -/
theorem uniformStartRed_coin33 :
    Red1CoinCap (B33).tierM1_B (B33).coin1_M1_I
      (dynOuterCoinCompiledTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).uniformStartRed :=
  coin1_coin33_of_static (uniformStartRed_raw_cap hWin hW hℓ hPt C K Dh encPt encT decT lam hw0)
    (by decide) (by decide)

/-- **Epoch0 2/2 bonus (`uniformStartRed`):** `Red1RelocCap relocTightPolicy tierM1_B tierM1_I`. -/
theorem uniformStartRed_reloc33 :
    Red1RelocCap relocTightPolicy (B33).tierM1_B (B33).tierM1_I
      (dynOuterCoinCompiledTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).uniformStartRed :=
  coin1_reloc33_of_nativeRC C K Dh encPt encT decT lam hw0 _
    (uniformStartRed_raw_cap hWin hW hℓ hPt C K Dh encPt encT decT lam hw0) (by decide) (by decide)

/-- **Sharp raw static cap** (`331M` bits, `762k` instrs) for `spkLeakRed`. -/
theorem spkLeakRed_raw_cap :
    Red1StaticCap 331000000 762000
      (dynSpkCompiledRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).spkLeakRed := by
  have hn : n < 2 ^ 192 := (wire_lt_two_pow_of_ramWidthOK hW).trans_le (Nat.pow_le_pow_right (by decide) hWin.2)
  obtain ⟨_, hbq, _, hbc, hbc1⟩ := session_q_and_bits_bounds hWin hW
  let R₀ := spkLeakRedHaltedTier1 (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey
    lam ℓ q (qepClamp qep q)
  have hEqR : R₀ = spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT
      defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) := by
    dsimp only [R₀]; unfold spkLeakRedHaltedTier1; simp only [hℓ, ↓reduceIte]
  have hInst : instDynComp PLift defaultIdKey defaultIdKey (patchIdsInComp R₀.init) = R₀.init := by
    rw [hEqR]; exact instDynComp_patch_spkInitHaltedC _ _
  dsimp only [dynSpkCompiledRedsTight]
  refine spkPtPrf_sharp_of (M := 328500000) (L_lit := 19000) false hWin hn hℓ hPt hw0 _
    (spkLeak_widthCapOps ℓ Pt C K Dh encPt encT decT lam qep q)
    ((dynSpkLeakRedTier1_size_le_tight hWin hW hℓ C K Dh encPt encT decT lam).trans (by norm_num))
    (hop2Prf_desLen_rIn_le hw0) ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
  · refine_dyn_patch_pt false, R₀, hInst
    have hI : sharpCW sharpSampM PtQWS
        (spkInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam) ≤ 9800000 := by
      dsimp only [sharpCW, cWeight]
      rw [cWeightForm_eq_ast, cWeightSpec_eq_flat (extractPtPrfIface ℓ Pt) _ _ _ _
        (sharpOpCWFlat C K Dh encPt encT decT lam) sharpSampCWFlat (fun _ => 113708)
        (sharpOpCWFlat_eq C K Dh encPt encT decT lam) sharpSampCWFlat_eq
        (ptQWSharp_flat_eq C K Dh encPt encT decT lam)]
      spk_init_ast_close (extractPtPrfIface ℓ Pt),
        (flatCWeightSpec (O := AOps) (extractPtPrfIface ℓ Pt)
          (sharpOpCWFlat C K Dh encPt encT decT lam) (sharpSampCWFlat (ℓ := ℓ) (Pt := Pt)) (fun _ => 113708))
    have hFin : sharpCW sharpSampM PtQWS (spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt
        encT decT defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q)).finish ≤ 500000 := by
      dsimp only [spkLeakRedRInProgHaltedReal, sharpCW, cWeight]
      rw [cWeightForm_eq_ast, cWeightSpec_eq_flat (extractPtPrfIface ℓ Pt) _ _ _ _
        (sharpOpCWFlat C K Dh encPt encT decT lam) sharpSampCWFlat (fun _ => 113708)
        (sharpOpCWFlat_eq C K Dh encPt encT decT lam) sharpSampCWFlat_eq
        (ptQWSharp_flat_eq C K Dh encPt encT decT lam)]
      fast_ast
    have := spkStepHaltedC_sharp_cw_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q (qepClamp qep q)
    rw [hEqR]; dsimp only [spkLeakRedRInProgHaltedReal] at hFin ⊢; omega
  · dsimp only [dynSpkLeakRedTier1]; rw [dynPatchInitOnlyRed_compLitW_eq R₀ hInst, hEqR]
    have hI : compLitW (spkInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT
        defaultIdKey defaultIdKey lam) ≤ 400 := by
      rw [compLitW_eq_ast]
      spk_init_ast_close (extractPtPrfIface ℓ Pt), (litWSpec (atomicSig ℓ Pt) AOps (extractPtPrfIface ℓ Pt))
    have := compLitW_spkStepHaltedC_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam hbq hbc hbc1
    have hF : compLitW (spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT
        defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q)).finish ≤ 100 := by
      dsimp only [spkLeakRedRInProgHaltedReal]; rw [compLitW_eq_ast]; fast_ast
    dsimp only [spkLeakRedRInProgHaltedReal] at hF ⊢; omega

/-- **Sharp raw static cap** (`832M` bits, `1,915k` instrs) for `hop2PrgRedK j`. -/
theorem hop2PrgRedK_raw_cap {j : ℕ} (hj : j < spkSwapHybridCount) :
    Red1StaticCap 832000000 1915000
      ((dynSpkCompiledRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).hop2PrgRedK j) := by
  have hn : n < 2 ^ 192 := (wire_lt_two_pow_of_ramWidthOK hW).trans_le (Nat.pow_le_pow_right (by decide) hWin.2)
  obtain ⟨_, hbq, hbq1, hbc, hbc1⟩ := session_q_and_bits_bounds hWin hW
  have hj16 : j < 16 := by unfold spkSwapHybridCount at hj; omega
  have hbj : bits j ≤ 5 := (ReductionDsl.bits_mono (by omega : j ≤ 16)).trans (by decide : bits 16 ≤ 5)
  let R₀ := spkHop2PrgProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey
    lam ℓ q (qepClamp qep q) j
  have hEqR : R₀ = spkHop2PrgProgHaltedReal (Pt := Pt) C K Dh encPt encT decT
      defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) j := by
    dsimp only [R₀]; unfold spkHop2PrgProgHaltedTier1; simp only [hℓ, hj16, and_self, ↓reduceIte]
  have hInst : instDynComp PLift defaultIdKey defaultIdKey (patchIdsInComp R₀.init) = R₀.init := by
    rw [hEqR]; exact instDynComp_patch_hop2InitBodyTrackC _ _ j
  dsimp only [dynSpkCompiledRedsTight, dynHop2CoinParamsTight]
  refine spkCoin_sharp_of (M := 829000000) (L_lit := 50000) true hWin hn hℓ hPt hw0 _
    (hop2Prg_widthCapOps ℓ Pt C K Dh encPt encT decT lam qep q j hj)
    (dynHop2PrgRedKTier1_size_le_tight hWin hW hℓ C K Dh encPt encT decT lam hj)
    (hop2Prg_desLen_rIn_le hw0) ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
  · refine_dyn_patch_coin true, R₀, hInst
    have hI : sharpCW sharpSampM Empty.elim ((prgCoinMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
        (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)).embedCoin
        (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam j)) ≤ 10000000 := by
      dsimp only [prgCoinMode, sharpCW, cWeight]
      rw [cWeightForm_eq_ast, cWeightSpec_eq_flat (coinOnlyIface ℓ Pt) _ _ _ _
        (sharpOpCWFlat C K Dh encPt encT decT lam) sharpSampCWFlat Empty.elim
        (sharpOpCWFlat_eq C K Dh encPt encT decT lam) sharpSampCWFlat_eq (fun g => g.elim)]
      spk_init_ast_close (coinOnlyIface ℓ Pt),
        (flatCWeightSpec (O := AOps) (coinOnlyIface ℓ Pt)
          (sharpOpCWFlat C K Dh encPt encT decT lam) (sharpSampCWFlat (ℓ := ℓ) (Pt := Pt)) Empty.elim)
    have := hop2PrgStepTrackC_sharp_cw_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q (qepClamp qep q) j
    have hFin : sharpCW sharpSampM Empty.elim (spkHop2PrgProgHaltedReal (Pt := Pt) C K Dh encPt
        encT decT defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) j).finish ≤ 500000 := by
      dsimp only [spkHop2PrgProgHaltedReal, hop2GameTrackRed, sharpCW, cWeight]
      rw [cWeightForm_eq_ast, cWeightSpec_eq_flat (coinOnlyIface ℓ Pt) _ _ _ _
        (sharpOpCWFlat C K Dh encPt encT decT lam) sharpSampCWFlat Empty.elim
        (sharpOpCWFlat_eq C K Dh encPt encT decT lam) sharpSampCWFlat_eq (fun g => g.elim)]
      fast_ast
    rw [hEqR]; dsimp only [spkHop2PrgProgHaltedReal, hop2GameTrackRed] at hFin ⊢; omega
  · dsimp only [dynHop2PrgRedKTier1]; rw [dynPatchInitOnlyRed_compLitW_eq R₀ hInst, hEqR]
    have hI : compLitW ((prgCoinMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)).embedCoin
        (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam j)) ≤ 400 := by
      dsimp only [prgCoinMode]; rw [compLitW_eq_ast]
      spk_init_ast_close (coinOnlyIface ℓ Pt), (litWSpec (atomicSig ℓ Pt) AOps (coinOnlyIface ℓ Pt))
    have := compLitW_hop2PrgStepTrackC_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam hbq hbq1 hbc hbc1 hbj
    have hF : compLitW (spkHop2PrgProgHaltedReal (Pt := Pt) C K Dh encPt encT decT
        defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) j).finish ≤ 100 := by
      dsimp only [spkHop2PrgProgHaltedReal, hop2GameTrackRed]; rw [compLitW_eq_ast]; fast_ast
    dsimp only [spkHop2PrgProgHaltedReal, hop2GameTrackRed] at hF ⊢; omega

/-- **Sharp raw static cap** (`832M` bits, `1,915k` instrs) for `hop2PrfRedK j`. -/
theorem hop2PrfRedK_raw_cap {j : ℕ} (hj : j < spkSwapHybridCount) :
    Red1StaticCap 832000000 1915000
      ((dynSpkCompiledRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).hop2PrfRedK j) := by
  have hn : n < 2 ^ 192 := (wire_lt_two_pow_of_ramWidthOK hW).trans_le (Nat.pow_le_pow_right (by decide) hWin.2)
  obtain ⟨_, hbq, hbq1, hbc, hbc1⟩ := session_q_and_bits_bounds hWin hW
  have hj16 : j < 16 := by unfold spkSwapHybridCount at hj; omega
  have hbj : bits j ≤ 5 := (ReductionDsl.bits_mono (by omega : j ≤ 16)).trans (by decide : bits 16 ≤ 5)
  let R₀ := spkHop2PrfProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey
    lam ℓ q (qepClamp qep q) j
  have hEqR : R₀ = spkHop2PrfProgHaltedReal (Pt := Pt) C K Dh encPt encT decT
      defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) j := by
    dsimp only [R₀]; unfold spkHop2PrfProgHaltedTier1; simp only [hℓ, hj16, and_self, ↓reduceIte]
  have hInst : instDynComp PLift defaultIdKey defaultIdKey (patchIdsInComp R₀.init) = R₀.init := by
    rw [hEqR]; exact instDynComp_patch_hop2InitPrfTrackC _ _ j
  dsimp only [dynSpkCompiledRedsTight, dynHop2PtPrfParamsTight]
  refine spkPtPrf_sharp_of (M := 829000000) (L_lit := 50000) true hWin hn hℓ hPt hw0 _
    (hop2Prf_widthCapOps ℓ Pt C K Dh encPt encT decT lam qep q j hj)
    (dynHop2PrfRedKTier1_size_le_tight hWin hW hℓ C K Dh encPt encT decT lam hj)
    (hop2Prf_desLen_rIn_le hw0) ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
  · refine_dyn_patch_pt true, R₀, hInst
    have hI : sharpCW sharpSampM PtQWS
        (hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam j) ≤ 10200000 := by
      dsimp only [sharpCW, cWeight]
      rw [cWeightForm_eq_ast, cWeightSpec_eq_flat (extractPtPrfIface ℓ Pt) _ _ _ _
        (sharpOpCWFlat C K Dh encPt encT decT lam) sharpSampCWFlat (fun _ => 113708)
        (sharpOpCWFlat_eq C K Dh encPt encT decT lam) sharpSampCWFlat_eq
        (ptQWSharp_flat_eq C K Dh encPt encT decT lam)]
      let sp := flatCWeightSpec (O := AOps) (extractPtPrfIface ℓ Pt)
        (sharpOpCWFlat C K Dh encPt encT decT lam) (sharpSampCWFlat (ℓ := ℓ) (Pt := Pt)) (fun _ => 113708)
      let spC := flatCWeightSpec (O := AOps) (coinOnlyIface ℓ Pt)
        (sharpOpCWFlat C K Dh encPt encT decT lam) (sharpSampCWFlat (ℓ := ℓ) (Pt := Pt)) Empty.elim
      have _ := fun {Δ t} c => astCompM_compCoinToPrf_flatCW (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Γ := Δ) (t := t) c
      have _ := astCompM_wk1Comp sp; have _ := astExprM_renExpr sp; have _ := astCompM_renComp sp
      have _ := astExprM_renExpr spC; spk_init_ast_close (coinOnlyIface ℓ Pt), spC
    have := hop2PrfStepTrackC_sharp_cw_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q (qepClamp qep q) j
    have hFin : sharpCW sharpSampM PtQWS (spkHop2PrfProgHaltedReal (Pt := Pt) C K Dh encPt
        encT decT defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) j).finish ≤ 500000 := by
      dsimp only [spkHop2PrfProgHaltedReal, hop2GameTrackRed, sharpCW, cWeight]
      rw [cWeightForm_eq_ast, cWeightSpec_eq_flat (extractPtPrfIface ℓ Pt) _ _ _ _
        (sharpOpCWFlat C K Dh encPt encT decT lam) sharpSampCWFlat (fun _ => 113708)
        (sharpOpCWFlat_eq C K Dh encPt encT decT lam) sharpSampCWFlat_eq
        (ptQWSharp_flat_eq C K Dh encPt encT decT lam)]
      fast_ast
    rw [hEqR]; dsimp only [spkHop2PrfProgHaltedReal, hop2GameTrackRed] at hFin ⊢; omega
  · dsimp only [dynHop2PrfRedKTier1]; rw [dynPatchInitOnlyRed_compLitW_eq R₀ hInst, hEqR]
    have hI : compLitW (hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT
        defaultIdKey defaultIdKey lam j) ≤ 400 := by
      rw [compLitW_eq_ast]
      let sp := litWSpec (atomicSig ℓ Pt) AOps (extractPtPrfIface ℓ Pt)
      let spC := litWSpec (atomicSig ℓ Pt) AOps (coinOnlyIface ℓ Pt)
      have _ := fun {Δ t} c => astCompM_compCoinToPrf_lit (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Γ := Δ) (t := t) c
      have _ := astCompM_wk1Comp sp; have _ := astExprM_renExpr sp; have _ := astCompM_renComp sp
      have _ := astExprM_renExpr spC; spk_init_ast_close (coinOnlyIface ℓ Pt), spC
    have := compLitW_hop2PrfStepTrackC_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam hbq hbq1 hbc hbc1 hbj
    have hF : compLitW (spkHop2PrfProgHaltedReal (Pt := Pt) C K Dh encPt encT decT
        defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) j).finish ≤ 100 := by
      dsimp only [spkHop2PrfProgHaltedReal, hop2GameTrackRed]; rw [compLitW_eq_ast]; fast_ast
    dsimp only [spkHop2PrfProgHaltedReal, hop2GameTrackRed] at hF ⊢; omega

omit hW in
/-- **`XS` tight static cap** (`100M` bits, `140k` instrs) for `spkLeakRedU`. -/
theorem spkLeakRedU_tight36 :
    Red1StaticCap 100000000 140000
      (dynSpkCompiledRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).spkLeakRedU := by
  have hw64 : 64 ≤ w := hWin.1
  have hP192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
  have hwN : w ≤ 2 ^ 192 + 2 ^ 37 := by have : w < 2 ^ w := Nat.lt_two_pow_self; omega
  have hcapW : wordCap w ≤ 2 ^ 192 + 2 ^ 37 := by unfold wordCap; omega
  have h512 : 512 ≤ 2 ^ 192 + 2 ^ 37 := by norm_num
  have hPtN : ptBitsOf Pt ≤ 2 ^ 192 + 2 ^ 37 := by omega
  have hℓN : 8 * ℓ ≤ 2 ^ 192 + 2 ^ 37 := by omega
  have hcapU : spkLeakUCap ≤ 2 ^ 192 + 2 ^ 37 := by unfold spkLeakUCap; norm_num
  let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
  let EC := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (preReSampAtomicSampCode (J := Computational.Proofs.ReductionDsl.OpQuerySess.sessIface ℓ Pt (PtPrfG Pt)
      C K Dh encPt encT decT lam (withBaseSmp (extractPtPrfBaseIface ℓ Pt))) rfl w hw0)
    (spkPureRestQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0 spkLeakUCap) concreteCompMapCfmCode
  have hEL : ExtOpLen sessOpLenTight E := sessPureExtCode_extOpLen C K Dh encPt encT decT lam hw64
  have hEW : ExtWOp (2 ^ 192 + 2 ^ 37) (sessOpWTight ℓ) E :=
    sessPureExtCode_extWOp_tight C K Dh encPt encT decT lam hw64 (by norm_num) hwN
  have hER : ExtR 7 E := sessPureExtCode_extR ℓ Pt C K Dh encPt encT decT lam w hw64
  have hECW : ExtWC (2 ^ 192 + 2 ^ 37) EC :=
    asmExtWC _ _ _ (by norm_num) (preReSampAtomicSampCode_sessRest_W hw0 (by norm_num) hcapW h512)
      (spkPureRestQueryCode_queryW hw0 hwN h512 hPtN hℓN hcapU) (concreteCompMapCfmCode_W (by norm_num))
  have hECL : ExtCodeCLBy 75 (fun _ => 120) EC :=
    asmExtCodeC_extCodeCLBy _ _ (preReSampAtomicSampCode_sessRest_L hw0 (by omega) le_rfl)
      (spkPureRestQueryCode_queryLBy hw0)
  have hERC : ExtRC 7 EC :=
    asmExtRC _ _ _ (by decide) ⟨fun _ => by change 1 + 2 ≤ 7; decide⟩
      ⟨fun _ => by change 1 + 2 ≤ 7; decide⟩ (concreteCompMapCfmCode_R le_rfl)
  have hRw := liftRestRed_spkLeakU_eq ℓ Pt C K Dh encPt encT decT lam (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
  let Rp := spkLeakUPreReSampProg ℓ Pt (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
  have hLI : compLen E EC Rp.init ≤ 200 := (compLen_le_tightCompLen hEL hECL Rp.init).trans
    (by dsimp only [Rp, spkLeakUPreReSampProg, tightCompLen, tightExprLen]; omega)
  have hLS : compLen E EC Rp.handle ≤ 200 := (compLen_le_tightCompLen hEL hECL Rp.handle).trans
    (by dsimp only [Rp, spkLeakUPreReSampProg, tightCompLen, tightExprLen]; omega)
  have hLF : compLen E EC Rp.finish ≤ 200 := (compLen_le_tightCompLen hEL hECL Rp.finish).trans
    (by dsimp only [Rp, spkLeakUPreReSampProg, tightCompLen, tightExprLen]; omega)
  have hW0 : compOpW (sessOpWTight ℓ) Rp.init + compOpW (sessOpWTight ℓ) Rp.handle +
      compOpW (sessOpWTight ℓ) Rp.finish = 0 := rfl
  have hLit0 : compLitW Rp.init + compLitW Rp.handle + compLitW Rp.finish = 0 := rfl
  have nI : compNodes Rp.init = 7 := rfl; have nS : compNodes Rp.handle = 7 := rfl
  have nF : compNodes Rp.finish = 2 := rfl
  have dU := flatPt_desLen_unit (ℓ := ℓ) (Pt := Pt) (tD := 2 ^ 26 + spkPhaseSlack ℓ n) (tS := 2 ^ 26 + spkPhaseSlack ℓ n) hw0
  have dQ := flatPt_desLen_PtT (ℓ := ℓ) (Pt := Pt) (tD := 2 ^ 26 + spkPhaseSlack ℓ n) (tS := 2 ^ 26 + spkPhaseSlack ℓ n) hw0
  have dB := flatPt_desLen_bool (ℓ := ℓ) (Pt := Pt) (tD := 2 ^ 26 + spkPhaseSlack ℓ n) (tS := 2 ^ 26 + spkPhaseSlack ℓ n) hw0
  have sR := flatPt_serLen_bv256 (ℓ := ℓ) (Pt := Pt) (tD := 2 ^ 26 + spkPhaseSlack ℓ n) (tS := 2 ^ 26 + spkPhaseSlack ℓ n) hw0
  have sB := flatPt_serLen_bool (ℓ := ℓ) (Pt := Pt) (tD := 2 ^ 26 + spkPhaseSlack ℓ n) (tS := 2 ^ 26 + spkPhaseSlack ℓ n) hw0
  dsimp only [dynSpkCompiledRedsTight]; unfold compilePureRestAdv
  refine compileRedB_tight_cap (N := 2 ^ 192 + 2 ^ 37) (cP := 1600) (Lbody := 600) (Wtot := 0)
    (opW := sessOpWTight ℓ) E EC _ _ (by norm_num) (by norm_num) hwN hEW hECW ?_ ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num)
  · exact nativeRC_pcCaps (cP := 1600) (by norm_num) E EC _ _
      (flatPtCodecCode_small hw0 hwN h512 hPtN hℓN) (by norm_num) (by norm_num) (by norm_num)
      (by rw [dU, sR]; norm_num) (by rw [dQ, sR]; norm_num) (by rw [dB, sB]; norm_num)
      (by rw [hRw, dU, sR]; dsimp only [Rp] at hLI; omega)
      (by rw [hRw, dQ, sR]; dsimp only [Rp] at hLS; omega)
      (by rw [hRw, dB, sB]; dsimp only [Rp] at hLF; omega)
  · rw [hRw]
    have qI := compReq_le_nodes E EC (by decide) hER hERC Rp.init
    have qS := compReq_le_nodes E EC (by decide) hER hERC Rp.handle
    have qF := compReq_le_nodes E EC (by decide) hER hERC Rp.finish
    dsimp only [nativeRC, spkLeakRedUParams, initPCN, handlePCN, finishPCN, Rp] at qI qS qF nI nS nF ⊢
    omega
  · rw [hRw]; dsimp only [Rp] at hLI hLS hLF; omega
  · rw [hRw]; dsimp only [Rp] at hW0 hLit0; omega

/-- All 4 SPK fields of `SessRedsStaticCapsAt SessChainBudget.tight36 qep q (dynSessionRAMRedsTight ...)`. -/
theorem dynSpkReds_tight36 [Inhabited Pt] :
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
    let B := SessChainBudget.tight36
    Red1StaticCap B.tierM1_B B.tierM1_L D.spk.spkLeakRed ∧
      Red1StaticCap B.tierXS_B B.tierXS_L D.spk.spkLeakRedU ∧
      (∀ j < spkSwapHybridCount, Red1StaticCap B.tierM2_B B.tierM2_L (D.spk.hop2PrgRedK j)) ∧
      (∀ j < spkSwapHybridCount, Red1StaticCap B.tierM2_B B.tierM2_L (D.spk.hop2PrfRedK j)) :=
  ⟨(spkLeakRed_raw_cap hWin hW hℓ hPt C K Dh encPt encT decT lam hw0).mono (by decide) (by decide),
    spkLeakRedU_tight36 hWin hℓ hPt C K Dh encPt encT decT lam hw0,
    fun _ hj => (hop2PrgRedK_raw_cap hWin hW hℓ hPt C K Dh encPt encT decT lam hw0 hj).mono (by decide) (by decide),
    fun _ hj => (hop2PrfRedK_raw_cap hWin hW hℓ hPt C K Dh encPt encT decT lam hw0 hj).mono (by decide) (by decide)⟩

end ExportedSpkAndEpoch0

end Computational.Proofs.WordRAM.Session.DynSpkRegimeTightSpk
