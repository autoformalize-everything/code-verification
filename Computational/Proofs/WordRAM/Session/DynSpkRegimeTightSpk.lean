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
  CostedReduction Expr GameCodec Iface Ops PtT Sig Ty atomicSamplers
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
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (astCompM)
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
open Computational.Proofs.WordRAM.Session.DynSpkRegimeTightFig8Core (astCompM_liftCompCoins
  astCompM_renComp astCompM_wk1Comp astExprM_liftExpr astExprM_renExpr astExprM_wk1Expr
  cWeightForm_eq_ast cWeightSpec compLitW_eq_ast liftE2ESpec litWSpec)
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

/-! ## §3. Modular Zero-Heartbeat Sharp Weight & `compLitW` Bounds -/

section SharedSharpWeights

private def ptQWSharp (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    (extractPtPrfIface ℓ Pt).Tag → ℕ :=
  fun g => sessPtTagLenSharp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (.inr (.inr g)) + 12

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "PLift" => pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
local notation "PtQWS" => ptQWSharp ℓ Pt C K Dh encPt encT decT lam
local notation "CoinSp" => cWeightSpec (O := AOps) (coinOnlyIface ℓ Pt) sharpOpMacroLDyn sharpOpWCap sharpSampM Empty.elim
local notation "PtSp" => cWeightSpec (O := AOps) (extractPtPrfIface ℓ Pt) sharpOpMacroLDyn sharpOpWCap sharpSampM PtQWS
local notation "PrgM" => prgCoinMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation "PrfM" => prfOracleMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)

private theorem astCompM_compCoinToPrf_cw
    (opM opW : (AOps).Op → ℕ) (sW : (atomicSamplers ℓ Pt).Samp → ℕ)
    (qW : (extractPtPrfIface ℓ Pt).Tag → ℕ)
    ⦃Γ : List (Ty ASig)⦄ ⦃t : Ty ASig⦄ (c : Comp AOps (coinOnlyIface ℓ Pt) Γ t) :
    astCompM (cWeightSpec (extractPtPrfIface ℓ Pt) opM opW sW qW) (compCoinToPrf c) =
      astCompM (cWeightSpec (coinOnlyIface ℓ Pt) opM opW sW Empty.elim) c := by
  rw [← cWeightForm_eq_ast, ← cWeightForm_eq_ast]; exact cWeight_compCoinToPrf opM opW sW qW c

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
    auto_ast))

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
    auto_ast))

local macro "hop2_cw_go" sp:term : tactic =>
  `(tactic| (
    have _ := fun {Δ t} c => astCompM_compCoinToPrf_cw (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
      (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      sharpOpMacroLDyn sharpOpWCap sharpSampM PtQWS (Γ := Δ) (t := t) c
    hop2_ast_run $sp, CoinSp))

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
  dsimp only [sharpCW, cWeight]; rw [cWeightForm_eq_ast]
  spk_ast_run CoinSp, (liftE2ESpec (coinOnlyIface ℓ Pt) rfl CoinSp)

private theorem unifInit_sharp_cw_le (idA idB : IdentityKey) :
    sharpCW sharpSampM Empty.elim
      (Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init.initEpoch0GsTrackC
        (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB) ≤ 14000000 := by
  dsimp only [sharpCW, cWeight]; rw [cWeightForm_eq_ast]
  spk_ast_run CoinSp, (liftE2ESpec (coinOnlyIface ℓ Pt) rfl CoinSp)

set_option maxRecDepth 4096 in
private theorem epoch0Handle_sharp_cw_le (q Δ qep : ℕ) :
    sharpCW sharpSampM Empty.elim
      (epoch0OracleStepTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q Δ qep
        (Γ := [Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step.epoch0HaltedStTy ℓ Pt,
          liftTy (Pt := Pt) smQT]) .v0 .v1) ≤ 245000000 := by
  dsimp only [sharpCW, cWeight]; rw [cWeightForm_eq_ast]
  spk_ast_run CoinSp, (liftE2ESpec (coinOnlyIface ℓ Pt) rfl CoinSp)

set_option maxRecDepth 4096 in
private theorem unifHandle_sharp_cw_le (q Δ qep : ℕ) :
    sharpCW sharpSampM Empty.elim
      (r1OracleStepTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q Δ qep) ≤ 200000000 := by
  dsimp only [sharpCW, cWeight]; rw [cWeightForm_eq_ast]
  spk_ast_run CoinSp, (liftE2ESpec (coinOnlyIface ℓ Pt) rfl CoinSp)

set_option maxRecDepth 4096 in
private theorem spkStepHaltedC_sharp_cw_le (q qep : ℕ) :
    sharpCW sharpSampM PtQWS (spkStepHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep) ≤
      318000000 := by
  dsimp only [sharpCW, cWeight]; rw [cWeightForm_eq_ast]
  spk_ast_run PtSp, (liftE2ESpec (extractPtPrfIface ℓ Pt) rfl PtSp)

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
  dsimp only [sharpCW, cWeight]; rw [cWeightForm_eq_ast]; hop2_cw_go CoinSp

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
  dsimp only [sharpCW, cWeight]; rw [cWeightForm_eq_ast]; hop2_cw_go PtSp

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
    auto_ast))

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
    dsimp only [sharpCW, cWeight]; rw [cWeightForm_eq_ast]; auto_ast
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
    dsimp only [sharpCW, cWeight]; rw [cWeightForm_eq_ast]; auto_ast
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
      dsimp only [sharpCW, cWeight]; rw [cWeightForm_eq_ast]
      spk_init_ast_close (extractPtPrfIface ℓ Pt),
        (cWeightSpec (O := AOps) (extractPtPrfIface ℓ Pt) sharpOpMacroLDyn sharpOpWCap sharpSampM PtQWS)
    have hFin : sharpCW sharpSampM PtQWS (spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt
        encT decT defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q)).finish ≤ 500000 := by
      dsimp only [spkLeakRedRInProgHaltedReal, sharpCW, cWeight]; rw [cWeightForm_eq_ast]; auto_ast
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
      dsimp only [spkLeakRedRInProgHaltedReal]; rw [compLitW_eq_ast]; auto_ast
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
      dsimp only [prgCoinMode, sharpCW, cWeight]; rw [cWeightForm_eq_ast]
      spk_init_ast_close (coinOnlyIface ℓ Pt),
        (cWeightSpec (O := AOps) (coinOnlyIface ℓ Pt) sharpOpMacroLDyn sharpOpWCap sharpSampM Empty.elim)
    have := hop2PrgStepTrackC_sharp_cw_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q (qepClamp qep q) j
    have hFin : sharpCW sharpSampM Empty.elim (spkHop2PrgProgHaltedReal (Pt := Pt) C K Dh encPt
        encT decT defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) j).finish ≤ 500000 := by
      dsimp only [spkHop2PrgProgHaltedReal, hop2GameTrackRed, sharpCW, cWeight]; rw [cWeightForm_eq_ast]; auto_ast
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
      dsimp only [spkHop2PrgProgHaltedReal, hop2GameTrackRed]; rw [compLitW_eq_ast]; auto_ast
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
      dsimp only [sharpCW, cWeight]; rw [cWeightForm_eq_ast]
      let sp := cWeightSpec (O := AOps) (extractPtPrfIface ℓ Pt) sharpOpMacroLDyn sharpOpWCap sharpSampM PtQWS
      let spC := cWeightSpec (O := AOps) (coinOnlyIface ℓ Pt) sharpOpMacroLDyn sharpOpWCap sharpSampM Empty.elim
      have _ := astCompM_compCoinToPrf_cw (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) sharpOpMacroLDyn sharpOpWCap sharpSampM PtQWS
      have _ := astCompM_wk1Comp sp; have _ := astExprM_renExpr sp; have _ := astCompM_renComp sp
      have _ := astExprM_renExpr spC; spk_init_ast_close (coinOnlyIface ℓ Pt), spC
    have := hop2PrfStepTrackC_sharp_cw_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q (qepClamp qep q) j
    have hFin : sharpCW sharpSampM PtQWS (spkHop2PrfProgHaltedReal (Pt := Pt) C K Dh encPt
        encT decT defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) j).finish ≤ 500000 := by
      dsimp only [spkHop2PrfProgHaltedReal, hop2GameTrackRed, sharpCW, cWeight]; rw [cWeightForm_eq_ast]; auto_ast
    rw [hEqR]; dsimp only [spkHop2PrfProgHaltedReal, hop2GameTrackRed] at hFin ⊢; omega
  · dsimp only [dynHop2PrfRedKTier1]; rw [dynPatchInitOnlyRed_compLitW_eq R₀ hInst, hEqR]
    have hI : compLitW (hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT
        defaultIdKey defaultIdKey lam j) ≤ 400 := by
      rw [compLitW_eq_ast]
      let sp := litWSpec (atomicSig ℓ Pt) AOps (extractPtPrfIface ℓ Pt)
      let spC := litWSpec (atomicSig ℓ Pt) AOps (coinOnlyIface ℓ Pt)
      have _ := astCompM_compCoinToPrf_lit (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      have _ := astCompM_wk1Comp sp; have _ := astExprM_renExpr sp; have _ := astCompM_renComp sp
      have _ := astExprM_renExpr spC; spk_init_ast_close (coinOnlyIface ℓ Pt), spC
    have := compLitW_hop2PrfStepTrackC_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam hbq hbq1 hbc hbc1 hbj
    have hF : compLitW (spkHop2PrfProgHaltedReal (Pt := Pt) C K Dh encPt encT decT
        defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) j).finish ≤ 100 := by
      dsimp only [spkHop2PrfProgHaltedReal, hop2GameTrackRed]; rw [compLitW_eq_ast]; auto_ast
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
