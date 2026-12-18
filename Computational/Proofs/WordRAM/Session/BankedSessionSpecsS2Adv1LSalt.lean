/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs  -- proof-setup: allow-public-import SessAdv1Spec, sessAllPrimCap, sessPhaseTimeSlot, sessQueryMaxSaltPrf, sessQueryMaxSlot, sessSlotAnsCap, sessSlotQPred appear in exported lSaltRed theorems
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight  -- proof-setup: allow-public-import dynSessionRAMRedsTight, dynHop2CoinParamsTight, dynHop2PtPrfParamsTight appear in exported lSaltRed theorems
public import Computational.Proofs.WordRAM.Session.LinkInst  -- proof-setup: allow-public-import pos_of_ramWordWindow appears in exported lSaltRed theorems
public import Computational.Proofs.WordRAM.Session.SpkCompile  -- proof-setup: allow-public-import SessBaseRedParams and SessCoinBaseRedParams appear in exported lSaltRed theorems
public import Computational.Specifications.LibsignalCli.CliBudgets
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Session.BankedRegimeS2Adv1Core
import ProofLib.Solvers
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryPad
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse
import Computational.Proofs.WordRAM.Compile.InlineWordOps
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.UnifSampRand
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Base
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Canon
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1PhaseCore
import Computational.Proofs.WordRAM.Session.AutoSessBankedS2Core
import Computational.Proofs.WordRAM.Session.AutoSessBankedS2TwoStage
import Computational.Proofs.WordRAM.Session.DynFsCompiledRedsStatic
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsFsSim
import Computational.Proofs.WordRAM.Session.DynIdsTransducers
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
import Computational.Proofs.WordRAM.Session.FsSim1Inst
import Computational.Proofs.WordRAM.Session.FsSim2Base
import Computational.Proofs.WordRAM.Session.FsSim2Ops
import Computational.Proofs.WordRAM.Session.FsSimBase
import Computational.Proofs.WordRAM.Session.FsSimLSaltInst
import Computational.Proofs.WordRAM.Session.FsSimLWireBase
import Computational.Proofs.WordRAM.Session.FsSimSlotAeadOps
import Computational.Proofs.WordRAM.Session.FsSimSlotBase
import Computational.Proofs.WordRAM.Session.FsSimSlotOps
import Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst
import Computational.Proofs.WordRAM.Session.FsSimSlotStep
import Computational.Proofs.WordRAM.Session.FsSliceInst
import Computational.Proofs.WordRAM.Session.FsWireSurj
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.NatFieldsFit
import Computational.Proofs.WordRAM.Session.SessionTouchedClose
import Computational.Proofs.WordRAM.Session.SessionTouchedLWire
import Computational.Proofs.WordRAM.Session.SpkEpoch0Side
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.WireSurjIso
import Mathlib.Data.Nat.Log

/-!
# Unconditional `#22` Slice `s2` `lSaltRed` Banked Phase Spec (`BankedSessionSpecsS2Adv1LSalt`)

**Not trusted.** Discharges the `SessionRedsPhaseSpecs.lSaltRed` field (`BankedSessionSpecs.lean`)
for `(dynSessionRAMRedsTight …).fs.lSaltRed` with zero open obligations and zero `Fits w (qep + 1)`
hypothesis:

1. **`dynFsLSaltRed_sessAdv1Spec_at` & `dynFsLSaltRed_sessAdv1Spec`**: proves `SessAdv1Spec` on
   `SlotG Pt ℓ → SaltPrfG` at `sessPhaseTimeSlot` and `ratchetFsAdapterBudgetN (fsQ q) (qep + 1)`
   by transferring `lSalt_step_runtime` across `ElimDynTransfer*`, proving tight dynamic
   `CompXBSum` bounds (`XI ≤ fsSlotActualXI q`, `XS ≤ fsSlotActualXS ℓ n_red q`,
   `XF ≤ fsSlotActualXF`), and closing all 3 phases via
   `BankedSessionSpecsS2Adv1PhaseCore.dynFsSlot1_phases_closed`.
2. **Closed `0`-hypothesis Regime A (`w = 64, ℓ = 999999, n = 2 ^ 20, qep = 105, q = 100`) &
   wide-word Regime B (`w = 192, ℓ = 999999, n = 2 ^ 130, qep = 2 ^ 30 + 5, q = 2 ^ 30`, zero
   `ramWireMax`) witnesses** at both `BitVec 256` and ground `X25519Pt` (`realPEParams`, `x25519Dh`).

LEAVES: `#22` (`TCH-2` Session `s2` `lSaltRed`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.AEAD.Costed (lctTy saltWireOps saltWireSig slotAdTy wireTagTy)
open CryptoGames.CBC (Plain nBlocks)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Dh x25519EncPt x25519EncT)
open CryptoGames.Ratchet.LibsignalInst (dummyKey)
open CryptoGames.Ratchet.LibsignalInst.Costed (chalOptTy chalPairTy eqChalSomeE eqSaltE lSaltDecC
  lSaltEncC lSaltRedProg orE saltOfE saltRedStTy)
open CryptoVerification.E2E (Bytes idsOf ratchetFsAdapterBudgetN)
open CryptoVerification.E2E.Abstract (instBitCodecX25519PtAbstract instInhabitedX25519PtAbstract
  saltPrfAnsBudget sessionWireMin)
open CryptoVerification.E2E.RAM (PtPrfG SaltPrfG SessPrimArgs SlotG fsQ gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.SignalSession (realPEParams)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer OracleRangeCodec RAMInstr
  RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMSnapshot RAMWidthOK RAMWordWindow
  ShortAnsAt ansBudgetSum stepFuel)
open MainSecurity.RAMBound (nativeWire)
open ReductionDsl (AtomicPureOp AtomicSort AtomicSymOp B BV256 Comp CostedReduction Env Expr Iface
  Ops PlainT Sig Ty U64 UniformSamplerTag Var atomicFsOps atomicPureOps atomicSig bits
  derivedMsgKeysT extractPtPrfBaseIface liftRen saltPrfTargetIface slotAdOfV slotAdT slotAdV
  slotOtccaCodec slotOtccaTargetIface toLEBytes wireSaltCtOfV wireSaltCtT wireSaltCtV
  wireSignalHdrT)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1LSalt

open Computational.Proofs.LibsignalCli.ConcreteX25519Group (x25519DecT_x25519EncT)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_bool_length
  encode_unit_length lawfulBitCodec_bitVec)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst fsLSaltRedAtomic
  lSaltMacroBundle swBaseTy)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle castHandle compWkTop1
  compilePureComp compilePureComp_queries_le compilePureExpr compilePureRed mapPureCtx)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKDecExpr aeadKEncExpr
  clampedProtoSignalCodec eqSaltExpr exprWkTop1 idKeyLitExpr lHeaderExpr opPtEncPk opPure opSym
  pkLitExpr saltOfSlotAdExpr sampleIdealComp sampleU64Comp signalEncodeSerOnlyExpr)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQTbl RestQ TEmbed guardQ
  inlRed liftC liftE liftRed qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_option_none_len
  encode_option_some_len encode_prod_len encode_sum_inl_len encode_sum_inr_len)
open Computational.Proofs.WordRAM.Compile.CanonQueries (GenCanonC)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFOpB_covers compMFTbl compSz)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB compQFit)
open Computational.Proofs.WordRAM.Compile.DynSites (dynX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (compileExpr exprExtra exprLen exprReq)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (asmExtCodeC concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (encode_bytes_length)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW gsupp numRegs opFitsK
  wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InOK LayoutOK)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queries_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampCodeR_XS)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_bitCodecPt lawful_publicKey
  lawful_saltPrfG_domain)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainStages (PhaseQSpec StagePhaseQBound
  stageQBufOKWhere)
open Computational.Proofs.WordRAM.Link.BankedChainStep (PassAInMode)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (encode_salt32OfV saltPrfCod_adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec sLayPt)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.Session.BankedRegimeS2Adv1Core (compFitsW_dynFinishWrap
  compFitsW_dynHandleWrap compFitsW_dynInitWrap compOpWeight compOpWeight_reSampC
  compOpWeight_renameM compQFit_of_queriesIn_shared compXBSum_dynHandleWrap
  compXBSum_sampleIdealComp_generic costedRed_heq_parts dynFinishWrap dynHandleWrap dynInitWrap
  dynWrap_cost_nodes_queries exprOpWeight exprOpWeight_compilePureExpr_le
  fsSlot_total_time_le_shared fsTblAdv_postE_renameM gsupp_bind_eq gsupp_ret_eq
  gsupp_wireEval_query_eq liftC_noStbl_queries_inl_le liftC_queries_game_eq
  mem_gsupp_dynHandleWrap mem_gsupp_dynInitWrap natFieldsFit_slot_of_natFit60
  noLIdsC_compilePureComp_of noLIdsE_compilePureExpr_of postStep_of_slotRespOK_shared
  queriesIn_isLeft_of_fsPadSmallTag queries_congr_wQ queries_inlR_eq queries_renameM_eq
  ren2_env_eq ren3_env_eq sessAllPrimCap_eq_local shortAnsNonemptyAt_sum_default
  slotLiftE_sampleIdeal_tail_ok_shared)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessAdv1Spec
  sessAdv1Spec_hQOutSem_of_qGame_le sessAllPrimCap sessPhaseTimeSlot sessQueryMaxSaltPrf
  sessQueryMaxSlot sessSlotAnsCap sessSlotQPred sessSlotQPred_encode_le
  shortAnsNonemptyAt_sessAllPrimCap)
open Computational.Proofs.WordRAM.Session.AutoSessBankedS2Core (compXBSum_of_compXB noLIdsC_reSampC
  bits_div_256_of_fits_local bytesLen32_op_ok_local bytesTake32_op_ok_local
  bv256Lit0_op_ok_local slotLiftE_signalEncodeSerOnlyExpr_ok_local
  noLIdsE_liftStaticE noLIdsC_liftStaticC noLIdsE_renameM noLIdsC_renameM)
open Computational.Proofs.WordRAM.Session.AutoSessBankedS2TwoStage (sessAdv1Spec_of_phases_closed)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Base (dynFsLSaltRed_fsPreSmall
  fsLiftRest1_reSampR_small_and_ops fsPadSmallTag fsPadSmallTag_isLeft)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Canon (asmCompileComp_canonSum_on
  saltPrfQC_canonOn stageQBufOKWhereLocal stageQBufOKWhere_of_fsPad)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1PhaseCore (
  dynFsSlot1_phases_closed fsSlotActualXF fsSlotActualXI fsSlotActualXS fsSlotTightDelta
  fsSlotTight_bank_and_fits fsSlot_wPrimExtra_sum_le mul_1536_wtStageExtra_le_saltPrfQC_XQ
  shortAnsAt_to_fsSaltPadA)
open Computational.Proofs.WordRAM.Session.DynFsCompiledRedsStatic (dynFsCompiledReds_static)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT PureOpLift appendEnv defaultIdOf
  dynExtOps dynInTy elimDynComp elimDynRed instDynComp instDynRed liftC_elimDynComp_queries_eq
  liftStaticC liftStaticE noLIdsC noLIdsE pureOpLiftFs ren2 ren3)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynFsLSaltRed dynFsLSaltRedExt
  dynFsLSaltRedExt_inst_fs dynFsLSaltRedR_ops fsLSaltRedAtomicExt lSaltMacroBundleExt)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFig8XS dynFsCompileCodeInst
  dynFsCompiledReds dynFsSlotCC)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynHop2CoinParamsTight
  dynHop2PtPrfParamsTight dynSessionRAMRedsTight)
open Computational.Proofs.WordRAM.Session.ElimDynTransfer (compFitsW_liftC_elimDynComp
  exactX_liftC_elimDynComp_le)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (cDepth cDepth_inlR cDepth_renameM
  compFitsW_inlR_iff compFitsW_renameM_iff compNodes_inlR compNodes_renameM compQFit_inlR_iff
  compQFit_renameM_iff compReq_asm_le_cDepth cost_inlR eDepth eDepth_renameM exactX_inlR_eq
  exactX_renameM_eq gsupp_inlR_eq reSampC_elimDynComp reSampC_instDynComp reSampC_renameM
  reSampR_elimDynRed reSampR_instDynRed wireEval_renameM_eq)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (PureOpEmb
  cDepth_liftC_elimDynComp_le compNodes_liftC_elimDynComp_le cost_liftC_elimDynComp_le maxLIdsC
  maxLIdsC_eq_zero_of_noLIds maxLIdsE maxLIdsE_eq_zero_of_noLIds pureOpEmbFs
  wireEval_liftC_elimDynComp_eq)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsLiftRest1 fsPadIface fsPadSurj fsTblAdv)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsDst fsFB fsHB fsOtherTD fsOtherTS
  fsOtherXMax fsPrimAnsCap fsSlotAnsCap saltPrfQC slotOtccaQC)
open Computational.Proofs.WordRAM.Session.FsExtCode (fsAdvSampCode fsAdvSampCode_R fsAdvSampCode_ok35
  fsEMF fsEMF0 fsEMF0_opTableOKSize fsOpB)
open Computational.Proofs.WordRAM.Session.FsIterSum (CompXBSum compXBSum_sampleIdealBlocksC envRen
  fsEMF_eq_fsEMF0 sampleIdealBlocksC sampleIdealBlocksC_gsupp_len)
open Computational.Proofs.WordRAM.Session.FsLiftCost (lSaltRed_hcost)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (slotRTSer slotRTSer_bits_inl
  slotRTSer_bits_inr)
open Computational.Proofs.WordRAM.Session.FsReSamp (fsSampFn saltPrfTargetIfaceR saltPrfWireSurjR
  slotOtccaTargetIfaceR)
open Computational.Proofs.WordRAM.Session.FsSim1Inst (encode_vec8_length gsuppFiniteAll_of_padA
  inOK_of_len_le_slot nativeWire_decodeOut slotG_range_lawful)
open Computational.Proofs.WordRAM.Session.FsSim2Ops (bindSumBound compXBSum_bind_of_finite)
open Computational.Proofs.WordRAM.Session.FsSimBase (fsCovPrimAns fsSaltPadA fsSlotPadA
  padDomCodec padPairCodec slotG_sigma_split valFitsW_of_fsSaltPadA)
open Computational.Proofs.WordRAM.Session.FsSimLSaltInst (lSalt_step_runtime)
open Computational.Proofs.WordRAM.Session.FsSimLWireBase (qFree_renameM_eq)
open Computational.Proofs.WordRAM.Session.FsSimSlotAeadOps (slotLiftE_aeadKDecExpr_ok
  slotLiftE_aeadKEncExpr_ok slotLiftE_lHeaderExpr_ok slotLiftE_signalMsgEncode)
open Computational.Proofs.WordRAM.Session.FsSimSlotBase (ChalBound SlotAdBound SlotRespOK
  WireSaltCtBound encode_wireSaltCtOfV_len exactX_eq_dynX_direct fits_bytes_of_len fits_of_lt_2p64
  fits_opFitsK_of_headroom fsEMF_extR7 fsTbl_postE_nodes inlR_renameM sessOK_ite_max slotE
  slotE_opX_le slotLiftE slotQueryFit_dec_bound slotQueryFit_enc_bound slotSiteD valFitsW_bv256
  valFitsW_slotQenc valFitsW_u64)
open Computational.Proofs.WordRAM.Session.FsSimSlotOps (eqSaltExpr_ok idKeyLitExpr_ok
  liftC_renameM liftE_renameM qFree_idKeyLitExpr qFree_pkLitExpr qFree_saltOfSlotAdExpr
  sessOK_wk1 sessOK_wkTop1 slotLiftE_ite_eq slotLiftE_letE_eq slotLiftE_pair slotLiftE_renameM
  slotLiftE_ret_of_qFree wkTop1Ren)
open Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst (compNodes_liftC_le_tightCN exprNoOp
  srcExprN srcTightCN srcTightEN swOpB swOpMacro_exprNodes_le swOpMacro_tightEN_le swOpN tightCN
  tightCN_compilePureComp_le tightCN_reSampC tightCN_renameM tightEN tightENP)
open Computational.Proofs.WordRAM.Session.FsSimSlotStep (qFree_compile_eqChalSomeE
  slotCompileE slotLiftE_compile_eqChalSomeE_ok slotLiftE_inl_eq slotLiftE_inr_eq
  slotLiftE_or_sessOK slotLiftE_some slotLiftE_wkTop1)
open Computational.Proofs.WordRAM.Session.FsSliceInst (fits_fsPrimAnsCap)
open Computational.Proofs.WordRAM.Session.FsWireSurj (saltPrfWireBij)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessSendMaxSlot slotQueryFit)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.SessionTouchedClose (compileExpr_fsEMF97_okT)
open Computational.Proofs.WordRAM.Session.SessionTouchedLWire (RedGenOK1HTSum dynLSaltRed_genHTSum)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams)
open Computational.Proofs.WordRAM.Session.SpkEpoch0Side (e0_leafPremises_regimeA
  e0_leafPremises_regimeB)
open Computational.Proofs.WordRAM.Session.SpkExtCode (finishPCN handlePCN initPCN nativeRC)

/-! ## §1. Local Type Abbreviations & `saltLiftE ↔ slotLiftE` `exactX` Transfer -/

section SaltSlotBridge

private abbrev saltStAT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod .bool (.opt (.prod slotAdT wireSaltCtT))

private abbrev saltReplyAT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .sum (.opt wireSaltCtT) (.opt PlainT)

private abbrev saltPadI (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) :=
  fsPadIface ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)

private abbrev slotPadI (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) :=
  fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)

private abbrev saltE (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) :=
  fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)

private abbrev saltEC (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n : ℕ) :
    ExtCodeC (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) :=
  asmExtCodeC (fsAdvSampCode ℓ Pt C encT SaltPrfG w hw0)
    (saltPrfQC ℓ Pt C encT w hw0 n) concreteCompMapCfmCode

private theorem saltEC_sampX_eq {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ}
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (s x) :
    (saltEC ℓ Pt C encT w hw0 n).sampX s x = 6 :=
  congrArg (· + 6) (unifSampCodeR_XS (I := saltPadI ℓ Pt C encT w hw0) (atomicBaseRand ℓ Pt w hw0) rfl s x)

private abbrev slotEC (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n : ℕ) :
    ExtCodeC (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) :=
  asmExtCodeC (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) w hw0)
    (slotOtccaQC ℓ Pt C encT w hw0 n) concreteCompMapCfmCode

private abbrev saltLiftE {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey) {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) Γ t :=
  Comp.inlR _ _ (liftE (saltPrfTargetIfaceR ℓ Pt w hw0)
    (TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG) (fsTblAdv ℓ Pt C encT SaltPrfG) (noStbl _) e)

private abbrev saltLiftC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey) {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} (c : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) Γ t) :
    Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) Γ t :=
  Comp.inlR _ _ (liftC (saltPrfTargetIfaceR ℓ Pt w hw0)
    (TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG) (fsTblAdv ℓ Pt C encT SaltPrfG) (noStbl _)
    (reSampC (fsSampFn ℓ Pt w hw0) c))

private abbrev SaltRdyn (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :=
  fsLiftRest1 ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
    (reSampR (fsSampFn ℓ Pt w hw0) (dynFsLSaltRed (Pt := Pt) ℓ C encT))

private abbrev saltChalTag (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) :
    (saltPadI ℓ Pt C encT w hw0).Tag :=
  .inl (.inr (.inr (show (saltPrfTargetIfaceR ℓ Pt w hw0).Tag from ())))

private abbrev SaltSlotEq {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (n : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cS : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) Γ t)
    (cL : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) Γ t)
    (ρ : Env Γ) : Prop :=
  gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n) (wireEval cS ρ) =
    gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n) (wireEval cL ρ) ∧
  exactX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w) (saltEC ℓ Pt C encT w hw0 n) cS ρ =
    exactX (fsSlotPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w) (slotEC ℓ Pt C encT w hw0 n) cL ρ

private theorem fsTblAdv_pure_none (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) {ιW : Type} (W : OracleSpec ιW) (p : AtomicPureOp) :
    (fsTblAdv ℓ Pt C encT W ((pureOpEmbFs ℓ Pt C encT).toOp p)).isSome = false := rfl

private theorem inlR_renameM_symm {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I' : Iface S T) (Rt : RestQ S T) {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I' Γ t) :
    Comp.inlR I' Rt (c.renameM ξ) = (Comp.inlR I' Rt c).renameM ξ :=
  (inlR_renameM I' Rt ξ c).symm

private theorem fsLiftC_renameM {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (c : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIfaceR ℓ Pt w hw0) Γ t) :
    liftC (saltPrfTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG)
      (fsTblAdv ℓ Pt C encT SaltPrfG) (noStbl _) (c.renameM ξ) =
    (liftC (saltPrfTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG)
      (fsTblAdv ℓ Pt C encT SaltPrfG) (noStbl _) c).renameM ξ :=
  liftC_renameM _ _ _ _ (fsTblAdv_postE_renameM ℓ Pt C encT SaltPrfG) ξ c

private def nonPureW {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} :
    (atomicFsOps ℓ Pt C encT).Op → ℕ
  | .inl _ => 0
  | .inr _ => 1

private theorem saltPadA_gsuppFinite {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ}
    (hw0 : 0 < w) (hPtL : LawfulBitCodec Pt) (C : Crypto) (encT : Pt → PublicKey) :
    GsuppFiniteAll (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n) :=
  gsuppFiniteAll_of_padA hPtL (fun _ _ _ h => h) (fun _ => ⟨saltPrfCod_adm, 2048, fun _ _ h => h⟩)
    (fun _ _ _ h => h)

private theorem ret_gsupp_exactX_eq {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) (ρ : Env Γ) :
    SaltSlotEq hw0 C encT n (.ret e) (.ret e) ρ :=
  ⟨(gsupp_ret_eq _ e ρ).trans (gsupp_ret_eq _ e ρ).symm, rfl⟩

private theorem bind_gsupp_exactX_eq {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {cS : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) Γ a}
    {cL : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) Γ a}
    {kS : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) (a :: Γ) b}
    {kL : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) (a :: Γ) b} {ρ : Env Γ}
    (hc : SaltSlotEq hw0 C encT n cS cL ρ) (hk : ∀ x : a.denote, SaltSlotEq hw0 C encT n kS kL (.cons x ρ)) :
    SaltSlotEq hw0 C encT n (.bind cS kS) (.bind cL kL) ρ := by
  refine ⟨?_, ?_⟩
  · dsimp only [wireEval]; rw [gsupp_bind_eq, gsupp_bind_eq, hc.1]
    exact Set.ext fun _ => exists_congr fun x => and_congr_right fun _ => by rw [(hk x).1]
  · dsimp only [exactX]
    refine congrArg₂ Nat.add hc.2 (congrArg sSup (Set.ext fun m => ?_))
    simp only [Set.mem_image, hc.1]; exact exists_congr fun x => and_congr_right fun _ => by rw [(hk x).2]

private theorem inlR_renameM_gsupp_exactX_eq {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Δ Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (ξ : ∀ ⦃u⦄, Var Δ u → Var Γ u)
    (cS : Comp (atomicFsOps ℓ Pt C encT)
      (withOpQ (saltPrfTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG) (fsTblAdv ℓ Pt C encT SaltPrfG) (noStbl _)) Δ t)
    (cL : Comp (atomicFsOps ℓ Pt C encT)
      (withOpQ (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)) (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)) Δ t)
    {ρ₀ : Env Δ} {ρ : Env Γ} (hξ : ∀ ⦃u⦄ (v : Var Δ u), ρ.get (ξ v) = ρ₀.get v)
    (hc : SaltSlotEq hw0 C encT n (Comp.inlR _ _ cS) (Comp.inlR _ _ cL) ρ₀) :
    SaltSlotEq hw0 C encT n (Comp.inlR _ _ (cS.renameM ξ)) (Comp.inlR _ _ (cL.renameM ξ)) ρ := by
  unfold SaltSlotEq
  rw [inlR_renameM_symm, inlR_renameM_symm, wireEval_renameM_eq ξ _ hξ, wireEval_renameM_eq ξ _ hξ,
    exactX_renameM_eq _ _ _ ξ _ hξ, exactX_renameM_eq _ _ _ ξ _ hξ]
  exact hc

private def noLoopQE {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey) :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} → Expr (atomicFsOps ℓ Pt C encT) Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a | _, _, .op _ a => noLoopQE C encT a
  | _, _, .letE a b | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b
  | _, _, .and a b | _, _, .pair a b | _, _, .cons a b | _, _, .take a b
  | _, _, .appendL _ a b | _, _, .tget a b => noLoopQE C encT a && noLoopQE C encT b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      noLoopQE C encT c && noLoopQE C encT a && noLoopQE C encT b
  | _, _, e@(.findB _ _ _) | _, _, e@(.anyB _ _ _)
  | _, _, e@(.mapB _ _ _) | _, _, e@(.foldrB _ _ _ _) => qFree (fsTblAdv ℓ Pt C encT SaltPrfG) e

private theorem qFree_salt_eq_slot {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    qFree (fsTblAdv ℓ Pt C encT SaltPrfG) e = qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) e := by
  induction e with
  | op o _ iha =>
    have ho : (fsTblAdv ℓ Pt C encT SaltPrfG o).isSome = (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ) o).isSome := by
      rcases o with _ | ⟨_⟩ | _ <;> rfl
    simp only [qFree, iha, ho]
  | _ => simp [qFree, *]

private theorem guardQ_gsupp_exactX_eq {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (atomicFsOps ℓ Pt C encT) Γ t)
    (cS : Comp (atomicFsOps ℓ Pt C encT)
      (withOpQ (saltPrfTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG) (fsTblAdv ℓ Pt C encT SaltPrfG) (noStbl _)) Γ t)
    (cL : Comp (atomicFsOps ℓ Pt C encT)
      (withOpQ (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)) (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)) Γ t)
    (ρ : Env Γ) (hc : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) e = false → SaltSlotEq hw0 C encT n (Comp.inlR _ _ cS) (Comp.inlR _ _ cL) ρ) :
    SaltSlotEq hw0 C encT n (Comp.inlR _ _ (guardQ (fsTblAdv ℓ Pt C encT SaltPrfG) e cS))
      (Comp.inlR _ _ (guardQ (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) e cL)) ρ := by
  dsimp only [guardQ]; rw [← qFree_salt_eq_slot C encT e]
  cases hq : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) e
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hc hq
  · simp only [↓reduceIte, Comp.inlR]; exact ret_gsupp_exactX_eq hw0 C encT e ρ

private theorem fsTblAdv_isSome_salt_eq_slot {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)
    (o : (atomicFsOps ℓ Pt C encT).Op) :
    (fsTblAdv ℓ Pt C encT SaltPrfG o).isSome = (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ) o).isSome := by
  rcases o with _ | ⟨_⟩ | _ <;> rfl

private theorem op_some_gsupp_exactX_eq {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : (atomicFsOps ℓ Pt C encT).Op)
    (hS : (fsTblAdv ℓ Pt C encT SaltPrfG o).isSome = true) (hL : (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ) o).isSome = true)
    (x : ((atomicFsOps ℓ Pt C encT).dom o).denote) (ρ : Env Γ) :
    let IS := withOpQ (saltPrfTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG) (fsTblAdv ℓ Pt C encT SaltPrfG) (noStbl _)
    let IL := withOpQ (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)) (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)
    SaltSlotEq hw0 C encT n
      (Comp.inlR IS _ (.bind (Comp.query (I := IS) (Sum.inl ⟨o, hS⟩) (.var .zero)) (.ret (((fsTblAdv ℓ Pt C encT SaltPrfG o).get hS).postE Γ))))
      (Comp.inlR IL _ (.bind (Comp.query (I := IL) (Sum.inl ⟨o, hL⟩) (.var .zero)) (.ret (((fsTblAdv ℓ Pt C encT (SlotG Pt ℓ) o).get hL).postE Γ))))
      (.cons x ρ) := by
  intro IS IL
  rcases o with _ | (⟨⟩ | sop)
  · exact Bool.noConfusion hS
  all_goals
    dsimp only [Comp.inlR]
    refine bind_gsupp_exactX_eq hw0 C encT ⟨?_, rfl⟩ (fun r => ret_gsupp_exactX_eq hw0 C encT _ (.cons r (.cons x ρ)))
    exact (gsupp_wireEval_query_eq (fsSaltPadA ℓ Pt C encT w hw0 n) (.inl (.inl ⟨_, hS⟩)) (.var (O := atomicFsOps ℓ Pt C encT) .zero) (.cons x ρ)).trans
      (gsupp_wireEval_query_eq (fsSlotPadA ℓ Pt C encT w hw0 n) (.inl (.inl ⟨_, hL⟩)) (.var (O := atomicFsOps ℓ Pt C encT) .zero) (.cons x ρ)).symm

private theorem gsupp_and_exactX_saltLiftE_eq_slotLiftE {ℓ w n : ℕ} {Pt : Type}
    [BitCodec Pt] [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    noLoopQE C encT e = true → ∀ (ρ : Env Γ), SaltSlotEq hw0 C encT n (saltLiftE hw0 C encT e) (slotLiftE hw0 C encT e) ρ := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _ ρ; exact ret_gsupp_exactX_eq hw0 C encT _ ρ
  | findB _ _ _ | anyB _ _ _ | mapB _ _ _ | foldrB _ _ _ _ =>
    intro hno ρ; dsimp only [saltLiftE, slotLiftE, liftE]
    exact guardQ_gsupp_exactX_eq hw0 C encT _ _ _ ρ fun hqf => Bool.noConfusion (hno.symm.trans hqf)
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
    intro hno ρ; dsimp only [saltLiftE, slotLiftE, liftE]
    refine guardQ_gsupp_exactX_eq hw0 C encT _ _ _ ρ fun _ => ?_
    dsimp only [Comp.inlR]; exact bind_gsupp_exactX_eq hw0 C encT (iha hno ρ) (fun x => ret_gsupp_exactX_eq hw0 C encT _ (.cons x ρ))
  | op o a iha =>
    intro hno ρ; dsimp only [saltLiftE, slotLiftE, liftE]
    by_cases hS : (fsTblAdv ℓ Pt C encT SaltPrfG o).isSome = true
    · have hL : (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ) o).isSome = true :=
      (fsTblAdv_isSome_salt_eq_slot C encT o).symm.trans hS
      simp only [hS, hL, ↓reduceDIte]
      exact bind_gsupp_exactX_eq hw0 C encT (iha hno ρ) (fun x => op_some_gsupp_exactX_eq hw0 C encT o hS hL x ρ)
    · have hL : ¬ (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ) o).isSome = true := by
        rw [← fsTblAdv_isSome_salt_eq_slot C encT o]; exact hS
      simp only [hS, hL]; refine guardQ_gsupp_exactX_eq hw0 C encT _ _ _ ρ fun _ => ?_
      dsimp only [Comp.inlR]; exact bind_gsupp_exactX_eq hw0 C encT (iha hno ρ) (fun x => ret_gsupp_exactX_eq hw0 C encT _ (.cons x ρ))
  | letE a b iha ihb =>
    intro hno ρ
    simp only [noLoopQE, Bool.and_eq_true] at hno
    dsimp only [saltLiftE, slotLiftE, liftE]
    refine guardQ_gsupp_exactX_eq hw0 C encT _ _ _ ρ fun _ => ?_
    dsimp only [Comp.inlR]; exact bind_gsupp_exactX_eq hw0 C encT (iha hno.1 ρ) (fun x => ihb hno.2 (.cons x ρ))
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb | tget a b iha ihb =>
    intro hno ρ
    simp only [noLoopQE, Bool.and_eq_true] at hno
    dsimp only [saltLiftE, slotLiftE, liftE]
    refine guardQ_gsupp_exactX_eq hw0 C encT _ _ _ ρ fun _ => ?_
    dsimp only [Comp.inlR, Comp.wk1]
    exact bind_gsupp_exactX_eq hw0 C encT (iha hno.1 ρ) fun x =>
      bind_gsupp_exactX_eq hw0 C encT (inlR_renameM_gsupp_exactX_eq hw0 C encT _ _ _ (fun _ _ => rfl) (ihb hno.2 ρ))
        fun y => ret_gsupp_exactX_eq hw0 C encT _ (.cons y (.cons x ρ))
  | ite c a b ihc iha ihb =>
    intro hno ρ
    simp only [noLoopQE, Bool.and_eq_true] at hno
    dsimp only [saltLiftE, slotLiftE, liftE]
    refine guardQ_gsupp_exactX_eq hw0 C encT _ _ _ ρ fun _ => ?_
    dsimp only [Comp.inlR, Comp.wk1]; refine bind_gsupp_exactX_eq hw0 C encT (ihc hno.1.1 ρ) fun x => ?_
    dsimp only [SaltSlotEq, wireEval, exactX, Expr.eval, Env.get, exprExtra]; cases x <;> simp only [Nat.zero_add]
    · exact inlR_renameM_gsupp_exactX_eq hw0 C encT _ _ _ (fun _ _ => rfl) (ihb hno.2 ρ)
    · exact inlR_renameM_gsupp_exactX_eq hw0 C encT _ _ _ (fun _ _ => rfl) (iha hno.1.2 ρ)
  | caseOpt c a b ihc iha ihb =>
    intro hno ρ
    simp only [noLoopQE, Bool.and_eq_true] at hno
    dsimp only [saltLiftE, slotLiftE, liftE]
    refine guardQ_gsupp_exactX_eq hw0 C encT _ _ _ ρ fun _ => ?_
    dsimp only [Comp.inlR, Comp.wk1]; refine bind_gsupp_exactX_eq hw0 C encT (ihc hno.1.1 ρ) fun x => ?_
    dsimp only [SaltSlotEq, wireEval, exactX, Expr.eval, Env.get, exprExtra]
    cases x with
    | none => simp only [Nat.zero_add]; exact inlR_renameM_gsupp_exactX_eq hw0 C encT _ _ _ (fun _ _ => rfl) (iha hno.1.2 ρ)
    | some v => simp only [Nat.zero_add]; exact inlR_renameM_gsupp_exactX_eq hw0 C encT _ _ _ (fun _ k => by cases k <;> rfl) (ihb hno.2 (.cons v ρ))
  | caseSum c a b ihc iha ihb =>
    intro hno ρ
    simp only [noLoopQE, Bool.and_eq_true] at hno
    dsimp only [saltLiftE, slotLiftE, liftE]
    refine guardQ_gsupp_exactX_eq hw0 C encT _ _ _ ρ fun _ => ?_
    dsimp only [Comp.inlR, Comp.wk1]; refine bind_gsupp_exactX_eq hw0 C encT (ihc hno.1.1 ρ) fun x => ?_
    dsimp only [SaltSlotEq, wireEval, exactX, Expr.eval, Env.get, exprExtra]
    cases x with
    | inl v => simp only [Nat.zero_add]; exact inlR_renameM_gsupp_exactX_eq hw0 C encT _ _ _ (fun _ k => by cases k <;> rfl) (iha hno.1.2 (.cons v ρ))
    | inr v => simp only [Nat.zero_add]; exact inlR_renameM_gsupp_exactX_eq hw0 C encT _ _ _ (fun _ k => by cases k <;> rfl) (ihb hno.2 (.cons v ρ))
  | tset c a b ihc iha ihb =>
    intro hno ρ
    simp only [noLoopQE, Bool.and_eq_true] at hno
    dsimp only [saltLiftE, slotLiftE, liftE]
    refine guardQ_gsupp_exactX_eq hw0 C encT _ _ _ ρ fun _ => ?_
    dsimp only [Comp.inlR, Comp.wk1, Comp.wk2]
    exact bind_gsupp_exactX_eq hw0 C encT (ihc hno.1.1 ρ) fun x =>
      bind_gsupp_exactX_eq hw0 C encT (inlR_renameM_gsupp_exactX_eq hw0 C encT _ _ _ (fun _ _ => rfl) (iha hno.1.2 ρ)) fun y =>
        bind_gsupp_exactX_eq hw0 C encT (inlR_renameM_gsupp_exactX_eq hw0 C encT _ _ _ (fun _ _ => rfl) (ihb hno.2 ρ)) fun z =>
          ret_gsupp_exactX_eq hw0 C encT _ (.cons z (.cons y (.cons x ρ)))

private theorem exactX_saltLiftE_le_slotDynX {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (atomicFsOps ℓ Pt C encT) Γ t)
    (hno : noLoopQE C encT e = true) (ρ : Env Γ) :
    exactX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w) (saltEC ℓ Pt C encT w hw0 n) (saltLiftE hw0 C encT e) ρ ≤
      dynX (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n) (slotLiftE hw0 C encT e) ρ := by
  rw [(gsupp_and_exactX_saltLiftE_eq_slotLiftE (n := n) hw0 C encT e hno ρ).2, exactX_eq_dynX_direct]
  exact le_rfl

private theorem noLoopQE_renameM {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    noLoopQE C encT (e.renameM ξ) = noLoopQE C encT e := by
  induction e generalizing Δ with
  | findB _ _ _ | anyB _ _ _ | mapB _ _ _ | foldrB _ _ _ _ =>
    simp only [Expr.renameM, noLoopQE, qFree, qFree_renameM_eq]
  | _ => simp [Expr.renameM, noLoopQE, *]

end SaltSlotBridge

section DynLSaltTransfer

private theorem csSup_image_le_of_bdd {α : Type} {S : Set α} (hfin : S.Finite)
    (f : α → ℕ) (B : ℕ) (h : ∀ x ∈ S, f x ≤ B) : sSup (f '' S) ≤ B := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact csSup_le (hne.image f) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

private theorem saltPrfQC_queryX_chal_le {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (x : BitVec 256) :
    (saltEC ℓ Pt C encT w hw0 n).queryX (.inl (.inr (.inr ()))) x ≤ 2 ^ 20 := by
  let ser := Computational.Proofs.WordRAM.Native.SessQuerySer.saltPrfChalSer
    (ℓ := ℓ) (Pt := Pt) w Computational.Proofs.WordRAM.Native.SessQuerySer.regQ_ge13 [true]
  have ht : ser.time x ≤ 48 * (ser.bits x).length +
      Computational.Proofs.WordRAM.Native.SessQuerySer.flatTimeConst (BV256 (ℓ := ℓ) (Pt := Pt)) [] :=
    Computational.Proofs.WordRAM.Native.SessQuerySer.prefixedFlatSer_time_le
      (S := atomicSig ℓ Pt) (w := w) Computational.Proofs.WordRAM.Native.SessQuerySer.regQ_ge13 [true]
      (BV256 (ℓ := ℓ) (Pt := Pt)) rfl x
  have hbits : (ser.bits x).length = 257 := by
    rw [Computational.Proofs.WordRAM.Native.SessQuerySer.saltPrfChalSer_bits, List.length_append, List.length_singleton]
    have hs : (BitCodec.encode ((saltPrfWireBij ℓ Pt).toQ () x : SaltPrfG.Domain)).length = 256 := encode_vec8_length _
    omega
  have hfc : Computational.Proofs.WordRAM.Native.SessQuerySer.flatTimeConst (BV256 (ℓ := ℓ) (Pt := Pt)) [] ≤ 256 :=
    Nat.le_of_ble_eq_true rfl
  change (2 * (5 + ser.time x + 5) + ((ser.bits x).length + 2048) + 4 + (66 * 2048 + 2 ^ 16) + 12) + 6 ≤ 2 ^ 20
  omega

private theorem saltLiftC_bind_ret_letE_prfQuery {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
    (a : Expr (atomicFsOps ℓ Pt C encT) Γ u) (b : Expr (atomicFsOps ℓ Pt C encT) (u :: Γ) BV256)
    (hq : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) (.letE a b) = true) :
    saltLiftC hw0 C encT (.bind (.ret (.letE a b))
      (compWkTop1 (Comp.query (I := saltPrfTargetIface ℓ Pt) () (.var .zero)))) =
    .bind (.ret (.letE a b))
      (.query (I := saltPadI ℓ Pt C encT w hw0) (saltChalTag ℓ Pt C encT w hw0) (.var .zero)) := by
  dsimp only [saltLiftC, saltChalTag, compWkTop1, reSampC, liftC, liftE, guardQ, Comp.renameM]
  rw [hq]
  rfl

private theorem exactX_bind_ret_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (E : Computational.Proofs.WordRAM.Compile.ExprCompile.ExtCode O)
    (EC : ExtCodeC O I) {Γ : List (Ty S)} {a b : Ty S} (e : Expr O Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ) :
    exactX A E EC (.bind (.ret e) k) ρ = exprExtra E e ρ + exactX A E EC k (.cons (e.eval ρ) ρ) := by
  dsimp only [exactX]; rw [gsupp_ret_eq, Set.image_singleton, csSup_singleton]

private theorem exactX_bind_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (hfin : GsuppFiniteAll I A)
    (E : Computational.Proofs.WordRAM.Compile.ExprCompile.ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S)} {a b : Ty S} (c : Comp O I Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ) (B₁ B₂ : ℕ)
    (hc : exactX A E EC c ρ ≤ B₁) (hk : ∀ x ∈ gsupp I A (wireEval c ρ), exactX A E EC k (.cons x ρ) ≤ B₂) :
    exactX A E EC (.bind c k) ρ ≤ B₁ + B₂ :=
  Nat.add_le_add hc (csSup_image_le_of_bdd (hfin _) _ B₂ hk)

private theorem saltLiftC_prfQry_le_and_fit {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hw0 : 0 < w) (hPtL : LawfulBitCodec Pt) (C : Crypto) (encT : Pt → PublicKey)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (e1 : Expr (atomicFsOps ℓ Pt C encT) (a :: Γ) slotAdT)
    (hq1 : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) e1 = true)
    (hx1 : ∀ ρ, exprExtra (saltE ℓ Pt C encT w) (.letE e1 (Expr.wkTop1 (saltOfSlotAdExpr ℓ Pt C encT (.var .zero)))) ρ = 0)
    (ρ : Env (a :: Γ)) :
    let saltArg : Expr (atomicFsOps ℓ Pt C encT) (a :: Γ) BV256 :=
      .letE e1 (Expr.wkTop1 (saltOfSlotAdExpr ℓ Pt C encT (.var .zero)))
    let prfQry := saltLiftC hw0 C encT (.bind (.ret saltArg)
      (compWkTop1 (Comp.query (I := saltPrfTargetIface ℓ Pt) () (.var .zero))))
    exactX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w) (saltEC ℓ Pt C encT w hw0 n) prfQry ρ ≤ 2 ^ 20 ∧
    ∀ mk ∈ gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n) (wireEval prfQry ρ),
      ValFitsW w (aEnc ℓ Pt) derivedMsgKeysT mk := by
  intro saltArg prfQry
  have hqS : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) saltArg = true := by
    rw [qFree_salt_eq_slot]
    dsimp only [saltArg, Expr.wkTop1, qFree]
    rw [hq1, qFree_renameM_eq]
    rfl
  have hEq := saltLiftC_bind_ret_letE_prfQuery hw0 C encT e1 _ hqS
  refine ⟨?_, fun mk hmk => ?_⟩
  · dsimp only [prfQry]; rw [hEq]; dsimp only [exactX]; rw [hx1 ρ, Nat.zero_add]
    refine csSup_image_le_of_bdd (saltPadA_gsuppFinite (ℓ := ℓ) (n := n) hw0 hPtL C encT _) _ (2 ^ 20) fun s0 _ => ?_
    have hq := saltPrfQC_queryX_chal_le (ℓ := ℓ) (Pt := Pt) (n := n) hw0 C encT s0
    change 0 + (saltEC ℓ Pt C encT w hw0 n).queryX (.inl (.inr (.inr ()))) s0 ≤ 2 ^ 20; omega
  · dsimp only [prfQry] at hmk; rw [hEq] at hmk; obtain ⟨s0, _, hy⟩ := mem_gsupp_bind hmk
    exact valFitsW_of_fsSaltPadA (ℓ := ℓ) (Pt := Pt) (n := n) (C := C) (encT := encT) (hw := hw0)
      hWin.1 hcapP (saltChalTag ℓ Pt C encT w hw0) s0 mk (gsupp_query_inr_subset _ _ _ hy)

private theorem exactX_sampleIdeal_rest_le {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey) :
    let tailE : Expr (atomicFsOps ℓ Pt C encT) [U64, B 32, slotAdT] wireSaltCtT :=
      let a : Expr (atomicFsOps ℓ Pt C encT) [U64, B 32, slotAdT] slotAdT := .var (.succ (.succ .zero))
      .pair (.pair (.letE (.pair (lHeaderExpr ℓ Pt C encT a) (.var (.succ .zero)))
        (exprWkTop1 ℓ Pt C encT (signalEncodeSerOnlyExpr ℓ Pt C encT))) (.var .zero))
        (saltOfSlotAdExpr ℓ Pt C encT a)
    let restC : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) [B 32, slotAdT] wireSaltCtT :=
      .bind (saltLiftC hw0 C encT (sampleU64Comp ℓ Pt C encT
          (fun b => Comp.sample (I := saltPrfTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit)))
        (saltLiftE hw0 C encT tailE)
    ∀ (ct : Bytes) (a : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote),
      SlotAdBound (sessSendMaxSlot ℓ) a → ct.length = 16 * nBlocks ℓ →
      ValFitsW w (aEnc ℓ Pt) slotAdT a →
      exactX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w) (saltEC ℓ Pt C encT w hw0 n) restC
        (.cons ct (.cons a .nil) : Env [B 32, slotAdT]) ≤ 10000 * ℓ + 2 ^ 29 := by
  intro tailE restC ct a hsa hct hva
  let ρ_ca : Env [B 32, slotAdT] := .cons ct (.cons a .nil)
  have hfin : GsuppFiniteAll (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n) :=
    saltPadA_gsuppFinite (ℓ := ℓ) (n := n) hw0 hPtL C encT
  have hnb : nBlocks ℓ = ℓ / 16 + 1 := rfl
  have hdiv16 : 16 * (ℓ / 16) ≤ ℓ := Nat.mul_div_le ℓ 16
  have hct24 : 9 * ct.length + 1 ≤ 24 * ℓ + 2 ^ 16 := by clear * - hct hnb hdiv16; omega
  have hvCt : ValFitsW w (aEnc ℓ Pt) (B 32) ct :=
    fits_bytes_of_len hWin hℓ hW ct
      (by change 9 * ct.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16
          unfold sessQueryMaxSlot; clear * - hct24; omega)
  have hU64 : exactX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
      (saltEC ℓ Pt C encT w hw0 n)
      (saltLiftC hw0 C encT (sampleU64Comp ℓ Pt C encT
        (fun b => Comp.sample (I := saltPrfTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit)))
      ρ_ca ≤ 2 ^ 18 := by
    dsimp only [saltE]; rw [fsEMF_eq_fsEMF0 C encT (ℓ := ℓ) (Pt := Pt) (w := w)]
    have htbl := fsEMF0_opTableOKSize ℓ Pt C encT w hWin.1
    let tag128 : (saltPadI ℓ Pt C encT w hw0).smp.Samp := UniformSamplerTag.base .bv128
    have hsmp := saltEC_sampX_eq (Pt := Pt) (ℓ := ℓ) (w := w) (n := n) hw0 C encT tag128 ()
    have hsU : saltLiftC hw0 C encT (sampleU64Comp ℓ Pt C encT (Γ := [B 32, slotAdT])
        (fun b => Comp.sample (I := saltPrfTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit)) =
      .bind (Comp.sample (O := atomicFsOps ℓ Pt C encT) (I := saltPadI ℓ Pt C encT w hw0)
        (Γ := [B 32, slotAdT]) tag128 .unit)
        (.ret (opPure ℓ Pt C encT .bytesToU64Le
          (opPure ℓ Pt C encT (.bytesTakeK 16 8) (opPure ℓ Pt C encT .bv128ToBytes16 (.var .zero))))) := by
      dsimp only [sampleU64Comp, saltLiftC, reSampC, liftC]
      have hnone : (noStbl (T' := unifSpec + (sessPrimSpec ℓ Pt + SaltPrfG))
        (saltPrfTargetIfaceR ℓ Pt w hw0) (UniformSamplerTag.base .bv128)).isSome = false := rfl
      simp only [hnone, Bool.false_eq_true, ↓reduceDIte, qFree, ↓reduceIte]
      rw [Computational.Proofs.WordRAM.Session.FsSim1Inst.liftE_of_qFree _ _ _ _ _ rfl]; rfl
    rw [hsU]
    refine (exactX_bind_le _ hfin _ _ _ _ _ 64 (2 ^ 18 - 64)
      (by change 0 + (saltEC ℓ Pt C encT w hw0 n).sampX tag128 () ≤ 64; clear * - hsmp; bound_solve)
      fun u _ => ?_).trans (by omega)
    have hlen16 : (toLEBytes 16 u).length = 16 := by simp [toLEBytes]
    have hlen8 : ((toLEBytes 16 u).take 8).length ≤ 8 := List.length_take_le 8 _
    have h1 := htbl (.inl .bv128ToBytes16) (compMFOpB_covers ℓ Pt w hWin.1 .bv128ToBytes16 rfl) u
    change (fsEMF0 ℓ Pt C encT w).opX (.inl .bv128ToBytes16) u ≤
      1377 * 16 + 1377 * (1 + (((toLEBytes 16 u).length + 31) / 32 + 1)) at h1
    rw [hlen16] at h1
    have h2 := htbl (.inl (.bytesTakeK 16 8))
      (compMFOpB_covers ℓ Pt w hWin.1 (.bytesTakeK 16 8) rfl) (toLEBytes 16 u)
    have hc2 : (atomicPureOps ℓ Pt).cost (.bytesTakeK 16 8) ≤ 32 := by change 24 ≤ 32; decide
    have hio2 : (atomicPureOps ℓ Pt).ioW (.bytesTakeK 16 8) (toLEBytes 16 u) ≤ 4 := by
      change (((toLEBytes 16 u).length + 31) / 32 + 1) +
        ((((toLEBytes 16 u).take 8).length + 31) / 32 + 1) ≤ 4; rw [hlen16]; omega
    have h3 := htbl (.inl .bytesToU64Le)
      (compMFOpB_covers ℓ Pt w hWin.1 .bytesToU64Le rfl) ((toLEBytes 16 u).take 8)
    have hc3 : (atomicPureOps ℓ Pt).cost .bytesToU64Le ≤ 16 := by change 8 ≤ 16; decide
    have hio3 : (atomicPureOps ℓ Pt).ioW .bytesToU64Le ((toLEBytes 16 u).take 8) ≤ 3 := by
      change ((((toLEBytes 16 u).take 8).length + 31) / 32 + 1) + 1 ≤ 3; omega
    change (fsEMF0 ℓ Pt C encT w).opX (.inl (.bytesTakeK 16 8)) (toLEBytes 16 u) ≤
      1377 * (atomicPureOps ℓ Pt).cost (.bytesTakeK 16 8) +
        1377 * (atomicPureOps ℓ Pt).ioW (.bytesTakeK 16 8) (toLEBytes 16 u) at h2
    change (fsEMF0 ℓ Pt C encT w).opX (.inl .bytesToU64Le) ((toLEBytes 16 u).take 8) ≤
      1377 * (atomicPureOps ℓ Pt).cost .bytesToU64Le +
        1377 * (atomicPureOps ℓ Pt).ioW .bytesToU64Le ((toLEBytes 16 u).take 8) at h3
    change ((0 + (fsEMF0 ℓ Pt C encT w).opX (.inl .bv128ToBytes16) u) +
      (fsEMF0 ℓ Pt C encT w).opX (.inl (.bytesTakeK 16 8)) (toLEBytes 16 u)) +
      (fsEMF0 ℓ Pt C encT w).opX (.inl .bytesToU64Le) ((toLEBytes 16 u).take 8) ≤ 2 ^ 18 - 64
    clear * - h1 h2 hc2 hio2 h3 hc3 hio3; omega
  refine (exactX_bind_le _ hfin _ _ _ _ ρ_ca (2 ^ 18) (10000 * ℓ + 2 ^ 28) hU64 fun u _ => ?_).trans
    (by omega)
  exact (exactX_saltLiftE_le_slotDynX hw0 C encT tailE rfl _).trans
    ((slotLiftE_sampleIdeal_tail_ok_shared (n := n) (qep := qep) (q := q) hWin hw0
      (ptBitsOf_spec hPtF).1 (ptBitsOf_spec hPtF).2 hℓ hW C encT).dyn
      (.cons u ρ_ca) ⟨hsa, hct24⟩ ⟨valFitsW_u64 hWin.1 u, hvCt, hva, trivial⟩)

private theorem compXBSum_dyn_sampleIdealComp {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey) {Γ : List (Ty (atomicSig ℓ Pt))} :
    ∃ X : Env (slotAdT (ℓ := ℓ) (Pt := Pt) :: Γ) → Nat,
      CompXBSum (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w) (saltEC ℓ Pt C encT w hw0 n)
        (saltLiftC hw0 C encT (compWkTop1 (Γ := Γ) (sampleIdealComp ℓ Pt C encT
          (fun b => Comp.sample (I := saltPrfTargetIface ℓ Pt)
            (UniformSamplerTag.base b) .unit)))) X ∧
      ∀ ρ : Env (slotAdT (ℓ := ℓ) (Pt := Pt) :: Γ),
        SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ) → ValFitsW w (aEnc ℓ Pt) slotAdT (envHd ρ) →
        X ρ ≤ 1210000 * ℓ + 2 ^ 30 := by
  have hEeq : saltE ℓ Pt C encT w = fsEMF0 ℓ Pt C encT w :=
    fsEMF_eq_fsEMF0 (ℓ := ℓ) (w := w) (Pt := Pt) C encT
  let samp128 : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0)
      [B 32, slotAdT] (.base .bv128) :=
    saltLiftC hw0 C encT (Comp.sample (I := saltPrfTargetIface ℓ Pt)
      (UniformSamplerTag.base .bv128) .unit)
  have hsamp128 : CompXBSum (fsSaltPadA ℓ Pt C encT w hw0 n) (fsEMF0 ℓ Pt C encT w)
      (saltEC ℓ Pt C encT w hw0 n) samp128 (fun _ => 64) :=
    .sample _ _ _ fun _ => by
      have h := saltEC_sampX_eq (Pt := Pt) (ℓ := ℓ) (w := w) (n := n) hw0 C encT
        (UniformSamplerTag.base .bv128) ()
      change 0 + (saltEC ℓ Pt C encT w hw0 n).sampX (UniformSamplerTag.base .bv128) () ≤ 64
      clear * - h; bound_solve
  let tailE : Expr (atomicFsOps ℓ Pt C encT) [U64, B 32, slotAdT] wireSaltCtT :=
    let a : Expr (atomicFsOps ℓ Pt C encT) [U64, B 32, slotAdT] slotAdT := .var (.succ (.succ .zero))
    .pair (.pair (.letE (.pair (lHeaderExpr ℓ Pt C encT a) (.var (.succ .zero)))
      (exprWkTop1 ℓ Pt C encT (signalEncodeSerOnlyExpr ℓ Pt C encT))) (.var .zero))
      (saltOfSlotAdExpr ℓ Pt C encT a)
  let restC : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) [B 32, slotAdT] wireSaltCtT :=
    .bind (saltLiftC hw0 C encT (sampleU64Comp ℓ Pt C encT
      (fun b => Comp.sample (I := saltPrfTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit)))
      (saltLiftE hw0 C encT tailE)
  have hWkEq : saltLiftC hw0 C encT (compWkTop1 (Γ := Γ) (sampleIdealComp ℓ Pt C encT
      (fun b => Comp.sample (I := saltPrfTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit))) =
      (Comp.bind (sampleIdealBlocksC ℓ Pt C encT samp128) restC).renameM
        (wkTop1Ren (Γ := Γ) (a := slotAdT)) := by
    show Comp.inlR _ _ (liftC _ _ _ _ (reSampC _ ((sampleIdealComp _ _ _ _ _).renameM _))) = _
    rw [reSampC_renameM, fsLiftC_renameM hw0 C encT, inlR_renameM_symm]; congr 1
  rw [hEeq, hWkEq]
  exact compXBSum_sampleIdealComp_generic hWin hℓ C encT (fsSaltPadA ℓ Pt C encT w hw0 n)
    (saltEC ℓ Pt C encT w hw0 n) (saltPadA_gsuppFinite hw0 hPtL C encT) samp128 hsamp128 restC
    (fun ct a hsa hct hva =>
      hEeq ▸ exactX_sampleIdeal_rest_le (n := n) (qep := qep) (q := q) hWin hw0 hPtL hPtF hℓ hW
        C encT ct a hsa hct hva)

private def lSaltRealCtE {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    Expr (atomicFsOps ℓ Pt C encT) (derivedMsgKeysT :: [.prod slotAdT PlainT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q]) wireSaltCtT :=
  .letE (.pair (.var .zero) (.pair (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero)))))
    (Expr.wkTop1 (aeadKEncExpr ℓ Pt C encT idOf))

private def lSaltRealBrE {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    Expr (atomicFsOps ℓ Pt C encT) (derivedMsgKeysT :: [.prod slotAdT PlainT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q])
      (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
  .pair (.inl (.some (lSaltRealCtE C encT idOf)))
    (.pair (.fst (.var (.succ (.succ .zero)))) (.some (.pair (.fst (.var (.succ .zero))) (lSaltRealCtE C encT idOf))))

/-- Unified `SessOK` for `lSaltRealBrE` giving BOTH the `40000 * ℓ + 2 ^ 29` work bound AND `ChalBound v.2.2`. -/
private theorem realBrE_sessOK {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ' : Env (derivedMsgKeysT :: [.prod slotAdT PlainT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q]) =>
        SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl ρ')).1)
      (slotLiftE hw0 C encT (lSaltRealBrE C encT idOf)) (fun _ v => ChalBound v.2.2) (40000 * ℓ + 2 ^ 29) := by
  let Γ_mk : List (Ty (atomicSig ℓ Pt)) :=
    derivedMsgKeysT :: [.prod slotAdT PlainT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q]
  let realCtE := lSaltRealCtE (ℓ := ℓ) (Pt := Pt) C encT idOf
  dsimp only [lSaltRealBrE]
  have hqRealCt : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) realCtE = false := by
    dsimp only [realCtE, lSaltRealCtE, Expr.wkTop1, qFree]; rw [qFree_renameM_eq]; rfl
  let P_r : Env Γ_mk → Prop := fun ρ' => SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl ρ')).1
  have hCtOK : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n) P_r
      (slotLiftE hw0 C encT realCtE) (fun _ ct => WireSaltCtBound (fsSlotAnsCap ℓ .enc) ct) (20000 * ℓ + 2 ^ 28) := by
    dsimp only [realCtE, lSaltRealCtE]
    rw [slotLiftE_letE_eq hw0 C encT _ _ hqRealCt, slotLiftE_wkTop1 hw0 C encT]
    have hArg : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n) P_r
        (slotLiftE hw0 C encT (.pair (.var .zero) (.pair (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero))))))
        (fun _ x => SlotAdBound (sessSendMaxSlot ℓ) x.2.1) 0 :=
      slotLiftE_ret_of_qFree hw0 C encT rfl (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩⟩)
        (fun ρ' hp _ => by dsimp only [Γ_mk] at ρ'; cases ρ' with | cons _ ρ0 => cases ρ0 with | cons _ _ => exact hp) (fun _ _ _ => le_refl 0)
    have hK := sessOK_wkTop1 (a := .prod derivedMsgKeysT (.prod slotAdT PlainT)) (t := wireSaltCtT) (Γ := Γ_mk)
      (P := fun x : (Ty.prod derivedMsgKeysT (.prod slotAdT PlainT)).denote => SlotAdBound (sessSendMaxSlot ℓ) x.2.1)
      (Q := fun _ ct => WireSaltCtBound (fsSlotAnsCap ℓ .enc) ct)
      ((slotLiftE_aeadKEncExpr_ok (n := n) (qep := qep) (q := q) hWin hw0
        (ptBitsOf_spec hPtF).1 (ptBitsOf_spec hPtF).2 hℓ hW C encT idOf).conseq
        (fun _ h => h) (fun _ _ _ h => by dsimp only [WireSaltCtBound, fsSlotAnsCap] at h ⊢; omega) le_rfl)
    exact (SessOK.bind (b := wireSaltCtT) (Qb := fun _ ct => WireSaltCtBound (fsSlotAnsCap ℓ .enc) ct)
      hArg (hK.conseq (fun _ h => h.2) (fun _ _ _ h => h) le_rfl)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hRepOK : SessOK (t := saltReplyAT ℓ Pt) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P_r (slotLiftE hw0 C encT (.inl (.some realCtE)))
      (fun _ _ => True) (20000 * ℓ + 2 ^ 28) := by
    rw [slotLiftE_inl_eq hw0 C encT _ (by dsimp only [qFree]; rw [hqRealCt])]
    exact (SessOK.bind (b := saltReplyAT ℓ Pt) (Qb := fun _ _ => True)
      (slotLiftE_some hw0 C encT (by dsimp only [qFree]; rw [hqRealCt])
        (hCtOK.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl))
      (SessOK.ret _ _ (e := .inl (.var .zero)) (Q := fun _ _ => True)
        (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hAdVar : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n) P_r
      (slotLiftE hw0 C encT (.fst (.var (.succ .zero)))) (fun _ ad => SlotAdBound (sessSendMaxSlot ℓ) ad) 0 :=
    slotLiftE_ret_of_qFree hw0 C encT rfl (fun _ _ _ => trivial)
      (fun ρ' hp _ => by dsimp only [Γ_mk] at ρ'; cases ρ' with | cons _ ρ0 => cases ρ0 with | cons _ _ => exact hp) (fun _ _ _ => le_refl 0)
  have hBVar : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n) P_r
      (slotLiftE hw0 C encT (.fst (.var (.succ (.succ .zero))) : Expr _ Γ_mk .bool)) (fun _ _ => True) 0 :=
    slotLiftE_ret_of_qFree hw0 C encT rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)
  have hNewSt := slotLiftE_pair hw0 C encT (by dsimp only [qFree]; rw [hqRealCt]; rfl) hBVar
    (slotLiftE_some hw0 C encT (by dsimp only [qFree]; rw [hqRealCt]; rfl)
      (slotLiftE_pair hw0 C encT (by dsimp only [qFree]; rw [hqRealCt]; rfl) hAdVar hCtOK))
  exact (slotLiftE_pair hw0 C encT (by dsimp only [qFree]; rw [hqRealCt]; rfl) hRepOK hNewSt).conseq
    (fun _ h => h) (fun _ v _ h => by
      rcases v with ⟨_, _, _ | p⟩
      · trivial
      · exact h.2.2 p rfl)
    (show (20000 * ℓ + 2 ^ 28) + (0 + (0 + (20000 * ℓ + 2 ^ 28))) ≤ 40000 * ℓ + 2 ^ 29 by omega)

section DynLSaltRuntime

private def lSaltAtomicHandleC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt)
      [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
  (fsLSaltRedAtomic (Pt := Pt) C ℓ encT idOf).handle

private def lSaltDecGuardE {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    Expr (atomicFsOps ℓ Pt C encT) [.prod slotAdT wireSaltCtT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] .bool :=
  let Γ_sw : List (Ty (saltWireSig Pt ℓ)) :=
    .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: saltRedStTy (Pt := Pt) ℓ :: [CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ |>.Q]
  compilePureExpr (lSaltMacroBundle (Pt := Pt) C ℓ encT idOf) (Γ := Γ_sw)
    (orE C clampedProtoSignalCodec ℓ encT idOf 1
      (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ .zero)))
        (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1 (Γ := Γ_sw)
          (.snd (.var (.succ .zero))) (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero)))))
      (.not (eqSaltE C clampedProtoSignalCodec ℓ encT idOf 1 (Γ := Γ_sw)
        (.snd (.snd (.var .zero))) (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var .zero))))))

private def lSaltDecGuardCanon {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) :
    Expr (atomicFsOps ℓ Pt C encT) [.prod slotAdT wireSaltCtT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] .bool :=
  .ite (.ite (.fst (.var (.succ .zero))) (.bool true)
    (.caseOpt (.snd (.var (.succ .zero))) (.bool false)
      (.and (.letE (.pair (.fst (.var .zero)) (.fst (.var (.succ .zero))))
          (Expr.wkTop1 (Computational.Proofs.ReductionDsl.FsAtomicOps.eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))))
        (.letE (.pair (.snd (.var .zero)) (.snd (.var (.succ .zero))))
          (Expr.wkTop1 (Computational.Proofs.ReductionDsl.FsAtomicOps.eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))))))
    (.bool true)
    (.not (.letE (.pair (.snd (.snd (.var .zero)))
        (.letE (.fst (.var .zero)) (Expr.wkTop1 (saltOfSlotAdExpr ℓ Pt C encT (.var .zero)))))
      (Expr.wkTop1 (eqSaltExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))))

private def lSaltDecGuardExtCanon {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) :
    Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) [.prod slotAdT wireSaltCtT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] .bool :=
  .ite (.ite (.fst (.var (.succ .zero))) (.bool true)
    (.caseOpt (.snd (.var (.succ .zero))) (.bool false)
      (.and (.letE (.pair (.fst (.var .zero)) (.fst (.var (.succ .zero))))
          (Expr.wkTop1 (Computational.Proofs.WordRAM.Session.DynIdBase.liftStaticE
            (Computational.Proofs.ReductionDsl.FsAtomicOps.eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))))
        (.letE (.pair (.snd (.var .zero)) (.snd (.var (.succ .zero))))
          (Expr.wkTop1 (Computational.Proofs.WordRAM.Session.DynIdBase.liftStaticE
            (Computational.Proofs.ReductionDsl.FsAtomicOps.eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))))))))
    (.bool true)
    (.not (.letE (.pair (.snd (.snd (.var .zero)))
        (.letE (.fst (.var .zero)) (Expr.wkTop1 (Computational.Proofs.WordRAM.Session.DynIdBase.liftStaticE
          (saltOfSlotAdExpr ℓ Pt C encT (.var .zero))))))
      (Expr.wkTop1 (Computational.Proofs.WordRAM.Session.DynIdBase.liftStaticE
        (eqSaltExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))))))

private def lSaltDecKE_E {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    Expr (atomicFsOps ℓ Pt C encT)
      (derivedMsgKeysT :: [.prod slotAdT wireSaltCtT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q]) (.opt PlainT) :=
  .letE (.pair (.var .zero) (.pair (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero)))))
    (Expr.wkTop1 (aeadKDecExpr ℓ Pt C encT idOf))

private def lSaltDecPrfQryS {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey) :
    Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0)
      [.prod slotAdT wireSaltCtT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] derivedMsgKeysT :=
  saltLiftC hw0 C encT (.bind
    (.ret (.letE (.fst (.var .zero)) (Expr.wkTop1 (saltOfSlotAdExpr ℓ Pt C encT (.var .zero)))))
    (compWkTop1 (Comp.query (I := saltPrfTargetIface ℓ Pt) () (.var .zero))))

private theorem lSaltDecGuardE_qFree_slot {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (lSaltDecGuardE (ℓ := ℓ) (Pt := Pt) C encT idOf) = false := by
  let Γ_sw : List (Ty (saltWireSig Pt ℓ)) :=
    .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: saltRedStTy (Pt := Pt) ℓ :: [CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ |>.Q]
  let eqChSw := eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1 (Γ := Γ_sw)
    (.snd (.var (.succ .zero))) (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero)))
  have hqOr1 : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (slotCompileE C ℓ encT idOf (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ .zero))) eqChSw)) = false := by
    dsimp only [orE, slotCompileE, compilePureExpr, qFree]
    change (true && (true && qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (slotCompileE C ℓ encT idOf eqChSw))) = false
    rw [qFree_compile_eqChalSomeE]; rfl
  change (qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
    (slotCompileE C ℓ encT idOf (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ .zero))) eqChSw)) && _) = false
  rw [hqOr1]; rfl

private theorem lSaltDecGuardE_qFree {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    qFree (fsTblAdv ℓ Pt C encT SaltPrfG) (lSaltDecGuardE (ℓ := ℓ) (Pt := Pt) C encT idOf) = false :=
  (qFree_salt_eq_slot C encT _).trans (lSaltDecGuardE_qFree_slot C encT idOf)

private theorem lSaltDecKE_E_noLoopQE {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    noLoopQE C encT (lSaltDecKE_E (ℓ := ℓ) (Pt := Pt) C encT idOf) = true := by
  dsimp only [lSaltDecKE_E, Expr.wkTop1, noLoopQE]; rw [noLoopQE_renameM]; rfl

private theorem lSaltDecKE_E_qFree {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (lSaltDecKE_E (ℓ := ℓ) (Pt := Pt) C encT idOf) = false := by
  have h : ∀ (a0 b0 c0 d0 e0 f0 : Bool), c0 = false →
      ((true && (true && true)) && ((a0 && b0) && (((c0 && d0) && e0) && f0))) = false := by
    intro _ _ c0 _ _ _ hc0; subst hc0; simp
  dsimp only [lSaltDecKE_E, Expr.wkTop1, qFree]; rw [qFree_renameM_eq]; exact h _ _ _ _ _ _ rfl

private theorem exactX_ite_var0_wk1 {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I)
    (E : Computational.Proofs.WordRAM.Compile.ExprCompile.ExtCode O)
    (EC : Computational.Proofs.WordRAM.Compile.CompCompile.ExtCodeC O I)
    {Γ : List (Ty S)} {t : Ty S} (c₁ c₂ : Comp O I Γ t) (b : Bool) (ρ : Env Γ) :
    exactX A E EC (.ite (.var .zero) c₁.wk1 c₂.wk1) (.cons b ρ) =
      cond b (exactX A E EC c₁ ρ) (exactX A E EC c₂ ρ) := by
  cases b
  · change 0 + exactX A E EC (Comp.renameM _ c₂) (.cons (t := .bool) false ρ) = exactX A E EC c₂ ρ
    rw [Nat.zero_add, exactX_renameM_eq A E EC (fun ⦃_⦄ v => .succ v) c₂ (fun _ _ => rfl)]
  · change 0 + exactX A E EC (Comp.renameM _ c₁) (.cons (t := .bool) true ρ) = exactX A E EC c₁ ρ
    rw [Nat.zero_add, exactX_renameM_eq A E EC (fun ⦃_⦄ v => .succ v) c₁ (fun _ _ => rfl)]

private theorem lSaltDecGuardE_sessOK {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    let Γ_dec : List (Ty (atomicSig ℓ Pt)) :=
      [.prod slotAdT wireSaltCtT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q]
    let P_dec : Env Γ_dec → Prop := fun ρ =>
      ChalBound (envHd (envTl ρ)).2 ∧
        SlotAdBound (sessQueryMaxSlot ℓ n) (envHd ρ).1 ∧
        WireSaltCtBound (sessQueryMaxSlot ℓ n) (envHd ρ).2
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P_dec (slotLiftE hw0 C encT (lSaltDecGuardE (ℓ := ℓ) (Pt := Pt) C encT idOf)) (fun _ _ => True) (400 * ℓ + 2 ^ 26 + 2 ^ 16) := by
  intro Γ_dec P_dec
  have hqGuardL := lSaltDecGuardE_qFree_slot (ℓ := ℓ) (Pt := Pt) C encT idOf
  let Γ_sw : List (Ty (saltWireSig Pt ℓ)) :=
    .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: saltRedStTy (Pt := Pt) ℓ :: [CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ |>.Q]
  let eqChSw := eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1 (Γ := Γ_sw)
    (.snd (.var (.succ .zero))) (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero)))
  have hOr1OK := slotLiftE_or_sessOK hw0 C encT (P := P_dec)
    (a := (.fst (.var (.succ .zero)) : Expr (atomicFsOps ℓ Pt C encT) Γ_dec .bool)) (b := slotCompileE C ℓ encT idOf eqChSw)
    rfl (qFree_compile_eqChalSomeE C encT idOf _ _ _) (fun _ _ _ => ⟨trivial, le_refl 0⟩)
    (slotLiftE_compile_eqChalSomeE_ok hWin hw0 (ptBitsOf_spec hPtF).1 (ptBitsOf_spec hPtF).2 hℓ hW C encT idOf
      (Γ := Γ_sw) _ _ _ (P := P_dec) rfl rfl rfl
      (fun ρ hp _ => by cases ρ with | cons _ ρ1 => cases ρ1 with | cons _ _ => exact ⟨trivial, rfl, hp.1⟩)
      (fun ρ _ hp _ => by cases ρ with | cons _ ρ1 => cases ρ1 with | cons _ _ => exact ⟨trivial, rfl, hp.2.1, trivial, rfl, hp.2.2⟩))
  let notSaltA : Expr (atomicFsOps ℓ Pt C encT) Γ_dec .bool :=
    .not (.letE (.pair (.snd (.snd (.var .zero))) (.letE (.fst (.var .zero)) (saltOfSlotAdExpr ℓ Pt C encT (.var .zero))))
      (eqSaltExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))
  have hNotSaltOK : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n) P_dec
      (slotLiftE hw0 C encT notSaltA) (fun _ _ => True) (2 ^ 16) :=
    slotLiftE_ret_of_qFree hw0 C encT rfl
      (fun ρ _ _ => by dsimp only [Γ_dec] at ρ; cases ρ with | cons qv0 ρ1 => exact ⟨⟨trivial, trivial, trivial⟩, (eqSaltExpr_ok hWin hℓ hW C encT (.fst (.var .zero)) (.snd (.var .zero)) (.cons (qv0.2.2, qv0.1.2.2.2.2.1) (.cons qv0 ρ1)) trivial trivial).1⟩)
      (fun _ _ _ => trivial)
      (fun ρ _ _ => by dsimp only [Γ_dec] at ρ; cases ρ with | cons qv0 ρ1 =>
        have hb := (eqSaltExpr_ok hWin hℓ hW C encT (.fst (.var .zero)) (.snd (.var .zero)) (.cons (qv0.2.2, qv0.1.2.2.2.2.1) (.cons qv0 ρ1)) trivial trivial).2
        dsimp only [notSaltA, saltOfSlotAdExpr, exprWork, Expr.eval] at hb ⊢
        simp only [Env.get_cons_zero] at hb ⊢
        omega)
  let or1A : Expr (atomicFsOps ℓ Pt C encT) Γ_dec .bool :=
    .ite (.fst (.var (.succ .zero))) (.bool true) (slotCompileE C ℓ encT idOf eqChSw)
  change SessOK _ _ _ _ P_dec (slotLiftE hw0 C encT (.ite or1A (.bool true) notSaltA)) _ _
  rw [slotLiftE_ite_eq hw0 C encT or1A (.bool true) notSaltA hqGuardL]
  exact (SessOK.bind (Qb := fun _ _ => True) hOr1OK
    (sessOK_ite_max (b := (.var .zero : Expr _ (.bool :: Γ_dec) .bool)) (Bb := 0)
      (fun _ _ _ => ⟨trivial, le_refl 0⟩)
      (SessOK.ret _ _ (e := (.bool true : Expr _ (.bool :: Γ_dec) .bool)) (Q := fun _ _ => True)
        (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0))
      ((sessOK_wk1 (a := .bool) hNotSaltOK).conseq (fun _ h => h.1.1) (fun _ _ _ _ => trivial) le_rfl))).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

private theorem lSaltDecRetE_exactX_le {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (cap : ℕ) (hcap : cap ≤ sessQueryMaxSlot ℓ n)
    (ac : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote × (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote)
    (st : (saltStAT ℓ Pt).denote) (qv : (slotOtccaCodec ℓ Pt).Q.denote)
    (hac : ValFitsW w (aEnc ℓ Pt) (.prod slotAdT wireSaltCtT) ac) (hst : ValFitsW w (aEnc ℓ Pt) (saltStAT ℓ Pt) st)
    (hqv : ValFitsW w (aEnc ℓ Pt) (slotOtccaCodec ℓ Pt).Q qv)
    (hadB : SlotAdBound cap ac.1) (hctB : WireSaltCtBound cap ac.2) :
    let Γ_dec : List (Ty (atomicSig ℓ Pt)) :=
      [.prod slotAdT wireSaltCtT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q]
    let decRetE : Expr (atomicFsOps ℓ Pt C encT) (derivedMsgKeysT :: Γ_dec) (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
      .pair (.inr (lSaltDecKE_E (ℓ := ℓ) (Pt := Pt) C encT idOf)) (.var (.succ (.succ .zero)))
    ∀ mk, ValFitsW w (aEnc ℓ Pt) derivedMsgKeysT mk →
      exactX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w) (saltEC ℓ Pt C encT w hw0 n)
        (saltLiftE hw0 C encT decRetE) (.cons mk (.cons ac (.cons st (.cons qv .nil)))) ≤ 340 * cap + 2000 * ℓ + 2 ^ 27 := by
  intro Γ_dec decRetE mk hmk
  let ρ_dec : Env Γ_dec := .cons ac (.cons st (.cons qv .nil))
  have hEnv_dec : EnvFitsW w (aEnc ℓ Pt) ρ_dec := ⟨hac, hst, hqv, trivial⟩
  let decKE_E := lSaltDecKE_E (ℓ := ℓ) (Pt := Pt) C encT idOf
  refine (exactX_saltLiftE_le_slotDynX hw0 C encT decRetE rfl _).trans ?_
  have hqDecKE := lSaltDecKE_E_qFree (ℓ := ℓ) (Pt := Pt) C encT idOf
  let P_dmk : Env (derivedMsgKeysT :: Γ_dec) → Prop := fun ρ' =>
    SlotAdBound cap (envHd (envTl ρ')).1 ∧ WireSaltCtBound cap (envHd (envTl ρ')).2
  have hDecKE_OK : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n) P_dmk
      (slotLiftE hw0 C encT decKE_E) (fun _ _ => True) (340 * cap + 2000 * ℓ + 2 ^ 26) := by
    dsimp only [decKE_E, lSaltDecKE_E]
    rw [slotLiftE_letE_eq hw0 C encT _ _ hqDecKE, slotLiftE_wkTop1 hw0 C encT]
    exact (SessOK.bind (b := .opt PlainT) (Qb := fun _ _ => True)
      (slotLiftE_ret_of_qFree hw0 C encT
        (e := (.pair (.var .zero) (.pair (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero)))) :
          Expr _ (derivedMsgKeysT :: Γ_dec) (.prod derivedMsgKeysT (.prod slotAdT wireSaltCtT))))
        (Q := fun _ x => SlotAdBound cap x.2.1 ∧ WireSaltCtBound cap x.2.2)
        rfl (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩⟩)
        (fun ρ' hp _ => by cases ρ' with | cons _ ρ0 => dsimp only [Γ_dec] at ρ0; cases ρ0 with | cons _ _ => exact hp)
        (fun _ _ _ => le_refl 0))
      ((sessOK_wkTop1 (a := .prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)) (t := .opt PlainT) (Γ := derivedMsgKeysT :: Γ_dec)
        (P := fun x : (Ty.prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)).denote => SlotAdBound cap x.2.1 ∧ WireSaltCtBound cap x.2.2)
        (Q := fun _ _ => True)
        (slotLiftE_aeadKDecExpr_ok hWin hw0 (ptBitsOf_spec hPtF).1 (ptBitsOf_spec hPtF).2 hℓ hW C encT idOf cap hcap)).conseq
        (fun _ h => h.2) (fun _ _ _ _ => trivial) le_rfl)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hInrOK : SessOK (t := saltReplyAT ℓ Pt) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P_dmk (slotLiftE hw0 C encT (.inr decKE_E)) (fun _ _ => True) (340 * cap + 2000 * ℓ + 2 ^ 26) := by
    rw [slotLiftE_inr_eq hw0 C encT _ hqDecKE]
    exact (SessOK.bind (b := saltReplyAT ℓ Pt) (Qb := fun _ _ => True) hDecKE_OK
      (SessOK.ret _ _ (e := (.inr (.var .zero) : Expr _ _ (saltReplyAT ℓ Pt))) (Q := fun _ _ => True)
        (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  exact ((slotLiftE_pair hw0 C encT (by dsimp only [qFree]; rw [hqDecKE]; rfl) hInrOK
    (slotLiftE_ret_of_qFree hw0 C encT (e := (.var (.succ (.succ .zero)) : Expr _ (derivedMsgKeysT :: Γ_dec) (saltStAT ℓ Pt)))
      (Q := fun _ _ => True) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0))).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)).dyn (.cons mk ρ_dec) ⟨hadB, hctB⟩ ⟨hmk, hEnv_dec⟩

section
attribute [local irreducible] wireEval gsupp

private theorem exactX_static_decLifted_cap_le {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (cap : ℕ) (hcap : cap ≤ sessQueryMaxSlot ℓ n) :
    let Γ_dec : List (Ty (atomicSig ℓ Pt)) :=
      [.prod slotAdT wireSaltCtT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q]
    let decLifted : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) Γ_dec (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
      saltLiftC hw0 C encT (compilePureComp (lSaltMacroBundle (Pt := Pt) C ℓ encT idOf)
        (lSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := [CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ |>.Q])))
    ∀ (ac : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote × (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote)
      (st : (saltStAT ℓ Pt).denote) (qv : (slotOtccaCodec ℓ Pt).Q.denote),
      ValFitsW w (aEnc ℓ Pt) (.prod slotAdT wireSaltCtT) ac → ValFitsW w (aEnc ℓ Pt) (saltStAT ℓ Pt) st →
      ValFitsW w (aEnc ℓ Pt) (slotOtccaCodec ℓ Pt).Q qv → ChalBound st.2 → SlotAdBound cap ac.1 → WireSaltCtBound cap ac.2 →
      exactX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w) (saltEC ℓ Pt C encT w hw0 n) decLifted
        (.cons ac (.cons st (.cons qv .nil))) ≤ 340 * cap + 3000 * ℓ + 2 ^ 28 := by
  intro Γ_dec decLifted ac st qv hac hst hqv hChal hadB hctB
  have hfin : GsuppFiniteAll (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n) :=
    saltPadA_gsuppFinite (ℓ := ℓ) (n := n) hw0 hPtL C encT
  let guardE := lSaltDecGuardE (ℓ := ℓ) (Pt := Pt) C encT idOf
  have hGuardCanon : guardE = lSaltDecGuardCanon C encT := rfl
  have hNoLoopGuard : noLoopQE C encT guardE = true := by
    rw [hGuardCanon]
    dsimp only [lSaltDecGuardCanon, Expr.wkTop1, noLoopQE]
    rw [noLoopQE_renameM, noLoopQE_renameM, noLoopQE_renameM, noLoopQE_renameM]
    rfl
  have hqGuardS := lSaltDecGuardE_qFree (ℓ := ℓ) (Pt := Pt) C encT idOf
  have hGuardSlotOK := lSaltDecGuardE_sessOK (n := n) (qep := qep) (q := q) hWin hw0 hPtF hℓ hW C encT idOf
  have hEnv_dec : EnvFitsW w (aEnc ℓ Pt)
      (.cons ac (.cons st (.cons qv .nil)) : Env Γ_dec) := ⟨hac, hst, hqv, trivial⟩
  have hGuardX : exactX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w) (saltEC ℓ Pt C encT w hw0 n)
      (saltLiftE hw0 C encT guardE) (.cons ac (.cons st (.cons qv .nil))) ≤ 400 * ℓ + 2 ^ 26 + 2 ^ 16 :=
    (exactX_saltLiftE_le_slotDynX hw0 C encT guardE hNoLoopGuard (.cons ac (.cons st (.cons qv .nil)))).trans
      (hGuardSlotOK.dyn (.cons ac (.cons st (.cons qv .nil))) ⟨hChal, ⟨hadB.1.trans hcap, fun ad h => (hadB.2 ad h).trans hcap⟩, hctB.trans hcap⟩ hEnv_dec)
  have hDecRetX := lSaltDecRetE_exactX_le (n := n) (qep := qep) (q := q) hWin hw0 hPtF hℓ hW C encT idOf cap hcap ac st qv hac hst hqv hadB hctB
  dsimp only at hDecRetX
  let prfQryRaw : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) Γ_dec derivedMsgKeysT :=
    .bind (.ret (.letE (.fst (.var .zero)) (Expr.wkTop1 (saltOfSlotAdExpr ℓ Pt C encT (.var .zero)))))
      (compWkTop1 (Comp.query (I := saltPrfTargetIface ℓ Pt) () (.var .zero)))
  let prfQryD : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) Γ_dec derivedMsgKeysT :=
    saltLiftC hw0 C encT prfQryRaw
  let decRetE : Expr (atomicFsOps ℓ Pt C encT) (derivedMsgKeysT :: Γ_dec) (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    .pair (.inr (lSaltDecKE_E (ℓ := ℓ) (Pt := Pt) C encT idOf)) (.var (.succ (.succ .zero)))
  let rejectC : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) Γ_dec (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    .ret (.pair (.inr .none) (.var (.succ .zero)))
  have hDecEq : decLifted =
      .bind (saltLiftE hw0 C encT guardE)
        (.ite (.var .zero) rejectC.wk1 (Comp.bind prfQryD (saltLiftE hw0 C encT decRetE)).wk1) := by
    let cRej : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) Γ_dec (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
      .ret (.pair (.inr .none) (.var (.succ .zero)))
    let cAcc : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) Γ_dec (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
      .bind prfQryRaw (.ret decRetE)
    have hCompCanon : (compilePureComp (lSaltMacroBundle (Pt := Pt) C ℓ encT idOf)
        (lSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := [CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ |>.Q])) :
        Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) Γ_dec (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt))) =
        .ite (lSaltDecGuardCanon C encT) cRej cAcc := rfl
    have hComp : (compilePureComp (lSaltMacroBundle (Pt := Pt) C ℓ encT idOf)
        (lSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := [CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ |>.Q])) :
        Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) Γ_dec (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt))) =
        .ite guardE cRej cAcc :=
      hCompCanon.trans (congrArg (fun g => Comp.ite g cRej cAcc) hGuardCanon.symm)
    have hStep : saltLiftC hw0 C encT (.ite guardE cRej cAcc) =
        .bind (saltLiftE hw0 C encT guardE)
          (.ite (.var .zero) (saltLiftC hw0 C encT cRej).wk1 (saltLiftC hw0 C encT cAcc).wk1) := by
      unfold saltLiftC saltLiftE
      dsimp only [reSampC, liftC]
      rw [show qFree (fsTblAdv ℓ Pt C encT SaltPrfG) guardE = false from hqGuardS]
      simp only [Bool.false_eq_true, ↓reduceIte, Comp.inlR, Comp.wk1, inlR_renameM_symm]; rfl
    have hRej : saltLiftC hw0 C encT cRej = rejectC := by
      dsimp only [cRej, rejectC, saltLiftC, reSampC, liftC, liftE, guardQ, qFree, Comp.inlR]; rfl
    have hAcc : saltLiftC hw0 C encT cAcc = Comp.bind prfQryD (saltLiftE hw0 C encT decRetE) := by
      have hBindRet : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
          (c : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) Γ a)
          (e : Expr (atomicFsOps ℓ Pt C encT) (a :: Γ) b),
          saltLiftC hw0 C encT (.bind c (.ret e)) = .bind (saltLiftC hw0 C encT c) (saltLiftE hw0 C encT e) := fun _ _ => rfl
      exact hBindRet prfQryRaw decRetE
    have hRejAcc : (saltLiftE hw0 C encT guardE).bind
        (.ite (.var .zero) (saltLiftC hw0 C encT cRej).wk1 (saltLiftC hw0 C encT cAcc).wk1) =
        (saltLiftE hw0 C encT guardE).bind
          (.ite (.var .zero) rejectC.wk1 (Comp.bind prfQryD (saltLiftE hw0 C encT decRetE)).wk1) := by
      rw [hRej, hAcc]
    exact (congrArg (saltLiftC hw0 C encT) hComp).trans (hStep.trans hRejAcc)
  have hPrf := saltLiftC_prfQry_le_and_fit hWin hw0 hPtL C encT (fits_fsPrimAnsCap hWin hℓ hW)
    (.fst (.var .zero) : Expr _ Γ_dec slotAdT) rfl (fun _ => rfl) (.cons ac (.cons st (.cons qv .nil)))
  dsimp only at hPrf
  have hAccX : exactX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w) (saltEC ℓ Pt C encT w hw0 n)
      (Comp.bind prfQryD (saltLiftE hw0 C encT decRetE)) (.cons ac (.cons st (.cons qv .nil))) ≤
      2 ^ 20 + (340 * cap + 2000 * ℓ + 2 ^ 27) :=
    exactX_bind_le (fsSaltPadA ℓ Pt C encT w hw0 n) hfin (saltE ℓ Pt C encT w) (saltEC ℓ Pt C encT w hw0 n)
      prfQryD (saltLiftE hw0 C encT decRetE) (.cons ac (.cons st (.cons qv .nil)))
      (2 ^ 20) (340 * cap + 2000 * ℓ + 2 ^ 27) hPrf.1 (fun mk hmk => hDecRetX mk (hPrf.2 mk hmk))
  rw [hDecEq]
  refine (exactX_bind_le (fsSaltPadA ℓ Pt C encT w hw0 n) hfin (saltE ℓ Pt C encT w) (saltEC ℓ Pt C encT w hw0 n)
    (saltLiftE hw0 C encT guardE) (.ite (.var .zero) rejectC.wk1 (Comp.bind prfQryD (saltLiftE hw0 C encT decRetE)).wk1)
    (.cons ac (.cons st (.cons qv .nil)))
    (400 * ℓ + 2 ^ 26 + 2 ^ 16) (2 ^ 20 + (340 * cap + 2000 * ℓ + 2 ^ 27))
    hGuardX fun b _ => ?_).trans (by clear * -; omega)
  rw [exactX_ite_var0_wk1]
  cases b
  · dsimp only [cond]; exact hAccX
  · dsimp only [cond, rejectC, exactX, exprExtra]; clear * -; omega

end

private theorem saltLiftC_ite_true {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (b : Expr (atomicFsOps ℓ Pt C encT) Γ .bool) (c₁ c₂ : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) Γ t)
    (hb : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) b = true) :
    saltLiftC hw0 C encT (.ite b c₁ c₂) = .ite b (saltLiftC hw0 C encT c₁) (saltLiftC hw0 C encT c₂) := by
  unfold saltLiftC; dsimp only [reSampC, liftC]; simp only [hb, ↓reduceIte]; rfl

private theorem saltLiftC_ite_false {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (b : Expr (atomicFsOps ℓ Pt C encT) Γ .bool) (c₁ c₂ : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) Γ t)
    (hb : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) b = false) :
    saltLiftC hw0 C encT (.ite b c₁ c₂) =
      .bind (saltLiftE hw0 C encT b) (.ite (.var .zero) (saltLiftC hw0 C encT c₁).wk1 (saltLiftC hw0 C encT c₂).wk1) := by
  unfold saltLiftC saltLiftE
  dsimp only [reSampC, liftC]
  simp only [hb, Bool.false_eq_true, ↓reduceIte]
  dsimp only [Comp.inlR, Comp.wk1]; rw [inlR_renameM_symm, inlR_renameM_symm]

private theorem saltLiftC_caseSum_true {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey) {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ (.sum a b))
    (cl : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) (a :: Γ) t)
    (cr : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) (b :: Γ) t)
    (he : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) e = true) :
    saltLiftC hw0 C encT (.caseSum e cl cr) = .caseSum e (saltLiftC hw0 C encT cl) (saltLiftC hw0 C encT cr) := by
  unfold saltLiftC; dsimp only [reSampC, liftC]; simp only [he, ↓reduceIte]; rfl

private theorem saltLiftC_bind {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey) {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) Γ a)
    (k : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) (a :: Γ) b) :
    saltLiftC hw0 C encT (.bind c k) = .bind (saltLiftC hw0 C encT c) (saltLiftC hw0 C encT k) := rfl

private theorem saltLiftC_ret {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    saltLiftC hw0 C encT (.ret e) = saltLiftE hw0 C encT e := rfl

private theorem wireEval_caseSum_inr {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {u v w' : Ty S} (e : Expr O Γ (.sum u v)) (cL : Comp O I (u :: Γ) w')
    (cR : Comp O I (v :: Γ) w') (ρ : Env Γ) (y : v.denote) (hy : e.eval ρ = .inr y) :
    wireEval (Comp.caseSum e cL cR) ρ = wireEval cR (.cons y ρ) := by
  dsimp only [wireEval]; rw [hy]

private theorem wireEval_lSaltHandle_enc_eq {ℓ w : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    let Γ_encS : List (Ty (atomicSig ℓ Pt)) :=
      [.prod slotAdT PlainT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q]
    let Γ_mkS : List (Ty (atomicSig ℓ Pt)) := derivedMsgKeysT :: Γ_encS
    let prfQryS : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) Γ_encS derivedMsgKeysT :=
      saltLiftC hw0 C encT (.bind (.ret (.letE (.fst (.var .zero)) (Expr.wkTop1 (saltOfSlotAdExpr ℓ Pt C encT (.var .zero)))))
        (compWkTop1 (Comp.query (I := saltPrfTargetIface ℓ Pt) () (.var .zero))))
    let idealSampS : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) Γ_mkS wireSaltCtT :=
      saltLiftC hw0 C encT (compilePureComp (lSaltMacroBundle (Pt := Pt) C ℓ encT idOf)
        (Γ := .base .msgKey :: .prod (slotAdTy Pt ℓ) (.base .plain) :: saltRedStTy (Pt := Pt) ℓ :: [CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ |>.Q])
        (CryptoGames.Ratchet.LibsignalInst.Costed.sampleSaltIdealC C clampedProtoSignalCodec ℓ encT idOf 1 1 (.fst (.var (.succ .zero)))))
    ∀ (st : (saltStAT ℓ Pt).denote) (a : ℕ × CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart) (m : Plain ℓ),
      wireEval (I := saltPadI ℓ Pt C encT w hw0) (saltLiftC hw0 C encT (lSaltAtomicHandleC (ℓ := ℓ) (Pt := Pt) C encT idOf))
        (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc (.inl (a, m))) .nil)) =
      wireEval (I := saltPadI ℓ Pt C encT w hw0)
        (.ite (.caseOpt (.snd (.var (.succ .zero))) (.bool false) (.bool true))
          (.ret (.pair (.inl .none) (.var (.succ .zero))))
          (.bind prfQryS (.ite (.fst (.var (.succ (.succ .zero))))
            (.bind idealSampS (.ret (.pair (.inl (.some (.var .zero)))
              (.pair (.fst (.var (.succ (.succ (.succ .zero))))) (.some (.pair (.fst (.var (.succ (.succ .zero)))) (.var .zero)))))))
            (saltLiftE hw0 C encT (lSaltRealBrE C encT idOf)))))
        (.cons (slotAdV a, m) (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc (.inl (a, m))) .nil))) := by
  intro Γ_encS Γ_mkS prfQryS idealSampS st a m
  let cEncRaw : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) Γ_encS (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    .ite (.caseOpt (.snd (.var (.succ .zero))) (.bool false) (.bool true))
      (.ret (.pair (.inl .none) (.var (.succ .zero))))
      (.bind (.bind (.ret (.letE (.fst (.var .zero)) (Expr.wkTop1 (saltOfSlotAdExpr ℓ Pt C encT (.var .zero)))))
          (compWkTop1 (Comp.query (I := saltPrfTargetIface ℓ Pt) () (.var .zero))))
        (.ite (.fst (.var (.succ (.succ .zero))))
          (.bind (compilePureComp (lSaltMacroBundle (Pt := Pt) C ℓ encT idOf)
              (Γ := .base .msgKey :: .prod (slotAdTy Pt ℓ) (.base .plain) :: saltRedStTy (Pt := Pt) ℓ :: [CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ |>.Q])
              (CryptoGames.Ratchet.LibsignalInst.Costed.sampleSaltIdealC C clampedProtoSignalCodec ℓ encT idOf 1 1 (.fst (.var (.succ .zero)))))
            (.ret (.pair (.inl (.some (.var .zero)))
              (.pair (.fst (.var (.succ (.succ (.succ .zero))))) (.some (.pair (.fst (.var (.succ (.succ .zero)))) (.var .zero)))))))
          (.ret (lSaltRealBrE C encT idOf))))
  let cDecRaw : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt)
      [.prod slotAdT wireSaltCtT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    compilePureComp (lSaltMacroBundle (Pt := Pt) C ℓ encT idOf)
      (lSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := [CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ |>.Q]))
  have hHdlInner : lSaltAtomicHandleC (ℓ := ℓ) (Pt := Pt) C encT idOf =
      Comp.caseSum (.var (.succ .zero)) cEncRaw cDecRaw := rfl
  have hHdlEq : saltLiftC hw0 C encT (lSaltAtomicHandleC (ℓ := ℓ) (Pt := Pt) C encT idOf) =
      Comp.caseSum (.var (.succ .zero)) (saltLiftC hw0 C encT cEncRaw) (saltLiftC hw0 C encT cDecRaw) :=
    (congrArg (saltLiftC hw0 C encT) hHdlInner).trans (saltLiftC_caseSum_true hw0 C encT _ cEncRaw cDecRaw rfl)
  rw [hHdlEq]; change wireEval (saltLiftC hw0 C encT cEncRaw) _ = _
  dsimp only [cEncRaw]; rw [saltLiftC_ite_true hw0 C encT _ _ _ rfl]
  change wireEval (Comp.ite _ (.ret _) (.bind _ (saltLiftC hw0 C encT (.ite _ _ _)))) _ = _
  rw [saltLiftC_ite_true hw0 C encT _ _ _ rfl]; rfl

private theorem enc_case_chalBound {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (cPrf : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) [.prod slotAdT PlainT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] derivedMsgKeysT)
    (cId : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) (derivedMsgKeysT :: [.prod slotAdT PlainT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q]) wireSaltCtT)
    (cReal : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) (derivedMsgKeysT :: [.prod slotAdT PlainT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q]) (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)))
    (am : (Ty.prod slotAdT PlainT).denote) (st st' : (saltStAT ℓ Pt).denote)
    (qv : (slotOtccaCodec ℓ Pt).Q.denote) (o : Option wireSaltCtT.denote)
    (hadB : SlotAdBound (sessSendMaxSlot ℓ) am.1) (hChal : ChalBound st.2)
    (hrok : (BitCodec.encode (o.map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc)
    (hReal : ∀ mk, mk ∈ gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n_red) (wireEval cPrf (.cons am (.cons (false, none) (.cons qv .nil)))) →
      ((Sum.inl o : (saltReplyAT ℓ Pt).denote), st') ∈ gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n_red)
        (wireEval cReal (.cons mk (.cons am (.cons (false, none) (.cons qv .nil))))) → ChalBound st'.2)
    (hv1 : ((Sum.inl o : (saltReplyAT ℓ Pt).denote), st') ∈ gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n_red)
      (wireEval (.ite (.caseOpt (.snd (.var (.succ .zero))) (.bool false) (.bool true))
        (.ret (.pair (.inl .none) (.var (.succ .zero))))
        (.bind cPrf (.ite (.fst (.var (.succ (.succ .zero))))
          (.bind cId (.ret (.pair (.inl (.some (.var .zero)))
            (.pair (.fst (.var (.succ (.succ (.succ .zero))))) (.some (.pair (.fst (.var (.succ (.succ .zero)))) (.var .zero)))))))
          cReal)))
        (.cons am (.cons st (.cons qv .nil))))) :
    ChalBound st'.2 := by
  rcases st with ⟨b_st, _ | p⟩
  · dsimp only [wireEval, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hv1
    simp only [Bool.false_eq_true, ↓reduceIte] at hv1
    obtain ⟨mk, hmk0, hbr⟩ := mem_gsupp_bind hv1
    cases b_st
    · simp only [Bool.false_eq_true, ↓reduceIte] at hbr; exact hReal mk hmk0 hbr
    · simp only [↓reduceIte] at hbr
      obtain ⟨ctI, _, hbr2⟩ := mem_gsupp_bind hbr; cases mem_gsupp_pure hbr2
      have hlen := encode_wireSaltCtOfV_len ctI
      rw [Option.map_some, encode_option_some_len, hlen] at hrok
      exact ⟨hadB, by dsimp only [WireSaltCtBound, fsSlotAnsCap] at hrok ⊢; omega⟩
  · dsimp only [wireEval, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hv1
    simp only [↓reduceIte] at hv1; cases mem_gsupp_pure hv1; exact hChal

private theorem noLoopQE_aeadKEncExpr {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    noLoopQE C encT (aeadKEncExpr ℓ Pt C encT idOf) = true := rfl

private theorem noLoopQE_lSaltRealBrE {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    noLoopQE C encT (lSaltRealBrE (ℓ := ℓ) (Pt := Pt) C encT idOf) = true := by
  have hnoCt : noLoopQE C encT (lSaltRealCtE (ℓ := ℓ) (Pt := Pt) C encT idOf) = true := by
    dsimp only [lSaltRealCtE, Expr.wkTop1, noLoopQE]
    rw [noLoopQE_renameM, noLoopQE_aeadKEncExpr]
    rfl
  dsimp only [lSaltRealBrE, noLoopQE]; rw [hnoCt]; rfl

section IrredEncChal

attribute [local irreducible] lSaltAtomicHandleC lSaltRealBrE

private theorem static_lSaltEnc_chalBound {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey)
    (a : ℕ × CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart) (m : Plain ℓ)
    (st st' : (saltStAT ℓ Pt).denote) (o : Option wireSaltCtT.denote)
    (hqf : slotQueryFit ℓ n_red (.inl (a, m)))
    (hqvFit : ValFitsW w (aEnc ℓ Pt) (slotOtccaCodec ℓ Pt).Q ((slotOtccaCodec ℓ Pt).qenc (.inl (a, m))))
    (hChal : ChalBound st.2) (hrok : (BitCodec.encode (o.map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc)
    (hv0 : ((Sum.inl o : (saltReplyAT ℓ Pt).denote), st') ∈
      gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n_red)
        (wireEval (I := saltPadI ℓ Pt C encT w hw0)
          (saltLiftC hw0 C encT (lSaltAtomicHandleC (ℓ := ℓ) (Pt := Pt) C encT (idsOf idA idB)))
          (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc (.inl (a, m))) .nil)))) :
    ChalBound st'.2 := by
  have hadB := slotQueryFit_enc_bound a m hqf
  have hWeq := wireEval_lSaltHandle_enc_eq hw0 C encT (idsOf idA idB) st a m
  have hv1 := Eq.mp (congrArg (((Sum.inl o : (saltReplyAT ℓ Pt).denote), st') ∈
    gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n_red) ·) hWeq) hv0
  refine enc_case_chalBound (n_red := n_red) hw0 C encT _ _ (saltLiftE hw0 C encT (lSaltRealBrE C encT (idsOf idA idB)))
    (slotAdV a, m) st st' ((slotOtccaCodec ℓ Pt).qenc (.inl (a, m))) o hadB hChal hrok (fun mk hmk0 hbr => ?_) hv1
  have hmkFit := (saltLiftC_prfQry_le_and_fit hWin hw0 hLaw C encT (fits_fsPrimAnsCap hWin hℓ hWRAM)
    (.fst (.var .zero) : Expr _ [.prod slotAdT PlainT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] slotAdT) rfl (fun _ => rfl) _).2 mk hmk0
  have hvSlot := Eq.mp (congrArg (((Sum.inl o : (saltReplyAT ℓ Pt).denote), st') ∈ ·)
    (gsupp_and_exactX_saltLiftE_eq_slotLiftE (n := n_red) hw0 C encT (lSaltRealBrE C encT (idsOf idA idB))
      (noLoopQE_lSaltRealBrE C encT (idsOf idA idB))
      (.cons mk (.cons (slotAdV a, m) (.cons (false, none) (.cons ((slotOtccaCodec ℓ Pt).qenc (.inl (a, m))) .nil))))).1) hbr
  exact (realBrE_sessOK (n := n_red) (qep := qep) (q := q) hWin hw0 hPtF hℓ hWRAM C encT (idsOf idA idB)).post
    (.cons mk (.cons (slotAdV a, m) (.cons (false, none) (.cons ((slotOtccaCodec ℓ Pt).qenc (.inl (a, m))) .nil))))
    hadB ⟨hmkFit, hqvFit, ⟨trivial, trivial⟩, hqvFit, trivial⟩ _ hvSlot

end IrredEncChal

private theorem wireEval_lSaltHandle_dec_eq {ℓ w : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (st : (saltStAT ℓ Pt).denote)
    (a : ℕ × CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
    (c : CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32) :
    wireEval (I := saltPadI ℓ Pt C encT w hw0) (saltLiftC hw0 C encT (lSaltAtomicHandleC (ℓ := ℓ) (Pt := Pt) C encT idOf))
      (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc (.inr (a, c))) .nil)) =
    wireEval (I := saltPadI ℓ Pt C encT w hw0)
      (.bind (saltLiftE hw0 C encT (lSaltDecGuardE (ℓ := ℓ) (Pt := Pt) C encT idOf))
        (.ite (.var .zero)
          (Comp.ret (t := .prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) (.pair (Expr.inr (t := .opt wireSaltCtT) .none) (.var (.succ .zero)))).wk1
          (Comp.bind (lSaltDecPrfQryS (ℓ := ℓ) (Pt := Pt) hw0 C encT)
            (saltLiftE hw0 C encT (t := .prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt))
              (.pair (Expr.inr (t := .opt wireSaltCtT) (lSaltDecKE_E (ℓ := ℓ) (Pt := Pt) C encT idOf)) (.var (.succ (.succ .zero)))))).wk1))
      (.cons (slotAdV a, wireSaltCtV c) (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc (.inr (a, c))) .nil))) := by
  let cRej : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt)
      [.prod slotAdT wireSaltCtT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    .ret (.pair (Expr.inr (t := .opt wireSaltCtT) .none) (.var (.succ .zero)))
  let cAcc : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt)
      [.prod slotAdT wireSaltCtT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    .bind (.bind (.ret (.letE (.fst (.var .zero)) (Expr.wkTop1 (saltOfSlotAdExpr ℓ Pt C encT (.var .zero)))))
      (compWkTop1 (Comp.query (I := saltPrfTargetIface ℓ Pt) () (.var .zero))))
      (.ret (.pair (Expr.inr (t := .opt wireSaltCtT) (lSaltDecKE_E (ℓ := ℓ) (Pt := Pt) C encT idOf)) (.var (.succ (.succ .zero)))))
  let cDecRaw : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt)
      [.prod slotAdT wireSaltCtT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    .ite (lSaltDecGuardE (ℓ := ℓ) (Pt := Pt) C encT idOf) cRej cAcc
  let cEncRaw : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt)
      [.prod slotAdT PlainT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    compilePureComp (lSaltMacroBundle (Pt := Pt) C ℓ encT idOf)
      (lSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := [CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ |>.Q]))
  have hDecLift : saltLiftC hw0 C encT cDecRaw =
      .bind (saltLiftE hw0 C encT (lSaltDecGuardE (ℓ := ℓ) (Pt := Pt) C encT idOf))
        (.ite (.var .zero)
          (Comp.ret (t := .prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) (.pair (Expr.inr (t := .opt wireSaltCtT) .none) (.var (.succ .zero)))).wk1
          (Comp.bind (lSaltDecPrfQryS (ℓ := ℓ) (Pt := Pt) hw0 C encT)
            (saltLiftE hw0 C encT (t := .prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt))
              (.pair (Expr.inr (t := .opt wireSaltCtT) (lSaltDecKE_E (ℓ := ℓ) (Pt := Pt) C encT idOf)) (.var (.succ (.succ .zero)))))).wk1) := by
    dsimp only [cDecRaw]
    rw [saltLiftC_ite_false hw0 C encT _ cRej cAcc (lSaltDecGuardE_qFree (ℓ := ℓ) (Pt := Pt) C encT idOf)]
    dsimp only [cRej, cAcc, lSaltDecPrfQryS]
    rw [show saltLiftC hw0 C encT (t := .prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt))
          (.ret (.pair (Expr.inr (t := .opt wireSaltCtT) .none) (.var (.succ .zero)))) =
          .ret (t := .prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) (.pair (Expr.inr (t := .opt wireSaltCtT) .none) (.var (.succ .zero))) from rfl,
        saltLiftC_bind, saltLiftC_ret]
  have hHdlInner : lSaltAtomicHandleC (ℓ := ℓ) (Pt := Pt) C encT idOf =
      Comp.caseSum (t := .prod slotAdT PlainT) (u := .prod slotAdT wireSaltCtT) (v := .prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt))
        (.var (.succ .zero)) cEncRaw cDecRaw := rfl
  have hHdlEq : saltLiftC hw0 C encT (lSaltAtomicHandleC (ℓ := ℓ) (Pt := Pt) C encT idOf) =
      Comp.caseSum (t := .prod slotAdT PlainT) (u := .prod slotAdT wireSaltCtT) (v := .prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt))
        (.var (.succ .zero)) (saltLiftC hw0 C encT cEncRaw) (saltLiftC hw0 C encT cDecRaw) :=
    (congrArg (saltLiftC hw0 C encT) hHdlInner).trans (saltLiftC_caseSum_true hw0 C encT _ _ _ rfl)
  have h1 := congrArg (fun cm => wireEval (I := saltPadI ℓ Pt C encT w hw0) cm
    (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc (.inr (a, c))) .nil))) hHdlEq
  have h2 := wireEval_caseSum_inr (I := saltPadI ℓ Pt C encT w hw0) (.var (.succ .zero))
    (saltLiftC hw0 C encT cEncRaw) (saltLiftC hw0 C encT cDecRaw)
    (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc (.inr (a, c))) .nil)) (slotAdV a, wireSaltCtV c) rfl
  have h3 := congrArg (fun cm => wireEval (I := saltPadI ℓ Pt C encT w hw0) cm
    (.cons (slotAdV a, wireSaltCtV c) (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc (.inr (a, c))) .nil)))) hDecLift
  exact (h1.trans h2).trans h3

section IrredDecChal

attribute [local irreducible] lSaltDecGuardE lSaltDecKE_E lSaltDecPrfQryS lSaltAtomicHandleC

private theorem static_lSaltDec_chalBound {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey)
    (a : ℕ × CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
    (c : CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)
    (st st' : (saltStAT ℓ Pt).denote) (o : Option (Plain ℓ)) (hChal : ChalBound st.2)
    (hv0 : ((Sum.inr o : (saltReplyAT ℓ Pt).denote), st') ∈
      gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n_red)
        (wireEval (I := saltPadI ℓ Pt C encT w hw0)
          (saltLiftC hw0 C encT (lSaltAtomicHandleC (ℓ := ℓ) (Pt := Pt) C encT (idsOf idA idB)))
          (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc (.inr (a, c))) .nil)))) :
    ChalBound st'.2 := by
  rw [wireEval_lSaltHandle_dec_eq (ℓ := ℓ) hw0 C encT (idsOf idA idB) st a c] at hv0
  obtain ⟨bG, _, hvG⟩ := mem_gsupp_bind hv0
  cases bG <;> dsimp only [wireEval, Expr.eval, Env.get_cons_zero, Comp.wk1] at hvG <;>
    simp only [Bool.false_eq_true, ↓reduceIte] at hvG <;>
    rw [wireEval_renameM_eq (fun ⦃_⦄ v => .succ v) _ (fun _ _ => rfl)] at hvG
  · obtain ⟨mk, _, hvD⟩ := mem_gsupp_bind hvG
    have hnoD : noLoopQE C encT (.pair (Expr.inr (t := .opt wireSaltCtT) (lSaltDecKE_E (ℓ := ℓ) (Pt := Pt) C encT (idsOf idA idB)))
        (.var (.succ (.succ .zero))) : Expr _ _ (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt))) = true := by
      dsimp only [noLoopQE]; rw [lSaltDecKE_E_noLoopQE]; rfl
    have hvSlot := Eq.mp (congrArg (((Sum.inr o : (saltReplyAT ℓ Pt).denote), st') ∈ ·)
      (gsupp_and_exactX_saltLiftE_eq_slotLiftE (n := n_red) hw0 C encT _ hnoD _).1) hvD
    rw [Computational.Proofs.WordRAM.Session.FsSimSlotOps.slotLiftE_pair_eq hw0 C encT _ _
      (by dsimp only [qFree]; rw [lSaltDecKE_E_qFree]; rfl)] at hvSlot
    obtain ⟨_, _, h1⟩ := mem_gsupp_bind hvSlot; obtain ⟨_, hz, h2⟩ := mem_gsupp_bind h1
    cases mem_gsupp_pure hz; cases mem_gsupp_pure h2; exact hChal
  · cases mem_gsupp_pure hvG; exact hChal

end IrredDecChal

section FsInstIrred

attribute [local irreducible]
  CryptoGames.Ratchet.LibsignalInst.lIds CryptoGames.AEAD.Costed.libsignalAeadKeyIndexedAd
  CryptoGames.Ratchet.LibsignalInst.lAeadK CryptoGames.Ratchet.LibsignalInst.lAeadR
  Computational.Proofs.ReductionDsl.FsAtomicBundles.fsCostedRedsBoundedWitness

private theorem fsCostedRedsInst_lSaltRed_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hℓ : ℓ < 10 ^ 6) (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (qR : ℕ) :
    (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).lSaltRed =
      fsLSaltRedAtomic (Pt := Pt) C ℓ encT idOf := by dsimp only [fsCostedRedsInst]; split_ifs; rfl

private theorem dynFsLSaltRedExt_eq_atomic {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hℓ : ℓ < 10 ^ 6) (C : Crypto) (encT : Pt → PublicKey) :
    dynFsLSaltRedExt (Pt := Pt) ℓ C encT = fsLSaltRedAtomicExt (Pt := Pt) ℓ C encT := by
  dsimp only [dynFsLSaltRedExt]; split_ifs; rfl

private theorem fsLSaltRedAtomicExt_inst_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hℓ : ℓ < 10 ^ 6) (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) :
    instDynRed (pureOpLiftFs ℓ Pt C encT) idA idB (fsLSaltRedAtomicExt (Pt := Pt) ℓ C encT) =
      fsLSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) :=
  (congrArg (instDynRed (pureOpLiftFs ℓ Pt C encT) idA idB) (dynFsLSaltRedExt_eq_atomic hℓ C encT).symm).trans
    ((dynFsLSaltRedExt_inst_fs (Pt := Pt) ℓ C encT idA idB 1).trans (fsCostedRedsInst_lSaltRed_eq hℓ C encT (idsOf idA idB) 1))

private theorem dynFsLSaltRed_eq_Rdyn0 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6) (C : Crypto) (encT : Pt → PublicKey) :
    SaltRdyn ℓ w Pt hw0 C encT = fsLiftRest1 ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
      (elimDynRed (pureOpLiftFs ℓ Pt C encT) (reSampR (fsSampFn ℓ Pt w hw0) (fsLSaltRedAtomicExt (Pt := Pt) ℓ C encT))) := by
  dsimp only [SaltRdyn, dynFsLSaltRed]
  exact congrArg (fsLiftRest1 ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0))
    ((congrArg (fun R => reSampR (fsSampFn ℓ Pt w hw0) (elimDynRed (pureOpLiftFs ℓ Pt C encT) R))
      (dynFsLSaltRedExt_eq_atomic hℓ C encT)).trans (reSampR_elimDynRed _ _ _))

end FsInstIrred

attribute [local irreducible]
  CryptoGames.Ratchet.LibsignalInst.lIds CryptoGames.Ratchet.LibsignalInst.lAeadK
  CryptoGames.Ratchet.LibsignalInst.lAeadR
  Computational.Proofs.ReductionDsl.FsAtomicBundles.fsCostedRedsBoundedWitness

private def swNoIdsP {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] (C : Crypto) (encT : Pt → PublicKey) :
    (Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf (Pt := Pt) ℓ C encT defaultIdOf).Op → Prop
  | .inr (.inr .idsOf) => False
  | _ => True

private theorem noLIdsE_swOpMacroExt_noIds {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] (C : Crypto) (encT : Pt → PublicKey)
    (o : (Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf (Pt := Pt) ℓ C encT defaultIdOf).Op)
    (ho : swNoIdsP (Pt := Pt) C encT o) :
    noLIdsE (Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpMacroExt (Pt := Pt) ℓ C encT o) = true := by
  have hKEnc : noLIdsE (Computational.Proofs.WordRAM.Session.DynIdsFsSim.aeadKEncExprExt (Pt := Pt) ℓ C encT) = true := by
    dsimp only [Computational.Proofs.WordRAM.Session.DynIdsFsSim.aeadKEncExprExt,
      Computational.Proofs.WordRAM.Session.DynIdBase.dynPartyIdKeyE,
      Computational.Proofs.WordRAM.Session.DynIdBase.dynIdKeyE, noLIdsE]
    simp only [noLIdsE_liftStaticE, Bool.and_self]
  have hKDec : noLIdsE (Computational.Proofs.WordRAM.Session.DynIdsFsSim.aeadKDecExprExt (Pt := Pt) ℓ C encT) = true := by
    dsimp only [Computational.Proofs.WordRAM.Session.DynIdsFsSim.aeadKDecExprExt,
      Computational.Proofs.WordRAM.Session.DynIdBase.dynPartyIdKeyE,
      Computational.Proofs.WordRAM.Session.DynIdBase.dynIdKeyE, noLIdsE]
    simp only [noLIdsE_liftStaticE, Bool.and_self]
  rcases o with o₁ | o₂ | o₃
  · cases o₁
    · exact hKEnc
    · exact hKDec
    all_goals exact noLIdsE_liftStaticE _
  · cases o₂
    · change noLIdsE (Computational.Proofs.WordRAM.Session.DynIdsFsSim.aeadREncExprExt (Pt := Pt) ℓ C encT) = true
      dsimp only [Computational.Proofs.WordRAM.Session.DynIdsFsSim.aeadREncExprExt, noLIdsE]
      rw [noLIdsE_liftStaticE, noLIdsE_renameM, hKEnc]; rfl
    · change noLIdsE (Computational.Proofs.WordRAM.Session.DynIdsFsSim.aeadRDecExprExt (Pt := Pt) ℓ C encT) = true
      dsimp only [Computational.Proofs.WordRAM.Session.DynIdsFsSim.aeadRDecExprExt, noLIdsE]
      rw [noLIdsE_liftStaticE, noLIdsE_liftStaticE, noLIdsE_renameM, hKDec]; rfl
    all_goals exact noLIdsE_liftStaticE _
  · cases o₃
    · exact False.elim ho
    all_goals exact noLIdsE_liftStaticE _

private theorem noLIdsC_fsLSaltRedAtomicExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] (C : Crypto) (encT : Pt → PublicKey) :
    noLIdsC (fsLSaltRedAtomicExt (Pt := Pt) ℓ C encT).init = true ∧
    noLIdsC (fsLSaltRedAtomicExt (Pt := Pt) ℓ C encT).handle = true ∧
    noLIdsC (fsLSaltRedAtomicExt (Pt := Pt) ℓ C encT).finish = true := by
  have hOn : ∀ {Γ t} (c : Comp _ _ Γ t), CompOps (swNoIdsP (Pt := Pt) C encT) c →
      noLIdsC (compilePureComp (lSaltMacroBundleExt (Pt := Pt) ℓ C encT) c) = true :=
    fun _ hc => noLIdsC_compilePureComp_of (lSaltMacroBundleExt (Pt := Pt) ℓ C encT)
      (swNoIdsP (Pt := Pt) C encT) (noLIdsE_swOpMacroExt_noIds C encT)
      (fun _ => noLIdsC_liftStaticC _) (fun _ => noLIdsC_liftStaticC _) _ hc
  dsimp only [fsLSaltRedAtomicExt, compilePureRed, castHandle]
  refine ⟨hOn _ ?_, hOn _ ?_, hOn _ ?_⟩ <;>
    (dsimp only [swNoIdsP, lSaltRedProg, CryptoGames.Ratchet.LibsignalInst.Costed.lSaltInitC,
      CryptoGames.Ratchet.LibsignalInst.Costed.sampleSaltBoolC, lSaltEncC, lSaltDecC,
      CryptoGames.Ratchet.LibsignalInst.Costed.isSomeE,
      CryptoGames.Ratchet.LibsignalInst.Costed.querySaltPrfC,
      saltOfE, CryptoGames.Ratchet.LibsignalInst.Costed.sampleSaltIdealC,
      CryptoGames.Ratchet.LibsignalInst.Costed.encKE, orE, eqChalSomeE,
      CryptoGames.Ratchet.LibsignalInst.Costed.eqADE,
      CryptoGames.Ratchet.LibsignalInst.Costed.eqCE, eqSaltE,
      CryptoGames.Ratchet.LibsignalInst.Costed.decKE,
      CryptoGames.Ratchet.LibsignalInst.Costed.lSaltFinishC,
      CryptoGames.Ratchet.LibsignalInst.Costed.eqBoolE,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, CompOps, ExprOps]; simp only [and_self])

private def srcNonPureC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface S T}
    (opQ : O.Op → ℕ) (sQ : I.smp.Samp → ℕ) (gQ : I.Tag → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e => exprOpWeight opQ e
  | _, _, .sample s e => exprOpWeight opQ e + sQ s
  | _, _, .query g e => exprOpWeight opQ e + gQ g
  | _, _, .bind c k => srcNonPureC opQ sQ gQ c + srcNonPureC opQ sQ gQ k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      exprOpWeight opQ b + max (srcNonPureC opQ sQ gQ c) (srcNonPureC opQ sQ gQ d)
  | _, _, .iter K e b | _, _, .findM K e b | _, _, .anyM K e b | _, _, .mapM K e b =>
      exprOpWeight opQ e + K * srcNonPureC opQ sQ gQ b
  | _, _, .consumeFirstM K l p mk =>
      exprOpWeight opQ l + K * srcNonPureC opQ sQ gQ p + K * exprOpWeight opQ mk
  | _, _, .foldM K l z f =>
      exprOpWeight opQ l + exprOpWeight opQ z + K * srcNonPureC opQ sQ gQ f

private theorem compOpWeight_compilePureComp_max_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (opW : O₂.Op → ℕ)
    (opQ : O₁.Op → ℕ) (sQ : I₁.smp.Samp → ℕ) (gQ : I₁.Tag → ℕ)
    (hopQ : ∀ o, exprOpWeight opW (M.opMacro o) ≤ opQ o)
    (hsQ : ∀ s, compOpWeight opW (M.sampMacro s) ≤ sQ s)
    (hgQ : ∀ g, compOpWeight opW (M.queryMacro g) ≤ gQ g)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) :
    compOpWeight opW (compilePureComp M c) ≤ srcNonPureC opQ sQ gQ c := by
  have hE := fun {Γ₀ t₀} (e : Expr O₁ Γ₀ t₀) => exprOpWeight_compilePureExpr_le M opW opQ hopQ e
  induction c with
  | ret e => exact hE e
  | sample s e =>
    dsimp only [compilePureComp, compWkTop1, compOpWeight, srcNonPureC]
    rw [compOpWeight_renameM]; exact Nat.add_le_add (hE e) (hsQ s)
  | query g e =>
    dsimp only [compilePureComp, compWkTop1, compOpWeight, srcNonPureC]
    rw [compOpWeight_renameM]; exact Nat.add_le_add (hE e) (hgQ g)
  | bind _ _ ih1 ih2 => exact Nat.add_le_add ih1 ih2
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
    have := hE b; dsimp only [compilePureComp, compOpWeight, srcNonPureC]; omega
  | iter K e _ ih | findM K e _ ih | anyM K e _ ih | mapM K e _ ih =>
    exact Nat.add_le_add (hE e) (Nat.mul_le_mul_left K ih)
  | consumeFirstM K l _ mk ih =>
    exact Nat.add_le_add (Nat.add_le_add (hE l) (Nat.mul_le_mul_left K ih))
      (Nat.mul_le_mul_left K (hE mk))
  | foldM K l z _ ih =>
    exact Nat.add_le_add (Nat.add_le_add (hE l) (hE z)) (Nat.mul_le_mul_left K ih)

private theorem eDepth_eq_fs2 {S : Sig} {O : Ops S} :
    ∀ {Γ t} (e : Expr O Γ t),
      eDepth e = Computational.Proofs.WordRAM.Session.FsSim2Base.eDepth e := by
  intro _ _ e
  induction e <;> simp only [eDepth, Computational.Proofs.WordRAM.Session.FsSim2Base.eDepth, *]

private theorem cDepth_eq_fs2 {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ t} (c : Comp O I Γ t),
      cDepth c = Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth c := by
  intro _ _ c
  induction c <;>
    simp only [cDepth, Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth, eDepth_eq_fs2, *]

private def srcEDepth {S : Sig} {O : Ops S} (opD : O.Op → ℕ) : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 1
  | _, _, .op o a => max (srcEDepth opD a) (opD o) + 1
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a => srcEDepth opD a + 1
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b | _, _, .pair a b
  | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b | _, _, .tget a b =>
      max (srcEDepth opD a) (srcEDepth opD b) + 1
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      max (srcEDepth opD c) (max (srcEDepth opD a) (srcEDepth opD b)) + 1
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => srcEDepth opD a + srcEDepth opD b + 1
  | _, _, .foldrB _ a b c => srcEDepth opD a + srcEDepth opD b + srcEDepth opD c + 1

private def srcCDepth {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface S T}
    (opD : O.Op → ℕ) (sD : I.smp.Samp → ℕ) (qD : I.Tag → ℕ) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e => srcEDepth opD e + 1
  | _, _, .sample s e => max (srcEDepth opD e + 1) (sD s) + 1
  | _, _, .query g e => max (srcEDepth opD e + 1) (qD g) + 1
  | _, _, .bind c k => max (srcCDepth opD sD qD c) (srcCDepth opD sD qD k) + 1
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      max (srcEDepth opD b) (max (srcCDepth opD sD qD c) (srcCDepth opD sD qD d)) + 1
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
      max (srcEDepth opD e) (srcCDepth opD sD qD b) + 1
  | _, _, .consumeFirstM _ l p m => max (srcEDepth opD l) (max (srcCDepth opD sD qD p) (srcEDepth opD m)) + 1
  | _, _, .foldM _ l z f => max (srcEDepth opD l) (max (srcEDepth opD z) (srcCDepth opD sD qD f)) + 1

private theorem eDepth_compilePureExpr_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (opD : O₁.Op → ℕ) (hopD : ∀ o, eDepth (M.opMacro o) ≤ opD o)
    {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t) : eDepth (compilePureExpr M e) ≤ srcEDepth opD e := by
  induction e with
  | op o _ iha => have := hopD o; dsimp only [compilePureExpr, Expr.wkTop1, eDepth, srcEDepth]; rw [eDepth_renameM]; omega
  | _ => dsimp only [compilePureExpr, eDepth, srcEDepth]; omega

private theorem cDepth_compilePureComp_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (opD : O₁.Op → ℕ) (sD : I₁.smp.Samp → ℕ) (qD : I₁.Tag → ℕ)
    (hopD : ∀ o, eDepth (M.opMacro o) ≤ opD o) (hsD : ∀ s, cDepth (M.sampMacro s) ≤ sD s) (hqD : ∀ g, cDepth (M.queryMacro g) ≤ qD g)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) : cDepth (compilePureComp M c) ≤ srcCDepth opD sD qD c := by
  induction c with
  | ret e => have := eDepth_compilePureExpr_le M opD hopD e; dsimp only [compilePureComp, cDepth, srcCDepth]; omega
  | sample s e => have := eDepth_compilePureExpr_le M opD hopD e; have := hsD s; dsimp only [compilePureComp, compWkTop1, cDepth, srcCDepth]; rw [cDepth_renameM]; omega
  | query g e => have := eDepth_compilePureExpr_le M opD hopD e; have := hqD g; dsimp only [compilePureComp, compWkTop1, cDepth, srcCDepth]; rw [cDepth_renameM]; omega
  | bind _ _ ih1 ih2 => dsimp only [compilePureComp, cDepth, srcCDepth]; omega
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
    have := eDepth_compilePureExpr_le M opD hopD b
    dsimp only [compilePureComp, cDepth, srcCDepth]
    omega
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    have := eDepth_compilePureExpr_le M opD hopD e
    dsimp only [compilePureComp, cDepth, srcCDepth]
    omega
  | consumeFirstM _ l _ m ih =>
    have := eDepth_compilePureExpr_le M opD hopD l
    have := eDepth_compilePureExpr_le M opD hopD m
    dsimp only [compilePureComp, cDepth, srcCDepth]
    omega
  | foldM _ l z _ ih =>
    have := eDepth_compilePureExpr_le M opD hopD l
    have := eDepth_compilePureExpr_le M opD hopD z
    dsimp only [compilePureComp, cDepth, srcCDepth]
    omega

@[reducible] private def mkSaltReSampRed {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw0 : 0 < w)
    {O : Ops (atomicSig ℓ Pt)}
    (rI : Comp O (saltPrfTargetIfaceR ℓ Pt w hw0) [.unit] (.prod .unit (saltStAT ℓ Pt)))
    (rH : Comp O (saltPrfTargetIfaceR ℓ Pt w hw0) [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] (.prod (slotOtccaCodec ℓ Pt).R (saltStAT ℓ Pt)))
    (rF : Comp O (saltPrfTargetIfaceR ℓ Pt w hw0) [saltStAT ℓ Pt, .bool] .bool) :
    CostedReduction O (saltPrfTargetIfaceR ℓ Pt w hw0)
      (CryptoGames.AEADScheme.otccaSpec
        (ℕ × CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
        (Plain ℓ) CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)
      (slotOtccaCodec ℓ Pt) .unit .unit .bool .bool :=
  ⟨saltStAT ℓ Pt, rI, rH, rF⟩

/-- Combined `cost`, `LayoutOK`, and `queries` bounds for `SaltRdyn` (`dynFsLSaltRed`). -/
private theorem dynFsLSaltRed_cost_lay_queries {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_pad := saltPadI ℓ Pt C encT w hw0
    let E := saltE ℓ Pt C encT w
    let EC := saltEC ℓ Pt C encT w hw0 n_red
    let R_dyn := SaltRdyn ℓ w Pt hw0 C encT
    (R_dyn.init.cost ≤ 2 ^ 28 ∧ R_dyn.handle.cost ≤ 2 ^ 28 ∧ R_dyn.finish.cost ≤ 2 ^ 28) ∧
    (LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R_dyn.init) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R_dyn.handle) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R_dyn.finish)) ∧
    (R_dyn.init.queries (fun g : I_pad.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ 0 ∧
     R_dyn.init.queries (fun g : I_pad.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ 0 ∧
     R_dyn.handle.queries (fun g : I_pad.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ 16 ∧
     R_dyn.handle.queries (fun g : I_pad.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ 1 ∧
     R_dyn.finish.queries (fun g : I_pad.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ 0 ∧
     R_dyn.finish.queries (fun g : I_pad.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ 0) := by
  intro hw0 I_pad E EC R_dyn
  let L := pureOpLiftFs ℓ Pt C encT
  let emb := pureOpEmbFs ℓ Pt C encT
  let f := fsSampFn ℓ Pt w hw0
  let I_R := saltPrfTargetIfaceR ℓ Pt w hw0
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG
  let tbl := fsTblAdv ℓ Pt C encT SaltPrfG
  have hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false := fsTblAdv_pure_none ℓ Pt C encT SaltPrfG
  let id0 : IdentityKey := ⟨dummyKey⟩
  let R_ext := fsLSaltRedAtomicExt (Pt := Pt) ℓ C encT
  let cI0 : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (saltPrfTargetIface ℓ Pt) [.unit] (.prod .unit (saltStAT ℓ Pt)) := R_ext.init
  let cH0 : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (saltPrfTargetIface ℓ Pt) [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] (.prod (slotOtccaCodec ℓ Pt).R (saltStAT ℓ Pt)) := R_ext.handle
  let cF0 : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (saltPrfTargetIface ℓ Pt) [saltStAT ℓ Pt, .bool] .bool := R_ext.finish
  let R_sh := fsLiftRest1 ℓ Pt C encT SaltPrfG I_R (elimDynRed L (mkSaltReSampRed hw0 (reSampC f cI0) (reSampC f cH0) (reSampC f cF0)))
  rw [show R_dyn = R_sh from dynFsLSaltRed_eq_Rdyn0 hw0 hℓ C encT]
  -- Static cost, depth, and query bounds on `fsLSaltRedAtomic` at `id0`:
  have hInst0 := fsLSaltRedAtomicExt_inst_eq hℓ C encT id0 id0
  have hTot1 : (liftRed (saltPrfTargetIface ℓ Pt) Emb tbl (noStbl _) (fsLSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf id0 id0))).totalCost 1 ≤ 40000000 := by
    have hH := lSaltRed_hcost (Pt := Pt) (ℓ := ℓ) C encT (idsOf id0 id0) 1 0
    rw [fsCostedRedsInst_lSaltRed_eq hℓ C encT (idsOf id0 id0) 1] at hH
    exact hH.trans (by decide : ratchetFsAdapterBudgetN 1 0 ≤ 40000000)
  dsimp only [liftRed, CostedReduction.totalCost, fsLSaltRedAtomic, compilePureRed, castHandle] at hTot1
  obtain ⟨hNoI, hNoH, hNoF⟩ := noLIdsC_fsLSaltRedAtomicExt (Pt := Pt) (ℓ := ℓ) C encT
  let swOpQ : (saltWireOps C clampedProtoSignalCodec ℓ encT (idsOf id0 id0) 1).Op → ℕ := fun
    | .inl .enc => 4 | .inl .dec => 5 | .inl .eqAD => 4 | .inl _ => 0
    | .inr (.inl .enc) => 5 | .inr (.inl .dec) => 6 | .inr (.inl .eqAD) => 4 | .inr (.inl _) => 0
    | .inr (.inr .hdrOf) => 2 | .inr (.inr .eqHdr) => 2 | .inr (.inr _) => 0
  let lSaltSQ : ((Empty ⊕ Unit) ⊕ UniformSamplerTag Empty) → ℕ := fun
    | .inl (.inl e) => nomatch e | .inl (.inr ()) => 3
    | .inr .bool | .inr (.index _) => 0 | .inr (.base e) => nomatch e
  have hopDQ : ∀ o, eDepth ((lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0)).opMacro o) ≤ 40 ∧
      exprOpWeight nonPureW ((lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0)).opMacro o) ≤ swOpQ o := by
    rintro (o₁ | (o₂ | o₃))
    · cases o₁ <;> (dsimp only [saltWireOps, ReductionDsl.Ops.sum, Sum.elim, lSaltMacroBundle,
        Computational.Proofs.ReductionDsl.FsAtomicBundles.swOpMacro, swOpQ, aeadKEncExpr, aeadKDecExpr, saltOfSlotAdExpr,
        Computational.Proofs.ReductionDsl.FsAtomicOps.eqSlotAdExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.eqFig8PubAdExpr,
        Computational.Proofs.ReductionDsl.FsAtomicOps.optPtEqExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.eqLpubExpr,
        Computational.Proofs.ReductionDsl.FsAtomicOps.optBytesEqExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.eqPlainExpr,
        Computational.Proofs.ReductionDsl.FsAtomicOps.eqWireSaltCtExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.eqWireSignalHdrExpr,
        eqSaltExpr, lHeaderExpr, signalEncodeSerOnlyExpr, pkLitExpr, idKeyLitExpr, Expr.wkTop1, exprWkTop1, Expr.renameM, liftRen,
        opSym, opPure, opPtEncPk, eDepth, exprOpWeight, nonPureW]; exact ⟨by decide, by omega⟩)
    · cases o₂ <;> (dsimp only [saltWireOps, ReductionDsl.Ops.sum, Sum.elim, lSaltMacroBundle,
        Computational.Proofs.ReductionDsl.FsAtomicBundles.swOpMacro, swOpQ,
        Computational.Proofs.ReductionDsl.FsAtomicOps.aeadREncExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.aeadRDecExpr,
        aeadKEncExpr, aeadKDecExpr, saltOfSlotAdExpr,
        Computational.Proofs.ReductionDsl.FsAtomicOps.eqSlotAdExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.eqFig8PubAdExpr,
        Computational.Proofs.ReductionDsl.FsAtomicOps.optPtEqExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.eqLpubExpr,
        Computational.Proofs.ReductionDsl.FsAtomicOps.optBytesEqExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.eqPlainExpr,
        Computational.Proofs.ReductionDsl.FsAtomicOps.eqWireSaltCtExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.eqWireSignalHdrExpr,
        eqSaltExpr, lHeaderExpr, signalEncodeSerOnlyExpr, pkLitExpr, idKeyLitExpr, Expr.wkTop1, exprWkTop1, Expr.renameM, liftRen,
        opSym, opPure, opPtEncPk, eDepth, exprOpWeight, nonPureW]; exact ⟨by decide, by omega⟩)
    · cases o₃ <;> (dsimp only [saltWireOps, ReductionDsl.Ops.sum, Sum.elim, lSaltMacroBundle,
        Computational.Proofs.ReductionDsl.FsAtomicBundles.swOpMacro, swOpQ,
        Computational.Proofs.ReductionDsl.FsAtomicOps.lIdsExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.fitPlainExpr,
        lHeaderExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.eqWireSignalHdrExpr,
        Computational.Proofs.ReductionDsl.FsAtomicOps.optBytesEqExpr, pkLitExpr, idKeyLitExpr,
        Expr.wkTop1, exprWkTop1, Expr.renameM, liftRen, opSym, opPure, opPtEncPk, eDepth, exprOpWeight, nonPureW]; exact ⟨by decide, by omega⟩)
  have hsDQ : ∀ s, cDepth ((lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0)).sampMacro s) ≤ 40 ∧
      compOpWeight nonPureW ((lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0)).sampMacro s) ≤ lSaltSQ s ∧
      ((lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0)).sampMacro s).queries (fun _ => 1) (fun _ => 0) ≤ 0 := by
    rintro ((e | ⟨⟩) | (_ | _ | e))
    · exact nomatch e
    · dsimp only [lSaltMacroBundle, lSaltSQ, sampleIdealComp, sampleU64Comp, lHeaderExpr, signalEncodeSerOnlyExpr,
        saltOfSlotAdExpr, pkLitExpr, idKeyLitExpr, exprWkTop1, Expr.wkTop1, Expr.renameM, liftRen,
        opSym, opPure, opPtEncPk, cDepth, eDepth, compOpWeight, exprOpWeight, nonPureW, Comp.queries]
      simp only [Nat.add_zero, Nat.mul_zero]; exact ⟨by decide, by omega, by omega⟩
    · dsimp only [lSaltMacroBundle, lSaltSQ, cDepth, eDepth, compOpWeight, exprOpWeight,
        nonPureW, Comp.queries]; exact ⟨by decide, by omega, by omega⟩
    · dsimp only [lSaltMacroBundle, lSaltSQ, cDepth, eDepth, compOpWeight, exprOpWeight,
        nonPureW, Comp.queries]; exact ⟨by decide, by omega, by omega⟩
    · exact nomatch e
  have hqDQ : ∀ g, cDepth ((lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0)).queryMacro g) ≤ 10 ∧
      compOpWeight nonPureW ((lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0)).queryMacro g) ≤ 0 ∧
      ((lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0)).queryMacro g).queries (fun _ => 1) (fun _ => 0) ≤ 1 := by
    rintro ⟨⟩; dsimp only [lSaltMacroBundle, cDepth, eDepth, compOpWeight, exprOpWeight, nonPureW, Comp.queries]; exact ⟨by decide, by omega, by omega⟩
  have hPhase : ∀ {Γ t Γs ts} (cSrc : Comp _ _ Γs ts)
      (cExt : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (saltPrfTargetIface ℓ Pt) Γ t)
      (hΓ : Γ = mapPureCtx (lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0)).baseTy Γs)
      (ht : t = mapTy (lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0)).baseTy ts)
      (hInst : HEq (instDynComp L id0 id0 cExt) (compilePureComp (lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0)) cSrc))
      (hNo : noLIdsC cExt = true)
      (hC : (liftC (saltPrfTargetIface ℓ Pt) Emb tbl (noStbl _) (compilePureComp (lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0)) cSrc)).cost ≤ 40000000)
      (hD : srcCDepth (fun _ => 40) (fun _ => 40) (fun _ => 10) cSrc ≤ 60)
      (qP qG : ℕ) (hP : srcNonPureC swOpQ lSaltSQ (fun _ => 0) cSrc ≤ qP)
      (hG : cSrc.queries (fun _ => 1) (fun _ => 0) ≤ qG),
      (liftC I_R Emb tbl (noStbl _) (elimDynComp L (reSampC f cExt))).cost ≤ 4 * 40000000 + 200 ∧
      cDepth (liftC I_R Emb tbl (noStbl _) (elimDynComp L (reSampC f cExt))) ≤ 2000 ∧
      (liftC I_R Emb tbl (noStbl _) (elimDynComp L (reSampC f cExt))).queries (fun g : (withOpQ I_R Emb tbl (noStbl I_R)).Tag => match g with | .inl _ => 1 | _ => 0) (fun _ => 0) ≤ qP ∧
      (liftC I_R Emb tbl (noStbl _) (elimDynComp L (reSampC f cExt))).queries (fun g : (withOpQ I_R Emb tbl (noStbl I_R)).Tag => match g with | .inr (.inr _) => 1 | _ => 0) (fun _ => 0) ≤ qG := by
    intro Γ t Γs ts cSrc cExt hΓ ht hInst hNo hC hD qP qG hP hG
    subst hΓ; subst ht; replace hInst := eq_of_heq hInst
    have hMax : maxLIdsC (reSampC f cExt) = 0 :=
      maxLIdsC_eq_zero_of_noLIds _ (by rw [noLIdsC_reSampC]; exact hNo)
    have hStatC : (liftC I_R Emb tbl (noStbl _) (instDynComp L id0 id0 (reSampC f cExt))).cost ≤ 40000000 := by
      rw [← reSampC_instDynComp]; dsimp +zetaDelta only [I_R, saltPrfTargetIfaceR, f]
      rw [Computational.Proofs.WordRAM.Session.FsReSamp.liftC_reSampC_cost, hInst]; exact hC
    have hCost := cost_liftC_elimDynComp_le emb I_R Emb tbl (noStbl _) hTbl id0 id0 (reSampC f cExt)
    rw [hMax, Nat.mul_zero, Nat.add_zero] at hCost
    have hDep := cDepth_liftC_elimDynComp_le emb I_R Emb tbl (noStbl _) hTbl id0 id0 (reSampC f cExt)
    have hStatD : cDepth (liftC I_R Emb tbl (noStbl _) (instDynComp L id0 id0 (reSampC f cExt))) ≤ 500 := by
      rw [cDepth_eq_fs2, ← reSampC_instDynComp]
      dsimp +zetaDelta only [I_R, saltPrfTargetIfaceR, f]
      rw [Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth_liftC_reSampC, hInst]
      refine (Computational.Proofs.WordRAM.Session.FsSim2Base.cDepth_liftC_le (saltPrfTargetIface ℓ Pt)
        Emb tbl (Computational.Proofs.WordRAM.Session.FsSim2Base.fsTbl_postE_eDepth_le C encT _) _).trans ?_
      rw [← cDepth_eq_fs2]
      have hsrc := (cDepth_compilePureComp_le (lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0))
        (fun _ => 40) (fun _ => 40) (fun _ => 10) (fun o => (hopDQ o).1) (fun s => (hsDQ s).1) (fun g => (hqDQ g).1) cSrc).trans hD
      clear * - hsrc; bound_solve
    have hPureQ : ∀ p : AtomicPureOp, qFree tbl (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true := fun _ => rfl
    have hQP : (liftC I_R Emb tbl (noStbl _) (elimDynComp L (reSampC f cExt))).queries
        (fun g : (withOpQ I_R Emb tbl (noStbl I_R)).Tag => match g with | .inl _ => 1 | _ => 0) (fun _ => 0) ≤ qP := by
      rw [liftC_elimDynComp_queries_eq L I_R Emb tbl (noStbl _) hPureQ id0 id0]
      refine (liftC_noStbl_queries_inl_le I_R Emb tbl nonPureW _
        (fun o ho => by rcases o with _ | _ <;> [exact Bool.noConfusion ho; exact le_rfl])
        (fun _ => rfl) _).trans ?_
      rw [← reSampC_instDynComp, compOpWeight_reSampC, hInst]
      exact (compOpWeight_compilePureComp_max_le (lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0))
        nonPureW swOpQ lSaltSQ (fun _ => 0) (fun o => (hopDQ o).2) (fun s => (hsDQ s).2.1) (fun g => (hqDQ g).2.1) cSrc).trans hP
    have hQG : (liftC I_R Emb tbl (noStbl _) (elimDynComp L (reSampC f cExt))).queries
        (fun g : (withOpQ I_R Emb tbl (noStbl I_R)).Tag => match g with | .inr (.inr _) => 1 | _ => 0) (fun _ => 0) ≤ qG := by
      rw [liftC_elimDynComp_queries_eq L I_R Emb tbl (noStbl _) hPureQ id0 id0]
      have hG0 := liftC_queries_game_eq I_R Emb tbl (instDynComp L id0 id0 (reSampC f cExt))
      refine ((queries_congr_wQ (fun g => by rcases g with _ | (_ | _) <;> rfl) _ _).trans hG0).trans_le ?_
      rw [← reSampC_instDynComp]
      refine (queries_reSampC (I := saltPrfTargetIface ℓ Pt) f (fun _ => 1) (fun _ => 0) _).trans_le ?_
      rw [hInst]
      exact (compilePureComp_queries_le (lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0))
        (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun s => (hsDQ s).2.2) (fun g => (hqDQ g).2.2) cSrc).trans hG
    dsimp only [L] at hStatC hCost hDep hStatD ⊢
    exact ⟨by clear * - hCost hStatC; omega, by clear * - hDep hStatD; bound_solve, hQP, hQG⟩
  have hp0 := costedRed_heq_parts hInst0
  have hPhI := hPhase (lSaltRedProg C clampedProtoSignalCodec ℓ encT (idsOf id0 id0) 1 1).init cI0 rfl rfl
    hp0.1 hNoI (by dsimp +zetaDelta only [Emb, tbl, id0] at hTot1 ⊢; omega)
    (by dsimp only [lSaltRedProg, CryptoGames.Ratchet.LibsignalInst.Costed.lSaltInitC, CryptoGames.Ratchet.LibsignalInst.Costed.sampleSaltBoolC, Expr.v0, srcCDepth, srcEDepth]; decide)
    0 0
    (by dsimp only [lSaltRedProg, CryptoGames.Ratchet.LibsignalInst.Costed.lSaltInitC, CryptoGames.Ratchet.LibsignalInst.Costed.sampleSaltBoolC, Expr.v0, srcNonPureC, exprOpWeight, lSaltSQ]; omega)
    (by dsimp only [lSaltRedProg, CryptoGames.Ratchet.LibsignalInst.Costed.lSaltInitC, CryptoGames.Ratchet.LibsignalInst.Costed.sampleSaltBoolC, Comp.queries]; omega)
  have hPhH := hPhase (lSaltRedProg C clampedProtoSignalCodec ℓ encT (idsOf id0 id0) 1 1).handle cH0 rfl rfl
    hp0.2.1 hNoH (by
      refine Nat.le_trans ?_ hTot1
      refine Nat.le_trans ?_ (Nat.le_add_right _ _)
      refine Nat.le_trans ?_ (Nat.le_add_left _ _)
      rw [Nat.one_mul]
      exact (Nat.le_add_right _ 16).trans (le_max_right _ _))
    (by dsimp only [lSaltRedProg, lSaltEncC, lSaltDecC, CryptoGames.Ratchet.LibsignalInst.Costed.isSomeE, CryptoGames.Ratchet.LibsignalInst.Costed.querySaltPrfC,
          saltOfE, CryptoGames.Ratchet.LibsignalInst.Costed.sampleSaltIdealC, CryptoGames.Ratchet.LibsignalInst.Costed.encKE, orE, eqChalSomeE,
          CryptoGames.Ratchet.LibsignalInst.Costed.eqADE, CryptoGames.Ratchet.LibsignalInst.Costed.eqCE, eqSaltE, CryptoGames.Ratchet.LibsignalInst.Costed.decKE,
          Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, srcCDepth, srcEDepth]; decide)
    16 1
    (by dsimp only [lSaltRedProg, lSaltEncC, lSaltDecC, CryptoGames.Ratchet.LibsignalInst.Costed.isSomeE, CryptoGames.Ratchet.LibsignalInst.Costed.querySaltPrfC,
          saltOfE, CryptoGames.Ratchet.LibsignalInst.Costed.sampleSaltIdealC, CryptoGames.Ratchet.LibsignalInst.Costed.encKE, orE, eqChalSomeE,
          CryptoGames.Ratchet.LibsignalInst.Costed.eqADE, CryptoGames.Ratchet.LibsignalInst.Costed.eqCE, eqSaltE, CryptoGames.Ratchet.LibsignalInst.Costed.decKE,
          Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, srcNonPureC, exprOpWeight, swOpQ, lSaltSQ]; decide)
    (by dsimp only [lSaltRedProg, lSaltEncC, lSaltDecC, CryptoGames.Ratchet.LibsignalInst.Costed.querySaltPrfC,
          CryptoGames.Ratchet.LibsignalInst.Costed.sampleSaltIdealC, Comp.queries]; decide)
  have hPhF := hPhase (lSaltRedProg C clampedProtoSignalCodec ℓ encT (idsOf id0 id0) 1 1).finish cF0 rfl rfl
    hp0.2.2 hNoF (by dsimp +zetaDelta only [Emb, tbl, id0] at hTot1 ⊢; omega)
    (by dsimp only [lSaltRedProg, CryptoGames.Ratchet.LibsignalInst.Costed.lSaltFinishC, CryptoGames.Ratchet.LibsignalInst.Costed.eqBoolE, Expr.v0, Expr.v1, srcCDepth, srcEDepth]; decide)
    0 0
    (by dsimp only [lSaltRedProg, CryptoGames.Ratchet.LibsignalInst.Costed.lSaltFinishC, CryptoGames.Ratchet.LibsignalInst.Costed.eqBoolE, Expr.v0, Expr.v1, srcNonPureC, exprOpWeight]; omega)
    (by dsimp only [lSaltRedProg, CryptoGames.Ratchet.LibsignalInst.Costed.lSaltFinishC, Comp.queries]; omega)
  have hqc5 : ∀ g, (saltPrfQC ℓ Pt C encT w hw0 n_red).rQ g ≤ 5 := by
    rintro ((_ | ⟨_, hs⟩ | _) | _) <;> first | exact nomatch hs | (dsimp only [saltPrfQC]; decide)
  have mkLay : ∀ {Γ' t'} (cm : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ' t'),
      cDepth cm ≤ 2500 → LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC cm) := by
    intro Γ' t' cm hd
    have hr := compReq_asm_le_cDepth E (fsEMF_extR7 hWin.1 C encT)
      (fsAdvSampCode ℓ Pt C encT SaltPrfG (J := I_R) w hw0) (saltPrfQC ℓ Pt C encT w hw0 n_red)
      (fun s => by have := (fsAdvSampCode_R ℓ Pt C encT SaltPrfG (J := I_R) hw0 (by decide : 3 ≤ 5) rfl).req_le s; omega)
      hqc5 cm
    have hr' : compReq E EC cm ≤ 7 * cDepth cm := hr
    dsimp only [LayoutOK, fsFB, fsHB, fsDst]; exact ⟨by omega, by omega, by omega⟩
  have hwtP : (fun g : (withOpQ I_R Emb tbl (noStbl I_R)).Tag =>
      (fun g' : I_pad.Tag => match g' with | .inl (.inl _) => 1 | _ => 0) (.inl g)) =
      (fun g => match g with | .inl _ => 1 | _ => 0) :=
        funext fun g => by rcases g with _ | _ <;> rfl
  have hwtG : (fun g : (withOpQ I_R Emb tbl (noStbl I_R)).Tag =>
      (fun g' : I_pad.Tag => match g' with | .inl (.inr (.inr _)) => 1 | _ => 0) (.inl g)) =
      (fun g => match g with | .inr (.inr _) => 1 | _ => 0) :=
        funext fun g => by rcases g with _ | (_ | _) <;> rfl
  let padR := Computational.Proofs.ReductionDsl.OpQueryPad.padRestL ℓ Pt SaltPrfG Computational.Proofs.ReductionDsl.OpQueryPad.fsCov
  let cIdyn := Comp.inlR (withOpQ I_R Emb tbl (noStbl I_R)) padR (liftC I_R Emb tbl (noStbl I_R) (elimDynComp L (reSampC f cI0)))
  let cHdyn := Comp.inlR (withOpQ I_R Emb tbl (noStbl I_R)) padR (liftC I_R Emb tbl (noStbl I_R) (elimDynComp L (reSampC f cH0)))
  let cFdyn := Comp.inlR (withOpQ I_R Emb tbl (noStbl I_R)) padR (liftC I_R Emb tbl (noStbl I_R) (elimDynComp L (reSampC f cF0)))
  have hShPh : R_sh.init = dynInitWrap cIdyn ∧
    R_sh.handle = dynHandleWrap cHdyn ∧
    R_sh.finish = dynFinishWrap cFdyn := by
    refine ⟨?_, ?_, ?_⟩ <;> (
      dsimp only [R_sh, mkSaltReSampRed, fsLiftRest1, liftRestRed, liftRed, inlRed, elimDynRed,
        dynInitWrap, dynHandleWrap, dynFinishWrap, liftC, liftE, guardQ, qFree, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
      simp only [Bool.and_self, ↓reduceIte, Comp.inlR]
      rw [fsLiftC_renameM hw0 C encT, inlR_renameM_symm])
  have hW_p := dynWrap_cost_nodes_queries (fun g : I_pad.Tag => match g with | .inl (.inl _) => 1 | _ => 0) cIdyn cHdyn cFdyn
  have hW_g := dynWrap_cost_nodes_queries (fun g : I_pad.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) cIdyn cHdyn cFdyn
  have hPairD : ∀ {O : Ops (atomicSig ℓ Pt)} {Γ a b c}
      (v0 : Var Γ (.prod a b)) (v1 : Var Γ c),
      eDepth (Expr.pair (O := O) (.fst (.var v0))
        (.pair (.snd (.var v0)) (.var v1))) = 4 := fun _ _ => rfl
  rw [hShPh.1, hShPh.2.1, hShPh.2.2]
  refine ⟨⟨hW_p.1.1.trans (by dsimp only [cIdyn]; erw [cost_inlR]; have := hPhI.1; clear * - this; omega),
      hW_p.1.2.1.trans (by dsimp only [cHdyn]; erw [cost_inlR]; have := hPhH.1; clear * - this; omega),
      hW_p.1.2.2.trans (by dsimp only [cFdyn]; erw [cost_inlR]; have := hPhF.1; clear * - this; omega)⟩,
    ⟨mkLay _ (by
        dsimp only [dynInitWrap, cDepth, Expr.v0, Expr.v1, Expr.v2]
        erw [hPairD, cDepth_renameM]; simp only [eDepth]; dsimp only [cIdyn]; erw [cDepth_inlR]
        have := hPhI.2.1; clear * - this; omega),
      mkLay _ (by
        dsimp only [dynHandleWrap, cDepth, Expr.v0, Expr.v2, Expr.v3]
        erw [hPairD, cDepth_renameM]; simp only [eDepth]; dsimp only [cHdyn]; erw [cDepth_inlR]
        have := hPhH.2.1; clear * - this; omega),
      mkLay _ (by
        dsimp only [dynFinishWrap, cDepth, Expr.v0, Expr.v2]
        simp only [eDepth]; erw [cDepth_renameM]; dsimp only [cFdyn]; erw [cDepth_inlR]
        have := hPhF.2.1; clear * - this; omega)⟩,
    ⟨hW_p.2.2.1.trans_le (by dsimp only [cIdyn]; erw [queries_inlR_eq, hwtP]; exact hPhI.2.2.1),
      hW_g.2.2.1.trans_le (by dsimp only [cIdyn]; erw [queries_inlR_eq, hwtG]; exact hPhI.2.2.2),
      hW_p.2.2.2.1.trans_le (by dsimp only [cHdyn]; erw [queries_inlR_eq, hwtP]; exact hPhH.2.2.1),
      hW_g.2.2.2.1.trans_le (by dsimp only [cHdyn]; erw [queries_inlR_eq, hwtG]; exact hPhH.2.2.2),
      hW_p.2.2.2.2.trans_le (by dsimp only [cFdyn]; erw [queries_inlR_eq, hwtP]; exact hPhF.2.2.1),
      hW_g.2.2.2.2.trans_le (by dsimp only [cFdyn]; erw [queries_inlR_eq, hwtG]; exact hPhF.2.2.2)⟩⟩

private theorem exprExtra_isSome_snd_v1_zero {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) {Γ : List (Ty (atomicSig ℓ Pt))}
    (ρ : Env (.prod slotAdT PlainT :: saltStAT ℓ Pt :: Γ)) :
    exprExtra (saltE ℓ Pt C encT w)
      (.caseOpt (.snd (.var (.succ .zero))) (.bool false) (.bool true) : Expr _ (.prod slotAdT PlainT :: saltStAT ℓ Pt :: Γ) .bool) ρ = 0 := by
  cases ρ with | cons am ρ1 => cases ρ1 with | cons st ρ2 =>
    dsimp only [exprExtra, Expr.eval]; simp only [Env.get_cons_zero, Env.get_cons_succ]; cases st.2 <;> rfl

private theorem dynFsLSaltRed_realBrD_exactX_le {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_R := saltPrfTargetIfaceR ℓ Pt w hw0
    let I_pad := saltPadI ℓ Pt C encT w hw0
    let A := fsSaltPadA ℓ Pt C encT w hw0 n_red
    let E := saltE ℓ Pt C encT w
    let EC := saltEC ℓ Pt C encT w hw0 n_red
    let L := pureOpLiftFs ℓ Pt C encT
    let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG
    let tbl := fsTblAdv ℓ Pt C encT SaltPrfG
    let Γ_core : List (Ty (atomicSig ℓ Pt)) := [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q, IdsT ℓ Pt]
    let Γ_encD : List (Ty (atomicSig ℓ Pt)) := .prod slotAdT PlainT :: Γ_core
    let Γ_mkD : List (Ty (atomicSig ℓ Pt)) := derivedMsgKeysT :: Γ_encD
    let realExtExpr := compilePureExpr (lSaltMacroBundleExt (Pt := Pt) ℓ C encT)
      (Γ := .base .msgKey :: .prod (slotAdTy Pt ℓ) (.base .plain) :: saltRedStTy (Pt := Pt) ℓ :: [CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ |>.Q])
      (t := .prod (.sum (.opt (lctTy Pt ℓ)) (.opt (.base .plain))) (saltRedStTy (Pt := Pt) ℓ))
      (.pair (.inl (.some (CryptoGames.Ratchet.LibsignalInst.Costed.encKE C clampedProtoSignalCodec ℓ encT defaultIdOf 1 (.var .zero) (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero))))))
        (.pair (.fst (.var (.succ (.succ .zero))))
          (.some (.pair (.fst (.var (.succ .zero)))
            (CryptoGames.Ratchet.LibsignalInst.Costed.encKE C clampedProtoSignalCodec ℓ encT defaultIdOf 1 (.var .zero) (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero))))))))
    let realBrD : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_mkD (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
      Comp.inlR _ _ (liftE I_R Emb tbl (noStbl _) (Computational.Proofs.WordRAM.Session.DynIdBase.elimDynExpr L realExtExpr))
    ∀ (ρ : Env Γ_encD) (mk : (derivedMsgKeysT (ℓ := ℓ) (Pt := Pt)).denote),
      SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ).1 →
      ValFitsW w (aEnc ℓ Pt) (.prod slotAdT PlainT) (envHd ρ) →
      ValFitsW w (aEnc ℓ Pt) (saltStAT ℓ Pt) (envHd (envTl ρ)) →
      ValFitsW w (aEnc ℓ Pt) (slotOtccaCodec ℓ Pt).Q (envHd (envTl (envTl ρ))) →
      ValFitsW w (aEnc ℓ Pt) derivedMsgKeysT mk →
      exactX A E EC realBrD (.cons mk ρ) ≤ 1210000 * ℓ + 2 ^ 30 := by
  intro hw0 I_R I_pad A E EC L Emb tbl Γ_core Γ_encD Γ_mkD realExtExpr realBrD ρ mk hadB hamFit hstFit hqvFit hmk
  let emb := pureOpEmbFs ℓ Pt C encT
  have hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false := fsTblAdv_pure_none ℓ Pt C encT SaltPrfG
  have hfin : GsuppFiniteAll (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n_red) :=
    saltPadA_gsuppFinite (ℓ := ℓ) (n := n_red) hw0 hLaw C encT
  let padR := Computational.Proofs.ReductionDsl.OpQueryPad.padRestL ℓ Pt SaltPrfG
    (Computational.Proofs.WordRAM.Session.FsAssembly.fsCovAdv ℓ Pt C encT SaltPrfG).cov
  let A_unpad : AnsPred (withOpQ I_R Emb tbl (noStbl I_R)) := fun g x y => A (.inl g) x y
  let EC_unpad := Computational.Proofs.WordRAM.Session.ElimDynTransferBase.unpadEC (withOpQ I_R Emb tbl (noStbl I_R)) padR EC
  have hfin_unpad : GsuppFiniteAll (withOpQ I_R Emb tbl (noStbl I_R)) A_unpad :=
    Computational.Proofs.WordRAM.Compile.GsuppFiniteA.gsupp_finite_of_ansFinite A_unpad fun g x => by
      have hq := gsupp_wireEval_query_eq A (.inl g) (.var .zero : Expr (atomicFsOps ℓ Pt C encT) [_] _) (.cons x .nil)
      exact hq ▸ hfin _
  dsimp only [Γ_encD, Γ_core] at ρ; cases ρ with | cons am ρ1 => cases ρ1 with | cons st ρ2 => cases ρ2 with | cons qv ρ3 => cases ρ3 with | cons ids ρ4 => cases ρ4 with | nil =>
    have htr := Computational.Proofs.WordRAM.Session.ElimDynTransfer.exactX_liftE_elimDynExpr_le
      emb I_R Emb tbl (noStbl _) hTbl A_unpad hfin_unpad E EC_unpad ids.1 ids.2 realExtExpr
      (.cons mk (.cons am (.cons st (.cons qv .nil))))
    have hinstE : Computational.Proofs.WordRAM.Session.DynIdBase.instDynExpr L ids.1 ids.2 realExtExpr =
        lSaltRealBrE (ℓ := ℓ) (Pt := Pt) C encT (idsOf ids.1 ids.2) := by
      let eRealCanon : Expr (dynExtOps (atomicFsOps ℓ Pt C encT))
          [derivedMsgKeysT, .prod slotAdT PlainT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q]
          (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
        .pair (.inl (.some (.letE (.pair (.var .zero) (.pair (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero)))))
          (Expr.wkTop1 (Computational.Proofs.WordRAM.Session.DynIdsFsSim.aeadKEncExprExt ℓ C encT)))))
          (.pair (.fst (.var (.succ (.succ .zero))))
            (.some (.pair (.fst (.var (.succ .zero)))
              (.letE (.pair (.var .zero) (.pair (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero)))))
                (Expr.wkTop1 (Computational.Proofs.WordRAM.Session.DynIdsFsSim.aeadKEncExprExt ℓ C encT))))))
      have hRealExtEq : (realExtExpr : Expr (dynExtOps (atomicFsOps ℓ Pt C encT))
          [derivedMsgKeysT, .prod slotAdT PlainT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q]
          (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt))) = eRealCanon := rfl
      have hInstCanon : Computational.Proofs.WordRAM.Session.DynIdBase.instDynExpr L ids.1 ids.2 eRealCanon =
          lSaltRealBrE (ℓ := ℓ) (Pt := Pt) C encT (idsOf ids.1 ids.2) := by
        dsimp only [eRealCanon, Computational.Proofs.WordRAM.Session.DynIdBase.instDynExpr, Expr.wkTop1]
        rw [Computational.Proofs.WordRAM.Session.DynIdBase.instDynExpr_renameM,
          Computational.Proofs.WordRAM.Session.DynIdsFsSim.instDynExpr_aeadKEncExprExt]
        dsimp only [lSaltRealBrE, lSaltRealCtE, Expr.wkTop1]
      exact (congrArg (Computational.Proofs.WordRAM.Session.DynIdBase.instDynExpr L ids.1 ids.2) hRealExtEq).trans hInstCanon
    have hstat := (exactX_saltLiftE_le_slotDynX (n := n_red) hw0 C encT (lSaltRealBrE C encT (idsOf ids.1 ids.2))
      (by dsimp only [lSaltRealBrE, lSaltRealCtE, Expr.wkTop1, noLoopQE]; rw [noLoopQE_renameM, noLoopQE_aeadKEncExpr]; rfl)
      (.cons mk (.cons am (.cons st (.cons qv .nil))))).trans
      ((realBrE_sessOK (n := n_red) (qep := qep) (q := q) hWin hw0 hPtFixed hℓ hWRAM C encT (idsOf ids.1 ids.2)).dyn
        _ hadB ⟨hmk, hamFit, hstFit, hqvFit, trivial⟩)
    dsimp only [saltLiftE] at hstat; rw [exactX_inlR_eq] at hstat
    have hmaxE : maxLIdsE realExtExpr = 0 := maxLIdsE_eq_zero_of_noLIds realExtExpr
      (noLIdsE_compilePureExpr_of _ (swNoIdsP (Pt := Pt) C encT) (noLIdsE_swOpMacroExt_noIds C encT) _
        (by dsimp only [swNoIdsP, CryptoGames.Ratchet.LibsignalInst.Costed.encKE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, ExprOps]; simp only [and_self]))
    rw [hinstE, hmaxE, Nat.mul_zero, Nat.add_zero] at htr
    change exactX A E EC realBrD (appendEnv (.cons mk (.cons am (.cons st (.cons qv .nil)))) (.cons (ids.1, ids.2) .nil)) ≤ _
    dsimp only [realBrD]; rw [exactX_inlR_eq]; exact (htr.trans hstat).trans (by omega)

private theorem dynFsLSaltRed_Cenc_compXBSum {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_R := saltPrfTargetIfaceR ℓ Pt w hw0
    let I_pad := saltPadI ℓ Pt C encT w hw0
    let A := fsSaltPadA ℓ Pt C encT w hw0 n_red
    let E := saltE ℓ Pt C encT w
    let EC := saltEC ℓ Pt C encT w hw0 n_red
    let L := pureOpLiftFs ℓ Pt C encT
    let f := fsSampFn ℓ Pt w hw0
    let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG
    let tbl := fsTblAdv ℓ Pt C encT SaltPrfG
    let padR := Computational.Proofs.ReductionDsl.OpQueryPad.padRestL ℓ Pt SaltPrfG
      (Computational.Proofs.WordRAM.Session.FsAssembly.fsCovAdv ℓ Pt C encT SaltPrfG).cov
    let Γ_core : List (Ty (atomicSig ℓ Pt)) := [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q, IdsT ℓ Pt]
    let Γ_encD : List (Ty (atomicSig ℓ Pt)) := .prod slotAdT PlainT :: Γ_core
    let encExt : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (saltPrfTargetIface ℓ Pt)
        (.prod slotAdT PlainT :: [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q]) (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
      compilePureComp (lSaltMacroBundleExt (Pt := Pt) ℓ C encT)
        (lSaltEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (Γ := [CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ |>.Q]))
    let C_enc : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_encD (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
      Comp.inlR (withOpQ I_R Emb tbl (noStbl I_R)) padR (liftC I_R Emb tbl (noStbl I_R) (reSampC f (elimDynComp L encExt)))
    ∃ X_encD : Env Γ_encD → ℕ,
      CompXBSum A E EC C_enc X_encD ∧
      ∀ (idA idB : IdentityKey) (a : ℕ × CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
        (m : Plain ℓ) (st : (saltStAT ℓ Pt).denote),
        slotQueryFit ℓ n_red (.inl (a, m)) →
        ValFitsW w (aEnc ℓ Pt) (.prod slotAdT PlainT) (slotAdV a, m) →
        ValFitsW w (aEnc ℓ Pt) (saltStAT ℓ Pt) st →
        X_encD (.cons (slotAdV a, m) (.cons st (.cons (.inl (slotAdV a, m)) (.cons (idA, idB) .nil)))) ≤ fsSlotActualXS ℓ n_red q := by
  intro hw0 I_R I_pad A E EC L f Emb tbl padR Γ_core Γ_encD encExt C_enc
  have hfin : GsuppFiniteAll (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n_red) :=
    saltPadA_gsuppFinite (ℓ := ℓ) (n := n_red) hw0 hLaw C encT
  let Γ_mkD : List (Ty (atomicSig ℓ Pt)) := derivedMsgKeysT :: Γ_encD
  let prfQryEncD : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_encD derivedMsgKeysT :=
    saltLiftC hw0 C encT (.bind (.ret (.letE (.fst (.var .zero)) (Expr.wkTop1 (saltOfSlotAdExpr ℓ Pt C encT (.var .zero)))))
      (compWkTop1 (Comp.query (I := saltPrfTargetIface ℓ Pt) () (.var .zero))))
  let idealArgD : Expr (atomicFsOps ℓ Pt C encT) Γ_mkD slotAdT := .fst (.var (.succ .zero))
  let idealRetD : Expr (atomicFsOps ℓ Pt C encT) (wireSaltCtT :: Γ_mkD) (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    .pair (.inl (.some (.var .zero))) (.pair (.fst (.var (.succ (.succ (.succ .zero))))) (.some (.pair (.fst (.var (.succ (.succ .zero)))) (.var .zero))))
  let idealWkC : Comp (atomicFsOps ℓ Pt C encT) I_pad (slotAdT :: Γ_mkD) wireSaltCtT :=
    saltLiftC hw0 C encT (compWkTop1 (Γ := Γ_mkD) (sampleIdealComp ℓ Pt C encT
      (fun b => Comp.sample (I := saltPrfTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit)))
  let idealBrD : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_mkD (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    .bind (.bind (.ret idealArgD) idealWkC) (.ret idealRetD)
  let realExtExpr := compilePureExpr (lSaltMacroBundleExt (Pt := Pt) ℓ C encT)
    (Γ := .base .msgKey :: .prod (slotAdTy Pt ℓ) (.base .plain) :: saltRedStTy (Pt := Pt) ℓ :: [CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ |>.Q])
    (t := .prod (.sum (.opt (lctTy Pt ℓ)) (.opt (.base .plain))) (saltRedStTy (Pt := Pt) ℓ))
    (.pair (.inl (.some (CryptoGames.Ratchet.LibsignalInst.Costed.encKE C clampedProtoSignalCodec ℓ encT defaultIdOf 1 (.var .zero) (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero))))))
      (.pair (.fst (.var (.succ (.succ .zero))))
        (.some (.pair (.fst (.var (.succ .zero)))
          (CryptoGames.Ratchet.LibsignalInst.Costed.encKE C clampedProtoSignalCodec ℓ encT defaultIdOf 1 (.var .zero) (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero))))))))
  let realBrD : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_mkD (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    Comp.inlR _ _ (liftE I_R Emb tbl (noStbl _) (Computational.Proofs.WordRAM.Session.DynIdBase.elimDynExpr L realExtExpr))
  have hCencEq : C_enc = .ite (.caseOpt (.snd (.var (.succ .zero))) (.bool false) (.bool true))
      (.ret (.pair (.inl .none) (.var (.succ .zero)))) (.bind prfQryEncD (.ite (.fst (.var (.succ (.succ .zero)))) idealBrD realBrD)) := by
    dsimp only [C_enc, encExt, lSaltEncC, CryptoGames.Ratchet.LibsignalInst.Costed.isSomeE,
      CryptoGames.Ratchet.LibsignalInst.Costed.querySaltPrfC, CryptoGames.Ratchet.LibsignalInst.Costed.sampleSaltIdealC,
      lSaltMacroBundleExt, lSaltMacroBundle, compilePureComp, compilePureExpr, elimDynComp,
      Computational.Proofs.WordRAM.Session.DynIdBase.elimDynExpr]; simp only [reSampC, liftC, qFree]; rfl
  obtain ⟨X_wkD, hWkSumD, hWkLeD⟩ := compXBSum_dyn_sampleIdealComp hWin hw0 hLaw hPtFixed hℓ hWRAM C encT (qep := qep) (q := q) (Γ := Γ_mkD)
  let P_idD : Env Γ_mkD → Prop := fun ρ' => SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl ρ')).1 ∧
    ValFitsW w (aEnc ℓ Pt) slotAdT (envHd (envTl ρ')).1
  have hId1D := compXBSum_bind_of_finite hfin (.ret idealArgD _ fun _ => le_refl 0) hWkSumD P_idD
    (fun _ a => SlotAdBound (sessSendMaxSlot ℓ) a ∧ ValFitsW w (aEnc ℓ Pt) slotAdT a) (fun _ => 1210000 * ℓ + 2 ^ 30)
    (fun ρ' hp a ha => by cases mem_gsupp_pure ha; dsimp only [Γ_mkD, Γ_encD, Γ_core] at ρ'; cases ρ' with | cons _ ρ0 => cases ρ0 with | cons _ _ => exact hp)
    (fun ρ' _ a ha => hWkLeD (.cons a ρ') ha.1 ha.2)
  have hId2D := compXBSum_bind_of_finite hfin hId1D.1 (.ret idealRetD _ fun _ => le_refl 0) P_idD
    (fun _ _ => True) (fun _ => 0) (fun _ _ _ _ => trivial) (fun _ _ _ _ => le_refl 0)
  let X_innerD : Env Γ_mkD → ℕ := fun ρ' =>
    if (Expr.fst (.var (.succ (.succ .zero))) : Expr (atomicFsOps ℓ Pt C encT) Γ_mkD .bool).eval ρ' then
      bindSumBound I_pad A (.bind (.ret idealArgD) idealWkC)
        (bindSumBound I_pad A (.ret idealArgD) (fun _ => 0) X_wkD P_idD (fun _ => 1210000 * ℓ + 2 ^ 30))
        (fun _ => 0) P_idD (fun _ => 0) ρ'
    else exactX A E EC realBrD ρ'
  have hInnerSumD : CompXBSum A E EC (.ite (.fst (.var (.succ (.succ .zero)))) idealBrD realBrD) X_innerD :=
    .ite _ _ _ _ _ X_innerD hId2D.1 (compXBSum_of_compXB (compXB_exactX A E EC hfin realBrD))
      fun ρ' => by change 0 + X_innerD ρ' ≤ X_innerD ρ'; rw [Nat.zero_add]
  have hcapPRed := fits_fsPrimAnsCap hWin hℓ hWRAM
  let P_noneD : Env Γ_encD → Prop := fun ρ =>
    SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ).1 ∧
      ValFitsW w (aEnc ℓ Pt) (.prod slotAdT PlainT) (envHd ρ) ∧
    ValFitsW w (aEnc ℓ Pt) (saltStAT ℓ Pt) (envHd (envTl ρ)) ∧
      ValFitsW w (aEnc ℓ Pt) (slotOtccaCodec ℓ Pt).Q (envHd (envTl (envTl ρ)))
  have hNoneSumD := compXBSum_bind_of_finite hfin (compXBSum_of_compXB (compXB_exactX A E EC hfin prfQryEncD)) hInnerSumD P_noneD
    (fun _ mk => ValFitsW w (aEnc ℓ Pt) derivedMsgKeysT mk) (fun _ => 1210000 * ℓ + 2 ^ 30)
    (fun ρ _ mk hmk => (saltLiftC_prfQry_le_and_fit hWin hw0 hLaw C encT hcapPRed (.fst (.var .zero)) rfl (fun _ => rfl) ρ).2 mk hmk)
    (fun ρ hp mk hmk => by
      dsimp only [X_innerD]
      cases hb : (Expr.fst (.var (.succ (.succ .zero))) : Expr (atomicFsOps ℓ Pt C encT) Γ_mkD .bool).eval (.cons mk ρ)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact dynFsLSaltRed_realBrD_exactX_le (n_red := n_red) (qep := qep) (q := q) hWin hLaw hPtFixed hℓ hWRAM C encT ρ mk hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hmk
      · simp only [↓reduceIte]; have hp_id : P_idD (.cons mk ρ) := ⟨hp.1, hp.2.1.1⟩
        rw [hId2D.2 (.cons mk ρ) hp_id, hId1D.2 (.cons mk ρ) hp_id]; omega)
  let X_encD : Env Γ_encD → ℕ := fun ρ =>
    if (Expr.caseOpt (.snd (.var (.succ .zero))) (.bool false) (.bool true) : Expr (atomicFsOps ℓ Pt C encT) Γ_encD .bool).eval ρ
    then 0 else bindSumBound I_pad A prfQryEncD (exactX A E EC prfQryEncD) X_innerD P_noneD (fun _ => 1210000 * ℓ + 2 ^ 30) ρ
  have hCencSum : CompXBSum A E EC C_enc X_encD := by
    rw [hCencEq]; refine .ite _ _ _ _ _ X_encD (.ret _ _ fun _ => le_refl 0) hNoneSumD.1 fun ρ => ?_
    rw [exprExtra_isSome_snd_v1_zero C encT ρ, Nat.zero_add]
  refine ⟨X_encD, hCencSum, fun idA idB a m st hFit hqvFit hstFit => ?_⟩
  have hadB := slotQueryFit_enc_bound a m hFit
  let ρ_e : Env Γ_encD := .cons (slotAdV a, m) (.cons st (.cons (.inl (slotAdV a, m)) (.cons (idA, idB) .nil)))
  have hBnd : bindSumBound I_pad A prfQryEncD (exactX A E EC prfQryEncD) X_innerD P_noneD (fun _ => 1210000 * ℓ + 2 ^ 30) ρ_e ≤ fsSlotActualXS ℓ n_red q := by
    rw [hNoneSumD.2 ρ_e ⟨hadB, hqvFit, hstFit, hqvFit⟩]
    have hPrfX : exactX A E EC prfQryEncD ρ_e ≤ 2 ^ 20 :=
      (saltLiftC_prfQry_le_and_fit hWin hw0 hLaw C encT hcapPRed (.fst (.var .zero)) rfl (fun _ => rfl) ρ_e).1
    dsimp only [fsSlotActualXS]; omega
  dsimp only [X_encD]
  split_ifs
  · exact Nat.zero_le _
  · exact hBnd

/-- Tight dynamic `CompXBSum` bound (`≤ fsSlotActualXS ℓ n_red q`) for `R_dyn1.handle`. -/
private theorem dynFsLSaltRed_handle_compXBSum {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_R := saltPrfTargetIfaceR ℓ Pt w hw0
    let A := fsSaltPadA ℓ Pt C encT w hw0 n_red
    let E := saltE ℓ Pt C encT w
    let EC := saltEC ℓ Pt C encT w hw0 n_red
    let R_ext := fsLSaltRedAtomicExt (Pt := Pt) ℓ C encT
    let f := fsSampFn ℓ Pt w hw0
    let R_dyn1 := fsLiftRest1 ℓ Pt C encT SaltPrfG I_R
      (elimDynRed (pureOpLiftFs ℓ Pt C encT) (mkSaltReSampRed hw0 (reSampC f R_ext.init) (reSampC f R_ext.handle) (reSampC f R_ext.finish)))
    let Q_ok : (SlotG Pt ℓ).Domain → Prop := fun t =>
      sessSlotQPred ℓ n_red t ∧ (BitCodec.encode t).length ≤ sessQueryMaxSlot ℓ n_red
    ∃ XS : Env [R_dyn1.σ, (slotOtccaCodec ℓ Pt).Q] → ℕ,
      CompXBSum A E EC R_dyn1.handle XS ∧
      (∀ (xIn : (IdentityKey × IdentityKey) × Unit) (t : (SlotG Pt ℓ).Domain) (s : R_dyn1.σ.denote),
        Q_ok t → s.2 = xIn.1 → ValFitsW w (aEnc ℓ Pt) (saltStAT ℓ Pt) s.1 → ChalBound s.1.2 →
        XS (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ≤ fsSlotActualXS ℓ n_red q) := by
  intro hw0 I_R A E EC R_ext f R_dyn1 Q_ok
  let I_pad := saltPadI ℓ Pt C encT w hw0
  let L := pureOpLiftFs ℓ Pt C encT
  let emb := pureOpEmbFs ℓ Pt C encT
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG
  let tbl := fsTblAdv ℓ Pt C encT SaltPrfG
  have hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false := fsTblAdv_pure_none ℓ Pt C encT SaltPrfG
  have hfin : GsuppFiniteAll (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n_red) :=
    saltPadA_gsuppFinite (ℓ := ℓ) (n := n_red) hw0 hLaw C encT
  let padR := Computational.Proofs.ReductionDsl.OpQueryPad.padRestL ℓ Pt SaltPrfG
    (Computational.Proofs.WordRAM.Session.FsAssembly.fsCovAdv ℓ Pt C encT SaltPrfG).cov
  let A_unpad : AnsPred (withOpQ I_R Emb tbl (noStbl I_R)) := fun g x y => A (.inl g) x y
  let EC_unpad := Computational.Proofs.WordRAM.Session.ElimDynTransferBase.unpadEC (withOpQ I_R Emb tbl (noStbl I_R)) padR EC
  have hfin_unpad : GsuppFiniteAll (withOpQ I_R Emb tbl (noStbl I_R)) A_unpad :=
    Computational.Proofs.WordRAM.Compile.GsuppFiniteA.gsupp_finite_of_ansFinite A_unpad fun g x => by
      have hq := gsupp_wireEval_query_eq A (.inl g) (.var .zero : Expr (atomicFsOps ℓ Pt C encT) [_] _) (.cons x .nil)
      exact hq ▸ hfin _
  let Γ_core : List (Ty (atomicSig ℓ Pt)) := [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q, IdsT ℓ Pt]
  let Γ_encD : List (Ty (atomicSig ℓ Pt)) := .prod slotAdT PlainT :: Γ_core
  let Γ_decD : List (Ty (atomicSig ℓ Pt)) := .prod slotAdT wireSaltCtT :: Γ_core
  let encExt : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (saltPrfTargetIface ℓ Pt)
      (.prod slotAdT PlainT :: [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q]) (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    compilePureComp (lSaltMacroBundleExt (Pt := Pt) ℓ C encT)
      (lSaltEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (Γ := [CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ |>.Q]))
  let decExt : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (saltPrfTargetIface ℓ Pt)
      (.prod slotAdT wireSaltCtT :: [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q]) (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    compilePureComp (lSaltMacroBundleExt (Pt := Pt) ℓ C encT)
      (lSaltDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (Γ := [CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ |>.Q]))
  let C_enc : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_encD (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    Comp.inlR (withOpQ I_R Emb tbl (noStbl I_R)) padR (liftC I_R Emb tbl (noStbl I_R) (reSampC f (elimDynComp L encExt)))
  let C_dec : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_decD (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    Comp.inlR (withOpQ I_R Emb tbl (noStbl I_R)) padR (liftC I_R Emb tbl (noStbl I_R) (reSampC f (elimDynComp L decExt)))
  obtain ⟨X_encD, hCencSum, hXencLe⟩ :=
    dynFsLSaltRed_Cenc_compXBSum (n_red := n_red) (qep := qep) (q := q) hWin hLaw hPtFixed hℓ hWRAM C encT
  let C_core : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_core (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    .caseSum (.var (.succ .zero)) C_enc C_dec
  let X_core : Env Γ_core → ℕ := fun ρ => match envHd (envTl ρ) with | .inl am => X_encD (.cons am ρ) | .inr ac => exactX A E EC C_dec (.cons ac ρ)
  have hCoreSum : CompXBSum A E EC C_core X_core :=
    .caseSum (.var (.succ .zero)) C_enc C_dec X_encD (exactX A E EC C_dec) X_core hCencSum
      (compXBSum_of_compXB (compXB_exactX A E EC hfin C_dec)) fun ρ => by
        cases ρ with | cons st ρ1 => cases ρ1 with | cons qv _ =>
          dsimp only [X_core, exprExtra, Expr.eval, envHd, envTl]
          simp only [Env.get_cons_zero, Env.get_cons_succ]
          cases qv <;> simp only [Sum.elim_inl, Sum.elim_inr, Nat.zero_add, le_rfl]
  have hHdlEq : R_dyn1.handle = dynHandleWrap C_core := by
    have hCore : elimDynComp L (reSampC (I := saltPrfTargetIface ℓ Pt) f R_ext.handle :
        Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I_R
          [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt))) =
        Comp.caseSum (.var (.succ .zero)) (reSampC f (elimDynComp L encExt)) (reSampC f (elimDynComp L decExt)) := by
      have hRaw : (R_ext.handle : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (saltPrfTargetIface ℓ Pt)
          [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt))) =
          .caseSum (.var (.succ .zero)) encExt decExt := rfl
      have h1 : (reSampC (I := saltPrfTargetIface ℓ Pt) f R_ext.handle :
          Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I_R
            [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt))) =
          .caseSum (.var (.succ .zero)) (reSampC f encExt) (reSampC f decExt) :=
        congrArg (reSampC (I := saltPrfTargetIface ℓ Pt) f) hRaw
      rw [h1]
      dsimp only [elimDynComp, Computational.Proofs.WordRAM.Session.DynIdBase.elimDynExpr,
        Computational.Proofs.WordRAM.Session.DynIdBase.wkBotVar]
      rw [← reSampC_elimDynComp L f encExt, ← reSampC_elimDynComp L f decExt]; rfl
    have hGen : ∀ (h : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I_R
        [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)))
        (c1 : Comp (atomicFsOps ℓ Pt C encT) I_R
          [.prod slotAdT PlainT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q, IdsT ℓ Pt]
          (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)))
        (c2 : Comp (atomicFsOps ℓ Pt C encT) I_R
          [.prod slotAdT wireSaltCtT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q, IdsT ℓ Pt]
          (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt))),
        elimDynComp L h = .caseSum (.var (.succ .zero)) c1 c2 →
        (fsLiftRest1 ℓ Pt C encT SaltPrfG I_R
          (elimDynRed L (mkSaltReSampRed hw0 (reSampC f R_ext.init) h (reSampC f R_ext.finish)))).handle =
        dynHandleWrap (.caseSum (.var (.succ .zero))
          (Comp.inlR (withOpQ I_R Emb tbl (noStbl I_R)) padR (liftC I_R Emb tbl (noStbl I_R) c1))
          (Comp.inlR (withOpQ I_R Emb tbl (noStbl I_R)) padR (liftC I_R Emb tbl (noStbl I_R) c2))) := by
      intro h c1 c2 hh
      dsimp only [mkSaltReSampRed, fsLiftRest1, liftRestRed, liftRed, inlRed, elimDynRed,
        dynHandleWrap, liftC, liftE, guardQ, qFree, Comp.inlR, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
      simp only [Bool.and_self, ↓reduceIte, Comp.inlR]
      rw [hh, fsLiftC_renameM hw0 C encT, inlR_renameM_symm]
      rfl
    exact hGen (reSampC (I := saltPrfTargetIface ℓ Pt) f R_ext.handle)
      (reSampC f (elimDynComp L encExt)) (reSampC f (elimDynComp L decExt)) hCore
  let XS : Env [R_dyn1.σ, (slotOtccaCodec ℓ Pt).Q] → ℕ := fun ρ =>
    X_core (.cons (envHd ρ).1 (.cons (envHd (envTl ρ)) (.cons (envHd ρ).2 .nil)))
  have hXSSum : CompXBSum A E EC R_dyn1.handle XS :=
    hHdlEq ▸ compXBSum_dynHandleWrap C_core X_core hCoreSum
  refine ⟨XS, hXSSum, fun ⟨⟨idA, idB⟩, ⟨⟩⟩ t ⟨st, ids⟩ ht hids hstFit hChal => ?_⟩
  dsimp only at hids; subst hids
  have hQin : slotQueryFit ℓ n_red t ∧
    natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t :=
    ⟨ht.1.1, natFieldsFit_slot_of_natFit60 hWin.1 t ht.1.2.1⟩
  have hqvFit := valFitsW_slotQenc hWin hℓ hWRAM t hQin.1 hQin.2
  rcases t with ⟨a, m⟩ | ⟨a, c⟩
  · exact hXencLe idA idB a m st hQin.1 hqvFit hstFit
  · let capDec := Computational.Proofs.WordRAM.Session.BankedSessionSpecs.sessQueryMaxFs ℓ n_red + 2 ^ 16
    have hpfB : SlotAdBound (ℓ := ℓ) (Pt := Pt) capDec (slotAdV a) ∧
      WireSaltCtBound (ℓ := ℓ) (Pt := Pt) capDec (wireSaltCtV c) := by
      have hpf := ht.1.2.2
      dsimp only [Computational.Proofs.WordRAM.Session.BankedSessionSpecs.slotPairFit] at hpf
      refine ⟨Computational.Proofs.WordRAM.Session.FsSimSlotBase.slotAdBound_of_enc_len (ℓ := ℓ) (Pt := Pt) _
        (by rw [Computational.Proofs.WordRAM.Session.FsWireSurj.slotAdOfV_slotAdV]; exact hpf.1), ?_⟩
      have hc := encode_wireSaltCtOfV_len (ℓ := ℓ) (Pt := Pt) (wireSaltCtV c)
      rw [Computational.Proofs.WordRAM.Session.FsWireSurj.wireSaltCtOfV_wireSaltCtV] at hc
      change 9 * (wireSaltCtV c).1.1.length + 1 ≤ capDec; omega
    let ac := (slotAdV (ℓ := ℓ) (Pt := Pt) a, wireSaltCtV (ℓ := ℓ) (Pt := Pt) c)
    let qv : (slotOtccaCodec ℓ Pt).Q.denote := .inr ac
    change exactX A E EC C_dec (appendEnv (.cons ac (.cons st (.cons qv .nil))) (.cons (idA, idB) .nil)) ≤ fsSlotActualXS ℓ n_red q
    dsimp only [C_dec]
    rw [exactX_inlR_eq, reSampC_elimDynComp L (I := saltPrfTargetIface ℓ Pt) f decExt]
    have htr := exactX_liftC_elimDynComp_le emb I_R Emb tbl (noStbl _) hTbl A_unpad hfin_unpad E EC_unpad
      idA idB (reSampC (I := saltPrfTargetIface ℓ Pt) f decExt) (.cons ac (.cons st (.cons qv .nil)))
    have hinstD : instDynComp L idA idB (reSampC (I := saltPrfTargetIface ℓ Pt) f decExt) =
        reSampC (I := saltPrfTargetIface ℓ Pt) f (compilePureComp (lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB))
          (lSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (Γ := [CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ |>.Q]))) := by
      rw [← reSampC_instDynComp]; refine congrArg (reSampC (I := saltPrfTargetIface ℓ Pt) f) ?_
      let decCanonExt : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (saltPrfTargetIface ℓ Pt)
          [.prod slotAdT wireSaltCtT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
        .ite (lSaltDecGuardExtCanon C encT)
          (.ret (.pair (.inr .none) (.var (.succ .zero))))
          (.bind (.bind (.ret (.letE (.fst (.var .zero))
              (Expr.wkTop1 (Computational.Proofs.WordRAM.Session.DynIdBase.liftStaticE
                (saltOfSlotAdExpr ℓ Pt C encT (.var .zero))))))
            (compWkTop1 (Comp.query (I := saltPrfTargetIface ℓ Pt) () (.var .zero))))
            (.ret (.pair (.inr (.letE (.pair (.var .zero) (.pair (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero)))))
              (Expr.wkTop1 (Computational.Proofs.WordRAM.Session.DynIdsFsSim.aeadKDecExprExt ℓ C encT)))) (.var (.succ (.succ .zero))))))
      let decCanonStat : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt)
          [.prod slotAdT wireSaltCtT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
        .ite (lSaltDecGuardCanon C encT)
          (.ret (.pair (.inr .none) (.var (.succ .zero))))
          (.bind (.bind (.ret (.letE (.fst (.var .zero))
              (Expr.wkTop1 (saltOfSlotAdExpr ℓ Pt C encT (.var .zero)))))
            (compWkTop1 (Comp.query (I := saltPrfTargetIface ℓ Pt) () (.var .zero))))
            (.ret (.pair (.inr (lSaltDecKE_E C encT (idsOf idA idB))) (.var (.succ (.succ .zero))))))
      have hExtC : decExt = decCanonExt := rfl
      have hStatC : (compilePureComp (lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB))
          (lSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (Γ := [CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ |>.Q])) :
          Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt)
            [.prod slotAdT wireSaltCtT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt))) =
          decCanonStat := rfl
      have hInstCanonD : instDynComp L idA idB decCanonExt = decCanonStat := by
        dsimp only [L, decCanonExt, decCanonStat, lSaltDecGuardExtCanon, lSaltDecGuardCanon,
          lSaltDecKE_E, instDynComp, Computational.Proofs.WordRAM.Session.DynIdBase.instDynExpr,
          Expr.wkTop1, compWkTop1]
        simp only [Computational.Proofs.WordRAM.Session.DynIdBase.instDynExpr_renameM,
          Computational.Proofs.WordRAM.Session.DynIdBase.instDynComp_renameM,
          Computational.Proofs.WordRAM.Session.DynIdBase.instDynExpr_liftStaticE,
          Computational.Proofs.WordRAM.Session.DynIdsFsSim.instDynExpr_aeadKDecExprExt]
        rfl
      exact (congrArg (instDynComp L idA idB) hExtC).trans (hInstCanonD.trans hStatC.symm)
    have hstat := exactX_static_decLifted_cap_le hWin hw0 hLaw hPtFixed hℓ hWRAM C encT (idsOf idA idB) capDec
      (by dsimp only [capDec, Computational.Proofs.WordRAM.Session.BankedSessionSpecs.sessQueryMaxFs, sessQueryMaxSlot]; omega)
      ac st qv hqvFit hstFit hqvFit hChal hpfB.1 hpfB.2
    dsimp only [saltLiftC] at hstat; rw [exactX_inlR_eq] at hstat
    have hmaxD : maxLIdsC (reSampC (I := saltPrfTargetIface ℓ Pt) f decExt) = 0 :=
      maxLIdsC_eq_zero_of_noLIds _ (by
        rw [noLIdsC_reSampC]
        exact noLIdsC_compilePureComp_of _ (swNoIdsP (Pt := Pt) C encT) (noLIdsE_swOpMacroExt_noIds C encT)
          (fun _ => noLIdsC_liftStaticC _) (fun _ => noLIdsC_liftStaticC _) _
          (by dsimp only [swNoIdsP, lSaltDecC, orE, eqChalSomeE, CryptoGames.Ratchet.LibsignalInst.Costed.eqADE,
                CryptoGames.Ratchet.LibsignalInst.Costed.eqCE, eqSaltE, saltOfE, CryptoGames.Ratchet.LibsignalInst.Costed.querySaltPrfC,
                CryptoGames.Ratchet.LibsignalInst.Costed.decKE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, CompOps, ExprOps]; simp only [and_self]))
    rw [hinstD, hmaxD, Nat.mul_zero, Nat.add_zero] at htr
    exact (htr.trans hstat).trans (by dsimp only [fsSlotActualXS, capDec, Computational.Proofs.WordRAM.Session.BankedSessionSpecs.sessQueryMaxFs]; omega)

private theorem mkSaltReSampRed_eq_reSampR_atomic {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    mkSaltReSampRed hw0
      (reSampC (I := saltPrfTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0) (fsLSaltRedAtomic (Pt := Pt) C ℓ encT idOf).init)
      (reSampC (I := saltPrfTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0) (fsLSaltRedAtomic (Pt := Pt) C ℓ encT idOf).handle)
      (reSampC (I := saltPrfTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0) (fsLSaltRedAtomic (Pt := Pt) C ℓ encT idOf).finish) =
    reSampR (I := saltPrfTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0) (fsLSaltRedAtomic (Pt := Pt) C ℓ encT idOf) := rfl

private theorem mkSaltReSampRed_handle_eq {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    (fsLiftRest1 ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
      (mkSaltReSampRed hw0
        (reSampC (I := saltPrfTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0) (fsLSaltRedAtomic (Pt := Pt) C ℓ encT idOf).init)
        (reSampC (I := saltPrfTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0) (fsLSaltRedAtomic (Pt := Pt) C ℓ encT idOf).handle)
        (reSampC (I := saltPrfTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0) (fsLSaltRedAtomic (Pt := Pt) C ℓ encT idOf).finish))).handle =
    saltLiftC hw0 C encT (lSaltAtomicHandleC (ℓ := ℓ) (Pt := Pt) C encT idOf) := rfl

attribute [local irreducible] lSaltAtomicHandleC

/-- Transfer `DynReach`, step postcondition, and `compFitsW` over opaque `(rI, rH, rF)` / `(sI, sH, sF)` shells. -/
private theorem dynFsLSaltRed_shell_transfer {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt) (hℓ : ℓ < 10 ^ 6)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) (C : Crypto) (encT : Pt → PublicKey)
    (rI : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (saltPrfTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)) [.unit] (.prod .unit (saltStAT ℓ Pt)))
    (rH : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (saltPrfTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)) [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] (.prod (slotOtccaCodec ℓ Pt).R (saltStAT ℓ Pt)))
    (rF : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (saltPrfTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)) [saltStAT ℓ Pt, .bool] .bool)
    (sI : IdentityKey → IdentityKey → Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)) [.unit] (.prod .unit (saltStAT ℓ Pt)))
    (sH : IdentityKey → IdentityKey → Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)) [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] (.prod (slotOtccaCodec ℓ Pt).R (saltStAT ℓ Pt)))
    (sF : IdentityKey → IdentityKey → Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)) [saltStAT ℓ Pt, .bool] .bool)
    (hrI_eval : rI = .bind (.bind (.ret .unit) (.sample UniformSamplerTag.bool .unit)) (.ret (.pair .unit (.pair (.var .zero) .none))))
    (hrI_inst : ∀ idA idB, instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB rI = sI idA idB)
    (hrH_inst : ∀ idA idB, instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB rH = sH idA idB)
    (hrF_inst : ∀ idA idB, instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB rF = sF idA idB) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_R := saltPrfTargetIfaceR ℓ Pt w hw0
    let I_pad := saltPadI ℓ Pt C encT w hw0
    let A := fsSaltPadA ℓ Pt C encT w hw0 n_red
    let R_sh := fsLiftRest1 ℓ Pt C encT SaltPrfG I_R (elimDynRed (pureOpLiftFs ℓ Pt C encT) (mkSaltReSampRed hw0 rI rH rF))
    let RL0 := fun idA idB => fsLiftRest1 ℓ Pt C encT SaltPrfG I_R (mkSaltReSampRed hw0 (sI idA idB) (sH idA idB) (sF idA idB))
    let Q_ok : (SlotG Pt ℓ).Domain → Prop := fun t => sessSlotQPred ℓ n_red t ∧
      (BitCodec.encode t).length ≤ sessQueryMaxSlot ℓ n_red
    let Q_in : (SlotG Pt ℓ).Domain → Prop := fun t => slotQueryFit ℓ n_red t ∧
      natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t
    ∀ (Reach0 : IdentityKey → IdentityKey → ℕ → (saltStAT ℓ Pt).denote → Prop)
      (_hFI0 : ∀ idA idB, compFitsW w (aEnc ℓ Pt) A (RL0 idA idB).init (.cons () .nil))
      (_hFS0 : ∀ idA idB rem t st, Q_in t → Reach0 idA idB (rem + 1) st → compFitsW w (aEnc ℓ Pt) A (RL0 idA idB).handle (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)))
      (_hFF0 : ∀ idA idB rem st b, Reach0 idA idB rem st → compFitsW w (aEnc ℓ Pt) A (RL0 idA idB).finish (.cons st (.cons b .nil)))
      (_hRI0 : ∀ idA idB v, v ∈ gsupp I_pad A (wireEval (RL0 idA idB).init (.cons () .nil)) → Reach0 idA idB (fsQ q) v.2)
      (_hRS0 : ∀ idA idB rem t st, rem < fsQ q → Q_in t → Reach0 idA idB (rem + 1) st →
        ∀ v ∈ gsupp I_pad A (wireEval (RL0 idA idB).handle (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))),
          SlotRespOK ℓ t v.1 ∧
            2 * (5 + (slotRTSer (ℓ := ℓ) (Pt := Pt) w).time v.1 + 5) ≤ fsOtherTS ℓ q ∧
            Reach0 idA idB rem v.2)
      (_hsH_chal : ∀ idA idB t st v, Q_in t → ValFitsW w (aEnc ℓ Pt) (slotOtccaCodec ℓ Pt).Q ((slotOtccaCodec ℓ Pt).qenc t) →
        ChalBound st.2 → SlotRespOK ℓ t v.1 →
        v ∈ gsupp I_pad A (wireEval (RL0 idA idB).handle (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) → ChalBound v.2.2),
      let DynReach : ((IdentityKey × IdentityKey) × Unit) → ℕ → R_sh.σ.denote → Prop :=
        fun xIn k s => s.2 = xIn.1 ∧
          ValFitsW w (aEnc ℓ Pt) (saltStAT ℓ Pt) s.1 ∧
          ChalBound s.1.2 ∧
          Reach0 xIn.1.1 xIn.1.2 k s.1
      (∀ xIn v, v ∈ gsupp I_pad A (wireEval R_sh.init (.cons xIn .nil)) → DynReach xIn (fsQ q) v.2) ∧
      (∀ xIn k t s, k < fsQ q → Q_ok t → DynReach xIn (k + 1) s →
        ∀ v ∈ gsupp I_pad A (wireEval R_sh.handle (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))),
          2 * (5 + (slotRTSer (ℓ := ℓ) (Pt := Pt) w).time v.1 + 5) ≤ fsOtherTS ℓ q ∧
          (let outBits := (slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1
           outBits.length ≤ sessSlotAnsCap ℓ t ∧
           BitCodec.encode (⟨t, (gameOf (SlotG Pt ℓ)).decR t outBits⟩ : Σ q', (SlotG Pt ℓ).Range q') = BitCodec.encode t ++ outBits) ∧
          DynReach xIn k v.2) ∧
      (∀ xIn, ValFitsW w (aEnc ℓ Pt) (dynInTy .unit) xIn → compFitsW w (aEnc ℓ Pt) A R_sh.init (.cons xIn .nil)) ∧
      (∀ xIn k t s, k < fsQ q → Q_ok t → DynReach xIn (k + 1) s → compFitsW w (aEnc ℓ Pt) A R_sh.handle (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
      (∀ xIn k s b, k ≤ fsQ q → DynReach xIn k s → compFitsW w (aEnc ℓ Pt) A R_sh.finish (.cons s (.cons b .nil))) := by
  intro hw0 I_R I_pad A R_sh RL0 Q_ok Q_in Reach0 hFI0 hFS0 hFF0 hRI0 hRS0 hsH_chal DynReach
  let L := pureOpLiftFs ℓ Pt C encT; let emb := pureOpEmbFs ℓ Pt C encT
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG; let tbl := fsTblAdv ℓ Pt C encT SaltPrfG
  have hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false := fsTblAdv_pure_none ℓ Pt C encT SaltPrfG
  let padR := Computational.Proofs.ReductionDsl.OpQueryPad.padRestL ℓ Pt SaltPrfG Computational.Proofs.ReductionDsl.OpQueryPad.fsCov
  have hQok_to_Qin : ∀ t, Q_ok t → Q_in t :=
    fun t ⟨⟨hqf, h60, _⟩, _⟩ => ⟨hqf, natFieldsFit_slot_of_natFit60 hWin.1 t h60⟩
  let cIdyn := Comp.inlR (withOpQ I_R Emb tbl (noStbl I_R)) padR (liftC I_R Emb tbl (noStbl I_R) (elimDynComp L rI))
  let cHdyn := Comp.inlR (withOpQ I_R Emb tbl (noStbl I_R)) padR (liftC I_R Emb tbl (noStbl I_R) (elimDynComp L rH))
  let cFdyn := Comp.inlR (withOpQ I_R Emb tbl (noStbl I_R)) padR (liftC I_R Emb tbl (noStbl I_R) (elimDynComp L rF))
  have hShPh : R_sh.init = dynInitWrap cIdyn ∧
    R_sh.handle = dynHandleWrap cHdyn ∧
    R_sh.finish = dynFinishWrap cFdyn := by
    refine ⟨?_, ?_, ?_⟩ <;> (
      dsimp only [R_sh, mkSaltReSampRed, fsLiftRest1, liftRestRed, liftRed, inlRed, elimDynRed,
        dynInitWrap, dynHandleWrap, dynFinishWrap, liftC, liftE, guardQ, qFree, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
      simp only [Bool.and_self, ↓reduceIte, Comp.inlR]
      rw [fsLiftC_renameM hw0 C encT, inlR_renameM_symm])
  have hrI_supp : ∀ idA idB v0,
      v0 ∈ gsupp (withOpQ I_R Emb tbl (noStbl I_R)) (fun g x y => A (.inl g) x y)
        (wireEval (liftC I_R Emb tbl (noStbl I_R) (elimDynComp L rI)) (.cons () (.cons (idA, idB) .nil))) →
      ∃ b0, v0 = ((), (b0, none)) := by
    intro idA idB v0 hv; rw [hrI_eval] at hv
    dsimp only [elimDynComp, Computational.Proofs.WordRAM.Session.DynIdBase.elimDynExpr,
      Computational.Proofs.WordRAM.Session.DynIdBase.wkBotVar, liftC, liftE, guardQ, qFree, noStbl, wireEval] at hv
    obtain ⟨b0, _, hb0⟩ := mem_gsupp_bind hv; exact ⟨b0, mem_gsupp_pure hb0⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨⟨idA, idB⟩, ⟨⟩⟩ v hv
    rw [hShPh.1] at hv
    obtain ⟨v0, hv0, rfl⟩ := mem_gsupp_dynInitWrap (rIn := .unit) A cIdyn idA idB () hv
    replace hv0 := Eq.mp (congrArg (v0 ∈ ·) (gsupp_inlR_eq (withOpQ I_R Emb tbl (noStbl I_R)) padR A _ _)) hv0
    obtain ⟨b0, hv0_eq⟩ := hrI_supp idA idB v0 hv0
    rw [wireEval_liftC_elimDynComp_eq emb I_R Emb tbl (noStbl _) hTbl idA idB, hrI_inst idA idB] at hv0
    have hR0 := hRI0 idA idB v0 (Eq.mpr (congrArg (v0 ∈ ·) (gsupp_inlR_eq (withOpQ I_R Emb tbl (noStbl I_R)) padR A _ _)) hv0)
    subst hv0_eq; exact ⟨rfl, ⟨trivial, trivial⟩, trivial, hR0⟩
  · intro ⟨⟨idA, idB⟩, ⟨⟩⟩ k t ⟨st, ids⟩ hk ht ⟨hids, hstFit, hChal, hRst⟩ v hv
    dsimp only at hids; subst ids
    have hQin := hQok_to_Qin t ht; let qv := (slotOtccaCodec ℓ Pt).qenc t
    have hqvFit := valFitsW_slotQenc hWin hℓ hWRAM t hQin.1 hQin.2
    rw [hShPh.2.1] at hv
    obtain ⟨v0, hv0, rfl⟩ := mem_gsupp_dynHandleWrap A cHdyn st qv idA idB hv
    replace hv0 := Eq.mp (congrArg (v0 ∈ ·) (gsupp_inlR_eq (withOpQ I_R Emb tbl (noStbl I_R)) padR A _ _)) hv0
    rw [wireEval_liftC_elimDynComp_eq emb I_R Emb tbl (noStbl _) hTbl idA idB, hrH_inst idA idB] at hv0
    replace hv0 := Eq.mpr (congrArg (v0 ∈ ·) (gsupp_inlR_eq (withOpQ I_R Emb tbl (noStbl I_R)) padR A _ _)) hv0
    obtain ⟨hrok, htime, hR0'⟩ := hRS0 idA idB k t st hk hQin hRst v0 hv0
    have hv0Fit := compFitsW_val w (aEnc ℓ Pt) A (RL0 idA idB).handle (.cons st (.cons qv .nil))
      ⟨hstFit, hqvFit, trivial⟩ (hFS0 idA idB k t st hQin hRst) v0 hv0
    exact ⟨htime, postStep_of_slotRespOK_shared hLaw t v0.1 hrok,
      ⟨rfl, hv0Fit.2, hsH_chal idA idB t st v0 hQin hqvFit hChal hrok hv0, hR0'⟩⟩
  · intro ⟨⟨idA, idB⟩, ⟨⟩⟩ _
    rw [hShPh.1]
    refine compFitsW_dynInitWrap (rIn := .unit) hWin.1 A cIdyn idA idB () trivial
      ((compFitsW_inlR_iff (withOpQ I_R Emb tbl (noStbl I_R)) padR w (aEnc ℓ Pt) A _ _).mpr ?_)
    apply compFitsW_liftC_elimDynComp emb hWin I_R Emb tbl (noStbl _) hTbl (fun g x y => A (.inl g) x y) idA idB rI (.cons () .nil)
    rw [hrI_inst idA idB]
    exact (compFitsW_inlR_iff (withOpQ I_R Emb tbl (noStbl I_R)) padR w (aEnc ℓ Pt) A _ _).mp (hFI0 idA idB)
  · intro ⟨⟨idA, idB⟩, ⟨⟩⟩ k t ⟨st, ids⟩ _ ht ⟨hids, hstFit, _, hRst⟩
    dsimp only at hids; subst ids
    have hQin := hQok_to_Qin t ht; let qv := (slotOtccaCodec ℓ Pt).qenc t
    have hqvFit := valFitsW_slotQenc hWin hℓ hWRAM t hQin.1 hQin.2
    rw [hShPh.2.1]
    refine compFitsW_dynHandleWrap hWin.1 A cHdyn st qv idA idB hstFit hqvFit
      ((compFitsW_inlR_iff (withOpQ I_R Emb tbl (noStbl I_R)) padR w (aEnc ℓ Pt) A _ _).mpr ?_)
    apply compFitsW_liftC_elimDynComp emb hWin I_R Emb tbl (noStbl _) hTbl (fun g x y => A (.inl g) x y) idA idB rH (.cons st (.cons qv .nil))
    rw [hrH_inst idA idB]
    exact (compFitsW_inlR_iff (withOpQ I_R Emb tbl (noStbl I_R)) padR w (aEnc ℓ Pt) A _ _).mp (hFS0 idA idB k t st hQin hRst)
  · intro ⟨⟨idA, idB⟩, ⟨⟩⟩ k ⟨st, ids⟩ b _ ⟨hids, hstFit, _, hRst⟩
    dsimp only at hids; subst ids
    rw [hShPh.2.2]
    refine compFitsW_dynFinishWrap hWin.1 A cFdyn st b idA idB hstFit trivial
      ((compFitsW_inlR_iff (withOpQ I_R Emb tbl (noStbl I_R)) padR w (aEnc ℓ Pt) A _ _).mpr ?_)
    apply compFitsW_liftC_elimDynComp emb hWin I_R Emb tbl (noStbl _) hTbl (fun g x y => A (.inl g) x y) idA idB rF (.cons st (.cons b .nil))
    rw [hrF_inst idA idB]
    exact (compFitsW_inlR_iff (withOpQ I_R Emb tbl (noStbl I_R)) padR w (aEnc ℓ Pt) A _ _).mp (hFF0 idA idB k st b hRst)

section
attribute [local irreducible] wireEval gsupp

private theorem dynFsLSaltRed_runtime_bundle {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_pad := saltPadI ℓ Pt C encT w hw0
    let A := fsSaltPadA ℓ Pt C encT w hw0 n_red
    let E := saltE ℓ Pt C encT w
    let EC := saltEC ℓ Pt C encT w hw0 n_red
    let R_dyn := SaltRdyn ℓ w Pt hw0 C encT
    let Q_ok : (SlotG Pt ℓ).Domain → Prop := fun t => sessSlotQPred ℓ n_red t ∧
      (BitCodec.encode t).length ≤ sessQueryMaxSlot ℓ n_red
    (R_dyn.init.cost ≤ 2 ^ 28 ∧ R_dyn.handle.cost ≤ 2 ^ 28 ∧ R_dyn.finish.cost ≤ 2 ^ 28) ∧
    (LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R_dyn.init) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R_dyn.handle) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R_dyn.finish)) ∧
    (R_dyn.init.queries (fun g : I_pad.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ 0 ∧
     R_dyn.init.queries (fun g : I_pad.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ 0 ∧
     R_dyn.handle.queries (fun g : I_pad.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ 16 ∧
     R_dyn.handle.queries (fun g : I_pad.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ 1 ∧
     R_dyn.finish.queries (fun g : I_pad.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ 0 ∧
     R_dyn.finish.queries (fun g : I_pad.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ 0) ∧
    ∃ (Reach : ((IdentityKey × IdentityKey) × Unit) → ℕ → R_dyn.σ.denote → Prop)
      (XI : Env [dynInTy .unit] → ℕ) (XS : Env [R_dyn.σ, (slotOtccaCodec ℓ Pt).Q] → ℕ) (XF : Env [R_dyn.σ, .bool] → ℕ),
      CompXBSum A E EC R_dyn.init XI ∧ (∀ xIn, XI (.cons xIn .nil) ≤ fsSlotActualXI q) ∧
      CompXBSum A E EC R_dyn.handle XS ∧
      (∀ xIn k t s, k < fsQ q → Q_ok t → Reach xIn (k + 1) s → XS (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ≤ fsSlotActualXS ℓ n_red q) ∧
      CompXBSum A E EC R_dyn.finish XF ∧
        (∀ xIn k s b, k ≤ fsQ q → Reach xIn k s → XF (.cons s (.cons b .nil)) ≤ fsSlotActualXF) ∧
      (∀ xIn v, v ∈ gsupp I_pad A (wireEval R_dyn.init (.cons xIn .nil)) → Reach xIn (fsQ q) v.2) ∧
      (∀ xIn k t s, k < fsQ q → Q_ok t → Reach xIn (k + 1) s →
        ∀ v ∈ gsupp I_pad A (wireEval R_dyn.handle (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))),
          2 * (5 + (slotRTSer (ℓ := ℓ) (Pt := Pt) w).time v.1 + 5) ≤ fsOtherTS ℓ q ∧
          (let outBits := (slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1
           outBits.length ≤ sessSlotAnsCap ℓ t ∧
           BitCodec.encode (⟨t, (gameOf (SlotG Pt ℓ)).decR t outBits⟩ : Σ q', (SlotG Pt ℓ).Range q') = BitCodec.encode t ++ outBits) ∧
          Reach xIn k v.2) ∧
      (∀ xIn, ValFitsW w (aEnc ℓ Pt) (dynInTy .unit) xIn → compFitsW w (aEnc ℓ Pt) A R_dyn.init (.cons xIn .nil)) ∧
      (∀ xIn k t s, k < fsQ q → Q_ok t → Reach xIn (k + 1) s → compFitsW w (aEnc ℓ Pt) A R_dyn.handle (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
      (∀ xIn k s b, k ≤ fsQ q → Reach xIn k s → compFitsW w (aEnc ℓ Pt) A R_dyn.finish (.cons s (.cons b .nil))) := by
  intro hw0 I_pad A E EC R_dyn Q_ok
  have hCLQ := dynFsLSaltRed_cost_lay_queries (n_red := n_red) (Pt := Pt) hWin hℓ C encT
  refine ⟨hCLQ.1, hCLQ.2.1, hCLQ.2.2, ?_⟩
  have hfin : GsuppFiniteAll (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n_red) :=
    saltPadA_gsuppFinite (ℓ := ℓ) (n := n_red) hw0 hLaw C encT
  let L := pureOpLiftFs ℓ Pt C encT
  let f := fsSampFn ℓ Pt w hw0
  let I_R := saltPrfTargetIfaceR ℓ Pt w hw0
  let R_ext := fsLSaltRedAtomicExt (Pt := Pt) ℓ C encT
  let rI0 := reSampC f R_ext.init
  let rH0 := reSampC f R_ext.handle
  let rF0 := reSampC f R_ext.finish
  let sI0 := fun idA idB => reSampC f (fsLSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB)).init
  let sH0 := fun idA idB => reSampC f (fsLSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB)).handle
  let sF0 := fun idA idB => reSampC f (fsLSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB)).finish
  let R_dyn1 := fsLiftRest1 ℓ Pt C encT SaltPrfG I_R (elimDynRed L (mkSaltReSampRed hw0 rI0 rH0 rF0))
  rw [show R_dyn = R_dyn1 from dynFsLSaltRed_eq_Rdyn0 hw0 hℓ C encT]
  have hAtParts := fun idA idB => costedRed_heq_parts (fsLSaltRedAtomicExt_inst_eq hℓ C encT idA idB)
  have hRT_atomic : ∀ idA idB,
      let RL0 := fsLiftRest1 ℓ Pt C encT SaltPrfG I_R (mkSaltReSampRed hw0 (sI0 idA idB) (sH0 idA idB) (sF0 idA idB))
      let Q_in := fun t => slotQueryFit ℓ n_red t ∧
        natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t
      ∃ Reach0 : ℕ → (saltStAT ℓ Pt).denote → Prop,
        compFitsW w (aEnc ℓ Pt) A RL0.init (.cons () .nil) ∧
        (∀ rem t st, Q_in t → Reach0 (rem + 1) st → compFitsW w (aEnc ℓ Pt) A RL0.handle (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
        (∀ rem st b, Reach0 rem st → compFitsW w (aEnc ℓ Pt) A RL0.finish (.cons st (.cons b .nil))) ∧
        (∀ v, v ∈ gsupp I_pad A (wireEval RL0.init (.cons () .nil)) → Reach0 (fsQ q) v.2) ∧
        (∀ rem t st, rem < fsQ q → Q_in t → Reach0 (rem + 1) st →
          ∀ v ∈ gsupp I_pad A (wireEval RL0.handle (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))),
            SlotRespOK ℓ t v.1 ∧
              2 * (5 + (slotRTSer (ℓ := ℓ) (Pt := Pt) w).time v.1 + 5) ≤ fsOtherTS ℓ q ∧
              Reach0 rem v.2) := by
    intro idA idB
    have hRT := (lSalt_step_runtime (n := n_red) (qep := qep) (q := q) hWin hLaw hPtFixed C idA idB encT hℓ hWRAM).2.2
    dsimp only at hRT
    rw [fsCostedRedsInst_lSaltRed_eq hℓ C encT (idsOf idA idB) (fsQ q), ← mkSaltReSampRed_eq_reSampR_atomic hw0 C encT (idsOf idA idB)] at hRT
    obtain ⟨Reach0, _, _, _, _, _, _, _, _, _, hFI, hFS, hFF, hRI, hRS⟩ := hRT
    exact ⟨Reach0, hFI, hFS, hFF, hRI, hRS⟩
  have hsH0_chal : ∀ idA idB t st v,
      (slotQueryFit ℓ n_red t ∧ natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t) →
      ValFitsW w (aEnc ℓ Pt) (slotOtccaCodec ℓ Pt).Q ((slotOtccaCodec ℓ Pt).qenc t) → ChalBound st.2 → SlotRespOK ℓ t v.1 →
      v ∈ gsupp I_pad A (wireEval (fsLiftRest1 ℓ Pt C encT SaltPrfG I_R (mkSaltReSampRed hw0 (sI0 idA idB) (sH0 idA idB) (sF0 idA idB))).handle
        (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) → ChalBound v.2.2 := by
    intro idA idB t st v hQin hqvFit hChal hrok hv0
    have hv0' : v ∈ gsupp I_pad A (wireEval (saltLiftC hw0 C encT (lSaltAtomicHandleC (ℓ := ℓ) (Pt := Pt) C encT (idsOf idA idB)))
        (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) :=
      Eq.mp (congrArg (fun h => v ∈ gsupp I_pad A (wireEval h (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))))
        (mkSaltReSampRed_handle_eq hw0 C encT (idsOf idA idB))) hv0
    rcases t with ⟨a, m⟩ | ⟨a, c⟩ <;> rcases v with ⟨o | o, st'⟩
    · exact static_lSaltEnc_chalBound hWin hw0 hLaw hPtFixed hℓ hWRAM C encT idA idB a m st st' o hQin.1 hqvFit hChal hrok hv0'
    · exact False.elim hrok
    · exact False.elim hrok
    · exact static_lSaltDec_chalBound (ℓ := ℓ) (n_red := n_red) hw0 C encT idA idB a c st st' o hChal hv0'
  obtain ⟨XS, hXSSum, hXS_le0⟩ := dynFsLSaltRed_handle_compXBSum (n_red := n_red) (qep := qep) (q := q) hWin hLaw hPtFixed hℓ hWRAM C encT
  obtain ⟨hInitReach, hRtime, hFitsI, hFitsS, hFitsF⟩ :=
    dynFsLSaltRed_shell_transfer (n_red := n_red) (qep := qep) (q := q)
    hWin hLaw hℓ hWRAM C encT rI0 rH0 rF0 sI0 sH0 sF0 rfl
    (fun idA idB => (reSampC_instDynComp L f idA idB R_ext.init).symm.trans (congrArg (reSampC f) (eq_of_heq (hAtParts idA idB).1)))
    (fun idA idB => (reSampC_instDynComp L f idA idB R_ext.handle).symm.trans (congrArg (reSampC f) (eq_of_heq (hAtParts idA idB).2.1)))
    (fun idA idB => (reSampC_instDynComp L f idA idB R_ext.finish).symm.trans (congrArg (reSampC f) (eq_of_heq (hAtParts idA idB).2.2)))
    (fun idA idB => (hRT_atomic idA idB).choose)
    (fun idA idB => (hRT_atomic idA idB).choose_spec.1) (fun idA idB => (hRT_atomic idA idB).choose_spec.2.1)
    (fun idA idB => (hRT_atomic idA idB).choose_spec.2.2.1) (fun idA idB => (hRT_atomic idA idB).choose_spec.2.2.2.1)
    (fun idA idB => (hRT_atomic idA idB).choose_spec.2.2.2.2) hsH0_chal
  refine ⟨_, exactX A E EC R_dyn1.init, XS, exactX A E EC R_dyn1.finish,
    compXBSum_of_compXB (compXB_exactX A E EC hfin R_dyn1.init), ?_,
    hXSSum, fun xIn _ t s _ ht hR => hXS_le0 xIn t s ht hR.1 hR.2.1 hR.2.2.1,
    compXBSum_of_compXB (compXB_exactX A E EC hfin R_dyn1.finish), ?_,
    hInitReach, hRtime, hFitsI, hFitsS, hFitsF⟩
  · rintro ⟨⟨idA, idB⟩, ⟨⟩⟩
    let cInitConcrete : Comp (atomicFsOps ℓ Pt C encT) I_pad [.prod (IdsT ℓ Pt) .unit]
        (.prod .unit (.prod (saltStAT ℓ Pt) (IdsT ℓ Pt))) :=
      .bind (.ret (.fst (.var .zero))) (.bind (.ret (.snd (.var (.succ .zero))))
        (.bind (.bind (.bind (.ret .unit) (.sample (I := I_pad) UniformSamplerTag.bool .unit))
          (.ret (.pair .unit (.pair (.var .zero) .none))))
          (.ret (.pair (.fst (.var .zero)) (.pair (.snd (.var .zero)) (.var (.succ (.succ .zero))))))))
    have hInitDynEq : exactX A E EC R_dyn1.init (.cons ((idA, idB), ()) .nil) =
        exactX A E EC cInitConcrete (.cons ((idA, idB), ()) .nil : Env [.prod (IdsT ℓ Pt) .unit]) := rfl
    rw [hInitDynEq]; dsimp only [cInitConcrete]; rw [exactX_bind_ret_eq, exactX_bind_ret_eq]
    have h1 : exprExtra E (.fst (.var .zero) : Expr _ [.prod (IdsT ℓ Pt) .unit] _) (.cons ((idA, idB), ()) .nil) = 0 := rfl
    have h2 : ∀ ρ : Env [IdsT ℓ Pt, .prod (IdsT ℓ Pt) .unit], exprExtra E (.snd (.var (.succ .zero))) ρ = 0 := fun _ => rfl
    rw [h1, h2, Nat.zero_add, Nat.zero_add]
    let tagB : I_pad.smp.Samp := UniformSamplerTag.bool
    have hsmp : EC.sampX tagB () = 6 :=
      saltEC_sampX_eq (Pt := Pt) (ℓ := ℓ) (w := w) (n := n_red) hw0 C encT tagB ()
    refine (exactX_bind_le A hfin E EC _ _ _ 6 0
      ((exactX_bind_le A hfin E EC _ _ _ 6 0 (by rw [exactX_bind_ret_eq]; change 0 + (0 + EC.sampX tagB ()) ≤ 6; omega)
        (fun _ _ => le_rfl)).trans (by omega)) (fun _ _ => le_rfl)).trans (by dsimp only [fsSlotActualXI]; omega)
  · intro _ _ s b _ _
    let cFinConcrete : Comp (atomicFsOps ℓ Pt C encT) I_pad [.prod (saltStAT ℓ Pt) (IdsT ℓ Pt), .bool] .bool :=
      .bind (.ret (.snd (.var .zero))) (.bind (.ret (.var (.succ (.succ .zero))))
        (.bind (.ret (.fst (.var (.succ (.succ .zero)))))
          (.ret (.ite (.fst (.var .zero)) (.var (.succ .zero)) (.not (.var (.succ .zero)))))))
    have hFinDynEq : exactX A E EC R_dyn1.finish (.cons s (.cons b .nil)) =
        exactX A E EC cFinConcrete (.cons (s.1, s.2) (.cons b .nil) : Env [.prod (saltStAT ℓ Pt) (IdsT ℓ Pt), .bool]) := rfl
    rw [hFinDynEq]; dsimp only [cFinConcrete]
    rw [exactX_bind_ret_eq, exactX_bind_ret_eq, exactX_bind_ret_eq]
    dsimp only [exactX, exprExtra, fsSlotActualXF]
    omega

end

end DynLSaltRuntime

end DynLSaltTransfer

/-! ## §3. Unconditional `SessAdv1Spec` Theorems for `D.fs.lSaltRed` -/

section MainSpec

private abbrev SaltQInit (q : ℕ) : PhaseQSpec :=
  { qPrim := 0, qGame := 0, bPrimWords := 512, wPrimExtra := fsSlotActualXI q / 1536 }
private abbrev SaltQStep (ℓ n_red q : ℕ) : PhaseQSpec :=
  { qPrim := 16, qGame := 1, bPrimWords := 512, wPrimExtra := fsSlotActualXS ℓ n_red q / 1536 }
private abbrev SaltQFin : PhaseQSpec :=
  { qPrim := 0, qGame := 0, bPrimWords := 512, wPrimExtra := fsSlotActualXF / 1536 }

private abbrev SaltPhasesOK (ℓ w n_red q : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) (T_orig : OracleRAMTransducer)
    (tI tS tF : ℕ) (Inv : ((IdentityKey × IdentityKey) × Unit) → ℕ → RAMSnapshot T_orig.r → Prop) : Prop :=
  let Q_ok : (SlotG Pt ℓ).Domain → Prop := fun t => sessSlotQPred ℓ n_red t ∧
    (BitCodec.encode t).length ≤ sessQueryMaxSlot ℓ n_red
  let PostStep : (SlotG Pt ℓ).Domain → List Bool → Prop := fun t outBits =>
    outBits.length ≤ sessSlotAnsCap ℓ t ∧
    BitCodec.encode (⟨t, (gameOf (SlotG Pt ℓ)).decR t outBits⟩ : Σ q', (SlotG Pt ℓ).Range q') = BitCodec.encode t ++ outBits
  ∀ xIn : (IdentityKey × IdentityKey) × Unit,
    (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SaltPrfG) w T_orig.initP tI (SaltQInit q).qTotal (bankSz w)
       (ansBudgetSum bPrim saltPrfAnsBudget) (fun s => ∀ a ∈ s, a < bankSz w)
       (fun _ snap₀ => Inv xIn (fsQ q) snap₀) (RAMSnapshot.empty T_orig.r) (BitCodec.encode xIn) ∧
     RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SaltPrfG) w
       (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) SaltPrfG sessQueryMaxSaltPrf (fun _ => True))
       T_orig.initP tI (ansBudgetSum bPrim saltPrfAnsBudget) (RAMSnapshot.empty T_orig.r) (BitCodec.encode xIn) ∧
     StagePhaseQBound (sessPrimSpec ℓ Pt) SaltPrfG w bPrim saltPrfAnsBudget T_orig.initP tI (SaltQInit q)
       (RAMSnapshot.empty T_orig.r) (BitCodec.encode xIn)) ∧
    (∀ k snap, Inv xIn (k + 1) snap → ∀ t : (SlotG Pt ℓ).Domain, Q_ok t →
      RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SaltPrfG) w T_orig.handleP tS (SaltQStep ℓ n_red q).qTotal (bankSz w)
        (ansBudgetSum bPrim saltPrfAnsBudget) (fun s => ∀ a ∈ s, a < bankSz w)
        (fun outBits snap' => PostStep t outBits ∧ Inv xIn k snap') snap (BitCodec.encode t) ∧
      RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SaltPrfG) w
        (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) SaltPrfG sessQueryMaxSaltPrf (fun _ => True))
        T_orig.handleP tS (ansBudgetSum bPrim saltPrfAnsBudget) snap (BitCodec.encode t) ∧
      StagePhaseQBound (sessPrimSpec ℓ Pt) SaltPrfG w bPrim saltPrfAnsBudget T_orig.handleP tS (SaltQStep ℓ n_red q)
        snap (BitCodec.encode t)) ∧
    (∀ k snap, Inv xIn k snap → ∀ b : Bool,
      RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SaltPrfG) w T_orig.finishP tF SaltQFin.qTotal (bankSz w)
        (ansBudgetSum bPrim saltPrfAnsBudget) (fun s => ∀ a ∈ s, a < bankSz w) (fun _ _ => True) snap (BitCodec.encode b) ∧
      RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SaltPrfG) w
        (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) SaltPrfG sessQueryMaxSaltPrf (fun _ => True))
        T_orig.finishP tF (ansBudgetSum bPrim saltPrfAnsBudget) snap (BitCodec.encode b) ∧
      StagePhaseQBound (sessPrimSpec ℓ Pt) SaltPrfG w bPrim saltPrfAnsBudget T_orig.finishP tF SaltQFin snap (BitCodec.encode b))

private theorem saltPrf_canon_only {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt) (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n_red sOp)) (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := saltPrfWireSurjR ℓ Pt w hw0
    let I_R := saltPrfTargetIfaceR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT SaltPrfG I_R hI
    let _ := padPairCodec ℓ Pt C encT SaltPrfG I_R hI
    let I_pad := saltPadI ℓ Pt C encT w hw0
    let e := WireSurjIso.WireIso.ofSurj (fsPadSurj ℓ Pt C encT SaltPrfG I_R hI)
    let A := fsSaltPadA ℓ Pt C encT w hw0 n_red
    let E := saltE ℓ Pt C encT w
    let EC := saltEC ℓ Pt C encT w hw0 n_red
    ∀ (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
      {Q : ∀ g : I_pad.Tag, (I_pad.dom g).denote → Prop}
      (_hQToLen : ∀ g₀ x₀, Q (.inl (.inr (.inr g₀))) x₀ → (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ sessQueryMaxSaltPrf)
      {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {cm : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ t} {X : Env Γ → ℕ}
      (_hXSum : CompXBSum A E EC cm X) (_hOps : CompOps fsOpB cm) (_hQLeft : QueriesIn (fun g : I_pad.Tag => g.isLeft = true) cm),
      GenCanonC (ShortAnsAt (wireSpec I_pad) (ansBudgetSum bPrim saltPrfAnsBudget ∘ e.toQ)) Q
        (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) SaltPrfG sessQueryMaxSaltPrf (fun _ => True))
        w (aEnc ℓ Pt) A 35 (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) X cm := by
  intro hw0 hI I_R _ _ I_pad e A E EC bPrim Q hQToLen Γ t cm X hXSum hOps hQLeft
  exact asmCompileComp_canonSum_on E (fsAdvSampCode ℓ Pt C encT SaltPrfG w hw0) (saltPrfQC ℓ Pt C encT w hw0 n_red)
    (fun ex hex => by rw [← sEnc_eq_aEnc]; exact (compileExpr_fsEMF97_okT (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (B := 35)
      hWin.1 (by decide : 28 ≤ 35) (by have := hWin.2; omega) ex hex).toGenOK)
    (by rw [← sEnc_eq_aEnc]; exact fsAdvSampCode_ok35 ℓ Pt C encT SaltPrfG hWin.1 A rfl)
    (saltPrfQC_canonOn (n := n_red) C encT hw0 hWin.1 hWin.2 hLaw hPtEq hcapP _ Q _ fun g x hL hQ =>
      stageQBufOKWhere_of_fsPad (C := C) (encT := encT) (n_out := sessQueryMaxSaltPrf) SaltPrfG hI (fun _ => True) g x hL
        (by
          rcases g with ((_ | ⟨_, hs⟩ | g₀) | _)
          · exact trivial
          · exact nomatch hs
          · exact ⟨trivial, hQToLen g₀ x hQ⟩
          · exact trivial))
    le_rfl hXSum hOps hQLeft

attribute [local irreducible] dynFsLSaltRedExt

private theorem dynFsLSaltRed_phases_closed_inst {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbPrim : ∀ pq, bPrim pq ≤ sessAllPrimCap ℓ pq.1) (hNEPrim : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := saltPrfWireSurjR ℓ Pt w hw0
    let I_R := saltPrfTargetIfaceR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT SaltPrfG I_R hI
    let _ := padPairCodec ℓ Pt C encT SaltPrfG I_R hI
    let E := saltE ℓ Pt C encT w
    let EC := saltEC ℓ Pt C encT w hw0 n_red
    let R_dyn := SaltRdyn ℓ w Pt hw0 C encT
    let cc := dynFsSlotCC ℓ Pt w hw0 n_red q
    let rcTight := nativeRC E EC R_dyn cc (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (fsSlotActualXI q) (fsSlotActualXS ℓ n_red q) fsSlotActualXF
    let tInitTight := rcTight.init.tPre + (35 * R_dyn.init.cost + rcTight.init.xMax) + rcTight.init.tSuf + 1
    let tStepTight := rcTight.step.tPre + (35 * R_dyn.handle.cost + rcTight.step.xMax) + rcTight.step.tSuf + 1
    let tFinTight := rcTight.fin.tPre + (35 * R_dyn.finish.cost + rcTight.fin.xMax) + rcTight.fin.tSuf + 1
    let T_orig := compileRedB 35 w E EC R_dyn (nativeRC E EC R_dyn cc (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst
      (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q))
    (R_dyn.init.cost ≤ 2 ^ 28 ∧ R_dyn.handle.cost ≤ 2 ^ 28 ∧ R_dyn.finish.cost ≤ 2 ^ 28) ∧
    ((T_orig.r = numRegs ∧ T_orig.tStepK = [] ∧ tInitTight ≤ T_orig.tInit ∧ tStepTight ≤ T_orig.tStep ∧ tFinTight ≤ T_orig.tFin) ∧
     ∃ Inv, SaltPhasesOK ℓ w n_red q Pt bPrim T_orig tInitTight tStepTight tFinTight Inv) := by
  intro hw0 hI I_R _ _ E EC R_dyn cc rcTight tInitTight tStepTight tFinTight T_orig
  let I_pad := saltPadI ℓ Pt C encT w hw0
  let e := WireSurjIso.WireIso.ofSurj (fsPadSurj ℓ Pt C encT SaltPrfG I_R hI)
  let A := fsSaltPadA ℓ Pt C encT w hw0 n_red
  let sc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.SampCode I_pad :=
    fsAdvSampCode ℓ Pt C encT SaltPrfG w hw0
  let qc := saltPrfQC ℓ Pt C encT w hw0 n_red
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtFixed
  let B := Hmax (fsHB ℓ n_red) (fsSlotTightDelta ℓ n_red q (2 ^ 28)) (fsQ q) + fsOtherTS ℓ q
  obtain ⟨hWH, hBank⟩ := fsSlotTight_bank_and_fits (C_max := 2 ^ 28) hWin hℓ hWRAM (by omega)
  obtain ⟨⟨hcI, hcS, hcF⟩, ⟨hLI, hLS, hLF⟩, ⟨hqPI, hqGI, hqPS, hqGS, hqPF, hqGF⟩,
    Reach, XI, XS, XF, hXISum, hXI_le, hXSSum, hXS_le, hXFSum, hXF_le, hInitReach, hRtime, hFitsI, hFitsS, hFitsF⟩ :=
    dynFsLSaltRed_runtime_bundle hWin hLaw hPtFixed hℓ hWRAM C encT
  refine ⟨⟨hcI, hcS, hcF⟩, ?_⟩
  obtain ⟨hQSmall, _⟩ := fsLiftRest1_reSampR_small_and_ops (fsSampFn ℓ Pt w hw0) _ (dynFsLSaltRed_fsPreSmall (Pt := Pt) C encT)
  have hQLeft : QueriesIn (fun g : I_pad.Tag => g.isLeft = true) R_dyn.init ∧
      QueriesIn (fun g : I_pad.Tag => g.isLeft = true) R_dyn.handle ∧
      QueriesIn (fun g : I_pad.Tag => g.isLeft = true) R_dyn.finish :=
    ⟨queriesIn_isLeft_of_fsPadSmallTag _ hQSmall.init,
      queriesIn_isLeft_of_fsPadSmallTag _ hQSmall.handle,
      queriesIn_isLeft_of_fsPadSmallTag _ hQSmall.finish⟩
  have hcapP := fits_fsPrimAnsCap hWin hℓ hWRAM
  have hbPrimQ : ∀ pq, bPrim pq ≤ BankedSessionPhaseQ.sessAllPrimCap ℓ pq.1 :=
    fun pq => (hbPrim pq).trans_eq (sessAllPrimCap_eq_local ℓ pq.1).symm
  have hPA_out := shortAnsAt_to_fsSaltPadA (ℓ := ℓ) (Pt := Pt) (n := n_red) C encT hw0
    (ansG_out := saltPrfAnsBudget) hbPrimQ
  have hGenAll := dynLSaltRed_genHTSum (n := n_red) (q := q) C encT hw0 hWin.1 hWin.2 hLaw hPtEq hcapP
    (ShortAnsAt (wireSpec I_pad) (ansBudgetSum bPrim saltPrfAnsBudget ∘ e.toQ))
    (fun o x r h => hPA_out (.inl (.inl o)) x r rfl h) (fun g₀ x r h => hPA_out (.inl (.inr (.inr g₀))) x r rfl h)
  have hROps := dynFsLSaltRedR_ops (Pt := Pt) ℓ C encT hw0
  have hSaltLen : ∀ (g₀ : I_R.Tag) (x₀ : (I_R.dom g₀).denote), (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ sessQueryMaxSaltPrf := by
    rintro ⟨⟩ x₀; let x0 : BitVec 256 := x₀
    change (BitCodec.encode (ReductionDsl.salt32OfV x0)).length ≤ sessQueryMaxSaltPrf
    rw [encode_salt32OfV, encode_bitVec_length]; decide
  have castQ : ∀ {Γ' t'} {cm : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ' t'} {f₁ f₂ : I_pad.Tag → ℕ} {k : ℕ},
      cm.queries f₁ (fun _ => 0) ≤ k → (∀ g, f₁ g = f₂ g) → cm.queries f₂ (fun _ => 0) ≤ k := fun h hf => (funext hf) ▸ h
  exact dynFsSlot1_phases_closed (ℓ := ℓ) (w := w) (n := n_red) (q := q) (C_max := 2 ^ 28) (B := B)
    SaltPrfG hWin hLaw lawful_saltPrfG_domain hPtFixed C encT hI le_rfl hWH hBank
    A E qc R_dyn bPrim saltPrfAnsBudget saltPrfAnsBudget sessQueryMaxSaltPrf (fun _ => True) (fun _ => True) _
    (shortAnsNonemptyAt_sum_default SaltPrfG hNEPrim
      (fun gq r => Computational.Proofs.WordRAM.Session.FsSimBase.saltPrfG_sigma_split gq r)
      fun gq => by
        change (BitCodec.encode (default : ((BitVec 256 × BitVec 128) × BitVec 256))).length ≤ 2 ^ 17
        rw [encode_prod_len, encode_prod_len, encode_bitVec_length, encode_bitVec_length, encode_bitVec_length]
        decide)
    (fun _ _ => trivial) (fun _ _ => le_rfl)
    (mul_1536_wtStageExtra_le_saltPrfQC_XQ (n := n_red) C encT hWin.1 hw0 hbPrimQ)
    ⟨hQSmall.init, hQSmall.handle, hQSmall.finish⟩ hQLeft hcI hcS hcF sc hLI hLS hLF (Reach := Reach)
    (fun t ht => ⟨inOK_of_len_le_slot hWin hℓ hWRAM (BitCodec.encode t) ht.2,
      valFitsW_slotQenc hWin hℓ hWRAM t ht.1.1 (natFieldsFit_slot_of_natFit60 hWin.1 t ht.1.2.1),
      by have hlen := ht.2; have hw192 := hWin.2; dsimp only [sessQueryMaxSlot] at hlen; dsimp only [fsOtherTD]; omega⟩)
    XI hXISum hXI_le XS hXSSum hXS_le XF hXFSum hXF_le
    (hGenAll.init hXISum) (hGenAll.handle hXSSum) (hGenAll.finish hXFSum)
    (saltPrf_canon_only hWin hLaw hPtEq hcapP C encT bPrim (fun g₀ x₀ _ => hSaltLen g₀ x₀) hXISum hROps.1 hQLeft.1)
    (saltPrf_canon_only hWin hLaw hPtEq hcapP C encT bPrim (fun g₀ x₀ _ => hSaltLen g₀ x₀) hXSSum hROps.2.1 hQLeft.2.1)
    (saltPrf_canon_only hWin hLaw hPtEq hcapP C encT bPrim (fun g₀ x₀ _ => hSaltLen g₀ x₀) hXFSum hROps.2.2 hQLeft.2.2)
    (fun g x y h hsa => hPA_out g x y h.1 hsa) hRtime hInitReach hFitsI hFitsS hFitsF
    (fun xIn => compQFit_of_queriesIn_shared A _ (fun g : I_pad.Tag => g.isLeft = true)
      (by rintro ((_ | ⟨_, hs⟩ | g₀) | _) x hL; exact ⟨rfl, trivial⟩; exact nomatch hs
          exact ⟨rfl, trivial, hSaltLen g₀ x⟩; exact Bool.noConfusion hL)
      R_dyn.init (.cons xIn .nil) hQLeft.1)
    (fun _ _ t s _ _ _ => compQFit_of_queriesIn_shared A _ (fun g : I_pad.Tag => g.isLeft = true)
      (by rintro ((_ | ⟨_, hs⟩ | g₀) | _) x hL; exact ⟨rfl, trivial⟩; exact nomatch hs
          exact ⟨rfl, trivial, hSaltLen g₀ x⟩; exact Bool.noConfusion hL)
      R_dyn.handle (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) hQLeft.2.1)
    (fun _ _ s b _ _ => compQFit_of_queriesIn_shared A _ (fun g : I_pad.Tag => g.isLeft = true)
      (by rintro ((_ | ⟨_, hs⟩ | g₀) | _) x hL; exact ⟨rfl, trivial⟩; exact nomatch hs
          exact ⟨rfl, trivial, hSaltLen g₀ x⟩; exact Bool.noConfusion hL)
      R_dyn.finish (.cons s (.cons b .nil)) hQLeft.2.2)
    (SaltQInit q) (SaltQStep ℓ n_red q) SaltQFin
    ⟨rfl, Or.inl le_rfl, castQ hqPI (by rintro ((_ | _ | _) | _) <;> rfl), castQ hqGI (by rintro ((_ | _ | _) | _) <;> rfl)⟩
    ⟨rfl, Or.inl le_rfl, castQ hqPS (by rintro ((_ | _ | _) | _) <;> rfl), castQ hqGS (by rintro ((_ | _ | _) | _) <;> rfl)⟩
    ⟨rfl, Or.inl le_rfl, castQ hqPF (by rintro ((_ | _ | _) | _) <;> rfl), castQ hqGF (by rintro ((_ | _ | _) | _) <;> rfl)⟩

private theorem sessAdv1Spec_of_slot1_phases_closed {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] (hℓ : ℓ < 10 ^ 6)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp) {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (T_orig : OracleRAMTransducer) (hStat : Computational.Proofs.WordRAM.Session.DynSessionRAMRedsTightStatic.SessStaticOK T_orig)
    (tI tS tF : ℕ) (hr : T_orig.r = numRegs) (htStepK : T_orig.tStepK = [])
    (htI : tI ≤ T_orig.tInit) (htS0 : tS ≤ T_orig.tStep) (htF : tF ≤ T_orig.tFin)
    (hTimeSum : tI + fsQ q * tS + tF ≤ sessPhaseTimeSlot ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red)
    (Inv : ((IdentityKey × IdentityKey) × Unit) → ℕ → RAMSnapshot T_orig.r → Prop)
    (hPhAll : SaltPhasesOK ℓ w n_red q Pt bPrim T_orig tI tS tF Inv) :
    SessAdv1Spec ℓ Pt (SlotG Pt ℓ) SaltPrfG (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
      saltPrfAnsBudget sessQueryMaxSaltPrf ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimeSlot ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red)
      primImpl T_orig (sessSlotQPred ℓ n_red) (fun _ => True) (fun _ _ => True) bPrim :=
  sessAdv1Spec_of_phases_closed (SlotG Pt ℓ) SaltPrfG primImpl T_orig (sessSlotQPred ℓ n_red) (fun _ => True) bPrim
    tI tS tF (SaltQInit q) (SaltQStep ℓ n_red q) SaltQFin Inv
    (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) SaltPrfG sessQueryMaxSaltPrf (fun _ => True))
    (by funext rawLen bs; rcases bs with _ | ⟨b, _⟩ <;> [rfl; cases b <;> rfl])
    (hr ▸ show 6 ≤ numRegs by decide) (hr ▸ show numRegs ≤ 256 by decide)
    hStat.1 hStat.2 htStepK htI htS0 htF hTimeSum
    (by change 0 + fsQ q * 1 + 0 ≤ fsQ q; omega)
    (by change 0 + fsQ q * 16 + 0 ≤ ratchetFsAdapterBudgetN (fsQ q) (qep + 1); unfold ratchetFsAdapterBudgetN; omega)
    (by show 0 ≤ 4; decide) (by show 1 ≤ 2; decide) (by show 0 ≤ 4; decide) le_rfl le_rfl le_rfl
    (fsSlot_wPrimExtra_sum_le (n_red := n_red) (qep := qep) (q := q) hℓ)
    (fun x => let ⟨hPI, hPS, hPF⟩ := hPhAll x; ⟨hPI, fun f s h g hp hl => hPS f s h g ⟨hp, hl⟩, hPF⟩)

/-- **Unconditional `SessAdv1Spec` at `bPrim := sessAllPrimCap` for `#22` Slice `s2` `D.fs.lSaltRed`**
(matching `SessionRedsPhaseSpecs.lSaltRed` verbatim with zero `Fits w (qep + 1)` binder). -/
theorem dynFsLSaltRed_sessAdv1Spec {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hnMin : sessionWireMin ≤ n_red) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
      dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) :=
      dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q)
    (xSFig8 : ℕ := dynFig8XS ℓ n_red q) :
    SessAdv1Spec ℓ Pt (SlotG Pt ℓ) SaltPrfG
      (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
      saltPrfAnsBudget sessQueryMaxSaltPrf
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimeSlot ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red)
      primImpl
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q hop2PrgParams hop2PrfParams xSFig8).fs.lSaltRed
      (sessSlotQPred ℓ n_red) (fun _ => True) (fun _ _ => True)
      (fun pq => sessAllPrimCap ℓ pq.1) := by
  have _ := hnMin; have _ := hq32
  obtain ⟨k, hk, hkeq⟩ := hPtFixed
  have hNE : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) (fun pq => sessAllPrimCap ℓ pq.1) :=
    shortAnsNonemptyAt_sessAllPrimCap fun p => (hkeq p).le.trans hk
  obtain ⟨hPtLe, _⟩ := ptBitsOf_spec ⟨k, hk, hkeq⟩
  obtain ⟨⟨hcI, hcS, hcF⟩, ⟨hr, htStepK, htI, htS0, htF⟩, Inv, hPhAll⟩ :=
    dynFsLSaltRed_phases_closed_inst (qep := qep) hWin hLaw ⟨k, hk, hkeq⟩ hℓ hWRAM C encT
      (fun _ => le_rfl) hNE
  let hw0 := pos_of_ramWordWindow hWin
  let E := saltE ℓ Pt C encT w; let EC := saltEC ℓ Pt C encT w hw0 n_red
  let R_dyn := SaltRdyn ℓ w Pt hw0 C encT
  exact sessAdv1Spec_of_slot1_phases_closed hℓ primImpl _
    (dynFsCompiledReds_static C encT w hw0 n_red qep q hWin hℓ hWRAM hPtLe).2.2.2.2.1
    _ _ _ hr htStepK htI htS0 htF
    (fsSlot_total_time_le_shared (cI := R_dyn.init.cost) (cS := R_dyn.handle.cost)
      (cF := R_dyn.finish.cost) (rI := compReq E EC R_dyn.init) (rS := compReq E EC R_dyn.handle)
      (rF := compReq E EC R_dyn.finish) (lI := compLen E EC R_dyn.init)
      (lS := compLen E EC R_dyn.handle) (lF := compLen E EC R_dyn.finish)
      (qep := qep) (q := q) (n_red := n_red) (Pt := Pt) hWin hℓ
      (hcI.trans (Nat.le_add_right _ _)) (hcS.trans (Nat.le_add_right _ _))
      (hcF.trans (Nat.le_add_right _ _)))
    Inv hPhAll

end MainSpec

end Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1LSalt
