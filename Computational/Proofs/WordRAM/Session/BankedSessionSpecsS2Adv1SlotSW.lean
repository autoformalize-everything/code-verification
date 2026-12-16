/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.WordRAM.Link.NativePhaseReloc
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs  -- proof-setup: allow-public-import SessAdv1Spec, sessAllPrimCap, sessPhaseTimeSlot, sessQueryMaxSlot, sessSlotAnsCap, sessSlotQPred appear in exported theorems
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight  -- proof-setup: allow-public-import dynSessionRAMRedsTight, dynHop2CoinParamsTight, dynHop2PtPrfParamsTight appear in exported theorems
public import Computational.Proofs.WordRAM.Session.LinkInst  -- proof-setup: allow-public-import pos_of_ramWordWindow appears in exported theorems
public import Computational.Proofs.WordRAM.Session.SpkCompile  -- proof-setup: allow-public-import SessBaseRedParams and SessCoinBaseRedParams appear in exported theorems
public import Computational.Specifications.LibsignalCli.CliBudgets
import ProofLib.Solvers
import Computational.Proofs.WordRAM.Session.BankedRegimeS2Adv1Core
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.FSAEAD.SaltWireCosted
import Computational.Proofs.ReductionDsl.FsAtomicBounds
import Computational.Proofs.ReductionDsl.FsAtomicBoundsBase
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.FsAtomicMacrosBase
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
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
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse
import Computational.Proofs.WordRAM.Compile.InlineWordOps
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.UnifSampRand
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.BankedChainStep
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
import Computational.Proofs.WordRAM.Session.FsPhaseCodec
import Computational.Proofs.WordRAM.Session.FsReSamp
import Computational.Proofs.WordRAM.Session.FsSim1Inst
import Computational.Proofs.WordRAM.Session.FsSim2Ops
import Computational.Proofs.WordRAM.Session.FsSimBase
import Computational.Proofs.WordRAM.Session.FsSimLWireBase
import Computational.Proofs.WordRAM.Session.FsSimSlotAeadOps
import Computational.Proofs.WordRAM.Session.FsSimSlotBase
import Computational.Proofs.WordRAM.Session.FsSimSlotOps
import Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst
import Computational.Proofs.WordRAM.Session.FsSimSlotStep
import Computational.Proofs.WordRAM.Session.FsSimSlotWireInst
import Computational.Proofs.WordRAM.Session.FsSliceInst
import Computational.Proofs.WordRAM.Session.FsWireSurj
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.NatFieldsFit
import Computational.Proofs.WordRAM.Session.SessionTouchedClose
import Computational.Proofs.WordRAM.Session.SessionTouchedLWire
import Computational.Proofs.WordRAM.Session.SessionTouchedLWireBase
import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFs
import Computational.Proofs.WordRAM.Session.SpkEpoch0Side
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.WireSurjIso
import Mathlib.Data.Nat.Log

/-!
# Unconditional `#22` Slice `s2` `slotSaltRed` & `slotWireRed` Banked Phase Specs (`BankedSessionSpecsS2Adv1SlotSW`)

**Not trusted.** Discharges the `SessionRedsPhaseSpecs.{slotSaltRed, slotWireRed}` fields
(`BankedSessionSpecs.lean:1298-1324`) for `(dynSessionRAMRedsTight …).fs.{slotSaltRed, slotWireRed}`
across all `m < 2 * (fsQ q + maxForwardJumps + 2)` with zero open obligations and zero
`Fits w (qep + 1)` hypothesis:

1. **`dynFsSlotSaltRed_sessAdv1Spec_at` & `dynFsSlotSaltRed_sessAdv1Spec`**: proves `SessAdv1Spec`
   on `SlotG Pt ℓ → SlotG Pt ℓ` at `sessPhaseTimeSlot` and `ratchetFsAdapterBudgetN (fsQ q) (qep + 1)`.
2. **`dynFsSlotWireRed_sessAdv1Spec_at` & `dynFsSlotWireRed_sessAdv1Spec`**: proves `SessAdv1Spec`
   on `SlotG Pt ℓ → SlotG Pt ℓ` at `sessPhaseTimeSlot` and `ratchetFsAdapterBudgetN (fsQ q) (qep + 1)`.
3. **Closed `0`-hypothesis Regime A (`w = 64, ℓ = 999999, n = 2 ^ 20, qep = 105, q = 100`) &
   wide-word Regime B (`w = 192, ℓ = 999999, n = 2 ^ 130, qep = 2 ^ 30 + 5, q = 2 ^ 30`, zero
   `ramWireMax`) witnesses** at both `BitVec 256` and ground `X25519Pt` (`realPEParams`, `x25519Dh`)
   for both `slotSaltRed` and `slotWireRed`.

LEAVES: `#22` (`TCH-2` Session `s2` `slotSaltRed` & `slotWireRed`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.AEAD.Costed (lctTy saltWireOps saltWireSig slotAdTy slotOtccaIface)
open CryptoGames.CBC (Plain nBlocks)
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD.Thm5 (isLookaheadHop)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Dh x25519EncPt x25519EncT)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 dummyKey)
open CryptoGames.Ratchet.LibsignalInst.Costed (decKE decRE emptySaltSlotStE encKE encRE eqADE eqCE
  eqChalSomeE eqSaltE isSlotChalSaltE isSomeE leE orE ostTy otImplDecC otImplEncC querySlotDecC
  querySlotEncC saltOfE saltSlotStTy sampleSlotIdealC sampleSlotMsgKeyC sampleSlotSeedC slotKeyOfC
  slotRedDecC slotRedEncC slotRedHandleC slotSaltDecC slotSaltEncC slotSaltInitC slotSaltRedProg
  slotWireRedProg)
open CryptoVerification.E2E (Bytes idsOf ratchetFsAdapterBudgetN)
open CryptoVerification.E2E.Abstract (instBitCodecX25519PtAbstract instInhabitedX25519PtAbstract
  sessionWireMin)
open CryptoVerification.E2E.RAM (PtPrfG SessPrimArgs SlotG fsQ gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.SignalSession (realPEParams)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer OracleRangeCodec RAMMacros
  RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt ansBudgetSum stepFuel)
open MainSecurity.RAMBound (nativeWire)
open ReductionDsl (AtomicBaseUnif AtomicPureOp AtomicSort AtomicSymOp B BV128 BV256 Comp
  CostedReduction Env Expr IdKey Iface OTCCATag Ops PlainT Sig Ty U64 UniformSamplerTag Var
  atomicFsOps atomicPureOps atomicSig bits derivedMsgKeysT extractPtPrfBaseIface liftRen slotAdOfV
  slotAdT slotAdV slotOtccaCodec slotOtccaTargetIface toLEBytes wireSaltCtOfV wireSaltCtT
  wireSaltCtV wireSignalHdrT)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1SlotSW

open Computational.Proofs.LibsignalCli.ConcreteX25519Group (x25519DecT_x25519EncT)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_unit_length
  lawfulBitCodec_bitVec)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.FsAtomicBounds (bits_le_qR_add_15 compCostBoundUB
  compCostBound_le_UB exprCostBoundUB slotRedHandleC_cost_le slotSaltDecC_cost_le
  slotSaltEncC_cost_le slotSwQC slotSwQueryMacro_cost_le slotSwSC slotSwSampMacro_cost_le swOpCU
  swOpMacro_cost_le)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst fsSlotSaltRedAtomic
  fsSlotWireRedAtomic slotSwMacroBundle swBaseTy swOpMacro)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle castHandle compCostBound
  compWkTop1 compilePureComp compilePureComp_cost_le compilePureExpr compilePureRed exprCostBound
  mapPureCtx mapPureVar)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKDecExpr aeadKEncExpr aeadRDecExpr
  aeadREncExpr clampedProtoSignalCodec eqFig8PubAdExpr eqLpubExpr eqPlainExpr eqSaltExpr
  eqSlotAdExpr eqWireSaltCtExpr eqWireSignalHdrExpr exprWkTop1 fitPlainExpr idKeyLitExpr
  lHeaderExpr lIdsExpr opPtEncPk opPure opSym optBytesEqExpr optPtEqExpr pkLitExpr
  saltOfSlotAdExpr sampleIdealComp sampleMsgKeyComp sampleU64Comp signalEncodeSerOnlyExpr)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Comp.inlR_queries OpQTbl RestQ TEmbed
  guardQ inlRed liftC liftE liftRed qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_option_none_len
  encode_option_some_len encode_sum_inl_len encode_sum_inr_len shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Compile.CanonQueries (GenCanonC)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (compReq_le_nodes exprReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueriesIn.mono)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB compQFit)
open Computational.Proofs.WordRAM.Compile.ExprCompile (compileExpr exprExtra exprLen exprReq)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (asmExtCodeC concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll gsupp_finite_of_ansFinite)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (encode_bytes_length)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  numRegs opFitsK wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (queriesIn_inlR queriesIn_liftC)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InOK LayoutOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queriesIn_reSampC queries_reSampC reSampC
  reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_bitCodecPt lawful_publicKey
  lawful_slotG_domain)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainStages (PhaseQSpec StagePhaseQBound
  stageQBufOKWhere)
open Computational.Proofs.WordRAM.Link.BankedChainStep (PassAInMode)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (slotOtccaCod_adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.Session.BankedRegimeS2Adv1Core (compFitsW_dynFinishWrap
  compFitsW_dynHandleWrap compFitsW_dynInitWrap compOpWeight compOpWeight_compilePureComp_le
  compOpWeight_reSampC compQFit_dynFinishWrap compQFit_dynHandleWrap compQFit_dynInitWrap
  compQFit_mono compQFit_of_queriesIn_shared compXBSum_dynHandleWrap compXBSum_of_comp_eq
  compXBSum_sampleIdealComp_generic costedRed_heq_parts dynFinishWrap dynHandleWrap dynInitWrap
  dynWrap_cost_nodes_queries exactX_dynFinishWrap_le exactX_dynHandleWrap_le exactX_dynInitWrap_le
  exprOpWeight fsSlot_total_time_le_shared fsTblAdv_postE_renameM liftC_noStbl_queries_inl_le
  liftC_queries_game_eq liftE_of_qFree_eq mem_gsupp_dynHandleWrap mem_gsupp_dynInitWrap
  mem_gsupp_wireEval_congr natFieldsFit_slot_of_natFit60 noLIdsC_compilePureComp_of
  postStep_of_slotRespOK_shared queriesIn_isLeft_of_fsPadSmallTag queries_congr_wQ
  queries_renameM_eq sessAllPrimCap_eq_local shortAnsNonemptyAt_sum_default
  slotLiftC_sampleU64Comp_ok_shared slotLiftE_sampleIdeal_tail_ok_shared srcCompOpB)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessAdv1Spec
  sessAdv1Spec_hQOutSem_of_qGame_le sessAllPrimCap sessPhaseTimeSlot sessQueryMaxFs
  sessQueryMaxSlot sessSlotAnsCap sessSlotAnsCap_pos sessSlotQPred
  shortAnsNonemptyAt_sessAllPrimCap)
open Computational.Proofs.WordRAM.Session.AutoSessBankedS2Core (compXBSum_of_compXB noLIdsE_liftStaticE
  noLIdsC_liftStaticC noLIdsE_renameM noLIdsC_renameM wkBotVar_cons_eq_liftRen
  elimDynExpr_liftStaticE elimDynComp_liftStaticC noLIdsC_reSampC inlR_renameM_comm
  liftBotRen liftBotRen_botVar liftBotRen_wkBotVar liftBotRen_succ liftBotRen_liftRen
  liftBotRen_liftRen_eq elimDynExpr_renameM elimDynComp_renameM
  exprNodes_elimDyn_compilePureExpr_le tightENP_elimDyn_of_exprNoOp
  tightEN_elimDyn_compilePureExpr_le tightCN_elimDyn_compilePureComp_le
  swOpBExt swOpNExt swOpMacroExt_tightEN_le swOpMacroExt_exprNodes_le
  bits_div_256_of_fits_local bytesLen32_op_ok_local bytesTake32_op_ok_local
  bv256Lit0_op_ok_local slotLiftE_signalEncodeSerOnlyExpr_ok_local)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Base (dynFsSlotSaltRed_fsPreSmall
  dynFsSlotWireRed_fsPreSmall fsLiftRest1_reSampR_small_and_ops fsPadSmallTag fsPadSmallTag_isLeft)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Canon (asmCompileComp_canonSum_on
  shortAnsAt_to_fsSlotPadA slotOtccaQC_canonOn stageQBufOKWhereLocal stageQBufOKWhere_of_fsPad)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1PhaseCore (
  dynFsSlot1_phases_closed fsSlotActualXF fsSlotActualXI fsSlotActualXS fsSlotTightDelta
  fsSlotTight_bank_and_fits fsSlot_wPrimExtra_sum_le mul_1536_wtStageExtra_le_slotOtccaQC_XQ)
open Computational.Proofs.WordRAM.Session.DynFsCompiledRedsStatic (dynFsCompiledReds_static)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT PureOpLift appendEnv botVar defaultIdKey
  defaultIdOf dynExtOps dynIdKeyE dynInTy dynPartyIdKeyE elimDynComp elimDynExpr elimDynRed
  instDynComp instDynExpr instDynRed liftC_elimDynComp_queries_eq liftStaticC liftStaticE noLIdsC
  noLIdsE pureOpLiftFs ren2 ren3 wkBotVar)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (aeadKDecExprExt aeadKEncExprExt
  aeadRDecExprExt aeadREncExprExt dynFsSlotSaltRed dynFsSlotSaltRedExt dynFsSlotSaltRedExt_inst_fs
  dynFsSlotSaltRedR_ops dynFsSlotWireRed dynFsSlotWireRedExt dynFsSlotWireRedExt_inst_fs
  dynFsSlotWireRedR_ops fsSlotSaltRedAtomicExt fsSlotWireRedAtomicExt liftStaticRed
  slotSwMacroBundleExt swOpMacroExt swOpsOf)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFig8XS dynFsCompileCodeInst
  dynFsCompiledReds dynFsSlotCC dynOneStageGameCodecCode)
open Computational.Proofs.WordRAM.Session.DynSessionRAMRedsTightStatic (SessStaticOK)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynHop2CoinParamsTight
  dynHop2PtPrfParamsTight dynSessionRAMRedsTight)
open Computational.Proofs.WordRAM.Session.ElimDynTransfer (compFitsW_liftC_elimDynComp
  exactX_liftC_elimDynComp_le)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (compFitsW_inlR_iff
  compFitsW_renameM_iff compNodes_inlR compNodes_renameM compQFit_inlR_iff compQFit_renameM_iff
  cost_inlR exactX_inlR_eq exactX_renameM_eq gsupp_inlR_eq reSampC_elimDynComp reSampC_instDynComp
  reSampC_renameM reSampR_elimDynRed wireEval_renameM_eq)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (compNodes_liftC_elimDynComp_le
  compQFit_liftC_elimDynComp_iff cost_liftC_elimDynComp_le maxLIdsC maxLIdsC_eq_zero_of_noLIds
  pureOpEmbFs wireEval_liftC_elimDynComp_eq)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsLiftRest1 fsPadIface fsPadSurj fsTblAdv)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsDst fsFB fsHB fsOtherTD fsOtherTS
  fsOtherXMax fsPrimAnsCap fsSlotAnsCap slotOtccaQC)
open Computational.Proofs.WordRAM.Session.FsExtCode (fsAdvSampCode fsAdvSampCode_R fsAdvSampCode_ok35
  fsEMF0 fsOpB)
open Computational.Proofs.WordRAM.Session.FsIterSum (CompXBSum compXBSum_sampleIdealBlocksC envRen
  sampleIdealBlocksC sampleIdealBlocksC_gsupp_len)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (slotRTSer slotRTSer_bits_inl
  slotRTSer_bits_inr)
open Computational.Proofs.WordRAM.Session.FsReSamp (fsSampFn liftC_reSampC_cost slotOtccaTargetIfaceR
  slotOtccaWireSurjR)
open Computational.Proofs.WordRAM.Session.FsSim1Inst (encode_vec8_length inOK_of_len_le_slot
  nativeWire_decodeOut slotG_range_lawful)
open Computational.Proofs.WordRAM.Session.FsSim2Ops (bindSumBound compXBSum_bind_of_finite)
open Computational.Proofs.WordRAM.Session.FsSimBase (fsSlotPadA padDomCodec padPairCodec
  redQueriesIn_liftRestRed_isLeft slotG_sigma_split)
open Computational.Proofs.WordRAM.Session.FsSimSlotAeadOps (slotLiftE_aeadKDecExpr_ok
  slotLiftE_aeadKEncExpr_ok slotLiftE_aeadRDecExpr_ok slotLiftE_lHeaderExpr_ok
  slotLiftE_signalMsgEncode)
open Computational.Proofs.WordRAM.Session.FsSimSlotBase (ChalBound SlotAdBound SlotRespOK
  WireSaltCtBound encode_wireSaltCtOfV_len exactX_le_dynX_slot fits_bytes_of_len fits_of_lt_2p64
  fits_opFitsK_of_headroom fsEMF_extR7 fsTbl_postE_nodes layoutOK_of_compReq_le
  sessOK_caseSum_max sessOK_ite_max slotAdBound_of_enc_len slotE slotEC slotEC_extRC7
  slotEC_sampX_eq slotE_opX_le slotLiftC slotLiftE slotPadA_gsuppFinite slotPadI
  slotQueryFit_enc_bound slotRTSer_time_le slotSiteD valFitsW_bv128 valFitsW_bv256 valFitsW_idKey
  valFitsW_slotQenc valFitsW_u64)
open Computational.Proofs.WordRAM.Session.FsSimSlotOps (fsTbl_postE_renameM idKeyLitExpr_ok
  liftC_renameM qFree_idKeyLitExpr qFree_pkLitExpr qFree_renameM qFree_saltOfSlotAdExpr
  sessOK_wkTop1 slotLiftC_renameM slotLiftE_letE_eq slotLiftE_pair slotLiftE_renameM
  slotLiftE_ret_of_qFree wkTop1Ren)
open Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst (atomicFsOps_cost_pos
  compNodes_liftC_le_tightCN exprNoOp exprNodes_renameM' fsTblAdv_postLe slotSwQB
  slotSwQueryMacro_tightCN_le slotSwSB slotSwSampMacro_tightCN_le srcExprN srcTightCN srcTightEN
  swOpB swOpMacro_exprNodes_le swOpMacro_tightEN_le swOpN tightCN tightCN_compilePureComp_le
  tightCN_reSampC tightCN_renameM tightEN tightENP tightENP_fst_le tightENP_renameM)
open Computational.Proofs.WordRAM.Session.FsSimSlotStep (OstSlotOK SaltSlotOK SlotSaltReach
  SlotWireReach chalBound_some_of_enc compile_eqSaltE_ok compile_isSlotChalSaltE_ok
  enc_opt_len_le_of_wireSaltCtBound env_get_succ env_get_zero qFree_compile_eqChalSomeE
  qFree_compile_eqSaltE qFree_compile_isSlotChalSaltE qFree_compile_saltOfE saltSlotOK_mono
  saltSlotStAT sessOK_of_cm_eq sessOK_of_eq sessOK_of_opq sessOK_to_opq slotCompileC slotCompileE
  slotCompileE_bool slotCompileE_fst slotCompileE_ite slotCompileE_not slotCompileE_snd
  slotCompileE_var slotLiftCOpq slotLiftC_bind_eq
  slotLiftC_caseOpt_qFree slotLiftC_caseSum_qFree slotLiftC_compWkTop1 slotLiftC_ite_qFree
  slotLiftC_ite_sessOK slotLiftC_otImplEncC_ok slotLiftC_querySlotDecC_ok slotLiftC_querySlotEncC_ok
  slotLiftC_ret_eq slotLiftC_slotKeyOfC_ok slotLiftC_slotRedEncC_ok
  slotLiftC_slotSaltEncC_false_ok slotLiftC_slotSaltInitC_ok slotLiftE_compile_eqChalSomeE_ok
  slotLiftE_or_sessOK slotLiftE_wkTop1)
open Computational.Proofs.WordRAM.Session.FsSimSlotWireInst (slotWire_step_runtime)
open Computational.Proofs.WordRAM.Session.FsSliceInst (fits_fsPrimAnsCap fits_fsSlotAnsCap)
open Computational.Proofs.WordRAM.Session.FsWireSurj (slotAdOfV_slotAdV wireSaltCtOfV_wireSaltCtV)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessSendMaxSlot slotQueryFit)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.SessionTouchedClose (compileExpr_fsEMF97_okT)
open Computational.Proofs.WordRAM.Session.SessionTouchedLWire (RedGenOK1HTSum dynSlotWireRed_genHTSum)
open Computational.Proofs.WordRAM.Session.SessionTouchedLWireBase (compileComp_fsEMF97_okHTSum)
open Computational.Proofs.WordRAM.Session.SessionTouchedSliceFs (slotOtccaEC_extOKCHaltOn)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams)
open Computational.Proofs.WordRAM.Session.SpkEpoch0Side (e0_leafPremises_regimeA
  e0_leafPremises_regimeB)
open Computational.Proofs.WordRAM.Session.SpkExtCode (finishPCN handlePCN initPCN nativeRC)


/-! ## §0. Local Shorthands -/

private abbrev SWEmb (ℓ : ℕ) (Pt : Type) := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
private abbrev SWTbl (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] (C : Crypto) (encT : Pt → PublicKey) :=
  fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)
private abbrev SWOpq (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :=
  withOpQ (slotOtccaTargetIfaceR ℓ Pt w hw0) (SWEmb ℓ Pt) (SWTbl ℓ Pt C encT)
    (noStbl (slotOtccaTargetIfaceR ℓ Pt w hw0))
private abbrev SWRestAdv (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] (C : Crypto) (encT : Pt → PublicKey) :=
  ReductionDsl.OpQueryPad.padRestL ℓ Pt (SlotG Pt ℓ)
    (Computational.Proofs.WordRAM.Session.FsAssembly.fsCovAdv ℓ Pt C encT (SlotG Pt ℓ)).cov
private abbrev SWRestFs (ℓ : ℕ) (Pt : Type) :=
  ReductionDsl.OpQueryPad.padRestL ℓ Pt (SlotG Pt ℓ) ReductionDsl.OpQueryPad.fsCov
private abbrev SWExtRed (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto) (encT : Pt → PublicKey) :=
  CostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
    (SlotG Pt ℓ) (slotOtccaCodec ℓ Pt) .unit .unit .bool .bool
private abbrev SWPadRed (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :=
  CostedReduction (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0)
    (SlotG Pt ℓ) (slotOtccaCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool
private abbrev SWQ (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] := (slotOtccaCodec ℓ Pt).Q
private abbrev SWR (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] := (slotOtccaCodec ℓ Pt).R
private abbrev SWComp (ℓ : ℕ) (Pt : Type) [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :=
  Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
    (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
private abbrev SWSOK {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} :=
  SessOK (Γ := Γ) (t := t) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
    (slotSiteD ℓ Pt C encT w hw0 n)
private abbrev SWLiftCore {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) {Γ t}
    (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIfaceR ℓ Pt w hw0) Γ t) :=
  liftC (slotOtccaTargetIfaceR ℓ Pt w hw0) (SWEmb ℓ Pt) (SWTbl ℓ Pt C encT) (noStbl _) c
private abbrev SWLiftDynR {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (R0 : SWExtRed ℓ Pt C encT) :=
  fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    (elimDynRed (pureOpLiftFs ℓ Pt C encT) (reSampR (fsSampFn ℓ Pt w hw0) R0))
private abbrev SWWtPrim {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) : (slotPadI ℓ Pt C encT w hw0).Tag → ℕ
  | .inl (.inl _) => 1
  | _ => 0
private abbrev SWWtGame {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) : (slotPadI ℓ Pt C encT w hw0).Tag → ℕ
  | .inl (.inr (.inr _)) => 1
  | _ => 0
private abbrev SWQOk (ℓ n : ℕ) (Pt : Type) [BitCodec Pt] (t : (SlotG Pt ℓ).Domain) : Prop :=
  sessSlotQPred ℓ n t ∧ (BitCodec.encode t).length ≤ sessQueryMaxSlot ℓ n
private abbrev SWPostStep (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (t : (SlotG Pt ℓ).Domain) (outBits : List Bool) : Prop :=
  outBits.length ≤ sessSlotAnsCap ℓ t ∧
  BitCodec.encode (⟨t, (gameOf (SlotG Pt ℓ)).decR t outBits⟩ : Σ q', (SlotG Pt ℓ).Range q') =
    BitCodec.encode t ++ outBits

/-! ## §1. Structural Helpers: `noLIdsC`, `NoGameTag`, Wrappers, & `dynSlotSaltRed_genHTSum` -/

section StructuralHelpers

private theorem fsTblAdv_pure_none (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) {ιW : Type} (W : OracleSpec ιW) (p : ReductionDsl.AtomicPureOp) :
    (fsTblAdv ℓ Pt C encT W ((pureOpEmbFs ℓ Pt C encT).toOp p)).isSome = false := rfl

private theorem band_eq_true {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]; rfl

private def noIdsOfOp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] {C : Crypto} {encT : Pt → PublicKey} :
    (swOpsOf (Pt := Pt) ℓ C encT defaultIdOf).Op → Bool
  | .inr (.inr .idsOf) => false
  | _ => true

private theorem noLIdsE_swOpMacroExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey)
    (o : (swOpsOf (Pt := Pt) ℓ C encT defaultIdOf).Op) (ho : noIdsOfOp o = true) :
    noLIdsE (swOpMacroExt (Pt := Pt) ℓ C encT o) = true := by
  have hKE : noLIdsE (aeadKEncExprExt (Pt := Pt) ℓ C encT) = true := by
    dsimp only [aeadKEncExprExt, dynPartyIdKeyE, DynIdBase.dynIdKeyE]
    simp only [noLIdsE, noLIdsE_liftStaticE, Bool.and_self]
  have hKD : noLIdsE (aeadKDecExprExt (Pt := Pt) ℓ C encT) = true := by
    dsimp only [aeadKDecExprExt, dynPartyIdKeyE, DynIdBase.dynIdKeyE]
    simp only [noLIdsE, noLIdsE_liftStaticE, Bool.and_self]
  rcases o with (_ | _ | _ | _ | _ | _ | _) | ((_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _))
  · exact hKE
  · exact hKD
  · exact noLIdsE_liftStaticE _
  · exact noLIdsE_liftStaticE _
  · exact noLIdsE_liftStaticE _
  · exact noLIdsE_liftStaticE _
  · exact noLIdsE_liftStaticE _
  · dsimp only [swOpMacroExt, aeadREncExprExt, noLIdsE]
    exact band_eq_true (noLIdsE_liftStaticE _) (band_eq_true rfl ((noLIdsE_renameM _ _).trans hKE))
  · dsimp only [swOpMacroExt, aeadRDecExprExt, noLIdsE]
    exact band_eq_true (band_eq_true (noLIdsE_liftStaticE _)
      (band_eq_true (noLIdsE_liftStaticE _) (band_eq_true rfl ((noLIdsE_renameM _ _).trans hKD)))) rfl
  · exact noLIdsE_liftStaticE _
  · exact noLIdsE_liftStaticE _
  · exact noLIdsE_liftStaticE _
  · exact noLIdsE_liftStaticE _
  · exact noLIdsE_liftStaticE _
  · exact Bool.noConfusion ho
  · exact noLIdsE_liftStaticE _
  · exact noLIdsE_liftStaticE _
  · exact noLIdsE_liftStaticE _

private def swNoIdsE {S : Sig} {O : Ops S} (p : O.Op → Bool) : ∀ {Γ t}, Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op o a => p o && swNoIdsE p a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
    swNoIdsE p a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .letE a b | _, _, .findB _ a b | _, _, .anyB _ a b
  | _, _, .mapB _ a b => swNoIdsE p a && swNoIdsE p b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => swNoIdsE p c && swNoIdsE p a && swNoIdsE p b

private def swNoIdsC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (p : O.Op → Bool) : ∀ {Γ t}, Comp O I Γ t → Bool
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => swNoIdsE p e
  | _, _, .bind c k => swNoIdsC p c && swNoIdsC p k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
    swNoIdsE p b && swNoIdsC p c && swNoIdsC p d
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
    swNoIdsE p e && swNoIdsC p b
  | _, _, .consumeFirstM _ l c m => swNoIdsE p l && swNoIdsC p c && swNoIdsE p m
  | _, _, .foldM _ l z f => swNoIdsE p l && swNoIdsE p z && swNoIdsC p f

private theorem swNoIdsE_sound {S : Sig} {O : Ops S} (p : O.Op → Bool) :
    ∀ {Γ t} (e : Expr O Γ t), swNoIdsE p e = true → ExprOps (fun o => p o = true) e := by
  intro Γ t e h; induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op _ _ ih => simp only [swNoIdsE, Bool.and_eq_true] at h; exact ⟨h.1, ih h.2⟩
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih h
  | ite _ _ _ i1 i2 i3 | caseOpt _ _ _ i1 i2 i3 | caseSum _ _ _ i1 i2 i3
  | tset _ _ _ i1 i2 i3 | foldrB _ _ _ _ i1 i2 i3 =>
      simp only [swNoIdsE, Bool.and_eq_true] at h; exact ⟨i1 h.1.1, i2 h.1.2, i3 h.2⟩
  | add _ _ i1 i2 | sub _ _ i1 i2 | lt _ _ i1 i2 | eqN _ _ i1 i2 | and _ _ i1 i2
  | pair _ _ i1 i2 | letE _ _ i1 i2 | cons _ _ i1 i2 | take _ _ i1 i2
  | appendL _ _ _ i1 i2 | tget _ _ i1 i2 | findB _ _ _ i1 i2 | anyB _ _ _ i1 i2
  | mapB _ _ _ i1 i2 =>
      simp only [swNoIdsE, Bool.and_eq_true] at h; exact ⟨i1 h.1, i2 h.2⟩

private theorem swNoIdsC_sound {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (p : O.Op → Bool) :
    ∀ {Γ t} (c : Comp O I Γ t), swNoIdsC p c = true → CompOps (fun o => p o = true) c := by
  intro Γ t c h; induction c with
  | ret e | sample _ e | query _ e => exact swNoIdsE_sound p e h
  | bind _ _ i1 i2 => simp only [swNoIdsC, Bool.and_eq_true] at h; exact ⟨i1 h.1, i2 h.2⟩
  | ite b _ _ i1 i2 | caseOpt b _ _ i1 i2 | caseSum b _ _ i1 i2 =>
      simp only [swNoIdsC, Bool.and_eq_true] at h
      exact ⟨swNoIdsE_sound p b h.1.1, i1 h.1.2, i2 h.2⟩
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      simp only [swNoIdsC, Bool.and_eq_true] at h; exact ⟨swNoIdsE_sound p e h.1, ih h.2⟩
  | consumeFirstM _ l _ m ih =>
      simp only [swNoIdsC, Bool.and_eq_true] at h
      exact ⟨swNoIdsE_sound p l h.1.1, ih h.1.2, swNoIdsE_sound p m h.2⟩
  | foldM _ l z _ ih =>
      simp only [swNoIdsC, Bool.and_eq_true] at h
      exact ⟨swNoIdsE_sound p l h.1.1, swNoIdsE_sound p z h.1.2, ih h.2⟩

private theorem maxLIdsC_reSampC_slotSw_b {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ t} (c : Comp (swOpsOf (Pt := Pt) ℓ C encT defaultIdOf) _ Γ t)
    (hc : swNoIdsC noIdsOfOp c = true := by rfl) :
    maxLIdsC (reSampC (fsSampFn ℓ Pt w hw0)
      (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) c)) = 0 := by
  apply maxLIdsC_eq_zero_of_noLIds; rw [noLIdsC_reSampC]
  exact noLIdsC_compilePureComp_of (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
    (fun o => noIdsOfOp o = true) (noLIdsE_swOpMacroExt C encT)
    (fun _ => noLIdsC_liftStaticC _) (fun _ => noLIdsC_liftStaticC _) c
    (swNoIdsC_sound noIdsOfOp c hc)

private def NoGameTag (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) :
    (slotPadI ℓ Pt C encT w hw0).Tag → Prop :=
  fun g => g.isLeft = true ∧ match g with | .inl (.inr (.inr _)) => False | _ => True

private theorem exprOps_true_local {S : Sig} {O : Ops S} {P : O.Op → Prop} (hP : ∀ o, P o) :
    ∀ {Γ t} (e : Expr O Γ t), ExprOps P e := by
  intro Γ t e; induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op o _ ih => exact ⟨hP o, ih⟩
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih
  | ite _ _ _ i1 i2 i3 | caseOpt _ _ _ i1 i2 i3 | caseSum _ _ _ i1 i2 i3
  | foldrB _ _ _ _ i1 i2 i3 | tset _ _ _ i1 i2 i3 => exact ⟨i1, i2, i3⟩
  | _ => exact ⟨‹_›, ‹_›⟩

private theorem compOps_true_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {P : O.Op → Prop} (hP : ∀ o, P o) :
    ∀ {Γ t} (c : Comp O I Γ t), CompOps P c := by
  intro Γ t c; induction c with
  | ret e | sample _ e | query _ e => exact exprOps_true_local hP e
  | bind _ _ i1 i2 => exact ⟨i1, i2⟩
  | ite b _ _ i1 i2 | caseOpt b _ _ i1 i2 | caseSum b _ _ i1 i2 => exact ⟨exprOps_true_local hP b, i1, i2⟩
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih => exact ⟨exprOps_true_local hP e, ih⟩
  | consumeFirstM _ l _ m ih => exact ⟨exprOps_true_local hP l, ih, exprOps_true_local hP m⟩
  | foldM _ l z _ ih => exact ⟨exprOps_true_local hP l, exprOps_true_local hP z, ih⟩

private theorem queriesIn_noGame_slotLiftC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t)
    (hc : QueriesIn (fun _ => False) c) :
    QueriesIn (NoGameTag ℓ Pt C encT w hw0) (slotLiftC hw0 C encT c) := by
  dsimp only [slotLiftC, slotOtccaTargetIfaceR]
  refine (queriesIn_inlR _ _ _).mpr ?_
  have hr : QueriesIn (I := reSampI (slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
      (fun _ => False) (reSampC (fsSampFn ℓ Pt w hw0) c) :=
    (queriesIn_reSampC (I := slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0) _ c).mpr hc
  exact queriesIn_liftC (fun _ hs => Bool.noConfusion hs) _
    (compOps_true_local (fun _ _ => ⟨rfl, trivial⟩) _)
    (QueriesIn.mono (fun _ (h : False) => h.elim) _ hr)

private def srcGameQ {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ t}, Comp O I Γ t → ℕ
  | _, _, .ret _ | _, _, .sample _ _ => 0
  | _, _, .query _ _ => 1
  | _, _, .bind c k => srcGameQ c + srcGameQ k
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => max (srcGameQ c) (srcGameQ d)
  | _, _, .iter n _ b | _, _, .findM n _ b | _, _, .anyM n _ b | _, _, .mapM n _ b
  | _, _, .consumeFirstM n _ b _ | _, _, .foldM n _ _ b => n * srcGameQ b

private theorem compilePureComp_queries_le_srcGameQ {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂)
    (hsmp : ∀ s, (M.sampMacro s).queries (fun _ => 1) (fun _ => 0) = 0)
    (hqry : ∀ g, (M.queryMacro g).queries (fun _ => 1) (fun _ => 0) ≤ 1) :
    ∀ {Γ t} (c : Comp O₁ I₁ Γ t),
      (compilePureComp M c).queries (fun _ => 1) (fun _ => 0) ≤ srcGameQ c := by
  intro Γ t c; induction c with
  | ret _ => exact le_rfl
  | sample s _ =>
      dsimp only [compilePureComp, srcGameQ, compWkTop1, Comp.queries]
      rw [queries_renameM_eq, hsmp s]
  | query g _ =>
      dsimp only [compilePureComp, srcGameQ, compWkTop1, Comp.queries]
      rw [queries_renameM_eq, Nat.zero_add]; exact hqry g
  | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
      dsimp only [compilePureComp, srcGameQ, Comp.queries]; clear * - i1 i2; bound_solve
  | iter n _ _ ih | findM n _ _ ih | anyM n _ _ ih | mapM n _ _ ih
  | consumeFirstM n _ _ _ ih | foldM n _ _ _ ih =>
      dsimp only [compilePureComp, srcGameQ, Comp.queries]; exact Nat.mul_le_mul_left n ih

private def nonPureFsOpW (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey) :
    (atomicFsOps ℓ Pt C encT).Op → ℕ
  | .inl _ => 0
  | .inr _ => 1

private def swOpQB :
    (CryptoGames.OTCCA.Costed.OtccaOp ⊕
      (CryptoGames.OTCCA.Costed.OtccaOp ⊕ CryptoGames.AEAD.Costed.WireOp)) → ℕ
  | .inl .enc | .inl .dec | .inr (.inl .enc) | .inr (.inl .dec) => 4
  | .inl .eqAD | .inr (.inl .eqAD) => 2
  | .inr (.inr .hdrOf) => 1
  | _ => 0

private def slotSwSampQB : (Unit ⊕ UniformSamplerTag Bool) → ℕ | .inl () => 2 | .inr _ => 0

private theorem swOpMacro_exprOpWeight_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    ∀ o, exprOpWeight (nonPureFsOpW ℓ Pt C encT)
      (swOpMacro (Pt := Pt) C ℓ encT idOf o) ≤ swOpQB o := by
  intro o
  rcases o with (_ | _ | _ | _ | _ | _ | _) | ((_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _)) <;>
  · simp only [swOpMacro, swOpQB, aeadKEncExpr, aeadKDecExpr, aeadREncExpr, aeadRDecExpr,
      eqSlotAdExpr, eqFig8PubAdExpr, optPtEqExpr, eqLpubExpr, eqPlainExpr, eqWireSaltCtExpr,
      eqSaltExpr, lIdsExpr, lHeaderExpr, eqWireSignalHdrExpr, fitPlainExpr, pkLitExpr,
      idKeyLitExpr, saltOfSlotAdExpr, optBytesEqExpr, exprWkTop1, Expr.renameM,
      opSym, opPure, opPtEncPk, exprOpWeight, nonPureFsOpW]; omega

private theorem slotSwSampMacro_compOpWeight_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    ∀ s : (slotOtccaIface (Pt := Pt) C clampedProtoSignalCodec ℓ encT 1).smp.Samp,
      compOpWeight (nonPureFsOpW ℓ Pt C encT)
        ((slotSwMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s) ≤ slotSwSampQB s
  | .inl () => by
      dsimp only [slotSwMacroBundle, slotSwSampQB, sampleIdealComp, sampleIdealBlocksC,
        sampleU64Comp, exprWkTop1, Expr.wkTop1]
      simp only [compOpWeight, exprOpWeight, Expr.renameM, lHeaderExpr, saltOfSlotAdExpr, pkLitExpr,
        signalEncodeSerOnlyExpr, idKeyLitExpr, opPure, opPtEncPk, opSym, nonPureFsOpW,
        Nat.add_zero, Nat.mul_zero]; omega
  | .inr .bool | .inr (.index _) | .inr (.base true) | .inr (.base false) => le_rfl

private theorem slotSwSampMacro_queries_zero {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    ∀ s : (slotOtccaIface (Pt := Pt) C clampedProtoSignalCodec ℓ encT 1).smp.Samp,
      ((slotSwMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s).queries
        (fun _ => 1) (fun _ => 0) = 0
  | .inl () => by
      dsimp only [slotSwMacroBundle, sampleIdealComp, sampleU64Comp, Comp.queries]
      simp only [Nat.mul_zero, Nat.add_zero]
  | .inr .bool | .inr (.index _) | .inr (.base true) | .inr (.base false) => rfl

private def slotDynLiftC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ r} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ r) :
    Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) (Γ ++ [IdsT ℓ Pt]) r :=
  Comp.inlR _ _ (SWLiftCore hw0 C encT
    (elimDynComp (pureOpLiftFs ℓ Pt C encT) (reSampC (fsSampFn ℓ Pt w hw0) c)))

private theorem fsLiftRest1_elimDynRed_phases {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (R0 : SWExtRed ℓ Pt C encT) :
    (SWLiftDynR hw0 C encT R0).init = dynInitWrap (slotDynLiftC hw0 C encT R0.init) ∧
    (SWLiftDynR hw0 C encT R0).handle = dynHandleWrap (slotDynLiftC hw0 C encT R0.handle) ∧
    (SWLiftDynR hw0 C encT R0).finish = dynFinishWrap (slotDynLiftC hw0 C encT R0.finish) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · dsimp only [SWLiftDynR, slotDynLiftC, SWLiftCore, fsLiftRest1, liftRestRed, liftRed, inlRed,
      elimDynRed, reSampR, dynInitWrap, dynHandleWrap, dynFinishWrap, liftC, liftE, guardQ, qFree,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3]
    simp only [Bool.and_self, ↓reduceIte, Comp.inlR]
    rw [liftC_renameM _ _ _ _ (fsTblAdv_postE_renameM ℓ Pt C encT (SlotG Pt ℓ)),
      inlR_renameM_comm]; rfl

private theorem liftC_reSampC_inst_cost {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey)
    {Γ t} (c₁ : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    (c₂ : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t)
    (hc : instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c₁ = c₂) :
    (SWLiftCore hw0 C encT (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB (reSampC (fsSampFn ℓ Pt w hw0) c₁))).cost =
    (liftC (slotOtccaTargetIface ℓ Pt) (SWEmb ℓ Pt) (SWTbl ℓ Pt C encT) (noStbl _) c₂).cost := by
  dsimp only [SWLiftCore, slotOtccaTargetIfaceR]; rw [← reSampC_instDynComp, hc]
  exact liftC_reSampC_cost (I := slotOtccaTargetIface ℓ Pt) (f := fsSampFn ℓ Pt w hw0)
    (E := SWEmb ℓ Pt) (tbl := SWTbl ℓ Pt C encT) c₂

private theorem liftC_reSampC_inst_cost_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey)
    {Γ t} (c₁ : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    (c₂ : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t)
    (hc : instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c₁ = c₂) :
    (SWLiftCore hw0 C encT (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB (reSampC (fsSampFn ℓ Pt w hw0) c₁))).cost ≤
    20 * c₂.cost + 20 := by
  rw [liftC_reSampC_inst_cost hw0 C encT idA idB c₁ c₂ hc]
  exact (Computational.Proofs.ReductionDsl.OpQuery.liftC_cost_le'
    (I := slotOtccaTargetIface ℓ Pt) (E := SWEmb ℓ Pt) (tbl := SWTbl ℓ Pt C encT) (stbl := noStbl _)
    (atomicFsOps_cost_pos C encT) (fsTblAdv_postLe C encT (SlotG Pt ℓ)) c₂).2.trans (Nat.le_add_right _ 20)

private theorem queries_swLiftDynR_phases {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (wt : (slotPadI ℓ Pt C encT w hw0).Tag → ℕ) (R0 : SWExtRed ℓ Pt C encT) :
    (SWLiftDynR hw0 C encT R0).init.queries wt (fun _ => 0) =
      (SWLiftCore hw0 C encT (elimDynComp (pureOpLiftFs ℓ Pt C encT) (reSampC (fsSampFn ℓ Pt w hw0) R0.init))).queries
        (fun g => wt (.inl g)) (fun _ => 0) ∧
    (SWLiftDynR hw0 C encT R0).handle.queries wt (fun _ => 0) =
      (SWLiftCore hw0 C encT (elimDynComp (pureOpLiftFs ℓ Pt C encT) (reSampC (fsSampFn ℓ Pt w hw0) R0.handle))).queries
        (fun g => wt (.inl g)) (fun _ => 0) ∧
    (SWLiftDynR hw0 C encT R0).finish.queries wt (fun _ => 0) =
      (SWLiftCore hw0 C encT (elimDynComp (pureOpLiftFs ℓ Pt C encT) (reSampC (fsSampFn ℓ Pt w hw0) R0.finish))).queries
        (fun g => wt (.inl g)) (fun _ => 0) := by
  have hp := fsLiftRest1_elimDynRed_phases hw0 C encT R0
  have hq := (dynWrap_cost_nodes_queries wt (slotDynLiftC hw0 C encT R0.init)
    (slotDynLiftC hw0 C encT R0.handle) (slotDynLiftC hw0 C encT R0.finish)).2.2
  refine ⟨?_, ?_, ?_⟩
  · exact (congrArg (fun c => c.queries wt (fun _ => 0)) hp.1).trans (hq.1.trans (Comp.inlR_queries _ _ _))
  · exact (congrArg (fun c => c.queries wt (fun _ => 0)) hp.2.1).trans (hq.2.1.trans (Comp.inlR_queries _ _ _))
  · exact (congrArg (fun c => c.queries wt (fun _ => 0)) hp.2.2).trans (hq.2.2.trans (Comp.inlR_queries _ _ _))

private theorem rDyn_queries_core_inl_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (id0 : IdentityKey)
    {Γ t} (wt : (SWOpq ℓ w Pt hw0 C encT).Tag → ℕ)
    (hwt_inl : ∀ x, wt (.inl x) = 1) (hwt_inr : ∀ g, wt (.inr (.inr g)) = 0)
    (c₁ : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    (c₂ : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t)
    (hc : instDynComp (pureOpLiftFs ℓ Pt C encT) id0 id0 c₁ = c₂) :
    (SWLiftCore hw0 C encT (elimDynComp (pureOpLiftFs ℓ Pt C encT)
      (reSampC (fsSampFn ℓ Pt w hw0) c₁))).queries wt (fun _ => 0) ≤
    compOpWeight (nonPureFsOpW ℓ Pt C encT) c₂ := by
  have hwPrim : ∀ o (h : (SWTbl ℓ Pt C encT o).isSome = true),
      wt (.inl ⟨o, h⟩) ≤ nonPureFsOpW ℓ Pt C encT o := by
    intro o h; rw [hwt_inl]; cases o with | inl _ => exact Bool.noConfusion h | inr _ => exact le_rfl
  rw [liftC_elimDynComp_queries_eq (pureOpLiftFs ℓ Pt C encT) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (SWEmb ℓ Pt) (SWTbl ℓ Pt C encT) (noStbl _) (fun _ => rfl) id0 id0 _ _
      (reSampC (fsSampFn ℓ Pt w hw0) c₁)]
  dsimp only [slotOtccaTargetIfaceR] at wt hwt_inl hwt_inr hwPrim ⊢
  rw [← reSampC_instDynComp, hc]
  exact (liftC_noStbl_queries_inl_le _ (SWEmb ℓ Pt) (SWTbl ℓ Pt C encT)
    (nonPureFsOpW ℓ Pt C encT) wt hwPrim hwt_inr _).trans_eq (compOpWeight_reSampC _ _ _)

private theorem rDyn_queries_core_game_eq {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (id0 : IdentityKey)
    {Γ t} (wt : (SWOpq ℓ w Pt hw0 C encT).Tag → ℕ)
    (hwt_inl : ∀ x, wt (.inl x) = 0) (hwt_game : ∀ g, wt (.inr (.inr g)) = 1)
    (c₁ : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    (c₂ : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t)
    (hc : instDynComp (pureOpLiftFs ℓ Pt C encT) id0 id0 c₁ = c₂) :
    (SWLiftCore hw0 C encT (elimDynComp (pureOpLiftFs ℓ Pt C encT)
      (reSampC (fsSampFn ℓ Pt w hw0) c₁))).queries wt (fun _ => 0) =
    c₂.queries (fun _ => 1) (fun _ => 0) := by
  rw [liftC_elimDynComp_queries_eq (pureOpLiftFs ℓ Pt C encT) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (SWEmb ℓ Pt) (SWTbl ℓ Pt C encT) (noStbl _) (fun _ => rfl) id0 id0 _ _
      (reSampC (fsSampFn ℓ Pt w hw0) c₁)]
  dsimp only [slotOtccaTargetIfaceR] at wt hwt_inl hwt_game ⊢
  rw [← reSampC_instDynComp, hc]
  exact (queries_congr_wQ
    (fun g => by rcases g with x | ⟨_, hs⟩ | g₀; exact hwt_inl x; exact nomatch hs; exact hwt_game g₀)
    _ _).trans
    ((liftC_queries_game_eq _ (SWEmb ℓ Pt) (SWTbl ℓ Pt C encT) _).trans
      (queries_reSampC (I := slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0)
        (fun _ => 1) (fun _ => 0) c₂))

private theorem slotDynLift_ite_qFree {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) {Γ r}
    (b : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ .bool)
    (c d : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ r)
    (hq : qFree (SWTbl ℓ Pt C encT) (elimDynExpr (pureOpLiftFs ℓ Pt C encT) b) = true) :
    slotDynLiftC hw0 C encT (.ite b c d) =
    .ite (elimDynExpr (pureOpLiftFs ℓ Pt C encT) b) (slotDynLiftC hw0 C encT c)
      (slotDynLiftC hw0 C encT d) := by
  dsimp only [slotDynLiftC, SWLiftCore, reSampC, elimDynComp, liftC]
  simp only [hq, ↓reduceIte]
  rfl

private theorem slotDynLift_bind {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) {Γ a r}
    (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ a)
    (k : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) (a :: Γ) r) :
    slotDynLiftC hw0 C encT (.bind c k) =
    .bind (slotDynLiftC hw0 C encT c) (slotDynLiftC hw0 C encT k) := rfl

private theorem slotDynLift_ret_qFree {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) {Γ r}
    (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ r)
    (hq : qFree (SWTbl ℓ Pt C encT) (elimDynExpr (pureOpLiftFs ℓ Pt C encT) e) = true) :
    slotDynLiftC hw0 C encT (Comp.ret (I := slotOtccaTargetIface ℓ Pt) e) =
    .ret (elimDynExpr (pureOpLiftFs ℓ Pt C encT) e) := by
  dsimp only [slotDynLiftC, SWLiftCore, reSampC, elimDynComp, liftC]
  rw [liftE_of_qFree_eq _ _ _ _ _ hq]; rfl

private theorem compNodes_elimDyn_slotSw_le {ℓ w : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ t} (c : Comp (swOpsOf (Pt := Pt) ℓ C encT defaultIdOf)
      (slotOtccaIface (Pt := Pt) C clampedProtoSignalCodec ℓ encT 1) Γ t) :
    compNodes (slotDynLiftC hw0 C encT (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) c)) ≤
    srcTightCN swOpBExt swOpNExt slotSwSB slotSwQB c := by
  let tbl := SWTbl ℓ Pt C encT
  dsimp only [slotDynLiftC, SWLiftCore]; rw [compNodes_inlR, ← reSampC_elimDynComp]
  refine (compNodes_liftC_le_tightCN _ _ tbl
    (fsTbl_postE_nodes (TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))) _).trans ?_
  rw [tightCN_reSampC]
  exact tightCN_elimDyn_compilePureComp_le (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) tbl
    swOpBExt swOpNExt slotSwSB slotSwQB (swOpMacroExt_tightEN_le C encT (SlotG Pt ℓ))
    (swOpMacroExt_exprNodes_le C encT)
    (fun s => by dsimp only [slotSwMacroBundleExt]; erw [elimDynComp_liftStaticC, tightCN_renameM tbl]; exact slotSwSampMacro_tightCN_le C encT defaultIdOf s)
    (fun g => by dsimp only [slotSwMacroBundleExt]; erw [elimDynComp_liftStaticC, tightCN_renameM tbl]; exact slotSwQueryMacro_tightCN_le C encT defaultIdOf g) c

private theorem slotSw_four_dyn_arms_nodes {ℓ w q m : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    let Γ_q := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]
    compNodes (slotDynLiftC hw0 C encT (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
      (slotRedEncC (slTy := ostTy (Pt := Pt) ℓ) (srTy := saltSlotStTy (Pt := Pt) ℓ)
        C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (m / 2)
        (fun {Γ} => otImplEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (Γ := Γ))
        (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false (fsQ q) (Γ := Γ))
        (Γ := Γ_q)))) ≤ 3500 ∧
    compNodes (slotDynLiftC hw0 C encT (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
      (slotRedDecC (slTy := ostTy (Pt := Pt) ℓ) (srTy := saltSlotStTy (Pt := Pt) ℓ)
        C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (m / 2)
        (fun {Γ} => otImplDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (Γ := Γ))
        (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false false (fsQ q) (Γ := Γ))
        (Γ := Γ_q)))) ≤ 3500 ∧
    compNodes (slotDynLiftC hw0 C encT (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
      (slotRedEncC (slTy := saltSlotStTy (Pt := Pt) ℓ) (srTy := saltSlotStTy (Pt := Pt) ℓ)
        C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (m / 2)
        (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false (fsQ q) (Γ := Γ))
        (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 true (fsQ q) (Γ := Γ))
        (Γ := Γ_q)))) ≤ 3500 ∧
    compNodes (slotDynLiftC hw0 C encT (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
      (slotRedDecC (slTy := saltSlotStTy (Pt := Pt) ℓ) (srTy := saltSlotStTy (Pt := Pt) ℓ)
        C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (m / 2)
        (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 true false (fsQ q) (Γ := Γ))
        (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false true (fsQ q) (Γ := Γ))
        (Γ := Γ_q)))) ≤ 3500 := by
  intro Γ_q
  refine ⟨(compNodes_elimDyn_slotSw_le hw0 C encT _).trans ?_,
    (compNodes_elimDyn_slotSw_le hw0 C encT _).trans ?_,
    (compNodes_elimDyn_slotSw_le hw0 C encT _).trans ?_,
    (compNodes_elimDyn_slotSw_le hw0 C encT _).trans ?_⟩ <;>
  · dsimp only [slotRedEncC, slotRedDecC, querySlotEncC, querySlotDecC, leE, isSlotChalSaltE,
      otImplEncC, otImplDecC, slotSaltEncC, slotSaltDecC, slotKeyOfC, sampleSlotMsgKeyC,
      sampleSlotIdealC, isSomeE, orE, eqChalSomeE, eqADE, eqCE, eqSaltE, saltOfE, encKE, decKE,
      encRE, decRE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
    simp only [Bool.false_eq_true, Bool.and_self, Bool.and_true, Bool.and_false, ↓reduceIte,
      srcTightCN, srcTightEN, exprNoOp, srcExprN, swOpBExt, swOpNExt, swOpB, slotSwSB, slotSwQB]
    omega

private theorem dynSlotSaltRed_genHTSum {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] (C : Crypto) (encT : Pt → PublicKey)
    (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp)) (hcapS : ∀ g₀, Fits w (fsSlotAnsCap ℓ g₀)) (m : ℕ) :
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) (slotOtccaWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) (slotOtccaWireSurjR ℓ Pt w hw0)
    let I_slot := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    ∀ (P : ∀ q' : (wireSpec I_slot).Domain, (wireSpec I_slot).Range q' → Prop)
      (_hPrim : ∀ o x r, P ⟨.inl (.inl o), x⟩ r → fsSlotPadA ℓ Pt C encT w hw0 n (.inl (.inl o)) x r)
      (_hSlot : ∀ g₀ x r, P ⟨.inl (.inr (.inr g₀)), x⟩ r → fsSlotPadA ℓ Pt C encT w hw0 n (.inl (.inr (.inr g₀))) x r),
      RedGenOK1HTSum P 35 w RAMMacros.none (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).slotSaltRed m).E
        ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).slotSaltRed m).EC
        (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
          (reSampR (fsSampFn ℓ Pt w hw0) (dynFsSlotSaltRed (Pt := Pt) ℓ C encT (fsQ q) m))) := by
  intro _ _ _ P hPrim hSlot
  have hEC := slotOtccaEC_extOKCHaltOn C encT hw0 hw hw192 hPtL hPt hcapP hcapS
    ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).slotSaltRed m).E P hPrim hSlot
  have hO := dynFsSlotSaltRedR_ops (Pt := Pt) ℓ C encT hw0 (fsQ q) m
  exact
    { init := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.1
        (redQueriesIn_liftRestRed_isLeft _ _ _ _ _).init
      handle := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.2.1
        (redQueriesIn_liftRestRed_isLeft _ _ _ _ _).handle
      finish := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.2.2
        (redQueriesIn_liftRestRed_isLeft _ _ _ _ _).finish }

end StructuralHelpers

/-! ## §2. Tight `capFs` `.dec` Bounds (`680 * n_red`), `PostStep`, & Outgoing `compQFit` -/

section TightDecAndQFit

private def capFs (ℓ n : ℕ) : ℕ := sessQueryMaxFs ℓ n + 2 ^ 16

private theorem capFs_le_sessQueryMaxSlot (ℓ n : ℕ) : capFs ℓ n ≤ sessQueryMaxSlot ℓ n := by
  dsimp only [capFs, sessQueryMaxFs, sessQueryMaxSlot, LinkSlices.sessQueryMaxSlot]; omega

private theorem slotPairFit_dec_bounds {Pt : Type} [BitCodec Pt] {ℓ n : ℕ}
    (a : ℕ × (CryptoGames.SM.Construction.Header Pt ×
      CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart))
    (c : LibsignalCiphertextWithSalt32) (hqP : sessSlotQPred ℓ n (.inr (a, c))) :
    SlotAdBound (ℓ := ℓ) (Pt := Pt) (capFs ℓ n) (slotAdV (ℓ := ℓ) (Pt := Pt) a) ∧
    WireSaltCtBound (ℓ := ℓ) (Pt := Pt) (capFs ℓ n) (wireSaltCtV (ℓ := ℓ) (Pt := Pt) c) ∧
    (BitCodec.encode (slotAdOfV (slotAdV (ℓ := ℓ) (Pt := Pt) a),
      wireSaltCtOfV (wireSaltCtV (ℓ := ℓ) (Pt := Pt) c))).length ≤ sessQueryMaxSlot ℓ n := by
  have hqf := hqP.1; have hpf := hqP.2.2
  dsimp only [BankedSessionSpecs.slotQueryFit] at hqf
  dsimp only [BankedSessionSpecs.slotPairFit] at hpf
  have hsum : (BitCodec.encode (Sum.inr (a, c) : (SlotG Pt ℓ).Domain)).length =
      1 + (BitCodec.encode (a, c)).length := encode_sum_inr_len _
  have had : SlotAdBound (ℓ := ℓ) (Pt := Pt) (capFs ℓ n) (slotAdV a) := by
    apply slotAdBound_of_enc_len; rw [slotAdOfV_slotAdV]; exact hpf.1
  have hct : WireSaltCtBound (ℓ := ℓ) (Pt := Pt) (capFs ℓ n) (wireSaltCtV c) := by
    have hc := encode_wireSaltCtOfV_len (ℓ := ℓ) (Pt := Pt) (wireSaltCtV (ℓ := ℓ) (Pt := Pt) c)
    rw [wireSaltCtOfV_wireSaltCtV] at hc
    have := hpf.2
    dsimp only [WireSaltCtBound, capFs]
    omega
  refine ⟨had, hct, ?_⟩; rw [slotAdOfV_slotAdV, wireSaltCtOfV_wireSaltCtV]; omega

private theorem qFree_aeadKDecExpr_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    qFree (SWTbl ℓ Pt C encT) (aeadKDecExpr ℓ Pt C encT idOf) = false :=
  (show ∀ a b c d e f : Bool, c = false → ((a && b) && (((c && d) && e) && f)) = false by
    rintro _ _ c _ _ _ rfl; simp) _ _ _ _ _ _ rfl

private theorem qFree_aeadRDecExpr_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    qFree (SWTbl ℓ Pt C encT) (aeadRDecExpr ℓ Pt C encT idOf) = false :=
  (show ∀ a b c d : Bool, b = false → ((a && (b && c)) && d) = false by
    rintro _ b _ _ rfl; simp) _ _ _ _ rfl

private theorem slotLiftC_slotSaltDecC_cap_ok {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (hPtLe : ptBitsOf Pt ≤ 512) (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (cap : ℕ) (hcap : cap ≤ LinkSlices.sessQueryMaxSlot ℓ n)
    (nf b : Bool) (qR bound : ℕ) (hqR : qR < 2 ^ 32) (hbound : bound + 1 < 2 ^ 32)
    {Γ : List (Ty (saltWireSig Pt ℓ))} :
    SWSOK (n := n) (t := .prod (.opt PlainT) (saltSlotStAT ℓ Pt)) hw0 C encT
      (fun ρ : Env (saltSlotStAT ℓ Pt :: .prod slotAdT wireSaltCtT :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) =>
        SaltSlotOK bound (envHd ρ) ∧
          SlotAdBound cap (envHd (envTl ρ)).1 ∧
          WireSaltCtBound cap (envHd (envTl ρ)).2)
      (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 nf b qR (Γ := Γ))))
      (fun _ y => SaltSlotOK (bound + 1) y.2) (340 * cap + 3000 * ℓ + qR * 2 ^ 16 + 2 ^ 28) := by
  let Γ_sw := saltSlotStTy (Pt := Pt) ℓ :: .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ
  let Γ₀ := saltSlotStAT ℓ Pt :: .prod slotAdT wireSaltCtT :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ
  let P0 : Env Γ₀ → Prop := fun ρ =>
    SaltSlotOK bound (envHd ρ) ∧
      SlotAdBound cap (envHd (envTl ρ)).1 ∧
      WireSaltCtBound cap (envHd (envTl ρ)).2
  let eqSaltTerm := slotCompileE C ℓ encT idOf (Γ := Γ_sw)
    (.not (eqSaltE C clampedProtoSignalCodec ℓ encT idOf 1
      (.snd (.snd (.var (.succ .zero))))
      (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ .zero))))))
  have hqSalt : qFree (SWTbl ℓ Pt C encT) eqSaltTerm = true := by
    dsimp only [eqSaltTerm, slotCompileE_not, qFree]
    exact qFree_compile_eqSaltE C encT idOf (Γ := Γ_sw) _ _ rfl (qFree_compile_saltOfE C encT idOf (Γ := Γ_sw) _ rfl)
  have hSaltCond : ∀ ρ : Env Γ₀, P0 ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) eqSaltTerm ρ ∧
        exprWork (slotE ℓ Pt C encT w).opX eqSaltTerm ρ ≤ 2 ^ 16 := fun ρ _ _ => by
    have h := compile_eqSaltE_ok hWin hℓ hW C encT idOf (Γ := Γ_sw)
      (.snd (.snd (.var (.succ .zero)))) (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ .zero))))
      ρ trivial ⟨trivial, trivial⟩
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    have h0 : exprWork (slotE ℓ Pt C encT w).opX (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
      (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ .zero))))) ρ = 0 := rfl
    have h1 : exprWork (slotE ℓ Pt C encT w).opX (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
      (.snd (.snd (.var (.succ .zero))))) ρ = 0 := rfl
    dsimp only [eqSaltTerm, slotCompileE_not, exprWork]; rw [h0, h1] at h2; omega
  have hRetNone : SWSOK (n := n) (t := .prod (.opt PlainT) (saltSlotStAT ℓ Pt)) hw0 C encT P0
      (slotLiftC hw0 C encT (.ret (.pair .none (.var .zero))))
      (fun _ y => SaltSlotOK (bound + 1) y.2) 0 :=
    SessOK.ret _ _ (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ hp _ => by simp only [Expr.eval, env_get_zero]; exact saltSlotOK_mono (Nat.le_succ _) hp.1)
      (fun _ _ _ => le_refl 0)
  let eqChE := eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1 (Γ := Γ_sw)
    (.fst (.var .zero)) (.fst (.var (.succ (.succ .zero)))) (.snd (.var (.succ (.succ .zero))))
  have hEqChal : SWSOK (n := n) (t := .bool) hw0 C encT P0
      (slotLiftE hw0 C encT (slotCompileE C ℓ encT idOf (Γ := Γ_sw) eqChE))
      (fun _ _ => True) (400 * ℓ + 2 ^ 26) :=
    slotLiftE_compile_eqChalSomeE_ok hWin hw0 hPtLe hPtEq hℓ hW C encT idOf (Γ := Γ_sw) _ _ _ rfl rfl rfl
      (fun ρ hp _ => ⟨trivial, rfl, by simp only [slotCompileE_fst, slotCompileE_var,
        mapPureVar, Expr.eval, env_get_zero]; exact hp.1.1⟩)
      (fun ρ _ hp _ => by
        simp only [slotCompileE_fst, slotCompileE_snd, slotCompileE_var, mapPureVar, Expr.eval,
          env_get_succ, env_get_zero]
        exact ⟨trivial, rfl, ⟨hp.2.1.1.trans hcap, fun ad had => (hp.2.1.2 ad had).trans hcap⟩, trivial, rfl, le_trans hp.2.2 hcap⟩)
  let Γ_dec := .prod (.base .msgKey) (saltSlotStTy (Pt := Pt) ℓ) :: .base .salt :: Γ_sw
  let bodyC : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ₀ (.prod (.opt PlainT) (saltSlotStAT ℓ Pt)) :=
    .bind (.ret (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
        (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ .zero))))))
      (.bind (slotCompileC C ℓ encT idOf
          (slotKeyOfC C clampedProtoSignalCodec ℓ encT idOf 1 1 qR (Γ := .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ)))
        (.ret (.pair (slotCompileE C ℓ encT idOf (Γ := Γ_dec)
            (decKE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var .zero))
              (.fst (.var (.succ (.succ (.succ .zero))))) (.snd (.var (.succ (.succ (.succ .zero)))))))
          (.snd (.var .zero)))))
  have hBody : SWSOK (n := n) hw0 C encT P0 (slotLiftC hw0 C encT bodyC)
      (fun _ y => SaltSlotOK (bound + 1) y.2) (qR * 2 ^ 16 + 18 + (340 * cap + 2000 * ℓ + 2 ^ 26)) := by
    have hSalt : SWSOK (n := n) (t := BV256) hw0 C encT P0
        (slotLiftC hw0 C encT (.ret (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
          (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ .zero))))))) (fun _ _ => True) 0 :=
      slotLiftE_ret_of_qFree hw0 C encT (qFree_compile_saltOfE C encT idOf (Γ := Γ_sw) _ rfl)
        (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)
    have hKey := (slotLiftC_slotKeyOfC_ok (Pt := Pt) (ℓ := ℓ) (n := n) hWin hw0 hℓ hW C encT idOf
      qR bound hqR hbound (Γ := .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ)).conseq
      (P' := fun ρ' : Env (BV256 :: Γ₀) => P0 (envTl ρ') ∧ True)
      (fun _ h => h.1.1) (fun _ _ _ h => h) le_rfl
    let Γ₂ := .prod derivedMsgKeysT (saltSlotStAT ℓ Pt) :: BV256 :: Γ₀
    let P2 : Env Γ₂ → Prop := fun ρ'' =>
      (P0 (envTl (envTl ρ'')) ∧ True) ∧
      ((envHd ρ'').2.1 = (envHd (envTl (envTl ρ''))).1 ∧ (envHd ρ'').2.2.length ≤ bound + 1)
    let decArgE : Expr (atomicFsOps ℓ Pt C encT) Γ₂ (.prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)) :=
      .pair (.fst (.var .zero)) (.pair (.fst (.var (.succ (.succ (.succ .zero))))) (.snd (.var (.succ (.succ (.succ .zero))))))
    let decComp := Expr.letE decArgE (Expr.wkTop1 (aeadKDecExpr ℓ Pt C encT idOf))
    have hqDec : qFree (SWTbl ℓ Pt C encT) decComp = false := by
      dsimp only [decComp, qFree]
      rw [qFree_renameM, qFree_aeadKDecExpr_local (ℓ := ℓ) (Pt := Pt) C encT idOf]
      simp
    have hDec : SWSOK (n := n) (t := .opt PlainT) hw0 C encT P2 (slotLiftE hw0 C encT decComp)
        (fun _ _ => True) (340 * cap + 2000 * ℓ + 2 ^ 26) := by
      dsimp only [decComp]
      rw [slotLiftE_letE_eq hw0 C encT _ _ hqDec, slotLiftE_wkTop1 hw0 C encT]
      have hArg : SWSOK (n := n) hw0 C encT P2 (slotLiftE hw0 C encT decArgE)
          (fun _ x => SlotAdBound cap x.2.1 ∧ WireSaltCtBound cap x.2.2) 0 :=
        slotLiftE_ret_of_qFree hw0 C encT rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
          (fun ρ'' hp _ => by simp only [decArgE, Expr.eval, env_get_succ, env_get_zero]; exact ⟨hp.1.1.2.1, hp.1.1.2.2⟩)
          (fun _ _ _ => le_refl 0)
      have hKD := sessOK_wkTop1 (a := .prod derivedMsgKeysT (.prod slotAdT wireSaltCtT))
        (P := fun p => SlotAdBound cap p.2.1 ∧ WireSaltCtBound cap p.2.2)
        (Q := fun _ _ => True) (Γ := Γ₂)
        (slotLiftE_aeadKDecExpr_ok hWin hw0 hPtLe hPtEq hℓ hW C encT idOf cap hcap)
      exact (SessOK.bind (Qb := fun _ _ => True) hArg (hKD.conseq (fun _ h => h.2) (fun _ _ _ _ => trivial) le_rfl)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
    have hStRet : SWSOK (n := n) (t := saltSlotStAT ℓ Pt) hw0 C encT P2
        (slotLiftE hw0 C encT (.snd (.var .zero))) (fun _ s => SaltSlotOK (bound + 1) s) 0 :=
      slotLiftE_ret_of_qFree hw0 C encT rfl (fun _ _ _ => trivial)
        (fun ρ'' hp _ => by simp only [Expr.eval, env_get_zero]; exact ⟨hp.2.1.symm ▸ hp.1.1.1.1, hp.2.2⟩)
        (fun _ _ _ => le_refl 0)
    have hPair : SWSOK (n := n) hw0 C encT P2
        (slotLiftC hw0 C encT (.ret (.pair decComp (.snd (.var .zero)))))
        (fun _ y => SaltSlotOK (bound + 1) y.2) (340 * cap + 2000 * ℓ + 2 ^ 26) :=
      (slotLiftE_pair hw0 C encT (by dsimp only [qFree]; rw [hqDec]; simp) hDec hStRet).conseq
        (fun _ h => h) (fun _ _ _ h => h.2) (by omega)
    have hDecEq : slotCompileE C ℓ encT idOf (Γ := Γ_dec)
        (decKE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var .zero))
          (.fst (.var (.succ (.succ (.succ .zero)))))
          (.snd (.var (.succ (.succ (.succ .zero)))))) = decComp := rfl
    refine sessOK_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _) ?_
    exact (SessOK.bind (Qa := fun _ _ => True)
      (Qb := fun _ (y : (Ty.prod (.opt PlainT) (saltSlotStAT ℓ Pt)).denote) => SaltSlotOK (bound + 1) y.2)
      hSalt (sessOK_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _)
        (SessOK.bind (Qb := fun _ (y : (Ty.prod (.opt PlainT) (saltSlotStAT ℓ Pt)).denote) => SaltSlotOK (bound + 1) y.2)
          hKey (sessOK_of_cm_eq hw0 C encT (by rw [hDecEq]) hPair)))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hClose : ∀ (rejE : Expr (atomicFsOps ℓ Pt C encT) Γ₀ .bool) (Brej : ℕ),
      slotCompileC C ℓ encT idOf (slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 nf b qR (Γ := Γ)) =
        .ite eqSaltTerm (.ret (.pair .none (.var .zero))) (.ite rejE (.ret (.pair .none (.var .zero))) bodyC) →
      qFree (SWTbl ℓ Pt C encT) rejE = false →
      SWSOK (n := n) hw0 C encT P0 (slotLiftE hw0 C encT rejE) (fun _ _ => True) Brej →
      Brej ≤ 2 ^ 16 + (400 * ℓ + 2 ^ 26) →
      SWSOK (n := n) (t := .prod (.opt PlainT) (saltSlotStAT ℓ Pt)) hw0 C encT P0
        (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
          (slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 nf b qR (Γ := Γ))))
        (fun _ y => SaltSlotOK (bound + 1) y.2) (340 * cap + 3000 * ℓ + qR * 2 ^ 16 + 2 ^ 28) := by
    intro rejE Brej hEq hqR hRej hBr
    refine sessOK_of_cm_eq hw0 C encT ((congrArg (slotLiftC hw0 C encT) hEq).trans
      (slotLiftC_ite_qFree hw0 C encT _ _ _ hqSalt)) ?_
    have hElse := slotLiftC_ite_sessOK hw0 C encT hqR hRej hRetNone hBody
    exact (sessOK_ite_max (w := w) (enc := aEnc ℓ Pt) (W := slotSiteD ℓ Pt C encT w hw0 n)
      (b := eqSaltTerm) hSaltCond (hRetNone.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
      (hElse.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  cases nf
  · refine hClose (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
      (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.bool b) eqChE)) (400 * ℓ + 2 ^ 26) rfl
      (by dsimp only [orE, slotCompileE_ite, slotCompileE_bool, qFree]; rw [qFree_compile_eqChalSomeE C encT idOf (Γ := Γ_sw)]; simp)
      ?_ (by omega)
    exact (slotLiftE_or_sessOK (w := w) (n := n) hw0 C encT (a := .bool b) rfl
      (qFree_compile_eqChalSomeE C encT idOf (Γ := Γ_sw) _ _ _)
      (fun _ _ _ => ⟨trivial, le_refl 0⟩) hEqChal).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  · let leftRaw := orE C clampedProtoSignalCodec ℓ encT idOf 1 (Γ := Γ_sw) (.bool b)
      (.not (isSlotChalSaltE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var .zero))
        (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ (.succ .zero)))))))
    have hqLeft : qFree (SWTbl ℓ Pt C encT) (slotCompileE C ℓ encT idOf (Γ := Γ_sw) leftRaw) = true := by
      dsimp only [leftRaw, orE, slotCompileE_ite, slotCompileE_bool, slotCompileE_not, qFree]
      rw [qFree_compile_isSlotChalSaltE C encT idOf (Γ := Γ_sw) _ _ rfl (qFree_compile_saltOfE C encT idOf _ rfl)]
      rfl
    have hLeftOk : ∀ ρ : Env Γ₀, P0 ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
        exprFitsW w (aEnc ℓ Pt) (slotCompileE C ℓ encT idOf (Γ := Γ_sw) leftRaw) ρ ∧
        exprWork (slotE ℓ Pt C encT w).opX (slotCompileE C ℓ encT idOf (Γ := Γ_sw) leftRaw) ρ ≤ 2 ^ 16 := fun ρ _ _ => by
      have his := compile_isSlotChalSaltE_ok hWin hℓ hW C encT idOf (Γ := Γ_sw) (.fst (.var .zero))
        (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ (.succ .zero)))))
        ρ trivial rfl (fun _ => ⟨⟨trivial, trivial⟩, rfl⟩)
      dsimp only [leftRaw, orE, slotCompileE_ite, slotCompileE_bool, slotCompileE_not]
      refine ⟨⟨trivial, by cases b <;> [exact his.1; exact trivial]⟩, ?_⟩
      change 0 + max 0 _ ≤ 2 ^ 16; dsimp only [exprWork]; have := his.2; omega
    refine hClose (slotCompileE C ℓ encT idOf (Γ := Γ_sw) (orE C clampedProtoSignalCodec ℓ encT idOf 1 leftRaw eqChE))
      (2 ^ 16 + (400 * ℓ + 2 ^ 26)) rfl
      (by dsimp only [orE, slotCompileE_ite, qFree]; rw [qFree_compile_eqChalSomeE C encT idOf (Γ := Γ_sw)]; simp)
      (slotLiftE_or_sessOK (w := w) (n := n) hw0 C encT hqLeft
        (qFree_compile_eqChalSomeE C encT idOf (Γ := Γ_sw) _ _ _) hLeftOk hEqChal) le_rfl

private theorem slotLiftC_otImplDecC_cap_ok {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (hPtLe : ptBitsOf Pt ≤ 512) (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (cap : ℕ) (hcap : cap ≤ LinkSlices.sessQueryMaxSlot ℓ n) {Γ : List (Ty (saltWireSig Pt ℓ))} :
    SWSOK (n := n) (t := .prod (.opt PlainT) (FsSimSlotStep.ostAT ℓ Pt)) hw0 C encT
      (fun ρ : Env (FsSimSlotStep.ostAT ℓ Pt :: .prod slotAdT wireSaltCtT :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) =>
        OstSlotOK (envHd ρ) ∧
          SlotAdBound cap (envHd (envTl ρ)).1 ∧
          WireSaltCtBound cap (envHd (envTl ρ)).2)
      (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf (otImplDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := Γ))))
      (fun _ y => OstSlotOK y.2) (340 * cap + 3000 * ℓ + 2 ^ 28) := by
  let Γ_sw := ostTy (Pt := Pt) ℓ :: .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ
  let Γ₀ := FsSimSlotStep.ostAT ℓ Pt :: .prod slotAdT wireSaltCtT :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ
  let P0 : Env Γ₀ → Prop := fun ρ =>
    OstSlotOK (envHd ρ) ∧ SlotAdBound cap (envHd (envTl ρ)).1 ∧ WireSaltCtBound cap (envHd (envTl ρ)).2
  let eqChE := eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1 (Γ := Γ_sw)
    (.snd (.snd (.var .zero))) (.fst (.var (.succ (.succ .zero)))) (.snd (.var (.succ (.succ .zero))))
  have hEqChal : SWSOK (n := n) (t := .bool) hw0 C encT P0
      (slotLiftE hw0 C encT (slotCompileE C ℓ encT idOf (Γ := Γ_sw) eqChE))
      (fun _ _ => True) (400 * ℓ + 2 ^ 26) :=
    slotLiftE_compile_eqChalSomeE_ok hWin hw0 hPtLe hPtEq hℓ hW C encT idOf (Γ := Γ_sw) _ _ _ rfl rfl rfl
      (fun ρ hp _ => ⟨trivial, rfl, by simp only [slotCompileE_snd, slotCompileE_var,
        mapPureVar, Expr.eval, env_get_zero]; exact hp.1.2⟩)
      (fun ρ _ hp _ => by
        simp only [slotCompileE_fst, slotCompileE_snd, slotCompileE_var, mapPureVar, Expr.eval,
          env_get_succ, env_get_zero]
        exact ⟨trivial, rfl, ⟨hp.2.1.1.trans hcap, fun ad had => (hp.2.1.2 ad had).trans hcap⟩, trivial, rfl, le_trans hp.2.2 hcap⟩)
  let rejE := slotCompileE C ℓ encT idOf (Γ := Γ_sw) (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.snd (.var .zero))) eqChE)
  have hqRej : qFree (SWTbl ℓ Pt C encT) rejE = false := by
    dsimp only [rejE, orE, slotCompileE_ite, slotCompileE_bool, slotCompileE_fst, slotCompileE_snd,
      slotCompileE_var, mapPureVar, qFree]
    rw [qFree_compile_eqChalSomeE C encT idOf (Γ := Γ_sw)]; simp
  have hRej : SWSOK (n := n) (t := .bool) hw0 C encT P0 (slotLiftE hw0 C encT rejE) (fun _ _ => True) (400 * ℓ + 2 ^ 26) :=
    (slotLiftE_or_sessOK (w := w) (n := n) hw0 C encT (a := .fst (.snd (.var .zero))) rfl
      (qFree_compile_eqChalSomeE C encT idOf (Γ := Γ_sw) _ _ _)
      (fun _ _ _ => ⟨trivial, le_refl 0⟩) hEqChal).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hThen : SWSOK (n := n) (t := .prod (.opt PlainT) (FsSimSlotStep.ostAT ℓ Pt)) hw0 C encT P0
      (slotLiftC hw0 C encT (.ret (.pair .none (.var .zero)))) (fun _ y => OstSlotOK y.2) 0 :=
    SessOK.ret _ _ (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ hp _ => by simp only [Expr.eval, env_get_zero]; exact hp.1) (fun _ _ _ => le_refl 0)
  let decArgE : Expr (atomicFsOps ℓ Pt C encT) Γ₀ (.prod BV256 (.prod slotAdT wireSaltCtT)) :=
    .pair (.fst (.var .zero)) (.pair (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero))))
  let decComp := Expr.letE decArgE (Expr.wkTop1 (aeadRDecExpr ℓ Pt C encT idOf))
  have hqDec : qFree (SWTbl ℓ Pt C encT) decComp = false := by
    dsimp only [decComp, qFree]
    rw [qFree_renameM, qFree_aeadRDecExpr_local (ℓ := ℓ) (Pt := Pt) C encT idOf]
    simp
  have hDec : SWSOK (n := n) (t := .opt PlainT) hw0 C encT P0 (slotLiftE hw0 C encT decComp)
      (fun _ _ => True) (340 * cap + 2000 * ℓ + 2 ^ 27) := by
    dsimp only [decComp]
    rw [slotLiftE_letE_eq hw0 C encT _ _ hqDec, slotLiftE_wkTop1 hw0 C encT]
    have hArg : SWSOK (n := n) hw0 C encT P0 (slotLiftE hw0 C encT decArgE)
        (fun _ x => SlotAdBound cap x.2.1 ∧ WireSaltCtBound cap x.2.2) 0 :=
      slotLiftE_ret_of_qFree hw0 C encT rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
        (fun ρ hp _ => by simp only [decArgE, Expr.eval, env_get_succ, env_get_zero]; exact hp.2)
        (fun _ _ _ => le_refl 0)
    have hRD := sessOK_wkTop1 (a := .prod BV256 (.prod slotAdT wireSaltCtT))
      (P := fun p => SlotAdBound cap p.2.1 ∧ WireSaltCtBound cap p.2.2) (Q := fun _ _ => True) (Γ := Γ₀)
      (slotLiftE_aeadRDecExpr_ok hWin hw0 hPtLe hPtEq hℓ hW C encT idOf cap hcap)
    exact (SessOK.bind (Qb := fun _ _ => True) hArg (hRD.conseq (fun _ h => h.2) (fun _ _ _ _ => trivial) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hSt : SWSOK (n := n) (t := FsSimSlotStep.ostAT ℓ Pt) hw0 C encT P0
      (slotLiftE hw0 C encT (.var .zero)) (fun _ s => OstSlotOK s) 0 :=
    slotLiftE_ret_of_qFree hw0 C encT rfl (fun _ _ _ => trivial) (fun ρ hp _ => by simp only [Expr.eval, env_get_zero]; exact hp.1) (fun _ _ _ => le_refl 0)
  have hElse : SWSOK (n := n) hw0 C encT P0 (slotLiftC hw0 C encT (.ret (.pair decComp (.var .zero))))
      (fun _ y => OstSlotOK y.2) (340 * cap + 2000 * ℓ + 2 ^ 27) :=
    (slotLiftE_pair hw0 C encT (by dsimp only [qFree]; rw [hqDec]; simp) hDec hSt).conseq (fun _ h => h)
    (fun _ _ _ hy => hy.2) (by omega)
  exact (slotLiftC_ite_sessOK hw0 C encT hqRej hRej hThen hElse).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem slotLiftC_slotRedDecC_cap_ok {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n : ℕ} (hWin : RAMWordWindow w) (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (cap : ℕ) {slTy srTy : Ty (saltWireSig Pt ℓ)} (k : ℕ) (hk : k + 1 < 2 ^ 32)
    (InvL0 InvL1 : (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy).denote → Prop)
    (InvR0 InvR1 : (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy).denote → Prop)
    (hML : ∀ s, InvL0 s → InvL1 s) (hMR : ∀ s, InvR0 s → InvR1 s)
    (decL : ∀ {Γ}, SWComp ℓ Pt C encT idOf (slTy :: .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ) (.prod (.opt (.base .plain)) slTy))
    (decR : ∀ {Γ}, SWComp ℓ Pt C encT idOf (srTy :: .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ) (.prod (.opt (.base .plain)) srTy))
    {BL BR : ℕ} {Γ : List (Ty (saltWireSig Pt ℓ))}
    (hDecL : SWSOK (n := n) (t := .prod (.opt PlainT) (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy)) hw0 C encT
      (fun ρ : Env (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy :: .prod slotAdT wireSaltCtT ::
          .prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy)) (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) ::
          mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) =>
        InvL0 (envHd ρ) ∧ SlotAdBound cap (envHd (envTl ρ)).1 ∧ WireSaltCtBound cap (envHd (envTl ρ)).2)
      (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf (decL (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ))))
      (fun _ y => InvL1 y.2) BL)
    (hDecR : SWSOK (n := n) (t := .prod (.opt PlainT) (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) hw0 C encT
      (fun ρ : Env (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy :: .prod slotAdT wireSaltCtT ::
          .prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy)) (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) ::
          mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) =>
        InvR0 (envHd ρ) ∧ SlotAdBound cap (envHd (envTl ρ)).1 ∧ WireSaltCtBound cap (envHd (envTl ρ)).2)
      (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf (decR (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ))))
      (fun _ y => InvR1 y.2) BR) :
    SWSOK (n := n) (t := .prod (SWR ℓ Pt)
        (.prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy)) (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy))))
      hw0 C encT
      (fun ρ : Env (.prod slotAdT wireSaltCtT ::
          .prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy)) (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) ::
          mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) =>
        (∀ i, InvL0 ((envHd (envTl ρ)).1 i)) ∧ (∀ i, InvR0 ((envHd (envTl ρ)).2 i)) ∧
        SlotAdBound cap (envHd ρ).1 ∧ WireSaltCtBound cap (envHd ρ).2 ∧
        (BitCodec.encode (slotAdOfV (envHd ρ).1, wireSaltCtOfV (envHd ρ).2)).length ≤ LinkSlices.sessQueryMaxSlot ℓ n)
      (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (slotRedDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 k decL decR (Γ := Γ))))
      (fun _ y => (∀ i, InvL1 (y.2.1 i)) ∧ (∀ i, InvR1 (y.2.2 i)) ∧ ∃ o, y.1 = .inr o)
      (max (97 * LinkSlices.sessQueryMaxSlot ℓ n + 1000 * ℓ + 2 ^ 20) (max BR BL)) := by
  let tL := mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy
  let tR := mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy
  let tOut : Ty (atomicSig ℓ Pt) := .prod (SWR ℓ Pt) (.prod (.tbl tL) (.tbl tR))
  let Γ_d := .prod slotAdT wireSaltCtT :: .prod (.tbl tL) (.tbl tR) :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ
  let PBase : Env Γ_d → Prop := fun ρ =>
    (∀ i, InvL0 ((envHd (envTl ρ)).1 i)) ∧ (∀ i, InvR0 ((envHd (envTl ρ)).2 i)) ∧
    SlotAdBound cap (envHd ρ).1 ∧ WireSaltCtBound cap (envHd ρ).2 ∧
    (BitCodec.encode (slotAdOfV (envHd ρ).1, wireSaltCtOfV (envHd ρ).2)).length ≤ LinkSlices.sessQueryMaxSlot ℓ n
  let Qd : Env Γ_d → tOut.denote → Prop := fun _ y => (∀ i, InvL1 (y.2.1 i)) ∧
    (∀ i, InvR1 (y.2.2 i)) ∧
    ∃ o, y.1 = .inr o
  refine sessOK_of_cm_eq hw0 C encT (slotLiftC_ite_qFree hw0 C encT _ _ _ rfl) ?_
  have hk1Fit : Fits w (k + 1) := fits_of_lt_2p64 hWin.1 (by omega)
  have hkFit : Fits w k := fits_of_lt_2p64 hWin.1 (by omega)
  have h1Fit : Fits w 1 := fits_of_lt_2p64 hWin.1 (by decide)
  let cB1 : Expr (atomicFsOps ℓ Pt C encT) Γ_d .bool := .eqN (.fst (.fst (.var .zero))) (.nat (k + 1))
  let cB2 : Expr (atomicFsOps ℓ Pt C encT) Γ_d .bool :=
    .and (.not (.lt (.fst (.fst (.var .zero))) (.nat 1))) (.not (.lt (.nat k) (.fst (.fst (.var .zero)))))
  let PExt : Env Γ_d → Prop := fun ρ => PBase ρ ∧ cB1.eval ρ = true
  have hExt : SWSOK (n := n) (t := tOut) hw0 C encT PExt
      (slotLiftC hw0 C encT (.bind (.bind (.ret (.var .zero))
          (compWkTop1 (Comp.query (I := slotOtccaTargetIface ℓ Pt) OTCCATag.dec (.var .zero))))
        (.ret (.pair (.inr (.var .zero)) (.var (.succ (.succ .zero)))))))
      Qd (97 * LinkSlices.sessQueryMaxSlot ℓ n + 1000 * ℓ + 2 ^ 20) := by
    refine sessOK_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _) ?_
    have hq := slotLiftC_querySlotDecC_ok (n := n) (P := PExt) hWin hw0 hℓ C encT (x := .var .zero) rfl
      (fun ρ hp _ => ⟨trivial, rfl, by simp only [Expr.eval, env_get_zero]; exact hp.1.2.2.2.2⟩)
    have hret : SWSOK (n := n) (t := tOut) hw0 C encT
        (fun ρ' : Env (.opt PlainT :: Γ_d) => PExt (envTl ρ') ∧ True)
        (slotLiftC hw0 C encT (.ret (.pair (.inr (.var .zero)) (.var (.succ (.succ .zero))))))
        (fun ρ' y => Qd (envTl ρ') y) 0 :=
      SessOK.ret _ _ (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ' hp _ => by simp only [Qd, Expr.eval, env_get_succ, env_get_zero]; exact ⟨fun i => hML _ (hp.1.1.1 i), fun i => hMR _ (hp.1.1.2.1 i), envHd ρ', rfl⟩)
        (fun _ _ _ => le_refl 0)
    exact (SessOK.bind (Qa := fun _ _ => True) (Qb := Qd) hq hret).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  let PR : Env Γ_d → Prop := fun ρ => (PBase ρ ∧ cB1.eval ρ = false) ∧ cB2.eval ρ = true
  let PL : Env Γ_d → Prop := fun ρ => (PBase ρ ∧ cB1.eval ρ = false) ∧ cB2.eval ρ = false
  have hRight : SWSOK (n := n) (t := tOut) hw0 C encT PR
      (slotLiftC hw0 C encT (.bind (.ret (.tget (.snd (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
        (.bind (slotCompileC C ℓ encT idOf (decR (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ)))
          (.ret (.pair (.inr (.fst (.var .zero))) (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
            (.tset (.snd (.var (.succ (.succ (.succ .zero))))) (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))))))))
      Qd BR := by
    refine sessOK_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _) ?_
    have hget : SWSOK (n := n) (t := tR) hw0 C encT PR (slotLiftC hw0 C encT (.ret (.tget (.snd (.var (.succ .zero))) (.fst (.fst (.var .zero)))))) (fun _ s => InvR0 s) 0 :=
      SessOK.ret _ _ (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ hp _ => by simp only [Expr.eval, env_get_succ, env_get_zero]; exact hp.1.1.2.1 (envHd ρ).1.1) (fun _ _ _ => le_refl 0)
    have hMid := hDecR.conseq (P' := fun ρ' : Env (tR :: Γ_d) => PR (envTl ρ') ∧ InvR0 (envHd ρ'))
      (fun _ h => ⟨h.2, h.1.1.1.2.2.1, h.1.1.1.2.2.2.1⟩) (fun _ _ _ hy => hy) le_rfl
    have hret : SWSOK (n := n) (t := tOut) hw0 C encT
        (fun ρ'' : Env (.prod (.opt PlainT) tR :: tR :: Γ_d) => (PR (envTl (envTl ρ'')) ∧ InvR0 (envHd (envTl ρ''))) ∧ InvR1 (envHd ρ'').2)
        (slotLiftC hw0 C encT (.ret (.pair (.inr (.fst (.var .zero))) (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
          (.tset (.snd (.var (.succ (.succ (.succ .zero))))) (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))))))
        (fun ρ'' y => Qd (envTl (envTl ρ'')) y) 0 :=
      SessOK.ret _ _ (fun _ _ _ => ⟨trivial, ⟨trivial, ⟨trivial, trivial, trivial⟩⟩⟩)
        (fun ρ'' hp _ => by
          simp only [Qd, Expr.eval, env_get_succ, env_get_zero]
          refine ⟨fun i => hML _ (hp.1.1.1.1.1 i), fun i => ?_, (envHd ρ'').1, rfl⟩
          change InvR1 (if i = (envHd (envTl (envTl ρ''))).1.1 then (envHd ρ'').2 else (envHd (envTl (envTl (envTl ρ'')))).2 i)
          split_ifs; exact hp.2; exact hMR _ (hp.1.1.1.1.2.1 i)) (fun _ _ _ => le_refl 0)
    exact (SessOK.bind (Qb := Qd) hget (sessOK_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _)
      (SessOK.bind (Qb := fun ρ' y => Qd (envTl ρ') y) hMid hret))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hLeft : SWSOK (n := n) (t := tOut) hw0 C encT PL
      (slotLiftC hw0 C encT (.bind (.ret (.tget (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
        (.bind (slotCompileC C ℓ encT idOf (decL (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ)))
          (.ret (.pair (.inr (.fst (.var .zero))) (.pair (.tset (.fst (.var (.succ (.succ (.succ .zero)))))
            (.fst (.fst (.var (.succ (.succ .zero)))))
            (.snd (.var .zero))) (.snd (.var (.succ (.succ (.succ .zero)))))))))))
      Qd BL := by
    refine sessOK_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _) ?_
    have hget : SWSOK (n := n) (t := tL) hw0 C encT PL (slotLiftC hw0 C encT (.ret (.tget (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero)))))) (fun _ s => InvL0 s) 0 :=
      SessOK.ret _ _ (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ hp _ => by simp only [Expr.eval, env_get_succ, env_get_zero]; exact hp.1.1.1 (envHd ρ).1.1) (fun _ _ _ => le_refl 0)
    have hMid := hDecL.conseq (P' := fun ρ' : Env (tL :: Γ_d) => PL (envTl ρ') ∧ InvL0 (envHd ρ'))
      (fun _ h => ⟨h.2, h.1.1.1.2.2.1, h.1.1.1.2.2.2.1⟩) (fun _ _ _ hy => hy) le_rfl
    have hret : SWSOK (n := n) (t := tOut) hw0 C encT
        (fun ρ'' : Env (.prod (.opt PlainT) tL :: tL :: Γ_d) => (PL (envTl (envTl ρ'')) ∧ InvL0 (envHd (envTl ρ''))) ∧ InvL1 (envHd ρ'').2)
        (slotLiftC hw0 C encT (.ret (.pair (.inr (.fst (.var .zero))) (.pair (.tset (.fst (.var (.succ (.succ (.succ .zero)))))
          (.fst (.fst (.var (.succ (.succ .zero)))))
          (.snd (.var .zero))) (.snd (.var (.succ (.succ (.succ .zero)))))))))
        (fun ρ'' y => Qd (envTl (envTl ρ'')) y) 0 :=
      SessOK.ret _ _ (fun _ _ _ => ⟨trivial, ⟨⟨trivial, trivial, trivial⟩, trivial⟩⟩)
        (fun ρ'' hp _ => by
          simp only [Qd, Expr.eval, env_get_succ, env_get_zero]
          refine ⟨fun i => ?_, fun i => hMR _ (hp.1.1.1.1.2.1 i), (envHd ρ'').1, rfl⟩
          change InvL1 (if i = (envHd (envTl (envTl ρ''))).1.1 then (envHd ρ'').2 else (envHd (envTl (envTl (envTl ρ'')))).1 i)
          split_ifs; exact hp.2; exact hML _ (hp.1.1.1.1.1 i)) (fun _ _ _ => le_refl 0)
    exact (SessOK.bind (Qb := Qd) hget (sessOK_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _)
      (SessOK.bind (Qb := fun ρ' y => Qd (envTl ρ') y) hMid hret))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hInner := sessOK_of_cm_eq hw0 C encT (slotLiftC_ite_qFree hw0 C encT _ _ _ rfl)
    (sessOK_ite_max (w := w) (enc := aEnc ℓ Pt) (W := slotSiteD ℓ Pt C encT w hw0 n) (b := cB2) (Bb := 0)
      (fun _ _ _ => ⟨by dsimp only [cB2, exprFitsW]; exact ⟨⟨trivial, h1Fit⟩, ⟨hkFit, trivial⟩⟩, le_refl 0⟩) hRight hLeft)
  exact (sessOK_ite_max (w := w) (enc := aEnc ℓ Pt) (W := slotSiteD ℓ Pt C encT w hw0 n) (b := cB1) (Bb := 0)
    (fun _ _ _ => ⟨by dsimp only [cB1, exprFitsW]; exact ⟨trivial, hk1Fit⟩, le_refl 0⟩) hExt hInner).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem slotLiftC_slotRedHandleC_eq {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {slTy srTy : Ty (saltWireSig Pt ℓ)} (k : ℕ)
    (encL : ∀ {Γ}, SWComp ℓ Pt C encT idOf (slTy :: .prod (slotAdTy Pt ℓ) (.base .plain) :: Γ) (.prod (.opt (lctTy Pt ℓ)) slTy))
    (decL : ∀ {Γ}, SWComp ℓ Pt C encT idOf (slTy :: .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ) (.prod (.opt (.base .plain)) slTy))
    (encR : ∀ {Γ}, SWComp ℓ Pt C encT idOf (srTy :: .prod (slotAdTy Pt ℓ) (.base .plain) :: Γ) (.prod (.opt (lctTy Pt ℓ)) srTy))
    (decR : ∀ {Γ}, SWComp ℓ Pt C encT idOf (srTy :: .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ) (.prod (.opt (.base .plain)) srTy)) :
    slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
      (slotRedHandleC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL decL encR decR)) =
    .caseSum (.var (.succ .zero))
      (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (slotRedEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL encR (Γ := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]))))
      (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (slotRedDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 k decL decR (Γ := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q])))) :=
  slotLiftC_caseSum_qFree hw0 C encT _ _ _ rfl

private theorem slotLiftC_slotRedEncC_eq {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {slTy srTy : Ty (saltWireSig Pt ℓ)} (k : ℕ)
    (encL : ∀ {Γ}, SWComp ℓ Pt C encT idOf (slTy :: .prod (slotAdTy Pt ℓ) (.base .plain) :: Γ) (.prod (.opt (lctTy Pt ℓ)) slTy))
    (encR : ∀ {Γ}, SWComp ℓ Pt C encT idOf (srTy :: .prod (slotAdTy Pt ℓ) (.base .plain) :: Γ) (.prod (.opt (lctTy Pt ℓ)) srTy))
    {Γ : List (Ty (saltWireSig Pt ℓ))} :
    slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf (slotRedEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL encR (Γ := Γ))) =
    .ite (.eqN (.fst (.fst (.var .zero))) (.nat (k + 1)))
      (slotLiftC hw0 C encT (.bind (.bind (.ret (.var .zero))
          (compWkTop1 (Comp.query (I := slotOtccaTargetIface ℓ Pt) OTCCATag.enc (.var .zero))))
        (.ret (.pair (.inl (.var .zero)) (.var (.succ (.succ .zero)))))))
      (.ite (.and (.not (.lt (.fst (.fst (.var .zero))) (.nat 1))) (.not (.lt (.nat k) (.fst (.fst (.var .zero))))))
        (slotLiftC hw0 C encT (.bind (.ret (.tget (.snd (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
          (.bind (slotCompileC C ℓ encT idOf (encR (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ)))
            (.ret (.pair (.inl (.fst (.var .zero))) (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
              (.tset (.snd (.var (.succ (.succ (.succ .zero))))) (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))))))))
        (slotLiftC hw0 C encT (.bind (.ret (.tget (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
          (.bind (slotCompileC C ℓ encT idOf (encL (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ)))
            (.ret (.pair (.inl (.fst (.var .zero))) (.pair (.tset (.fst (.var (.succ (.succ (.succ .zero)))))
              (.fst (.fst (.var (.succ (.succ .zero)))))
              (.snd (.var .zero))) (.snd (.var (.succ (.succ (.succ .zero)))))))))))) :=
  (slotLiftC_ite_qFree hw0 C encT _ _ _ rfl).trans (congrArg _ (slotLiftC_ite_qFree hw0 C encT _ _ _ rfl))

private theorem slotLiftCOpq_slotRedHandleC_eq {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {slTy srTy : Ty (saltWireSig Pt ℓ)} (k : ℕ)
    (encL : ∀ {Γ}, SWComp ℓ Pt C encT idOf (slTy :: .prod (slotAdTy Pt ℓ) (.base .plain) :: Γ) (.prod (.opt (lctTy Pt ℓ)) slTy))
    (decL : ∀ {Γ}, SWComp ℓ Pt C encT idOf (slTy :: .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ) (.prod (.opt (.base .plain)) slTy))
    (encR : ∀ {Γ}, SWComp ℓ Pt C encT idOf (srTy :: .prod (slotAdTy Pt ℓ) (.base .plain) :: Γ) (.prod (.opt (lctTy Pt ℓ)) srTy))
    (decR : ∀ {Γ}, SWComp ℓ Pt C encT idOf (srTy :: .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ) (.prod (.opt (.base .plain)) srTy)) :
    slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf
      (slotRedHandleC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL decL encR decR)) =
    .caseSum (.var (.succ .zero))
      (slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf
        (slotRedEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL encR (Γ := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]))))
      (slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf
        (slotRedDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 k decL decR (Γ := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q])))) :=
  slotLiftC_slotRedHandleC_eq hw0 C encT idOf k encL decL encR decR

section SaltTightHandle
attribute [local irreducible] slotLiftCOpq slotCompileC slotCompileE

private theorem slotLiftCOpq_slotRedHandleC_cap_ok {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n : ℕ} (hWin : RAMWordWindow w) (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {slTy srTy : Ty (saltWireSig Pt ℓ)} (k : ℕ) (hk : k + 1 < 2 ^ 32)
    (InvL0 InvL1 : (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy).denote → Prop)
    (InvR0 InvR1 : (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy).denote → Prop)
    (hML : ∀ s, InvL0 s → InvL1 s) (hMR : ∀ s, InvR0 s → InvR1 s)
    (encL : ∀ {Γ}, SWComp ℓ Pt C encT idOf (slTy :: .prod (slotAdTy Pt ℓ) (.base .plain) :: Γ) (.prod (.opt (lctTy Pt ℓ)) slTy))
    (decL : ∀ {Γ}, SWComp ℓ Pt C encT idOf (slTy :: .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ) (.prod (.opt (.base .plain)) slTy))
    (encR : ∀ {Γ}, SWComp ℓ Pt C encT idOf (srTy :: .prod (slotAdTy Pt ℓ) (.base .plain) :: Γ) (.prod (.opt (lctTy Pt ℓ)) srTy))
    (decR : ∀ {Γ}, SWComp ℓ Pt C encT idOf (srTy :: .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ) (.prod (.opt (.base .plain)) srTy))
    {BeL BeR BdL BdR : ℕ}
    (hEncL : SWSOK (n := n) (t := .prod (.opt wireSaltCtT) (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy)) hw0 C encT
      (fun ρ : Env (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy :: .prod slotAdT PlainT ::
          .prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy)) (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) ::
          mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]) =>
        InvL0 (envHd ρ) ∧ SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl ρ)).1)
      (slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf (encL (Γ := .prod (.tbl slTy) (.tbl srTy) :: [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]))))
      (fun _ y => InvL1 y.2 ∧ (BitCodec.encode (y.1.map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc) BeL)
    (hEncR : SWSOK (n := n) (t := .prod (.opt wireSaltCtT) (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) hw0 C encT
      (fun ρ : Env (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy :: .prod slotAdT PlainT ::
          .prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy)) (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) ::
          mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]) =>
        InvR0 (envHd ρ) ∧ SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl ρ)).1)
      (slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf (encR (Γ := .prod (.tbl slTy) (.tbl srTy) :: [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]))))
      (fun _ y => InvR1 y.2 ∧ (BitCodec.encode (y.1.map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc) BeR)
    (hDecL : SWSOK (n := n) (t := .prod (.opt PlainT) (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy)) hw0 C encT
      (fun ρ : Env (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy :: .prod slotAdT wireSaltCtT ::
          .prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy)) (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) ::
          mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]) =>
        InvL0 (envHd ρ) ∧
          SlotAdBound (capFs ℓ n) (envHd (envTl ρ)).1 ∧
          WireSaltCtBound (capFs ℓ n) (envHd (envTl ρ)).2)
      (slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf (decL (Γ := .prod (.tbl slTy) (.tbl srTy) :: [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]))))
      (fun _ y => InvL1 y.2) BdL)
    (hDecR : SWSOK (n := n) (t := .prod (.opt PlainT) (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) hw0 C encT
      (fun ρ : Env (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy :: .prod slotAdT wireSaltCtT ::
          .prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy)) (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) ::
          mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]) =>
        InvR0 (envHd ρ) ∧
          SlotAdBound (capFs ℓ n) (envHd (envTl ρ)).1 ∧
          WireSaltCtBound (capFs ℓ n) (envHd (envTl ρ)).2)
      (slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf (decR (Γ := .prod (.tbl slTy) (.tbl srTy) :: [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]))))
      (fun _ y => InvR1 y.2) BdR)
    (t : (SlotG Pt ℓ).Domain) (htP : sessSlotQPred ℓ n t)
    (s : (Ty.prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy)) (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy))).denote)
    (hsL : ∀ i, InvL0 (s.1 i)) (hsR : ∀ i, InvR0 (s.2 i)) :
    SWSOK (n := n) (t := .prod (SWR ℓ Pt)
        (.prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy)) (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy))))
      hw0 C encT
      (fun ρ : Env (.prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy)) (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) ::
          mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]) =>
        ρ = .cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))
      (slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf
        (slotRedHandleC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL decL encR decR)))
      (fun _ y => (∀ i, InvL1 (y.2.1 i)) ∧ (∀ i, InvR1 (y.2.2 i)) ∧ SlotRespOK ℓ t y.1)
      (max (max (10000 * ℓ + 2 ^ 30) (max BeR BeL))
        (max (97 * LinkSlices.sessQueryMaxSlot ℓ n + 1000 * ℓ + 2 ^ 20) (max BdR BdL))) := by
  refine sessOK_of_eq hw0 C encT (slotLiftCOpq_slotRedHandleC_eq hw0 C encT idOf k encL decL encR decR) ?_
  let Γ_q := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]
  let Γ_tail : List (Ty (atomicSig ℓ Pt)) :=
    .prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy)) (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) ::
    mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ_q
  let tOutH : Ty (atomicSig ℓ Pt) := .prod (SWR ℓ Pt)
    (.prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy)) (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)))
  let QH : tOutH.denote → Prop := fun y => (∀ i, InvL1 (y.2.1 i)) ∧
    (∀ i, InvR1 (y.2.2 i)) ∧
    SlotRespOK ℓ t y.1
  have hEncArm := (sessOK_to_opq hw0 C encT (slotLiftC_slotRedEncC_ok (slTy := slTy) (srTy := srTy)
    hWin hw0 hℓ C encT idOf k hk InvL0 InvL1 InvR0 InvR1 hML hMR encL encR
    (Γ := Γ_q) (sessOK_of_opq hw0 C encT hEncL) (sessOK_of_opq hw0 C encT hEncR))).conseq
    (P' := fun ρ' : Env (slotAdT.prod PlainT :: Γ_tail) =>
      envTl ρ' = .cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil) ∧
        ∃ t0, t = .inl t0 ∧
        envHd ρ' = (slotAdV t0.1, t0.2))
    (Q' := fun _ y => QH y)
    (fun ρ' ⟨hρ, t0, ht, hhd⟩ => by
      subst ht; have hsEq : envHd (envTl ρ') = s := congrArg envHd hρ
      have hqf0 : slotQueryFit ℓ n (.inl t0) := htP.1
      refine ⟨fun i => hsEq.symm ▸ hsL i, fun i => hsEq.symm ▸ hsR i, by rw [hhd]; exact slotQueryFit_enc_bound t0.1 t0.2 hqf0, ?_⟩
      rw [hhd]
      change (BitCodec.encode (slotAdOfV (slotAdV t0.1), t0.2)).length ≤ sessSendMaxSlot ℓ
      rw [slotAdOfV_slotAdV]; have hp0 : (t0.1, t0.2) = t0 := rfl; rw [hp0]
      have hlen := encode_sum_inl_len
        (α := (ℕ × (CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)) × Plain ℓ)
        (β := (ℕ × (CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)) × LibsignalCiphertextWithSalt32) t0
      dsimp only [slotQueryFit] at hqf0; omega)
    (fun _ y ⟨_, t0, ht, _⟩ ⟨hL, hR, o, ho, hlen⟩ => by subst ht; dsimp only [QH]; rw [ho]; exact ⟨hL, hR, hlen⟩) le_rfl
  have hDecArm := (sessOK_to_opq hw0 C encT (slotLiftC_slotRedDecC_cap_ok (slTy := slTy) (srTy := srTy)
    hWin hw0 hℓ C encT idOf (capFs ℓ n) k hk InvL0 InvL1 InvR0 InvR1 hML hMR decL decR
    (Γ := Γ_q) (sessOK_of_opq hw0 C encT hDecL) (sessOK_of_opq hw0 C encT hDecR))).conseq
    (P' := fun ρ' : Env (slotAdT.prod wireSaltCtT :: Γ_tail) =>
      envTl ρ' = .cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil) ∧
        ∃ t0, t = .inr t0 ∧
        envHd ρ' = (slotAdV t0.1, wireSaltCtV t0.2))
    (Q' := fun _ y => QH y)
    (fun ρ' ⟨hρ, t0, ht, hhd⟩ => by
      subst ht; have hsEq : envHd (envTl ρ') = s := congrArg envHd hρ
      have hbd := slotPairFit_dec_bounds t0.1 t0.2 htP
      refine ⟨fun i => hsEq.symm ▸ hsL i, fun i => hsEq.symm ▸ hsR i, by rw [hhd]; exact hbd.1, by rw [hhd]; exact hbd.2.1, by rw [hhd]; exact hbd.2.2⟩)
    (fun _ y ⟨_, t0, ht, _⟩ ⟨hL, hR, o, ho⟩ => by subst ht; dsimp only [QH]; rw [ho]; exact ⟨hL, hR, trivial⟩) le_rfl
  exact (sessOK_caseSum_max (w := w) (enc := aEnc ℓ Pt) (W := slotSiteD ℓ Pt C encT w hw0 n)
    (Γ := Γ_tail) (e := .var (.succ .zero)) (Be := 0)
    (Qa := fun _ x => ∃ t0, t = .inl t0 ∧ x = (slotAdV t0.1, t0.2))
    (Qb := fun _ y => ∃ t0, t = .inr t0 ∧ y = (slotAdV t0.1, wireSaltCtV t0.2)) (Q := fun _ y => QH y)
    (fun ρ hρ _ => ⟨trivial, le_refl 0,
      fun x hx => (by rw [hρ] at hx; cases t with | inl t0 => exact ⟨t0, rfl, Sum.inl.inj hx.symm⟩ | inr _ => cases hx),
      fun y hy => (by rw [hρ] at hy; cases t with | inl _ => cases hy | inr t0 => exact ⟨t0, rfl, Sum.inr.inj hy.symm⟩)⟩)
    hEncArm hDecArm).conseq (fun _ h => h) (fun _ _ _ h => h) (by clear * -; omega)

private theorem slotSaltRed_tight_budget_le {ℓ n q qR : ℕ} (hqR : qR ≤ fsQ q) :
    max (max (10000 * ℓ + 2 ^ 30) (max (qR * 2 ^ 16 + 40000 * ℓ + 2 ^ 29) (40000 * ℓ + 2 ^ 29)))
      (max (97 * LinkSlices.sessQueryMaxSlot ℓ n + 1000 * ℓ + 2 ^ 20)
        (max (340 * capFs ℓ n + 3000 * ℓ + qR * 2 ^ 16 + 2 ^ 28) (340 * capFs ℓ n + 3000 * ℓ + 2 ^ 28))) ≤
    fsSlotActualXS ℓ n q := by
  dsimp only [fsSlotActualXS, capFs, sessQueryMaxFs, LinkSlices.sessQueryMaxSlot]; omega

private theorem slotSaltRed_handle_tight_sessOK {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (hPtLe : ptBitsOf Pt ≤ 512) (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (k qR stepLeft : ℕ) (hk : k + 1 < 2 ^ 32) (hqR : qR < 2 ^ 32)
    (hstep : stepLeft < qR) (hqR_le : qR ≤ fsQ q)
    (t : (SlotG Pt ℓ).Domain) (htP : sessSlotQPred ℓ n t)
    (s : (Ty.prod (.tbl (FsSimSlotStep.ostAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt))).denote)
    (hs : SlotSaltReach qR (stepLeft + 1) s) :
    SWSOK (n := n) (t := .prod (SWR ℓ Pt) (.prod (.tbl (FsSimSlotStep.ostAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt))))
      hw0 C encT
      (fun ρ : Env [.prod (.tbl (FsSimSlotStep.ostAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt)), SWQ ℓ Pt] =>
        ρ = .cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))
      (slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf
        (slotRedHandleC C clampedProtoSignalCodec ℓ encT idOf 1 1 k
          (fun {Γ} => otImplEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := Γ))
          (fun {Γ} => otImplDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := Γ))
          (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 false qR (Γ := Γ))
          (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 false false qR (Γ := Γ)))))
      (fun _ y => SlotSaltReach qR stepLeft y.2 ∧ SlotRespOK ℓ t y.1) (fsSlotActualXS ℓ n q) := by
  let b0 := qR - (stepLeft + 1)
  have hbEq : b0 + 1 = qR - stepLeft := by dsimp only [b0]; omega
  have hb32 : b0 + 1 < 2 ^ 32 := by dsimp only [b0]; omega
  let Γ_s := [.prod (.tbl (ostTy (Pt := Pt) ℓ)) (.tbl (saltSlotStTy (Pt := Pt) ℓ)),
    (CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]
  have hEncL := (sessOK_to_opq hw0 C encT (slotLiftC_otImplEncC_ok (Pt := Pt) (ℓ := ℓ) (n := n)
    hWin hw0 hPtLe hPtEq hℓ hW C encT idOf (Γ := Γ_s))).conseq
    (Q' := fun _ (y : (Ty.prod (.opt wireSaltCtT) (FsSimSlotStep.ostAT ℓ Pt)).denote) =>
      OstSlotOK y.2 ∧ (BitCodec.encode (y.1.map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc)
    (fun _ h => h) (fun _ y _ hy => ⟨hy.1, enc_opt_len_le_of_wireSaltCtBound y.1 hy.2⟩) le_rfl
  have hEncR := (sessOK_to_opq hw0 C encT (slotLiftC_slotSaltEncC_false_ok (Pt := Pt) (ℓ := ℓ) (n := n)
    hWin hw0 hPtLe hPtEq hℓ hW C encT idOf qR b0 hqR hb32 (Γ := Γ_s))).conseq
    (Q' := fun _ (y : (Ty.prod (.opt wireSaltCtT) (saltSlotStAT ℓ Pt)).denote) =>
      SaltSlotOK (qR - stepLeft) y.2 ∧
        (BitCodec.encode (y.1.map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc)
    (fun _ h => h) (fun _ y _ hy => ⟨hbEq ▸ hy.1, enc_opt_len_le_of_wireSaltCtBound y.1 hy.2⟩) le_rfl
  have hDecL := sessOK_to_opq hw0 C encT (slotLiftC_otImplDecC_cap_ok (Pt := Pt) (ℓ := ℓ) (n := n)
    hWin hw0 hPtLe hPtEq hℓ hW C encT idOf (capFs ℓ n) (capFs_le_sessQueryMaxSlot ℓ n) (Γ := Γ_s))
  have hDecR := (sessOK_to_opq hw0 C encT (slotLiftC_slotSaltDecC_cap_ok (Pt := Pt) (ℓ := ℓ) (n := n)
    hWin hw0 hPtLe hPtEq hℓ hW C encT idOf (capFs ℓ n) (capFs_le_sessQueryMaxSlot ℓ n)
    false false qR b0 hqR hb32 (Γ := Γ_s))).conseq
    (Q' := fun _ (y : (Ty.prod (.opt PlainT) (saltSlotStAT ℓ Pt)).denote) => SaltSlotOK (qR - stepLeft) y.2)
    (fun _ h => h) (fun _ _ _ hy => hbEq ▸ hy) le_rfl
  exact (slotLiftCOpq_slotRedHandleC_cap_ok (slTy := ostTy (Pt := Pt) ℓ) (srTy := saltSlotStTy (Pt := Pt) ℓ)
    hWin hw0 hℓ C encT idOf k hk OstSlotOK OstSlotOK (SaltSlotOK b0) (SaltSlotOK (qR - stepLeft))
    (fun _ h => h) (fun _ h => saltSlotOK_mono (Nat.sub_le_sub_left (Nat.le_succ stepLeft) qR) h)
    (fun {Γ} => otImplEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := Γ))
    (fun {Γ} => otImplDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := Γ))
    (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 false qR (Γ := Γ))
    (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 false false qR (Γ := Γ))
    (BeL := 40000 * ℓ + 2 ^ 29) (BeR := qR * 2 ^ 16 + 40000 * ℓ + 2 ^ 29)
    (BdL := 340 * capFs ℓ n + 3000 * ℓ + 2 ^ 28)
    (BdR := 340 * capFs ℓ n + 3000 * ℓ + qR * 2 ^ 16 + 2 ^ 28)
    hEncL hEncR hDecL hDecR t htP s hs.1 hs.2).conseq
    (fun _ h => h) (fun _ _ _ hy => ⟨⟨hy.1, hy.2.1⟩, hy.2.2⟩)
    (slotSaltRed_tight_budget_le hqR_le)

end SaltTightHandle

private def compNoQueriesB {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ t}, Comp O I Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query _ _ => false
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
    compNoQueriesB c && compNoQueriesB k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compNoQueriesB b

private theorem queriesIn_of_noQueriesB {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ t} (c : Comp O I Γ t), compNoQueriesB c = true → QueriesIn (fun _ => False) c := by
  intro Γ t c h; induction c with
  | ret _ | sample _ _ => trivial
  | query _ _ => exact Bool.noConfusion h
  | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
      simp only [compNoQueriesB, Bool.and_eq_true] at h; exact ⟨i1 h.1, i2 h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih h

private theorem compQFit_of_noQueriesB {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Γ t} (c : Comp O I Γ t) (hc : compNoQueriesB c = true := by rfl) (ρ : Env Γ) :
    compQFit A Q c ρ :=
  compQFit_of_queriesIn_shared A Q (fun _ => False) (fun _ _ h => h.elim) c ρ
    (queriesIn_of_noQueriesB c hc)

private theorem queriesIn_renameM_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (U : I.Tag → Prop) :
    ∀ {Γ Δ t} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t), QueriesIn U c → QueriesIn U (c.renameM ξ) := by
  intro Γ Δ t ξ c h; induction c generalizing Δ with
  | ret _ | sample _ _ => trivial
  | query _ _ => exact h
  | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
      exact ⟨i1 _ h.1, i2 _ h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih _ h

private theorem queriesIn_compilePureComp_noQueries {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (hSamp : ∀ s, QueriesIn (fun _ => False) (M.sampMacro s)) :
    ∀ {Γ t} (c : Comp O₁ I₁ Γ t), QueriesIn (fun _ => False) c → QueriesIn (fun _ => False) (compilePureComp M c) := by
  intro Γ t c h; induction c with
  | ret _ => trivial
  | sample s _ => exact ⟨trivial, queriesIn_renameM_local _ _ _ (hSamp s)⟩
  | query _ _ => exact h.elim
  | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 => exact ⟨i1 h.1, i2 h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih h

private theorem queriesIn_noQueries_slotCompileC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {Γ t} (c : SWComp ℓ Pt C encT idOf Γ t) (hc : compNoQueriesB c = true := by rfl) :
    QueriesIn (fun _ => False) (slotCompileC C ℓ encT idOf c) :=
  queriesIn_compilePureComp_noQueries (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf)
    (fun s => match s with
      | .inl () | .inr (.base false) => queriesIn_of_noQueriesB _ rfl
      | .inr .bool | .inr (.index _) | .inr (.base true) => trivial)
    c (queriesIn_of_noQueriesB c hc)

@[reducible] private def slotQDom (ℓ w n : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    ∀ g : (slotPadI ℓ Pt C encT w hw0).Tag, ((slotPadI ℓ Pt C encT w hw0).dom g).denote → Prop :=
  fun g x => g.isLeft = true ∧
    match g, x with
    | .inl (.inr (.inr g₀)), x₀ => SWQOk ℓ n Pt ((slotOtccaWireSurjR ℓ Pt w hw0).toQ g₀ x₀)
    | _, _ => True

private theorem noGameTag_to_slotQDom {ℓ w n : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    ∀ g x, NoGameTag ℓ Pt C encT w hw0 g → slotQDom ℓ w n Pt hw0 C encT g x := by
  rintro ((_ | ⟨_, hs⟩ | _) | _) _ ⟨hL, hN⟩
  · exact ⟨hL, trivial⟩
  · exact nomatch hs
  · exact hN.elim
  · exact Bool.noConfusion hL

private theorem compQFit_slotRedHandleC {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {slTy srTy : Ty (saltWireSig Pt ℓ)} (k : ℕ)
    (encL : ∀ {Γ}, SWComp ℓ Pt C encT idOf (slTy :: .prod (slotAdTy Pt ℓ) (.base .plain) :: Γ) (.prod (.opt (lctTy Pt ℓ)) slTy))
    (decL : ∀ {Γ}, SWComp ℓ Pt C encT idOf (slTy :: .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ) (.prod (.opt (.base .plain)) slTy))
    (encR : ∀ {Γ}, SWComp ℓ Pt C encT idOf (srTy :: .prod (slotAdTy Pt ℓ) (.base .plain) :: Γ) (.prod (.opt (lctTy Pt ℓ)) srTy))
    (decR : ∀ {Γ}, SWComp ℓ Pt C encT idOf (srTy :: .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ) (.prod (.opt (.base .plain)) srTy))
    (hNoEL : ∀ {Γ}, QueriesIn (fun _ => False) (slotCompileC C ℓ encT idOf (encL (Γ := Γ))))
    (hNoDL : ∀ {Γ}, QueriesIn (fun _ => False) (slotCompileC C ℓ encT idOf (decL (Γ := Γ))))
    (hNoER : ∀ {Γ}, QueriesIn (fun _ => False) (slotCompileC C ℓ encT idOf (encR (Γ := Γ))))
    (hNoDR : ∀ {Γ}, QueriesIn (fun _ => False) (slotCompileC C ℓ encT idOf (decR (Γ := Γ))))
    (t : (SlotG Pt ℓ).Domain) (ht : SWQOk ℓ n Pt t)
    (s : (Ty.prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy)) (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy))).denote) :
    compQFit (fsSlotPadA ℓ Pt C encT w hw0 n) (slotQDom ℓ w n Pt hw0 C encT)
      (slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf
        (slotRedHandleC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL decL encR decR)))
      (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) := by
  let A := fsSlotPadA ℓ Pt C encT w hw0 n
  let Q_dom := slotQDom ℓ w n Pt hw0 C encT
  change compQFit A Q_dom _ _; dsimp only [slotLiftCOpq]
  have hNG : ∀ {Γ' t'} (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ' t'),
      QueriesIn (fun _ => False) c → ∀ ρ : Env Γ', compQFit A Q_dom (slotLiftC hw0 C encT c) ρ :=
    fun c hc ρ => compQFit_of_queriesIn_shared A Q_dom (NoGameTag ℓ Pt C encT w hw0)
      (noGameTag_to_slotQDom hw0 C encT) _ ρ (queriesIn_noGame_slotLiftC hw0 C encT c hc)
  let Γ_q := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]
  rw [slotLiftC_slotRedHandleC_eq hw0 C encT idOf k encL decL encR decR]
  rcases t with ⟨a, pm⟩ | ⟨a, ct⟩
  · change compQFit A Q_dom (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
      (slotRedEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL encR (Γ := Γ_q)))) _
    rw [show slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (slotRedEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL encR (Γ := Γ_q))) = _ from
      slotLiftC_ite_qFree hw0 C encT _ _ _ rfl]
    dsimp only [compQFit]; split_ifs
    · dsimp only [slotLiftC, compWkTop1, reSampC, liftC, qFree, ↓reduceIte, Comp.inlR,
        Comp.renameM, Expr.renameM, compQFit, wireEval]
      refine ⟨⟨trivial, fun _ hx0 => ?_⟩, fun _ _ => trivial⟩
      cases mem_gsupp_pure hx0; refine ⟨rfl, ?_⟩
      change SWQOk ℓ n Pt (.inl (slotAdOfV (slotAdV a), pm)); rw [slotAdOfV_slotAdV]; exact ht
    · refine hNG _ ?_ _; exact ⟨⟨trivial, hNoER, trivial⟩, ⟨trivial, hNoEL, trivial⟩⟩
  · change compQFit A Q_dom (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
      (slotRedDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 k decL decR (Γ := Γ_q)))) _
    rw [show slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (slotRedDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 k decL decR (Γ := Γ_q))) = _ from
      slotLiftC_ite_qFree hw0 C encT _ _ _ rfl]
    dsimp only [compQFit]; split_ifs
    · dsimp only [slotLiftC, compWkTop1, reSampC, liftC, qFree, ↓reduceIte, Comp.inlR,
        Comp.renameM, Expr.renameM, compQFit, wireEval]
      refine ⟨⟨trivial, fun _ hx0 => ?_⟩, fun _ _ => trivial⟩
      cases mem_gsupp_pure hx0; refine ⟨rfl, ?_⟩
      change SWQOk ℓ n Pt (.inr (slotAdOfV (slotAdV a), wireSaltCtOfV (wireSaltCtV ct)))
      rw [slotAdOfV_slotAdV, wireSaltCtOfV_wireSaltCtV]; exact ht
    · refine hNG _ ?_ _; exact ⟨⟨trivial, hNoDR, trivial⟩, ⟨trivial, hNoDL, trivial⟩⟩

end TightDecAndQFit

/-! ## §3. Runtime Bundles for Fallback (`¬ hm_le`), Active `slotSaltRed`, & Active `slotWireRed` -/

section RuntimeBundles

attribute [local irreducible] gsupp defaultIdKey CryptoGames.Ratchet.LibsignalInst.lIds
  CryptoGames.HMAC.keyToBytes32

private def SlotRuntimeBundle (ℓ w n_red q : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (R_dyn : SWPadRed ℓ w Pt hw0 C encT) : Prop :=
  let I_pad := slotPadI ℓ Pt C encT w hw0
  let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
  let E := slotE ℓ Pt C encT w
  let EC := slotEC ℓ Pt C encT w hw0 n_red
  let C_max := 2 ^ 28 + 2 ^ 20 * fsQ q
  (R_dyn.init.cost ≤ C_max ∧ R_dyn.handle.cost ≤ C_max ∧ R_dyn.finish.cost ≤ C_max) ∧
  (LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R_dyn.init) ∧
   LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R_dyn.handle) ∧
   LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R_dyn.finish)) ∧
  (R_dyn.init.queries (SWWtPrim hw0 C encT) (fun _ => 0) ≤ 0 ∧
   R_dyn.init.queries (SWWtGame hw0 C encT) (fun _ => 0) ≤ 0 ∧
   R_dyn.handle.queries (SWWtPrim hw0 C encT) (fun _ => 0) ≤ 32 ∧
   R_dyn.handle.queries (SWWtGame hw0 C encT) (fun _ => 0) ≤ 1 ∧
   R_dyn.finish.queries (SWWtPrim hw0 C encT) (fun _ => 0) ≤ 0 ∧
   R_dyn.finish.queries (SWWtGame hw0 C encT) (fun _ => 0) ≤ 0) ∧
  ∃ (Reach : ((IdentityKey × IdentityKey) × Unit) → ℕ → R_dyn.σ.denote → Prop)
    (XI : Env [dynInTy .unit] → ℕ) (XS : Env [R_dyn.σ, SWQ ℓ Pt] → ℕ) (XF : Env [R_dyn.σ, .bool] → ℕ),
    CompXBSum A E EC R_dyn.init XI ∧ (∀ xIn, XI (.cons xIn .nil) ≤ fsSlotActualXI q) ∧
    CompXBSum A E EC R_dyn.handle XS ∧
    (∀ xIn k t s, k < fsQ q → SWQOk ℓ n_red Pt t → Reach xIn (k + 1) s →
      XS (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ≤ fsSlotActualXS ℓ n_red q) ∧
    CompXBSum A E EC R_dyn.finish XF ∧
    (∀ xIn k s b, k ≤ fsQ q → Reach xIn k s → XF (.cons s (.cons b .nil)) ≤ fsSlotActualXF) ∧
    (∀ xIn v, v ∈ gsupp I_pad A (wireEval R_dyn.init (.cons xIn .nil)) → Reach xIn (fsQ q) v.2) ∧
    (∀ xIn k t s, k < fsQ q → SWQOk ℓ n_red Pt t → Reach xIn (k + 1) s →
      ∀ v ∈ gsupp I_pad A (wireEval R_dyn.handle (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))),
        2 * (5 + (slotRTSer (ℓ := ℓ) (Pt := Pt) w).time v.1 + 5) ≤ fsOtherTS ℓ q ∧
        SWPostStep ℓ Pt t ((slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1) ∧ Reach xIn k v.2) ∧
    (∀ xIn, ValFitsW w (aEnc ℓ Pt) (dynInTy .unit) xIn → compFitsW w (aEnc ℓ Pt) A R_dyn.init (.cons xIn .nil)) ∧
    (∀ xIn k t s, k < fsQ q → SWQOk ℓ n_red Pt t → Reach xIn (k + 1) s →
      compFitsW w (aEnc ℓ Pt) A R_dyn.handle (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
    (∀ xIn k s b, k ≤ fsQ q → Reach xIn k s → compFitsW w (aEnc ℓ Pt) A R_dyn.finish (.cons s (.cons b .nil))) ∧
    (∀ xIn, compQFit A (slotQDom ℓ w n_red Pt hw0 C encT) R_dyn.init (.cons xIn .nil)) ∧
    (∀ xIn k t s, k < fsQ q → SWQOk ℓ n_red Pt t → Reach xIn (k + 1) s →
      compQFit A (slotQDom ℓ w n_red Pt hw0 C encT) R_dyn.handle (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
    (∀ xIn k s b, k ≤ fsQ q → Reach xIn k s → compQFit A (slotQDom ℓ w n_red Pt hw0 C encT) R_dyn.finish (.cons s (.cons b .nil)))

private theorem slotRuntimeBundle_congr {ℓ w n_red q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {R₁ R₂ : SWPadRed ℓ w Pt hw0 C encT} (hEq : R₁ = R₂) (h : SlotRuntimeBundle ℓ w n_red q Pt hw0 C encT R₂) :
    SlotRuntimeBundle ℓ w n_red q Pt hw0 C encT R₁ := by subst hEq; exact h

private theorem mkSlotLayoutOK {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    ∀ {Γ' t'} (cm : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) Γ' t'),
      compNodes cm ≤ 4680 →
      LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst
        (compReq (slotE ℓ Pt C encT w) (slotEC ℓ Pt C encT w hw0 n_red) cm) := fun cm hnd =>
  layoutOK_of_compReq_le ((compReq_le_nodes (slotE ℓ Pt C encT w) (slotEC ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red)
    (by decide : 4 ≤ 7) (fsEMF_extR7 hWin.1 C encT)
    (slotEC_extRC7 (pos_of_ramWordWindow hWin) C encT) cm).trans (by omega))

private theorem mkSlotHandleLayoutOK {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    ∀ {σ₀ : Ty (atomicSig ℓ Pt)}
      (cEnc : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0)
        [.prod slotAdT PlainT, σ₀, SWQ ℓ Pt, IdsT ℓ Pt] (.prod (SWR ℓ Pt) σ₀))
      (cDec : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0)
        [.prod slotAdT wireSaltCtT, σ₀, SWQ ℓ Pt, IdsT ℓ Pt] (.prod (SWR ℓ Pt) σ₀)),
      compNodes cEnc ≤ 3500 → compNodes cDec ≤ 3500 →
      LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst
        (compReq (slotE ℓ Pt C encT w) (slotEC ℓ Pt C encT w hw0 n_red)
          (dynHandleWrap (.caseSum (.var (.succ .zero)) cEnc cDec))) := by
  intro hw0 σ₀ cEnc cDec hnE hnD
  let E := slotE ℓ Pt C encT w; let EC := slotEC ℓ Pt C encT w hw0 n_red
  have hExtR := fsEMF_extR7 (Pt := Pt) (ℓ := ℓ) hWin.1 C encT
  have hExtRC := slotEC_extRC7 (Pt := Pt) (ℓ := ℓ) (n := n_red) hw0 C encT
  refine layoutOK_of_compReq_le ?_
  have hr1 := exprReq_le_nodes E (by decide : 4 ≤ 7) hExtR (Expr.snd .v0 : Expr _ [σ₀.prod (IdsT ℓ Pt), SWQ ℓ Pt] _)
  have hr2 := exprReq_le_nodes E (by decide : 4 ≤ 7) hExtR (Expr.v2 : Expr _ [IdsT ℓ Pt, σ₀.prod (IdsT ℓ Pt), SWQ ℓ Pt] _)
  have hr3 := exprReq_le_nodes E (by decide : 4 ≤ 7) hExtR (Expr.fst .v2 : Expr _ [SWQ ℓ Pt, IdsT ℓ Pt, σ₀.prod (IdsT ℓ Pt), SWQ ℓ Pt] _)
  have hr4 := exprReq_le_nodes E (by decide : 4 ≤ 7) hExtR
    (Expr.pair (.fst .v0) (.pair (.snd .v0) .v3) : Expr _ [(SWR ℓ Pt).prod σ₀, σ₀, SWQ ℓ Pt, IdsT ℓ Pt, σ₀.prod (IdsT ℓ Pt), SWQ ℓ Pt] _)
  have hrv := exprReq_le_nodes E (by decide : 4 ≤ 7) hExtR
    (Expr.var (ren3 (a := σ₀) (b := SWQ ℓ Pt) (c := IdsT ℓ Pt) (Γ := [σ₀.prod (IdsT ℓ Pt), SWQ ℓ Pt]) (.succ .zero)) :
      Expr _ [σ₀, SWQ ℓ Pt, IdsT ℓ Pt, σ₀.prod (IdsT ℓ Pt), SWQ ℓ Pt] _)
  dsimp only [exprNodes, Expr.v0, Expr.v2, Expr.v3] at hr1 hr2 hr3 hr4 hrv
  have hrE := compReq_le_nodes E EC (by decide : 4 ≤ 7) hExtR hExtRC (cEnc.renameM (liftRen (ren3 (Γ := [σ₀.prod (IdsT ℓ Pt), SWQ ℓ Pt]))))
  have hrD := compReq_le_nodes E EC (by decide : 4 ≤ 7) hExtR hExtRC (cDec.renameM (liftRen (ren3 (Γ := [σ₀.prod (IdsT ℓ Pt), SWQ ℓ Pt]))))
  rw [compNodes_renameM] at hrE hrD
  dsimp only [dynHandleWrap, Expr.v0, Expr.v2, Expr.v3, Comp.renameM, Expr.renameM, compReq]
  change max 3 (max (exprReq E _ + 1) (max 3 (max (exprReq E _ + 1)
    (max 3 (max (exprReq E _ + 1) (max 3 (max (max 4 (max (exprReq E _ + 1)
      (max (compReq E EC _ + 3) (compReq E EC _ + 3))) + 1) (exprReq E _ + 2)) + 2)) + 2)) + 2)) ≤ 32764
  omega

private theorem swCostOf {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (id0 : IdentityKey)
    {Γ t} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    (hm : maxLIdsC (reSampC (fsSampFn ℓ Pt w hw0) c) = 0)
    (hle : (SWLiftCore hw0 C encT (instDynComp (pureOpLiftFs ℓ Pt C encT) id0 id0
      (reSampC (fsSampFn ℓ Pt w hw0) c))).cost ≤ 2 ^ 28 + 2 ^ 20 * fsQ q - 20) :
    (slotDynLiftC hw0 C encT c).cost + 20 ≤ 2 ^ 28 + 2 ^ 20 * fsQ q := by
  dsimp only [slotDynLiftC]; rw [cost_inlR]
  have hc := cost_liftC_elimDynComp_le (pureOpEmbFs ℓ Pt C encT) _ (SWEmb ℓ Pt) (SWTbl ℓ Pt C encT)
    (noStbl _) (fsTblAdv_pure_none ℓ Pt C encT (SlotG Pt ℓ)) id0 id0
    (reSampC (fsSampFn ℓ Pt w hw0) c)
  rw [hm, Nat.mul_zero, Nat.add_zero] at hc
  exact (Nat.add_le_add_right (hc.trans hle) 20).trans (by omega)

private theorem swNodesOf {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (id0 : IdentityKey)
    {Γ t} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    (hle : compNodes (SWLiftCore hw0 C encT (instDynComp (pureOpLiftFs ℓ Pt C encT) id0 id0
      (reSampC (fsSampFn ℓ Pt w hw0) c))) ≤ 100) :
    compNodes (slotDynLiftC hw0 C encT c) + 30 ≤ 4680 := by
  dsimp only [slotDynLiftC]; rw [compNodes_inlR]
  have hn := compNodes_liftC_elimDynComp_le (pureOpEmbFs ℓ Pt C encT) _ (SWEmb ℓ Pt)
    (SWTbl ℓ Pt C encT) (noStbl _) (fsTblAdv_pure_none ℓ Pt C encT (SlotG Pt ℓ)) id0 id0
    (reSampC (fsSampFn ℓ Pt w hw0) c)
  exact (Nat.add_le_add_right (hn.trans (Nat.mul_le_mul_left 9 hle)) 30).trans (by clear * -; bound_solve)

private theorem dynFsSlotFallback_runtime_bundle {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hℓ : ℓ < 10 ^ 6) (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_fb : CostedReduction (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt)
        (SlotG Pt ℓ) (slotOtccaCodec ℓ Pt) .unit .unit .bool .bool :=
      ⟨.unit, .ret (.pair .unit .unit), .ret (.pair (.inl .none) .unit), .ret (.bool false)⟩
    SlotRuntimeBundle ℓ w n_red q Pt hw0 C encT
      (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
        (reSampR (fsSampFn ℓ Pt w hw0) (elimDynRed (pureOpLiftFs ℓ Pt C encT) (liftStaticRed R_fb)))) := by
  intro hw0 R_fb
  let R_dyn := SWLiftDynR hw0 C encT (liftStaticRed R_fb)
  refine slotRuntimeBundle_congr hw0 C encT
    (congrArg (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0))
      (reSampR_elimDynRed (pureOpLiftFs ℓ Pt C encT) (fsSampFn ℓ Pt w hw0) (liftStaticRed R_fb))) ?_
  let I_pad := slotPadI ℓ Pt C encT w hw0; let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
  let E := slotE ℓ Pt C encT w; let EC := slotEC ℓ Pt C encT w hw0 n_red
  have hfin : GsuppFiniteAll (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red) :=
    slotPadA_gsuppFinite (Pt := Pt) (ℓ := ℓ) (n := n_red) hw0 hLaw C encT
  have hp := fsLiftRest1_elimDynRed_phases hw0 C encT (liftStaticRed R_fb)
  have hW := dynWrap_cost_nodes_queries (fun _ => 0)
    (slotDynLiftC hw0 C encT (liftStaticRed R_fb).init)
    (slotDynLiftC hw0 C encT (liftStaticRed R_fb).handle)
    (slotDynLiftC hw0 C encT (liftStaticRed R_fb).finish)
  have hCN : (R_dyn.init.cost ≤ 2 ^ 28 + 2 ^ 20 * fsQ q ∧ R_dyn.handle.cost ≤ 2 ^ 28 + 2 ^ 20 * fsQ q ∧
      R_dyn.finish.cost ≤ 2 ^ 28 + 2 ^ 20 * fsQ q) ∧
      (compNodes R_dyn.init ≤ 4680 ∧ compNodes R_dyn.handle ≤ 4680 ∧ compNodes R_dyn.finish ≤ 4680) := by
    refine ⟨⟨by rw [hp.1]; refine hW.1.1.trans ?_; dsimp only [slotDynLiftC, SWLiftCore, R_fb,
      liftStaticRed, liftStaticC, liftStaticE, elimDynComp, elimDynExpr, reSampC, liftC, liftE,
      guardQ, qFree]; simp only [Bool.and_self, ↓reduceIte, Comp.inlR, Comp.cost, Expr.cost]; omega,
      by rw [hp.2.1]; refine hW.1.2.1.trans ?_; dsimp only [slotDynLiftC, SWLiftCore, R_fb,
        liftStaticRed, liftStaticC, liftStaticE, elimDynComp, elimDynExpr, reSampC, liftC,
        liftE, guardQ, qFree]; simp only [Bool.and_self, ↓reduceIte, Comp.inlR, Comp.cost, Expr.cost]; omega,
      by rw [hp.2.2]; refine hW.1.2.2.trans ?_; dsimp only [slotDynLiftC, SWLiftCore, R_fb,
        liftStaticRed, liftStaticC, liftStaticE, elimDynComp, elimDynExpr, reSampC, liftC,
        liftE, guardQ, qFree, Comp.inlR, Comp.cost, Expr.cost]; omega⟩,
      ⟨by rw [hp.1]; refine hW.2.1.1.trans ?_; dsimp only [slotDynLiftC, SWLiftCore, R_fb,
        liftStaticRed, liftStaticC, liftStaticE, elimDynComp, elimDynExpr, reSampC, liftC,
        liftE, guardQ, qFree]; simp only [Bool.and_self, ↓reduceIte, Comp.inlR, compNodes, exprNodes]; omega,
      by rw [hp.2.1]; refine hW.2.1.2.1.trans ?_; dsimp only [slotDynLiftC, SWLiftCore, R_fb,
        liftStaticRed, liftStaticC, liftStaticE, elimDynComp, elimDynExpr, reSampC, liftC,
        liftE, guardQ, qFree]; simp only [Bool.and_self, ↓reduceIte, Comp.inlR, compNodes, exprNodes]; omega,
      by rw [hp.2.2]; refine hW.2.1.2.2.trans ?_; dsimp only [slotDynLiftC, SWLiftCore, R_fb,
        liftStaticRed, liftStaticC, liftStaticE, elimDynComp, elimDynExpr, reSampC, liftC,
        liftE, guardQ, qFree, Comp.inlR, compNodes, exprNodes]; omega⟩⟩
  have hqFb : ∀ wt : I_pad.Tag → ℕ,
      R_dyn.init.queries wt (fun _ => 0) = 0 ∧
        R_dyn.handle.queries wt (fun _ => 0) = 0 ∧
        R_dyn.finish.queries wt (fun _ => 0) = 0 := fun wt => by
    have hq := queries_swLiftDynR_phases hw0 C encT wt (liftStaticRed R_fb)
    refine ⟨hq.1.trans ?_, hq.2.1.trans ?_, hq.2.2.trans ?_⟩ <;>
    · dsimp only [SWLiftCore, R_fb, liftStaticRed, liftStaticC, liftStaticE, elimDynComp,
      elimDynExpr, reSampC, liftC, liftE, guardQ, qFree]
      simp only [Bool.and_self, ↓reduceIte, Comp.queries]
  refine ⟨hCN.1, ⟨mkSlotLayoutOK hWin C encT _ hCN.2.1, mkSlotLayoutOK hWin C encT _ hCN.2.2.1, mkSlotLayoutOK hWin C encT _ hCN.2.2.2⟩,
    ⟨(hqFb _).1.le, (hqFb _).1.le, (hqFb _).2.1.le.trans (by decide), (hqFb _).2.1.le.trans (by decide), (hqFb _).2.2.le, (hqFb _).2.2.le⟩,
    fun xIn _ s => s = ((), xIn.1), exactX A E EC R_dyn.init, exactX A E EC R_dyn.handle, exactX A E EC R_dyn.finish,
    compXBSum_of_compXB (compXB_exactX A E EC hfin R_dyn.init),
    fun ⟨⟨idA, idB⟩, ⟨⟩⟩ => by
      rw [hp.1]
      exact (exactX_dynInitWrap_le (rIn := .unit) (σ₀ := .unit) A E EC
        (slotDynLiftC hw0 C encT (liftStaticRed R_fb).init) idA idB ()).trans (Nat.zero_le _),
    compXBSum_of_compXB (compXB_exactX A E EC hfin R_dyn.handle),
    fun _ _ t ⟨st, ids⟩ _ _ _ => by
      rw [hp.2.1]
      exact (exactX_dynHandleWrap_le (σ₀ := .unit) A E EC
        (slotDynLiftC hw0 C encT (liftStaticRed R_fb).handle) st ((slotOtccaCodec ℓ Pt).qenc t)
        ids.1 ids.2).trans (Nat.zero_le _),
    compXBSum_of_compXB (compXB_exactX A E EC hfin R_dyn.finish),
    fun _ _ ⟨st, ids⟩ b _ _ => by
      rw [hp.2.2]
      exact (exactX_dynFinishWrap_le (σ₀ := .unit) A E EC
        (slotDynLiftC hw0 C encT (liftStaticRed R_fb).finish) st b ids.1 ids.2).trans
        (Nat.zero_le _),
    fun ⟨⟨idA, idB⟩, ⟨⟩⟩ v hv => by
      rw [hp.1] at hv
      obtain ⟨v0, hv0, rfl⟩ := mem_gsupp_dynInitWrap (rIn := .unit) (σ₀ := .unit) A _ idA idB () hv
      dsimp only [slotDynLiftC, SWLiftCore, R_fb, liftStaticRed, liftStaticC, liftStaticE,
        elimDynComp, elimDynExpr, reSampC, liftC, liftE, guardQ, qFree, Comp.inlR, wireEval] at hv0
      cases mem_gsupp_pure hv0; rfl,
    fun ⟨⟨idA, idB⟩, ⟨⟩⟩ _ t _ _ _ hR v hv => by
      rcases hR with rfl; rw [hp.2.1] at hv
      obtain ⟨v0, hv0, rfl⟩ := mem_gsupp_dynHandleWrap (σ₀ := .unit) A _ () ((slotOtccaCodec ℓ Pt).qenc t) idA idB hv
      dsimp only [slotDynLiftC, SWLiftCore, R_fb, liftStaticRed, liftStaticC, liftStaticE,
        elimDynComp, elimDynExpr, reSampC, liftC, liftE, guardQ, qFree, Comp.inlR, wireEval] at hv0
      cases mem_gsupp_pure hv0; dsimp only [Expr.eval]
      have hbits := slotRTSer_bits_inl (ℓ := ℓ) (Pt := Pt) w none
      dsimp only [Option.map] at hbits
      refine ⟨slotRTSer_time_le (.inl ((0, (0, none), ⟨0#32, [], List.Vector.replicate 32 0#8, none⟩), List.Vector.replicate ℓ 0#8)) (.inl none)
          (by dsimp only [SlotRespOK, fsSlotAnsCap, Option.map]; rw [encode_option_none_len]; omega),
        ⟨by rw [hbits, encode_option_none_len]; exact sessSlotAnsCap_pos ℓ t, ?_⟩, rfl⟩
      rw [hbits]; rcases t with am | ac
      · have hd : (gameOf (SlotG Pt ℓ)).decR (.inl am) (BitCodec.encode (none : Option LibsignalCiphertextWithSalt32)) = none :=
          @nativeWire_decodeOut _ (OracleRangeCodec.codec (G := SlotG Pt ℓ) (.inl am)) (slotG_range_lawful hLaw (.inl am)) default none
        rw [hd]; exact slotG_sigma_split (.inl am) none
      · have hd : (gameOf (SlotG Pt ℓ)).decR (.inr ac) (BitCodec.encode (none : Option (Plain ℓ))) = none :=
          @nativeWire_decodeOut _ (OracleRangeCodec.codec (G := SlotG Pt ℓ) (.inr ac)) (slotG_range_lawful hLaw (.inr ac)) default none
        change BitCodec.encode (⟨Sum.inr ac, (gameOf (SlotG Pt ℓ)).decR (.inr ac) (BitCodec.encode (none : Option (Plain ℓ)))⟩ : Σ q', (SlotG Pt ℓ).Range q') =
          BitCodec.encode (Sum.inr ac : (SlotG Pt ℓ).Domain) ++ BitCodec.encode (none : Option (Plain ℓ))
        rw [hd]; exact slotG_sigma_split (.inr ac) none,
    fun ⟨⟨idA, idB⟩, ⟨⟩⟩ _ => by
      rw [hp.1]
      exact compFitsW_dynInitWrap (rIn := .unit) (σ₀ := .unit) hWin.1 A _ idA idB () trivial
        ⟨trivial, trivial⟩,
    fun ⟨⟨idA, idB⟩, ⟨⟩⟩ _ t _ _ ht hR => by
      rcases hR with rfl; rw [hp.2.1]
      exact compFitsW_dynHandleWrap (σ₀ := .unit) hWin.1 A _ () ((slotOtccaCodec ℓ Pt).qenc t) idA idB trivial
        (valFitsW_slotQenc hWin hℓ hWRAM t ht.1.1 (natFieldsFit_slot_of_natFit60 hWin.1 t ht.1.2.1))
        (by dsimp only [slotDynLiftC, SWLiftCore, R_fb, liftStaticRed, liftStaticC,
          liftStaticE, elimDynComp, elimDynExpr, reSampC, liftC, liftE, guardQ, qFree,
          Comp.inlR, compFitsW]; exact ⟨trivial, trivial⟩),
    fun _ _ _ b _ hR => by
      rcases hR with rfl; rw [hp.2.2]
      exact compFitsW_dynFinishWrap (σ₀ := .unit) hWin.1 A _ () b _ _ trivial trivial
        (by dsimp only [slotDynLiftC, SWLiftCore, R_fb, liftStaticRed, liftStaticC,
          liftStaticE, elimDynComp, elimDynExpr, reSampC, liftC, liftE, guardQ, qFree,
          Comp.inlR, compFitsW]; trivial),
    fun _ => compQFit_of_noQueriesB A _ R_dyn.init rfl _,
    fun _ _ _ _ _ _ _ => compQFit_of_noQueriesB A _ R_dyn.handle rfl _,
    fun _ _ _ _ _ _ => compQFit_of_noQueriesB A _ R_dyn.finish rfl _⟩

private theorem slotWire_hHandleEq_local {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (idOf : Party → IdentityKey) (encT : Pt → PublicKey) (qR m : ℕ) :
    (Comp.inlR _ _ (SWLiftCore hw0 C encT (reSampC (fsSampFn ℓ Pt w hw0)
        (fsSlotWireRedAtomic (Pt := Pt) C ℓ encT idOf qR m).handle)) :
      Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) _ _) =
    slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf
      (slotRedHandleC C clampedProtoSignalCodec ℓ encT idOf 1 1 (m / 2)
        (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 false qR (Γ := Γ))
        (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 true false qR (Γ := Γ))
        (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 true qR (Γ := Γ))
        (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 false true qR (Γ := Γ)))) := rfl

private theorem slotUnpadA_gsuppFinite {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n_red : ℕ} (hw0 : 0 < w) (hLaw : LawfulBitCodec Pt) (C : Crypto) (encT : Pt → PublicKey) :
    GsuppFiniteAll (SWOpq ℓ w Pt hw0 C encT) (fun g x y => (fsSlotPadA ℓ Pt C encT w hw0 n_red) (.inl g) x y) := by
  refine gsupp_finite_of_ansFinite _ fun g _ => ?_; rcases g with o | ⟨_, hs⟩ | g₀
  · exact (Computational.Proofs.WordRAM.Session.FsSim1Inst.fsCovPrimAns_finite o).subset fun _ h => h
  · exact nomatch hs
  · exact (Computational.Proofs.WordRAM.Session.FsSim1Inst.finite_of_layEnc_le hLaw _ (slotOtccaCod_adm g₀) (fsSlotAnsCap ℓ g₀)).subset fun _ h => h

private theorem compFitsW_slotDynLift {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey)
    {Γ t} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t) (ρ : Env Γ)
    (hStat : compFitsW w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (Comp.inlR _ (SWRestAdv ℓ Pt C encT)
        (SWLiftCore hw0 C encT (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB (reSampC (fsSampFn ℓ Pt w hw0) c)))) ρ) :
    compFitsW w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (slotDynLiftC hw0 C encT c) (appendEnv ρ (.cons (idA, idB) .nil)) := by
  let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
  exact (compFitsW_inlR_iff (SWOpq ℓ w Pt hw0 C encT) (SWRestAdv ℓ Pt C encT) w (aEnc ℓ Pt) A _ _).mpr
    (compFitsW_liftC_elimDynComp (pureOpEmbFs ℓ Pt C encT) hWin _ (SWEmb ℓ Pt) (SWTbl ℓ Pt C encT) (noStbl _)
      (fsTblAdv_pure_none ℓ Pt C encT (SlotG Pt ℓ)) (fun g x y => A (.inl g) x y) idA idB _ ρ
      ((compFitsW_inlR_iff (SWOpq ℓ w Pt hw0 C encT) (SWRestAdv ℓ Pt C encT) w (aEnc ℓ Pt) A _ ρ).mp hStat))

private theorem exactX_slotDynLift_raw_le {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (hLaw : LawfulBitCodec Pt) (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey)
    {Γ t} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    (hMax : maxLIdsC (reSampC (fsSampFn ℓ Pt w hw0) c) = 0) (ρ : Env Γ) :
    exactX (fsSlotPadA ℓ Pt C encT w hw0 n_red) (slotE ℓ Pt C encT w) (slotEC ℓ Pt C encT w hw0 n_red)
      (slotDynLiftC hw0 C encT c) (appendEnv ρ (.cons (idA, idB) .nil)) ≤
    exactX (fsSlotPadA ℓ Pt C encT w hw0 n_red) (slotE ℓ Pt C encT w) (slotEC ℓ Pt C encT w hw0 n_red)
      (Comp.inlR _ (SWRestAdv ℓ Pt C encT)
        (SWLiftCore hw0 C encT (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB (reSampC (fsSampFn ℓ Pt w hw0) c)))) ρ := by
  let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
  let E := slotE ℓ Pt C encT w
  let EC := slotEC ℓ Pt C encT w hw0 n_red
  have h0 := exactX_liftC_elimDynComp_le (pureOpEmbFs ℓ Pt C encT) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    (SWEmb ℓ Pt) (SWTbl ℓ Pt C encT) (noStbl _) (fsTblAdv_pure_none ℓ Pt C encT (SlotG Pt ℓ))
    (fun g x y => A (.inl g) x y) (slotUnpadA_gsuppFinite (n_red := n_red) hw0 hLaw C encT)
    E (Computational.Proofs.WordRAM.Session.ElimDynTransferBase.unpadEC _ _ EC) idA idB (reSampC (fsSampFn ℓ Pt w hw0) c) ρ
  rw [hMax, Nat.mul_zero, Nat.add_zero] at h0
  exact (exactX_inlR_eq _ (SWRestAdv ℓ Pt C encT) A E EC _ _).trans_le
    (h0.trans (exactX_inlR_eq _ (SWRestAdv ℓ Pt C encT) A E EC _ ρ).symm.le)

private theorem exactX_slotDynLift_le {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (hLaw : LawfulBitCodec Pt) (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey)
    {Γ t} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    (hMax : maxLIdsC (reSampC (fsSampFn ℓ Pt w hw0) c) = 0) (ρ : Env Γ) :
    exactX (fsSlotPadA ℓ Pt C encT w hw0 n_red) (slotE ℓ Pt C encT w) (slotEC ℓ Pt C encT w hw0 n_red)
      (slotDynLiftC hw0 C encT c) (appendEnv ρ (.cons (idA, idB) .nil)) ≤
    exactX (fsSlotPadA ℓ Pt C encT w hw0 n_red) (slotE ℓ Pt C encT w) (slotEC ℓ Pt C encT w hw0 n_red)
      (slotLiftC hw0 C encT (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c)) ρ :=
  (exactX_slotDynLift_raw_le hw0 hLaw C encT idA idB c hMax ρ).trans
    (congrArg (fun x => exactX (fsSlotPadA ℓ Pt C encT w hw0 n_red) (slotE ℓ Pt C encT w)
      (slotEC ℓ Pt C encT w hw0 n_red) (Comp.inlR _ (SWRestAdv ℓ Pt C encT) (SWLiftCore hw0 C encT x)) ρ)
      (reSampC_instDynComp (pureOpLiftFs ℓ Pt C encT) (fsSampFn ℓ Pt w hw0) idA idB c).symm).le

private theorem sessOK_exactX_le {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ}
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) {Γ t P cm Q B}
    (hOK : SWSOK (n := n) (Γ := Γ) (t := t) hw0 C encT P cm Q B)
    (ρ : Env Γ) (hp : P ρ) (hf : EnvFitsW w (aEnc ℓ Pt) ρ) :
    exactX (fsSlotPadA ℓ Pt C encT w hw0 n) (slotE ℓ Pt C encT w) (slotEC ℓ Pt C encT w hw0 n) cm ρ ≤ B :=
  (exactX_le_dynX_slot (n := n) hw0 C encT cm ρ).trans (hOK.dyn ρ hp hf)

private theorem comp_caseSum_inj {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ a b v} {e₁ e₂ : Expr O Γ (.sum a b)} {l₁ l₂ : Comp O I (a :: Γ) v} {r₁ r₂ : Comp O I (b :: Γ) v}
    (h : Comp.caseSum e₁ l₁ r₁ = Comp.caseSum e₂ l₂ r₂) : l₁ = l₂ ∧ r₁ = r₂ :=
  ⟨eq_of_heq (Comp.caseSum.inj h).2.2.2.1, eq_of_heq (Comp.caseSum.inj h).2.2.2.2⟩
private theorem comp_ite_inj {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ t} {b₁ b₂ : Expr O Γ .bool} {c₁ c₂ d₁ d₂ : Comp O I Γ t}
    (h : Comp.ite b₁ c₁ d₁ = Comp.ite b₂ c₂ d₂) : c₁ = c₂ ∧
      d₁ = d₂ := ⟨(Comp.ite.inj h).2.1, (Comp.ite.inj h).2.2⟩
private theorem comp_bind_inj {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ t u} {c₁ c₂ : Comp O I Γ t} {k₁ k₂ : Comp O I (t :: Γ) u}
    (h : Comp.bind c₁ k₁ = Comp.bind c₂ k₂) : c₁ = c₂ ∧ k₁ = k₂ :=
  ⟨eq_of_heq (Comp.bind.inj h).2.1, eq_of_heq (Comp.bind.inj h).2.2⟩

private theorem mem_gsupp_slotDynLift {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey)
    {Γ t} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t) (ρ : Env Γ) (v0 : t.denote)
    (hv : v0 ∈ gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (wireEval (Comp.inlR _ (SWRestFs ℓ Pt) (SWLiftCore hw0 C encT (elimDynComp (pureOpLiftFs ℓ Pt C encT) (reSampC (fsSampFn ℓ Pt w hw0) c))))
        (appendEnv ρ (.cons (idA, idB) .nil)))) :
    v0 ∈ gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (wireEval (Comp.inlR _ (SWRestAdv ℓ Pt C encT)
        (SWLiftCore hw0 C encT (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB (reSampC (fsSampFn ℓ Pt w hw0) c)))) ρ) :=
  ((gsupp_inlR_eq _ (SWRestFs ℓ Pt) _ _ _).trans
    ((congrArg (gsupp _ _) (wireEval_liftC_elimDynComp_eq (pureOpEmbFs ℓ Pt C encT) _ (SWEmb ℓ Pt)
      (SWTbl ℓ Pt C encT) (noStbl _) (fsTblAdv_pure_none ℓ Pt C encT (SlotG Pt ℓ)) idA idB _ ρ)).trans
      (gsupp_inlR_eq _ (SWRestAdv ℓ Pt C encT) _ _ ρ).symm)) ▸ hv

private theorem mem_gsupp_slotDynLift_fsCov {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey)
    {Γ t} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    {c_at : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t}
    (hInst : instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c = c_at) (ρ : Env Γ) (v0 : t.denote)
    (hv : v0 ∈ gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (wireEval (Comp.inlR _ (SWRestFs ℓ Pt) (SWLiftCore hw0 C encT (elimDynComp (pureOpLiftFs ℓ Pt C encT) (reSampC (fsSampFn ℓ Pt w hw0) c))))
        (appendEnv ρ (.cons (idA, idB) .nil)))) :
    v0 ∈ gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (wireEval (Comp.inlR _ (SWRestFs ℓ Pt) (SWLiftCore hw0 C encT (reSampC (fsSampFn ℓ Pt w hw0) c_at))) ρ) := by
  subst hInst
  have h1 := mem_gsupp_slotDynLift (n_red := n_red) hw0 C encT idA idB c ρ v0 hv
  let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
  let cCore := SWLiftCore hw0 C encT (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB (reSampC (fsSampFn ℓ Pt w hw0) c))
  have h2 := (gsupp_inlR_eq (SWOpq ℓ w Pt hw0 C encT) (SWRestAdv ℓ Pt C encT) A cCore ρ).trans
    (gsupp_inlR_eq (SWOpq ℓ w Pt hw0 C encT) (SWRestFs ℓ Pt) A cCore ρ).symm
  exact (congrArg (fun x => gsupp (slotPadI ℓ Pt C encT w hw0) A
    (wireEval (Comp.inlR _ (SWRestFs ℓ Pt) (SWLiftCore hw0 C encT x)) ρ))
    (reSampC_instDynComp (pureOpLiftFs ℓ Pt C encT) (fsSampFn ℓ Pt w hw0) idA idB c).symm) ▸ (h2 ▸ h1)

private theorem mem_gsupp_slotDynLift_at {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey)
    {Γ t} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    {c_at : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t}
    (hInst : instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c = c_at) (ρ : Env Γ) (v0 : t.denote)
    (hv : v0 ∈ gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (wireEval (Comp.inlR _ (SWRestFs ℓ Pt) (SWLiftCore hw0 C encT (elimDynComp (pureOpLiftFs ℓ Pt C encT) (reSampC (fsSampFn ℓ Pt w hw0) c))))
        (appendEnv ρ (.cons (idA, idB) .nil)))) :
    v0 ∈ gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (wireEval (Comp.inlR _ (SWRestAdv ℓ Pt C encT) (SWLiftCore hw0 C encT (reSampC (fsSampFn ℓ Pt w hw0) c_at))) ρ) := by
  subst hInst
  exact (congrArg (fun x => gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
    (wireEval (Comp.inlR _ (SWRestAdv ℓ Pt C encT) (SWLiftCore hw0 C encT x)) ρ))
    (reSampC_instDynComp (pureOpLiftFs ℓ Pt C encT) (fsSampFn ℓ Pt w hw0) idA idB c).symm) ▸
    (mem_gsupp_slotDynLift (n_red := n_red) hw0 C encT idA idB c ρ v0 hv)

attribute [local irreducible] compFitsW

private theorem compFitsW_slotDynLift_fsCov {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey)
    {Γ t} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    {c_at : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t}
    (hInst : instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c = c_at) (ρ : Env Γ)
    (hStat : compFitsW w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (Comp.inlR _ (SWRestFs ℓ Pt) (SWLiftCore hw0 C encT (reSampC (fsSampFn ℓ Pt w hw0) c_at))) ρ) :
    compFitsW w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (slotDynLiftC hw0 C encT c) (appendEnv ρ (.cons (idA, idB) .nil)) := by
  subst hInst; let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
  exact compFitsW_slotDynLift hWin hw0 C encT idA idB c ρ
    ((compFitsW_inlR_iff (SWOpq ℓ w Pt hw0 C encT) (SWRestAdv ℓ Pt C encT) w (aEnc ℓ Pt) A _ ρ).mpr
      (by rw [(reSampC_instDynComp (pureOpLiftFs ℓ Pt C encT) (fsSampFn ℓ Pt w hw0) idA idB c).symm]
          exact (compFitsW_inlR_iff (SWOpq ℓ w Pt hw0 C encT) (SWRestFs ℓ Pt) w (aEnc ℓ Pt) A _ ρ).mp hStat))

attribute [local semireducible] compFitsW

private theorem compQFit_slotDynLift_at {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey)
    {Γ t} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    {c_at : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t}
    (hInst : instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c = c_at) (ρ : Env Γ)
    (hStat : compQFit (fsSlotPadA ℓ Pt C encT w hw0 n_red) (slotQDom ℓ w n_red Pt hw0 C encT)
      (slotLiftCOpq hw0 C encT c_at) ρ) :
    compQFit (fsSlotPadA ℓ Pt C encT w hw0 n_red) (slotQDom ℓ w n_red Pt hw0 C encT)
      (Comp.inlR _ (SWRestFs ℓ Pt) (SWLiftCore hw0 C encT (elimDynComp (pureOpLiftFs ℓ Pt C encT) (reSampC (fsSampFn ℓ Pt w hw0) c))))
      (appendEnv ρ (.cons (idA, idB) .nil)) := by
  subst hInst
  let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
  let Q_dom := slotQDom ℓ w n_red Pt hw0 C encT
  refine (compQFit_inlR_iff _ _ A Q_dom _ _).mpr
    ((compQFit_liftC_elimDynComp_iff (pureOpEmbFs ℓ Pt C encT) _ (SWEmb ℓ Pt) (SWTbl ℓ Pt C encT) (noStbl _)
      (fsTblAdv_pure_none ℓ Pt C encT (SlotG Pt ℓ)) _ _ idA idB _ ρ).mpr ?_)
  rw [(reSampC_instDynComp (pureOpLiftFs ℓ Pt C encT) (fsSampFn ℓ Pt w hw0) idA idB c).symm]
  exact (compQFit_inlR_iff (SWOpq ℓ w Pt hw0 C encT) (SWRestAdv ℓ Pt C encT) A Q_dom _ ρ).mp hStat

section SaltActiveBundle

attribute [local irreducible] wireEval compQFit

private def saltExtExplicit (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (q m : ℕ) : SWExtRed ℓ Pt C encT where
  σ := .prod (.tbl (FsSimSlotStep.ostAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt))
  init := compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
    (slotSaltInitC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1
      (if isLookaheadHop m then fsQ q + (maxForwardJumps + 1) else fsQ q) (Γ := [.unit]))
  handle := compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
    (slotRedHandleC (slTy := ostTy (Pt := Pt) ℓ) (srTy := saltSlotStTy (Pt := Pt) ℓ)
      C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (m / 2)
      (otImplEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1)
      (otImplDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1)
      (slotSaltEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false (fsQ q))
      (slotSaltDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false false (fsQ q)))
  finish := .ret (.var (.succ .zero))

private theorem saltExtExplicit_inst_parts {ℓ q m : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hℓ : ℓ < 10 ^ 6) (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1))
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) :
    let L := pureOpLiftFs ℓ Pt C encT; let R_ext := saltExtExplicit ℓ Pt C encT q m
    instDynComp L idA idB R_ext.init =
      slotCompileC C ℓ encT (idsOf idA idB) (slotSaltInitC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1
        (if isLookaheadHop m then fsQ q + (maxForwardJumps + 1) else fsQ q) (Γ := [.unit])) ∧
    instDynComp L idA idB R_ext.handle =
      (slotCompileC C ℓ encT (idsOf idA idB) (slotRedHandleC (slTy := ostTy (Pt := Pt) ℓ) (srTy := saltSlotStTy (Pt := Pt) ℓ)
          C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (m / 2)
          (fun {Γ} => otImplEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (Γ := Γ))
          (fun {Γ} => otImplDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (Γ := Γ))
          (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false (fsQ q) (Γ := Γ))
          (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false false (fsQ q) (Γ := Γ))) :
        Comp _ _ [R_ext.σ, SWQ ℓ Pt] (.prod (SWR ℓ Pt) R_ext.σ)) ∧
    instDynComp L idA idB R_ext.finish = .ret (.var (.succ .zero)) := by
  have hExtEq : dynFsSlotSaltRedExt (Pt := Pt) ℓ C encT (fsQ q) m = saltExtExplicit ℓ Pt C encT q m := by
    simp only [dynFsSlotSaltRedExt, hℓ, hm_le, and_self, ↓reduceIte]; rfl
  have hInstAt : instDynRed (pureOpLiftFs ℓ Pt C encT) idA idB (saltExtExplicit ℓ Pt C encT q m) =
      fsSlotSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q) m := by
    have h0 := dynFsSlotSaltRedExt_inst_fs (Pt := Pt) ℓ C encT idA idB (fsQ q) m
    rw [hExtEq] at h0; rw [h0]; simp only [fsCostedRedsInst, hℓ, hm_le, and_self, ↓reduceIte]
  have hp := costedRed_heq_parts hInstAt; exact ⟨eq_of_heq hp.1, eq_of_heq hp.2.1, rfl⟩

private theorem dynFsSlotSaltRed_active_costs_nodes {ℓ w n_red q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (_hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (C : Crypto) (encT : Pt → PublicKey) (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    let hw0 := pos_of_ramWordWindow hWin; let R_ext := saltExtExplicit ℓ Pt C encT q m
    let R_dyn := SWLiftDynR hw0 C encT R_ext
    let E := slotE ℓ Pt C encT w
    let EC := slotEC ℓ Pt C encT w hw0 n_red
    let C_max := 2 ^ 28 + 2 ^ 20 * fsQ q
    (R_dyn.init.cost ≤ C_max ∧ R_dyn.handle.cost ≤ C_max ∧ R_dyn.finish.cost ≤ C_max) ∧
    (LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R_dyn.init) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R_dyn.handle) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R_dyn.finish)) := by
  intro hw0 R_ext R_dyn E EC C_max; let _ := (E, EC, C_max)
  let L := pureOpLiftFs ℓ Pt C encT
  let emb := pureOpEmbFs ℓ Pt C encT
  let f := fsSampFn ℓ Pt w hw0
  let tbl := SWTbl ℓ Pt C encT; have hTbl := fsTblAdv_pure_none ℓ Pt C encT (SlotG Pt ℓ)
  let id0 : IdentityKey := defaultIdKey
  obtain ⟨hInstI, hInstH, hInstF⟩ := saltExtExplicit_inst_parts hℓ hm_le C encT id0 id0
  have hPh := fsLiftRest1_elimDynRed_phases hw0 C encT R_ext
  have hW := dynWrap_cost_nodes_queries (fun _ => 0)
    (slotDynLiftC hw0 C encT R_ext.init) (slotDynLiftC hw0 C encT R_ext.handle)
    (slotDynLiftC hw0 C encT R_ext.finish)
  have hmfj : maxForwardJumps = 25000 := rfl
  have hcI : R_dyn.init.cost ≤ 2 ^ 28 + 2 ^ 20 * fsQ q := by
    rw [hPh.1]
    refine hW.1.1.trans (swCostOf hw0 C encT id0 R_ext.init (maxLIdsC_reSampC_slotSw_b hw0 C encT _)
      ((liftC_reSampC_inst_cost_le hw0 C encT id0 id0 _ _ hInstI).trans
        ((Nat.add_le_add_right (Nat.mul_le_mul_left 20 (m := 8000000 + 400 * fsQ q) ?_) 20).trans (by clear * -; omega))))
    refine (compilePureComp_cost_le (slotSwMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0))
      swOpCU slotSwSC slotSwQC (swOpMacro_cost_le C ℓ encT _ hℓ) (slotSwSampMacro_cost_le C ℓ encT _ hℓ)
      (slotSwQueryMacro_cost_le C ℓ encT _ hℓ) _).trans ?_
    have hc1 : ReductionDsl.bits 1 = 1 := rfl
    dsimp only [slotSaltInitC, sampleSlotSeedC, emptySaltSlotStE, saltWireOps, Ops.sum,
      CryptoGames.OTCCA.Costed.otccaOps, slotOtccaIface, Iface.withSamp, Expr.v0, Expr.v1,
      compCostBound, exprCostBound, slotSwSC]
    simp only [hc1, hmfj]; split_ifs <;> (clear * -; omega)
  have hcS : R_dyn.handle.cost ≤ 2 ^ 28 + 2 ^ 20 * fsQ q := by
    rw [hPh.2.1]
    refine hW.1.2.1.trans (swCostOf hw0 C encT id0 R_ext.handle (maxLIdsC_reSampC_slotSw_b hw0 C encT _)
      ((liftC_reSampC_inst_cost_le hw0 C encT id0 id0 _ _ hInstH).trans
        ((Nat.add_le_add_right (Nat.mul_le_mul_left 20 (m := 5000000 + 200 * fsQ q) ?_) 20).trans (by clear * -; omega))))
    have hh := slotRedHandleC_cost_le (Pt := Pt) C ℓ encT (idsOf id0 id0) (m / 2) (fsQ q)
      (bits_le_qR_add_15 (show m / 2 ≤ fsQ q + 25002 by clear * - hm_le hmfj; omega))
      (bits_le_qR_add_15 (show m / 2 + 1 ≤ fsQ q + 25002 by clear * - hm_le hmfj; omega))
      (fun {Γ} => otImplEncC C clampedProtoSignalCodec ℓ encT (idsOf id0 id0) 1 1 (Γ := Γ))
      (fun {Γ} => otImplDecC C clampedProtoSignalCodec ℓ encT (idsOf id0 id0) 1 1 (Γ := Γ))
      (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf id0 id0) 1 1 false (fsQ q) (Γ := Γ))
      (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf id0 id0) 1 1 false false (fsQ q) (Γ := Γ))
      (fun {Γ} => (compCostBound_le_UB _ _ _ _).trans (by
        dsimp only [otImplEncC, sampleSlotIdealC, isSomeE, encRE, saltWireOps, Ops.sum,
          CryptoGames.OTCCA.Costed.otccaOps, slotOtccaIface, Iface.withSamp, Expr.v0, Expr.v1,
          Expr.v2, Expr.v3, compCostBoundUB, exprCostBoundUB, swOpCU, slotSwSC]
        clear * -; omega))
      (fun {Γ} => (compCostBound_le_UB _ _ _ _).trans (by
        dsimp only [otImplDecC, orE, eqChalSomeE, eqADE, eqCE, decRE, saltWireOps, Ops.sum,
          CryptoGames.OTCCA.Costed.otccaOps, Expr.v0, Expr.v1, Expr.v2, Expr.v3, compCostBoundUB,
          exprCostBoundUB, swOpCU]
        clear * -; omega))
      (fun {Γ} => slotSaltEncC_cost_le (Pt := Pt) (Γ := Γ) C ℓ encT (idsOf id0 id0) false (fsQ q))
      (fun {Γ} => slotSaltDecC_cost_le (Pt := Pt) (Γ := Γ) C ℓ encT (idsOf id0 id0) false false (fsQ q))
    exact (compilePureComp_cost_le (slotSwMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0))
      swOpCU slotSwSC slotSwQC (swOpMacro_cost_le C ℓ encT _ hℓ) (slotSwSampMacro_cost_le C ℓ encT _ hℓ)
      (slotSwQueryMacro_cost_le C ℓ encT _ hℓ) _).trans hh
  have hcF : R_dyn.finish.cost ≤ 2 ^ 28 + 2 ^ 20 * fsQ q := by
    rw [hPh.2.2]; refine hW.1.2.2.trans (swCostOf hw0 C encT id0 R_ext.finish rfl
      ((liftC_reSampC_inst_cost hw0 C encT id0 id0 _ _ hInstF).le.trans
        (by dsimp only [liftC, liftE, guardQ, qFree, Comp.cost, Expr.cost]; omega)))
  have hNodesI : compNodes R_dyn.init ≤ 4680 := by
    rw [hPh.1]; refine hW.2.1.1.trans (swNodesOf hw0 C encT id0 R_ext.init ?_)
    dsimp only [SWLiftCore]; rw [← reSampC_instDynComp, hInstI]
    refine (compNodes_liftC_le_tightCN _ _ tbl (fsTbl_postE_nodes (TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))) _).trans
      ((tightCN_reSampC (I := slotOtccaTargetIface ℓ Pt) tbl f _).le.trans ?_)
    dsimp only [R_ext, saltExtExplicit, slotCompileC, slotSaltInitC, sampleSlotSeedC, emptySaltSlotStE,
      slotSwMacroBundle, compilePureComp, compilePureExpr, mapPureVar, mapPureCtx, mapTy, swBaseTy,
      ostTy, saltSlotStTy, CryptoGames.Ratchet.LibsignalInst.Costed.chalOptTy,
      CryptoGames.Ratchet.LibsignalInst.Costed.chalPairTy, slotAdTy, lctTy, slotAdT,
      FsSimSlotStep.ostAT, saltSlotStAT, BV256, derivedMsgKeysT, wireSaltCtT, PlainT, B, U64, BV128,
      slotOtccaTargetIface, Iface.withSamp, ReductionDsl.atomicBaseSamplers, compWkTop1,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Comp.renameM, Expr.renameM, tightCN, tightEN, tightENP, Bool.and]
    simp only [↓reduceIte]; omega
  have hLayH : LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R_dyn.handle) := by
    have hHdlEqS : R_dyn.handle = dynHandleWrap (.caseSum (.var (.succ .zero))
        (slotDynLiftC hw0 C encT (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
          (slotRedEncC (slTy := ostTy (Pt := Pt) ℓ) (srTy := saltSlotStTy (Pt := Pt) ℓ)
            C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (m / 2)
            (fun {Γ} => otImplEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (Γ := Γ))
            (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false (fsQ q) (Γ := Γ))
            (Γ := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]))))
        (slotDynLiftC hw0 C encT (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
          (slotRedDecC (slTy := ostTy (Pt := Pt) ℓ) (srTy := saltSlotStTy (Pt := Pt) ℓ)
            C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (m / 2)
            (fun {Γ} => otImplDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (Γ := Γ))
            (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false false (fsQ q) (Γ := Γ))
            (Γ := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]))))) := hPh.2.1
    rw [hHdlEqS]
    have hArms := slotSw_four_dyn_arms_nodes (ℓ := ℓ) (q := q) (m := m) hw0 C encT
    exact mkSlotHandleLayoutOK hWin C encT _ _ hArms.1 hArms.2.1
  have hNodesF : compNodes R_dyn.finish ≤ 4680 := by
    rw [hPh.2.2]; refine hW.2.1.2.2.trans (swNodesOf hw0 C encT id0 R_ext.finish ?_)
    dsimp only [SWLiftCore]; rw [← reSampC_instDynComp, hInstF]
    dsimp only [reSampC, liftC, liftE, guardQ, qFree, compNodes, exprNodes]; omega
  exact ⟨⟨hcI, hcS, hcF⟩, ⟨mkSlotLayoutOK hWin C encT _ hNodesI, hLayH, mkSlotLayoutOK hWin C encT _ hNodesF⟩⟩

private theorem dynFsSlotSaltRed_active_queries {ℓ w q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6) (C : Crypto) (encT : Pt → PublicKey)
    (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    let R_dyn := SWLiftDynR hw0 C encT (saltExtExplicit ℓ Pt C encT q m)
    R_dyn.init.queries (SWWtPrim hw0 C encT) (fun _ => 0) ≤ 0 ∧
    R_dyn.init.queries (SWWtGame hw0 C encT) (fun _ => 0) ≤ 0 ∧
    R_dyn.handle.queries (SWWtPrim hw0 C encT) (fun _ => 0) ≤ 32 ∧
    R_dyn.handle.queries (SWWtGame hw0 C encT) (fun _ => 0) ≤ 1 ∧
    R_dyn.finish.queries (SWWtPrim hw0 C encT) (fun _ => 0) ≤ 0 ∧
    R_dyn.finish.queries (SWWtGame hw0 C encT) (fun _ => 0) ≤ 0 := by
  intro R_dyn
  let R_ext := saltExtExplicit ℓ Pt C encT q m
  let id0 : IdentityKey := defaultIdKey
  obtain ⟨hI, hH, hF⟩ := saltExtExplicit_inst_parts hℓ hm_le C encT id0 id0
  have hqP := queries_swLiftDynR_phases hw0 C encT (SWWtPrim hw0 C encT) R_ext
  have hqG := queries_swLiftDynR_phases hw0 C encT (SWWtGame hw0 C encT) R_ext
  have hOp := fun {Γ t} (c : SWComp ℓ Pt C encT (idsOf id0 id0) Γ t) =>
    compOpWeight_compilePureComp_le (slotSwMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0))
      (nonPureFsOpW ℓ Pt C encT) swOpQB slotSwSampQB (fun _ => 0)
      (swOpMacro_exprOpWeight_le C encT _) (slotSwSampMacro_compOpWeight_le C encT _)
      (fun g => by cases g <;> rfl) c
  have hGm := fun {Γ t} (c : SWComp ℓ Pt C encT (idsOf id0 id0) Γ t) =>
    compilePureComp_queries_le_srcGameQ (slotSwMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0))
      (slotSwSampMacro_queries_zero C encT _) (fun g => by cases g <;> exact le_rfl) c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hqP.1]
    refine (rDyn_queries_core_inl_le hw0 C encT id0 _ (fun _ => rfl) (fun _ => rfl) _ _ hI).trans
      ((hOp _).trans ?_)
    dsimp only [slotSaltInitC, sampleSlotSeedC, emptySaltSlotStE, srcCompOpB, exprOpWeight,
      slotSwSampQB, Expr.v0, Expr.v1]
    simp only [Nat.add_zero]; exact le_rfl
  · rw [hqG.1, rDyn_queries_core_game_eq hw0 C encT id0 _ (fun _ => rfl) (fun _ => rfl) _ _ hI]
    refine (hGm _).trans ?_
    dsimp only [slotSaltInitC, sampleSlotSeedC, srcGameQ]
    simp only [Nat.add_zero, Nat.mul_zero]
    exact le_rfl
  · rw [hqP.2.1]
    refine (rDyn_queries_core_inl_le hw0 C encT id0 _ (fun _ => rfl) (fun _ => rfl) _ _ hH).trans
      ((hOp _).trans ?_)
    dsimp only [slotRedHandleC, slotRedEncC, slotRedDecC, querySlotEncC, querySlotDecC, leE,
      isSlotChalSaltE, otImplEncC, otImplDecC, slotSaltEncC, slotSaltDecC, slotKeyOfC,
      sampleSlotMsgKeyC, sampleSlotIdealC, isSomeE, orE, eqChalSomeE, eqADE, eqCE, eqSaltE,
      saltOfE, encKE, decKE, encRE, decRE, saltWireOps, Ops.sum, CryptoGames.OTCCA.Costed.otccaOps,
      CryptoGames.AEAD.Costed.wireOps, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, srcCompOpB,
      exprOpWeight, swOpQB, slotSwSampQB]
    simp only [Bool.false_eq_true, ↓reduceIte, exprOpWeight, swOpQB, Nat.add_zero, Nat.mul_zero]
    omega
  · rw [hqG.2.1, rDyn_queries_core_game_eq hw0 C encT id0 _ (fun _ => rfl) (fun _ => rfl) _ _ hH]
    refine (hGm _).trans ?_
    dsimp only [slotRedHandleC, slotRedEncC, slotRedDecC, querySlotEncC, querySlotDecC, otImplEncC, otImplDecC,
      slotSaltEncC, slotSaltDecC, slotKeyOfC, sampleSlotMsgKeyC, sampleSlotIdealC, srcGameQ]
    simp only [Nat.add_zero, Nat.max_self]; omega
  · rw [hqP.2.2]; exact (rDyn_queries_core_inl_le hw0 C encT id0 _ (fun _ => rfl) (fun _ => rfl) _ _ hF).trans le_rfl
  · rw [hqG.2.2, rDyn_queries_core_game_eq hw0 C encT id0 _ (fun _ => rfl) (fun _ => rfl) _ _ hF]; exact le_rfl

private theorem dynFsSlotSaltRed_active_statOK {ℓ w n_red qep q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    let hw0 := pos_of_ramWordWindow hWin
    let L := pureOpLiftFs ℓ Pt C encT
    let f := fsSampFn ℓ Pt w hw0
    let R_ext := saltExtExplicit ℓ Pt C encT q m
    let N_init := if isLookaheadHop m then fsQ q + (maxForwardJumps + 1) else fsQ q
    (∀ idA idB : IdentityKey, SWSOK (n := n_red) hw0 C encT (fun ρ : Env [.unit] => ρ = .cons () .nil)
      (Comp.inlR _ _ (SWLiftCore hw0 C encT (instDynComp L idA idB (reSampC f R_ext.init))) :
        Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) _ _)
      (fun _ (y : Unit × R_ext.σ.denote) => SlotSaltReach (fsQ q) (fsQ q) y.2) (6 + N_init * 6)) ∧
    (∀ (idA idB : IdentityKey) (k : ℕ) (t : (SlotG Pt ℓ).Domain) (st : R_ext.σ.denote),
      k < fsQ q → sessSlotQPred ℓ n_red t → SlotSaltReach (fsQ q) (k + 1) st →
      SWSOK (n := n_red) hw0 C encT (fun ρ : Env [R_ext.σ, SWQ ℓ Pt] => ρ = .cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))
        (Comp.inlR _ _ (SWLiftCore hw0 C encT (instDynComp L idA idB (reSampC f R_ext.handle))) :
          Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) _ _)
        (fun _ (y : (SWR ℓ Pt).denote × R_ext.σ.denote) => SlotSaltReach (fsQ q) k y.2 ∧ SlotRespOK ℓ t y.1)
        (fsSlotActualXS ℓ n_red q)) := by
  intro hw0 L f R_ext N_init; obtain ⟨hPtLe, hPtEq⟩ := ptBitsOf_spec hPtFixed
  have hfsQ_le : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have hmfj : maxForwardJumps = 25000 := rfl
  have hN_le : N_init ≤ fsQ q + 25001 := by dsimp only [N_init]; split_ifs <;> omega
  refine ⟨fun idA idB => ?_, fun idA idB k t st hk htP hSR => ?_⟩
  · obtain ⟨hI, _, _⟩ := saltExtExplicit_inst_parts hℓ hm_le C encT idA idB
    exact sessOK_of_cm_eq hw0 C encT
      (congrArg (fun x => (Comp.inlR _ _ (SWLiftCore hw0 C encT x) : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) _ _))
        ((reSampC_instDynComp L f idA idB R_ext.init).symm.trans (congrArg (reSampC f) hI)))
      (slotLiftC_slotSaltInitC_ok (n := n_red) hWin hw0 C encT (idsOf idA idB) N_init (fsQ q) (by omega) (Γ := [.unit]))
  · obtain ⟨_, hH, _⟩ := saltExtExplicit_inst_parts hℓ hm_le C encT idA idB
    have hHdlEq : (Comp.inlR _ _ (SWLiftCore hw0 C encT (instDynComp L idA idB (reSampC f R_ext.handle))) :
          Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) _ _) =
        slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT (idsOf idA idB)
          (slotRedHandleC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (m / 2)
            (fun {Γ} => otImplEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (Γ := Γ))
            (fun {Γ} => otImplDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (Γ := Γ))
            (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false (fsQ q) (Γ := Γ))
            (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false false (fsQ q) (Γ := Γ)))) :=
      congrArg (fun x => (Comp.inlR _ _ (SWLiftCore hw0 C encT x) : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) _ _))
        ((reSampC_instDynComp L f idA idB R_ext.handle).symm.trans (congrArg (reSampC f) hH))
    exact sessOK_of_eq hw0 C encT hHdlEq
      (slotSaltRed_handle_tight_sessOK hWin hw0 hPtLe hPtEq hℓ hWRAM C encT (idsOf idA idB) (m / 2) (fsQ q) k
        (by clear * - hm_le hfsQ_le hq32 hmfj; omega)
        (by clear * - hfsQ_le hq32; omega) hk le_rfl t htP st hSR)

private theorem dynFsSlotSaltRed_active_qout {ℓ w n_red q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6) (C : Crypto) (encT : Pt → PublicKey)
    (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    let R_dyn := SWLiftDynR hw0 C encT (saltExtExplicit ℓ Pt C encT q m)
    let A := fsSlotPadA ℓ Pt C encT w hw0 n_red; let Q_dom := slotQDom ℓ w n_red Pt hw0 C encT
    (∀ xIn, compQFit A Q_dom R_dyn.init (.cons xIn .nil)) ∧
    (∀ (idA idB : IdentityKey) (t : (SlotG Pt ℓ).Domain) (st : (saltExtExplicit ℓ Pt C encT q m).σ.denote),
      SWQOk ℓ n_red Pt t → compQFit A Q_dom R_dyn.handle (.cons (st, (idA, idB)) (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
    (∀ s b, compQFit A Q_dom R_dyn.finish (.cons s (.cons b .nil))) := by
  intro R_dyn A Q_dom; let R_ext := saltExtExplicit ℓ Pt C encT q m
  have hPh := fsLiftRest1_elimDynRed_phases hw0 C encT R_ext
  refine ⟨fun ⟨⟨idA, idB⟩, ⟨⟩⟩ => ?_, fun idA idB t st ht => ?_, fun ⟨st, ⟨idA, idB⟩⟩ b => ?_⟩
  · obtain ⟨hI, _, _⟩ := saltExtExplicit_inst_parts hℓ hm_le C encT idA idB
    rw [hPh.1]
    refine compQFit_dynInitWrap (rIn := .unit) A _ idA idB ()
      (compQFit_slotDynLift_at (n_red := n_red) hw0 C encT idA idB R_ext.init hI _ ?_)
    exact compQFit_of_queriesIn_shared A _ (NoGameTag ℓ Pt C encT w hw0)
      (noGameTag_to_slotQDom hw0 C encT) _ _
      (queriesIn_noGame_slotLiftC hw0 C encT _
        (queriesIn_noQueries_slotCompileC C encT (idsOf idA idB) _ rfl))
  · obtain ⟨_, hH, _⟩ := saltExtExplicit_inst_parts hℓ hm_le C encT idA idB
    rw [hPh.2.1]; refine compQFit_dynHandleWrap A _ st ((slotOtccaCodec ℓ Pt).qenc t) idA idB
      (compQFit_slotDynLift_at (n_red := n_red) hw0 C encT idA idB R_ext.handle hH _ ?_)
    exact compQFit_slotRedHandleC hw0 C encT (idsOf idA idB) (m / 2)
      (fun {Γ} => otImplEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (Γ := Γ))
      (fun {Γ} => otImplDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (Γ := Γ))
      (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false (fsQ q) (Γ := Γ))
      (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false false (fsQ q) (Γ := Γ))
      (fun {Γ} => queriesIn_noQueries_slotCompileC C encT (idsOf idA idB) _ rfl)
      (fun {Γ} => queriesIn_noQueries_slotCompileC C encT (idsOf idA idB) _ rfl)
      (fun {Γ} => queriesIn_noQueries_slotCompileC C encT (idsOf idA idB) _ rfl)
      (fun {Γ} => queriesIn_noQueries_slotCompileC C encT (idsOf idA idB) _ rfl) t ht st
  · rw [hPh.2.2]
    exact compQFit_dynFinishWrap A (slotDynLiftC hw0 C encT R_ext.finish) st b idA idB
      (compQFit_of_noQueriesB A _ _ rfl _)

private theorem dynFsSlotSaltRed_active_bundle {ℓ w n_red qep q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    let hw0 := pos_of_ramWordWindow hWin
    SlotRuntimeBundle ℓ w n_red q Pt hw0 C encT
      (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
        (reSampR (fsSampFn ℓ Pt w hw0) (dynFsSlotSaltRed (Pt := Pt) ℓ C encT (fsQ q) m))) := by
  intro hw0
  let R_ext := saltExtExplicit ℓ Pt C encT q m
  let R_dyn := SWLiftDynR hw0 C encT R_ext
  have hCongr : fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0) (dynFsSlotSaltRed (Pt := Pt) ℓ C encT (fsQ q) m)) = R_dyn := by
    have hExtEq : dynFsSlotSaltRedExt (Pt := Pt) ℓ C encT (fsQ q) m = R_ext := by
      simp only [dynFsSlotSaltRedExt, hℓ, hm_le, and_self, ↓reduceIte]; rfl
    exact congrArg (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0))
      ((congrArg (reSampR (fsSampFn ℓ Pt w hw0)) (congrArg (elimDynRed (pureOpLiftFs ℓ Pt C encT)) hExtEq)).trans
        (reSampR_elimDynRed (pureOpLiftFs ℓ Pt C encT) (fsSampFn ℓ Pt w hw0) R_ext))
  refine slotRuntimeBundle_congr hw0 C encT hCongr ?_
  have hfin : GsuppFiniteAll (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red) :=
    slotPadA_gsuppFinite (Pt := Pt) (ℓ := ℓ) (n := n_red) hw0 hLaw C encT
  let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
  let E := slotE ℓ Pt C encT w
  let EC := slotEC ℓ Pt C encT w hw0 n_red
  have hPh := fsLiftRest1_elimDynRed_phases hw0 C encT R_ext
  have hmfj : maxForwardJumps = 25000 := rfl
  let N_init := if isLookaheadHop m then fsQ q + (maxForwardJumps + 1) else fsQ q
  have hN_le : N_init ≤ fsQ q + 25001 := by dsimp only [N_init]; split_ifs <;> omega
  obtain ⟨hCosts, hLay⟩ := dynFsSlotSaltRed_active_costs_nodes (n_red := n_red) hWin hℓ hq32 C encT hm_le
  have hQueries := dynFsSlotSaltRed_active_queries hw0 hℓ C encT hm_le
  obtain ⟨hInitOK, hStepOK⟩ := dynFsSlotSaltRed_active_statOK (n_red := n_red) hWin hPtFixed hℓ hq32 hWRAM C encT hm_le
  obtain ⟨hQOutI, hQOutS, hQOutF⟩ := dynFsSlotSaltRed_active_qout (n_red := n_red) hw0 hℓ C encT hm_le
  let DynReach : ((IdentityKey × IdentityKey) × Unit) → ℕ → R_dyn.σ.denote → Prop :=
    fun xIn k s => s.2 = xIn.1 ∧
      k ≤ fsQ q ∧
      ValFitsW w (aEnc ℓ Pt) R_ext.σ s.1 ∧
      SlotSaltReach (fsQ q) k s.1
  refine ⟨hCosts, hLay, hQueries, DynReach, exactX A E EC R_dyn.init, exactX A E EC R_dyn.handle, exactX A E EC R_dyn.finish,
    compXBSum_of_compXB (compXB_exactX A E EC hfin R_dyn.init), fun ⟨⟨idA, idB⟩, ⟨⟩⟩ => ?_,
    compXBSum_of_compXB (compXB_exactX A E EC hfin R_dyn.handle), fun ⟨⟨idA, idB⟩, ⟨⟩⟩ k t ⟨st, ids⟩ hk ht ⟨hids, _, hstF, hSR⟩ => ?_,
    compXBSum_of_compXB (compXB_exactX A E EC hfin R_dyn.finish), fun _ _ ⟨st, ids⟩ b _ _ => ?_,
    fun ⟨⟨idA, idB⟩, ⟨⟩⟩ v hv => ?_,
    fun ⟨⟨idA, idB⟩, ⟨⟩⟩ k t ⟨st, ids⟩ hk ht ⟨hids, _, hstF, hSR⟩ v hv => ?_,
    fun ⟨⟨idA, idB⟩, ⟨⟩⟩ _ => ?_,
    fun ⟨⟨idA, idB⟩, ⟨⟩⟩ k t ⟨st, ids⟩ hk ht ⟨hids, _, hstF, hSR⟩ => ?_,
    fun _ _ ⟨st, ids⟩ b _ ⟨_, _, hstF, _⟩ => ?_,
    hQOutI, fun ⟨⟨idA, idB⟩, ⟨⟩⟩ _ t ⟨st, ids⟩ _ ht ⟨hids, _, _, _⟩ => by dsimp only at hids; subst hids; exact hQOutS idA idB t st ht,
    fun _ _ s b _ _ => hQOutF s b⟩
  · rw [hPh.1]; refine (exactX_dynInitWrap_le (rIn := .unit) A E EC _ idA idB ()).trans
      ((exactX_slotDynLift_raw_le (n_red := n_red) hw0 hLaw C encT idA idB R_ext.init (maxLIdsC_reSampC_slotSw_b hw0 C encT _) _).trans
        ((sessOK_exactX_le hw0 C encT (hInitOK idA idB) _ rfl ⟨trivial, trivial⟩).trans (by dsimp only [fsSlotActualXI]; clear * - hN_le; omega)))
  · dsimp only at hids; subst hids
    have hqvF := valFitsW_slotQenc hWin hℓ hWRAM t ht.1.1 (natFieldsFit_slot_of_natFit60 hWin.1 t ht.1.2.1)
    rw [hPh.2.1]; exact (exactX_dynHandleWrap_le A E EC _ st _ idA idB).trans
      ((exactX_slotDynLift_raw_le (n_red := n_red) hw0 hLaw C encT idA idB R_ext.handle (maxLIdsC_reSampC_slotSw_b hw0 C encT _) _).trans
        (sessOK_exactX_le hw0 C encT (hStepOK idA idB k t st hk ht.1 hSR) _ rfl ⟨hstF, hqvF, trivial⟩))
  · rw [hPh.2.2]
    exact (exactX_dynFinishWrap_le A E EC (slotDynLiftC hw0 C encT R_ext.finish) st b ids.1
      ids.2).trans (Nat.zero_le _)
  · rw [hPh.1] at hv
    obtain ⟨v0, hv0, rfl⟩ := mem_gsupp_dynInitWrap (rIn := .unit) A _ idA idB () hv
    have hv0' := mem_gsupp_slotDynLift (n_red := n_red) hw0 C encT idA idB R_ext.init _ v0 hv0
    have hOK := hInitOK idA idB
    exact ⟨rfl, le_rfl, (hOK.valFitsW rfl ⟨trivial, trivial⟩ hv0').2, hOK.post _ rfl ⟨trivial, trivial⟩ v0 hv0'⟩
  · dsimp only at hids; subst hids
    have hqvF := valFitsW_slotQenc hWin hℓ hWRAM t ht.1.1 (natFieldsFit_slot_of_natFit60 hWin.1 t ht.1.2.1)
    rw [hPh.2.1] at hv; obtain ⟨v0, hv0, rfl⟩ := mem_gsupp_dynHandleWrap A _ st _ idA idB hv
    have hv0' := mem_gsupp_slotDynLift (n_red := n_red) hw0 C encT idA idB R_ext.handle _ v0 hv0
    have hOK := hStepOK idA idB k t st hk ht.1 hSR
    obtain ⟨hSR', hResp⟩ := hOK.post _ rfl ⟨hstF, hqvF, trivial⟩ v0 hv0'
    exact ⟨slotRTSer_time_le t v0.1 hResp, postStep_of_slotRespOK_shared hLaw t v0.1 hResp,
      ⟨rfl, Nat.le_of_lt hk, (hOK.valFitsW rfl ⟨hstF, hqvF, trivial⟩ hv0').2, hSR'⟩⟩
  · rw [hPh.1]; exact compFitsW_dynInitWrap (rIn := .unit) hWin.1 A _ idA idB () trivial
      (compFitsW_slotDynLift hWin hw0 C encT idA idB R_ext.init _ ((hInitOK idA idB).fits _ rfl ⟨trivial, trivial⟩))
  · dsimp only at hids; subst hids
    have hqvF := valFitsW_slotQenc hWin hℓ hWRAM t ht.1.1 (natFieldsFit_slot_of_natFit60 hWin.1 t ht.1.2.1)
    rw [hPh.2.1]; exact compFitsW_dynHandleWrap hWin.1 A _ st _ idA idB hstF hqvF
      (compFitsW_slotDynLift hWin hw0 C encT idA idB R_ext.handle _ ((hStepOK idA idB k t st hk ht.1 hSR).fits _ rfl ⟨hstF, hqvF, trivial⟩))
  · rw [hPh.2.2]
    exact compFitsW_dynFinishWrap hWin.1 A _ st b ids.1 ids.2 hstF trivial trivial

attribute [local semireducible] wireEval compQFit

end SaltActiveBundle

section WireActiveBundle

private theorem compXBSum_slot_sampleIdealComp {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey) {Γ : List (Ty (atomicSig ℓ Pt))} :
    ∃ X : Env (slotAdT (ℓ := ℓ) (Pt := Pt) :: Γ) → ℕ,
      CompXBSum (fsSlotPadA ℓ Pt C encT w hw0 n) (slotE ℓ Pt C encT w)
        (slotEC ℓ Pt C encT w hw0 n)
        (slotLiftC hw0 C encT (compWkTop1 (Γ := Γ) (sampleIdealComp ℓ Pt C encT
          (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt)
            (UniformSamplerTag.base b) .unit)))) X ∧
      ∀ ρ : Env (slotAdT (ℓ := ℓ) (Pt := Pt) :: Γ),
        SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ) → ValFitsW w (aEnc ℓ Pt) slotAdT (envHd ρ) →
        X ρ ≤ 1210000 * ℓ + 2 ^ 30 := by
  have hEeq : slotE ℓ Pt C encT w = fsEMF0 ℓ Pt C encT w :=
    Computational.Proofs.WordRAM.Session.FsIterSum.fsEMF_eq_fsEMF0 (ℓ := ℓ) (w := w) (Pt := Pt) C encT
  have hfin : GsuppFiniteAll (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n) :=
    slotPadA_gsuppFinite (Pt := Pt) (ℓ := ℓ) (n := n) hw0 hPtL C encT
  let samp128 : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0)
      [B 32, slotAdT] (.base .bv128) :=
    Comp.sample (I := slotPadI ℓ Pt C encT w hw0) (UniformSamplerTag.base .bv128) .unit
  let sampU : ∀ {Γ'} (b : AtomicBaseUnif),
      Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ' (.base b.sort) :=
    fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit
  let tailE : Expr (atomicFsOps ℓ Pt C encT) [U64, B 32, slotAdT] wireSaltCtT :=
    .pair (.pair (.letE (.pair (lHeaderExpr ℓ Pt C encT (.var (.succ (.succ .zero))))
        (.var (.succ .zero))) (exprWkTop1 ℓ Pt C encT (signalEncodeSerOnlyExpr ℓ Pt C encT)))
      (.var .zero)) (saltOfSlotAdExpr ℓ Pt C encT (.var (.succ (.succ .zero))))
  let restC : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0)
      [B 32, slotAdT] wireSaltCtT :=
    .bind (slotLiftC hw0 C encT (sampleU64Comp ℓ Pt C encT sampU (Γ := [B 32, slotAdT])))
      (slotLiftE hw0 C encT tailE)
  obtain ⟨hPtLe, hPtEq⟩ := ptBitsOf_spec hPtF
  have hRestOK := (SessOK.bind (Qa := fun _ _ => True)
    (Qb := fun _ out => WireSaltCtBound (24 * ℓ + 2 ^ 16) out)
    (slotLiftC_sampleU64Comp_ok_shared (n := n) (qep := qep) (q := q) hWin hw0 hℓ hW C encT
      (P := fun ρ' : Env [B 32, slotAdT] =>
        SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl ρ')) ∧
        9 * (envHd ρ').length + 1 ≤ 24 * ℓ + 2 ^ 16))
    ((slotLiftE_sampleIdeal_tail_ok_shared (n := n) (qep := qep) (q := q)
        hWin hw0 hPtLe hPtEq hℓ hW C encT).conseq
      (fun _ h => h.1) (fun _ _ _ hy => hy) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ hy => hy) (by omega : 2 ^ 18 + (10000 * ℓ + 2 ^ 28) ≤ 10000 * ℓ + 2 ^ 29)
  obtain ⟨X, hX, hXLe⟩ := compXBSum_sampleIdealComp_generic hWin hℓ C encT
    (fsSlotPadA ℓ Pt C encT w hw0 n) (slotEC ℓ Pt C encT w hw0 n) hfin samp128
    (.sample _ _ _ fun _ => by
      have hs := slotEC_sampX_eq (ℓ := ℓ) (n := n) hw0 C encT (UniformSamplerTag.base .bv128) ()
      exact (Nat.add_le_add_left hs.le 0).trans (by decide))
    restC (fun ct a ha hct hv => by
      have hnb : nBlocks ℓ = ℓ / 16 + 1 := rfl
      have h16 : 16 * (ℓ / 16) ≤ ℓ := Nat.mul_div_le ℓ 16
      have hct9 : 9 * ct.length + 1 ≤ 24 * ℓ + 2 ^ 16 := by rw [hct, hnb]; clear * - h16; omega
      rw [← hEeq]
      exact (exactX_le_dynX_slot (n := n) hw0 C encT restC _).trans
        (hRestOK.dyn (.cons ct (.cons a .nil)) ⟨ha, hct9⟩
          ⟨fits_bytes_of_len hWin hℓ hW ct
            (by unfold LinkSlices.sessQueryMaxSlot; clear * - hct9; omega), hv, trivial⟩))
    (Γ := Γ)
  exact ⟨X, compXBSum_of_comp_eq (slotLiftC_compWkTop1 hw0 C encT _) (hEeq.symm ▸ hX), hXLe⟩

private theorem slotWire_atomic_runtime {ℓ w n_red qep q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    let hw0 := pos_of_ramWordWindow hWin; let I_pad := slotPadI ℓ Pt C encT w hw0
    let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
    let Q_in : (SlotG Pt ℓ).Domain → Prop := fun t => slotQueryFit ℓ n_red t ∧
      natFieldsFit w (SWQ ℓ Pt) (slotOtccaCodec ℓ Pt).qenc t
    let RL0 := fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0) (fsSlotWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q) m))
    ∃ (Reach : ℕ → (Ty.prod (.tbl (saltSlotStAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt))).denote → Prop),
      (∀ v ∈ gsupp I_pad A (wireEval RL0.init (.cons () .nil)), Reach (fsQ q) v.2) ∧
      (∀ rem t st, Q_in t → Reach (rem + 1) st → compFitsW w (aEnc ℓ Pt) A RL0.handle (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
      (∀ rem t st, rem < fsQ q → Q_in t → Reach (rem + 1) st →
        ∀ v ∈ gsupp I_pad A (wireEval RL0.handle (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))),
          SlotRespOK ℓ t v.1 ∧
            2 * (5 + (slotRTSer (ℓ := ℓ) (Pt := Pt) w).time v.1 + 5) ≤ fsOtherTS ℓ q ∧
            Reach rem v.2) := by
  intro hw0 I_pad A Q_in RL0
  have hRT := slotWire_step_runtime (n := n_red) (qep := qep) (q := q) hWin hLaw hPtFixed C idA idB encT hℓ hq32 hWRAM m hm_le
  have hAt : (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q)).slotWireRed m =
      fsSlotWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q) m := by
    simp only [fsCostedRedsInst, hℓ, hm_le, and_self, ↓reduceIte]
  dsimp only [] at hRT; rw [hAt] at hRT
  obtain ⟨Reach, _, _, _, _, _, _, _, _, _, _, hFS, _, hInitR, hStepR⟩ := hRT.2.2
  exact ⟨Reach, hInitR, hFS, hStepR⟩

private def wireExtExplicit (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (q m : ℕ) : SWExtRed ℓ Pt C encT where
  σ := .prod (.tbl (saltSlotStAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt))
  init := .ret (.pair .unit (.pair (.tconst (.pair .none .nil)) (.tconst (.pair .none .nil))))
  handle := compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
    (slotRedHandleC (slTy := saltSlotStTy (Pt := Pt) ℓ) (srTy := saltSlotStTy (Pt := Pt) ℓ)
      C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (m / 2)
      (slotSaltEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false (fsQ q))
      (slotSaltDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 true false (fsQ q))
      (slotSaltEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 true (fsQ q))
      (slotSaltDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false true (fsQ q)))
  finish := .ret (.var (.succ .zero))

private theorem wireExtExplicit_inst_hdl {ℓ q m : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hℓ : ℓ < 10 ^ 6) (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1))
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) :
    let R_ext := wireExtExplicit ℓ Pt C encT q m
    instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB R_ext.handle =
      (slotCompileC C ℓ encT (idsOf idA idB) (slotRedHandleC (slTy := saltSlotStTy (Pt := Pt) ℓ) (srTy := saltSlotStTy (Pt := Pt) ℓ)
          C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (m / 2)
          (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false (fsQ q) (Γ := Γ))
          (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 true false (fsQ q) (Γ := Γ))
          (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 true (fsQ q) (Γ := Γ))
          (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false true (fsQ q) (Γ := Γ))) :
        Comp _ _ [R_ext.σ, SWQ ℓ Pt] (.prod (SWR ℓ Pt) R_ext.σ)) := by
  have hExtEq : dynFsSlotWireRedExt (Pt := Pt) ℓ C encT (fsQ q) m = wireExtExplicit ℓ Pt C encT q m := by
    simp only [dynFsSlotWireRedExt, hℓ, hm_le, and_self, ↓reduceIte]; rfl
  have hInstAt : instDynRed (pureOpLiftFs ℓ Pt C encT) idA idB (wireExtExplicit ℓ Pt C encT q m) =
      fsSlotWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q) m := by
    have h0 := dynFsSlotWireRedExt_inst_fs (Pt := Pt) ℓ C encT idA idB (fsQ q) m
    rw [hExtEq] at h0; rw [h0]; simp only [fsCostedRedsInst, hℓ, hm_le, and_self, ↓reduceIte]
  exact eq_of_heq (costedRed_heq_parts hInstAt).2.1

private theorem dynFsSlotWireRed_active_costs_nodes_queries {ℓ w q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (_hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (C : Crypto) (encT : Pt → PublicKey) (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_dyn := SWLiftDynR hw0 C encT (wireExtExplicit ℓ Pt C encT q m)
    let C_max := 2 ^ 28 + 2 ^ 20 * fsQ q
    (R_dyn.init.cost ≤ C_max ∧ R_dyn.handle.cost ≤ C_max ∧ R_dyn.finish.cost ≤ C_max) ∧
    (compNodes R_dyn.init ≤ 4680 ∧ compNodes R_dyn.finish ≤ 4680) ∧
    (R_dyn.init.queries (SWWtPrim hw0 C encT) (fun _ => 0) ≤ 0 ∧
     R_dyn.init.queries (SWWtGame hw0 C encT) (fun _ => 0) ≤ 0 ∧
     R_dyn.handle.queries (SWWtPrim hw0 C encT) (fun _ => 0) ≤ 32 ∧
     R_dyn.handle.queries (SWWtGame hw0 C encT) (fun _ => 0) ≤ 1 ∧
     R_dyn.finish.queries (SWWtPrim hw0 C encT) (fun _ => 0) ≤ 0 ∧
     R_dyn.finish.queries (SWWtGame hw0 C encT) (fun _ => 0) ≤ 0) := by
  intro hw0 R_dyn C_max; let _ := C_max; let R_ext := wireExtExplicit ℓ Pt C encT q m
  let L := pureOpLiftFs ℓ Pt C encT
  let emb := pureOpEmbFs ℓ Pt C encT
  let f := fsSampFn ℓ Pt w hw0
  let tbl := SWTbl ℓ Pt C encT; have hTbl := fsTblAdv_pure_none ℓ Pt C encT (SlotG Pt ℓ)
  let id0 : IdentityKey := defaultIdKey
  have hInstI : instDynComp L id0 id0 R_ext.init = .ret (.pair .unit (.pair (.tconst (.pair .none .nil)) (.tconst (.pair .none .nil)))) := rfl
  have hInstH := wireExtExplicit_inst_hdl hℓ hm_le C encT id0 id0
  have hInstF : instDynComp L id0 id0 R_ext.finish = .ret (.var (.succ .zero)) := rfl
  have hPh := fsLiftRest1_elimDynRed_phases hw0 C encT R_ext
  have hW := dynWrap_cost_nodes_queries (fun _ => 0)
    (slotDynLiftC hw0 C encT R_ext.init) (slotDynLiftC hw0 C encT R_ext.handle)
    (slotDynLiftC hw0 C encT R_ext.finish)
  have hmfj : maxForwardJumps = 25000 := rfl
  have hqP := queries_swLiftDynR_phases hw0 C encT (SWWtPrim hw0 C encT) R_ext
  have hqG := queries_swLiftDynR_phases hw0 C encT (SWWtGame hw0 C encT) R_ext
  refine ⟨⟨by
      rw [hPh.1]
      exact hW.1.1.trans (swCostOf hw0 C encT id0 R_ext.init rfl
        ((liftC_reSampC_inst_cost hw0 C encT id0 id0 _ _ hInstI).le.trans (by
          dsimp only [R_ext, wireExtExplicit, liftC, liftE, guardQ, qFree]
          simp only [Bool.and_self, ↓reduceIte, Comp.cost, Expr.cost]; omega))),
    by
      rw [hPh.2.1]
      refine hW.1.2.1.trans (swCostOf hw0 C encT id0 R_ext.handle (maxLIdsC_reSampC_slotSw_b hw0 C encT _)
        ((liftC_reSampC_inst_cost_le hw0 C encT id0 id0 _ _ hInstH).trans
          ((Nat.add_le_add_right (Nat.mul_le_mul_left 20 (m := 5000000 + 200 * fsQ q) ?_) 20).trans (by clear * -; omega))))
      have hh := slotRedHandleC_cost_le (Pt := Pt) C ℓ encT (idsOf id0 id0) (m / 2) (fsQ q)
        (bits_le_qR_add_15 (show m / 2 ≤ fsQ q + 25002 by clear * - hm_le hmfj; omega))
        (bits_le_qR_add_15 (show m / 2 + 1 ≤ fsQ q + 25002 by clear * - hm_le hmfj; omega))
        (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf id0 id0) 1 1 false (fsQ q) (Γ := Γ))
        (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf id0 id0) 1 1 true false (fsQ q) (Γ := Γ))
        (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf id0 id0) 1 1 true (fsQ q) (Γ := Γ))
        (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf id0 id0) 1 1 false true (fsQ q) (Γ := Γ))
        (fun {Γ} => slotSaltEncC_cost_le (Pt := Pt) (Γ := Γ) C ℓ encT (idsOf id0 id0) false (fsQ q))
        (fun {Γ} => slotSaltDecC_cost_le (Pt := Pt) (Γ := Γ) C ℓ encT (idsOf id0 id0) true false (fsQ q))
        (fun {Γ} => slotSaltEncC_cost_le (Pt := Pt) (Γ := Γ) C ℓ encT (idsOf id0 id0) true (fsQ q))
        (fun {Γ} => slotSaltDecC_cost_le (Pt := Pt) (Γ := Γ) C ℓ encT (idsOf id0 id0) false true (fsQ q))
      exact (compilePureComp_cost_le (slotSwMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0))
        swOpCU slotSwSC slotSwQC (swOpMacro_cost_le C ℓ encT _ hℓ) (slotSwSampMacro_cost_le C ℓ encT _ hℓ)
        (slotSwQueryMacro_cost_le C ℓ encT _ hℓ) _).trans hh,
    by rw [hPh.2.2]; exact hW.1.2.2.trans (swCostOf hw0 C encT id0 R_ext.finish rfl ((liftC_reSampC_inst_cost hw0 C encT id0 id0 _ _ hInstF).le.trans (by dsimp only [liftC, liftE, guardQ, qFree, Comp.cost, Expr.cost]; omega)))⟩,
    ⟨by rw [hPh.1]; refine hW.2.1.1.trans (swNodesOf hw0 C encT id0 R_ext.init ?_); dsimp only [SWLiftCore]; rw [← reSampC_instDynComp, hInstI]; dsimp only [R_ext, wireExtExplicit, reSampC, liftC, liftE, guardQ, qFree]; simp only [Bool.and_self, ↓reduceIte, compNodes, exprNodes]; omega,
     by rw [hPh.2.2]; refine hW.2.1.2.2.trans (swNodesOf hw0 C encT id0 R_ext.finish ?_); dsimp only [SWLiftCore]; rw [← reSampC_instDynComp, hInstF]; dsimp only [reSampC, liftC, liftE, guardQ, qFree, compNodes, exprNodes]; omega⟩,
    ⟨by rw [hqP.1]; exact (rDyn_queries_core_inl_le hw0 C encT id0 _ (fun _ => rfl) (fun _ => rfl) _ _ hInstI).trans le_rfl,
     by rw [hqG.1, rDyn_queries_core_game_eq hw0 C encT id0 _ (fun _ => rfl) (fun _ => rfl) _ _ hInstI]; exact le_rfl,
     by rw [hqP.2.1]; refine (rDyn_queries_core_inl_le hw0 C encT id0 _ (fun _ => rfl) (fun _ => rfl) _ _ hInstH).trans
          ((compOpWeight_compilePureComp_le (slotSwMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0))
            (nonPureFsOpW ℓ Pt C encT) swOpQB slotSwSampQB (fun _ => 0)
            (swOpMacro_exprOpWeight_le C encT _)
            (slotSwSampMacro_compOpWeight_le C encT _) (fun g => by cases g <;> rfl) _).trans ?_)
        dsimp only [slotRedHandleC, slotRedEncC, slotRedDecC, querySlotEncC, querySlotDecC, leE, isSlotChalSaltE,
          slotSaltEncC, slotSaltDecC, slotKeyOfC, sampleSlotMsgKeyC, sampleSlotIdealC, isSomeE, orE, eqChalSomeE,
          eqADE, eqCE, eqSaltE, saltOfE, encKE, decKE, saltWireOps, Ops.sum, CryptoGames.OTCCA.Costed.otccaOps,
          CryptoGames.AEAD.Costed.wireOps, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, srcCompOpB, exprOpWeight, swOpQB, slotSwSampQB]
        simp only [Bool.false_eq_true, ↓reduceIte, exprOpWeight, swOpQB, Nat.add_zero,
          Nat.mul_zero]
        omega,
     by rw [hqG.2.1, rDyn_queries_core_game_eq hw0 C encT id0 _ (fun _ => rfl) (fun _ => rfl) _ _ hInstH]
        refine (compilePureComp_queries_le_srcGameQ (slotSwMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0))
          (slotSwSampMacro_queries_zero C encT _) (fun g => by cases g <;> exact le_rfl) _).trans ?_
        dsimp only [slotRedHandleC, slotRedEncC, slotRedDecC, querySlotEncC, querySlotDecC, slotSaltEncC, slotSaltDecC,
          slotKeyOfC, sampleSlotMsgKeyC, sampleSlotIdealC, srcGameQ]; simp only [Nat.add_zero, Nat.max_self]; omega,
     by rw [hqP.2.2]; exact (rDyn_queries_core_inl_le hw0 C encT id0 _ (fun _ => rfl) (fun _ => rfl) _ _ hInstF).trans le_rfl,
     by rw [hqG.2.2, rDyn_queries_core_game_eq hw0 C encT id0 _ (fun _ => rfl) (fun _ => rfl) _ _ hInstF]; exact le_rfl⟩⟩

private theorem compFitsW_wireInit {ℓ w n_red q m : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) :
    compFitsW w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (slotDynLiftC hw0 C encT (wireExtExplicit ℓ Pt C encT q m).init)
      (appendEnv (.cons (() : Ty.unit.denote) .nil) (.cons (idA, idB) .nil)) := by
  dsimp only [wireExtExplicit, slotDynLiftC, SWLiftCore, elimDynComp, elimDynExpr, reSampC,
    liftC, liftE, guardQ, qFree]
  simp only [Bool.and_self, ↓reduceIte, Comp.inlR, compFitsW, exprFitsW]
  exact ⟨trivial, ⟨trivial, trivial⟩, trivial, trivial⟩

private theorem compFitsW_wireFinish {ℓ w n_red q m : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (st : (Ty.prod (.tbl (saltSlotStAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt))).denote)
    (b : Bool) (idA idB : IdentityKey) :
    compFitsW w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (slotDynLiftC hw0 C encT (wireExtExplicit ℓ Pt C encT q m).finish)
      (appendEnv (.cons st (.cons (b : Ty.bool.denote) .nil)) (.cons (idA, idB) .nil)) := by
  dsimp only [wireExtExplicit, slotDynLiftC, SWLiftCore, elimDynComp, elimDynExpr, reSampC,
    liftC, liftE, guardQ, qFree, Comp.inlR, compFitsW, exprFitsW]

attribute [local irreducible] compFitsW compQFit

private theorem dynFsSlotWireRed_active_hWR_step {ℓ w n_red qep q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    let hw0 := pos_of_ramWordWindow hWin; let I_pad := slotPadI ℓ Pt C encT w hw0
    let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
    let StT : Ty (atomicSig ℓ Pt) := .prod (.tbl (saltSlotStAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt))
    ∀ (idA idB : IdentityKey) (k : ℕ) (t : (SlotG Pt ℓ).Domain) (st : StT.denote) (v0 : (SWR ℓ Pt).denote × StT.denote),
      k < fsQ q → sessSlotQPred ℓ n_red t → EnvFitsW w (aEnc ℓ Pt) (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) →
      SlotWireReach (fsQ q) (k + 1) st →
      v0 ∈ gsupp I_pad A (wireEval (Comp.inlR _ (SWRestAdv ℓ Pt C encT) (SWLiftCore hw0 C encT
          (reSampC (fsSampFn ℓ Pt w hw0) (fsSlotWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q) m).handle)))
        (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) →
      SlotRespOK ℓ t v0.1 → SlotWireReach (fsQ q) k v0.2 := by
  intro hw0 I_pad A StT idA idB k t st v0 hk htP hEnv hWR hv0 hResp
  obtain ⟨hPtLe, hPtEq⟩ := ptBitsOf_spec hPtFixed
  have hfsQ_le : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have hmfj : maxForwardJumps = 25000 := rfl
  let Γ_q := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]
  let slTy := saltSlotStTy (Pt := Pt) ℓ
  let b0 := fsQ q - (k + 1)
  have hbEq : b0 + 1 = fsQ q - k := by dsimp only [b0]; clear * - hk; omega
  have hqR32 : fsQ q < 2 ^ 32 := by clear * - hfsQ_le hq32; omega
  have hb32 : b0 + 1 < 2 ^ 32 := by dsimp only [b0]; clear * - hk hqR32; omega
  have hk32 : m / 2 + 1 < 2 ^ 32 := by clear * - hm_le hfsQ_le hq32 hmfj; omega
  replace hv0 := mem_gsupp_wireEval_congr ((slotWire_hHandleEq_local hw0 C (idsOf idA idB) encT (fsQ q) m).trans
    (slotLiftCOpq_slotRedHandleC_eq hw0 C encT (idsOf idA idB) (m / 2) _ _ _ _)) hv0
  rcases t with ⟨a, pm⟩ | ⟨a, c⟩
  · have hadB := slotQueryFit_enc_bound (n := n_red) a pm htP.1
    dsimp only [wireEval, slotOtccaCodec, Expr.eval, env_get_succ, env_get_zero, slotLiftCOpq] at hv0
    replace hv0 := mem_gsupp_wireEval_congr (slotLiftC_slotRedEncC_eq hw0 C encT (idsOf idA idB) (m / 2)
      (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false (fsQ q) (Γ := Γ))
      (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 true (fsQ q) (Γ := Γ)) (Γ := Γ_q)) hv0
    dsimp only [wireEval] at hv0; split_ifs at hv0
    · replace hv0 := mem_gsupp_wireEval_congr (slotLiftC_bind_eq hw0 C encT _ _) hv0
      dsimp only [wireEval] at hv0
      obtain ⟨_, _, hv1⟩ := mem_gsupp_bind hv0
      cases mem_gsupp_pure hv1
      exact ⟨fun i => hbEq ▸ saltSlotOK_mono (Nat.le_succ _) (hWR.1 i), fun i => hbEq ▸ saltSlotOK_mono (Nat.le_succ _) (hWR.2 i)⟩
    · replace hv0 := mem_gsupp_wireEval_congr ((slotLiftC_bind_eq hw0 C encT _ _).trans (congrArg (Comp.bind _) (slotLiftC_bind_eq hw0 C encT _ _))) hv0
      dsimp only [wireEval] at hv0
      obtain ⟨sr0, hsr0, hv1⟩ := mem_gsupp_bind hv0; cases mem_gsupp_pure hsr0
      obtain ⟨yR, hyR, hv2⟩ := mem_gsupp_bind hv1; cases mem_gsupp_pure hv2
      have hyR_ok : SaltSlotOK (b0 + 1) yR.2 := by
        replace hyR := mem_gsupp_wireEval_congr ((slotLiftC_ite_qFree hw0 C encT _ _ _ rfl).trans
          (congrArg (Comp.ite _ _) ((slotLiftC_bind_eq hw0 C encT _ _).trans (congrArg (Comp.bind _) (slotLiftC_bind_eq hw0 C encT _ _))))) hyR
        dsimp only [wireEval] at hyR; split_ifs at hyR
        · cases mem_gsupp_pure hyR; exact saltSlotOK_mono (Nat.le_succ _) (hWR.2 a.1)
        · obtain ⟨s0, _, hyR1⟩ := mem_gsupp_bind hyR
          obtain ⟨kv, hkv, hyR2⟩ := mem_gsupp_bind hyR1
          have hkvPost := (slotLiftC_slotKeyOfC_ok (n := n_red) hWin hw0 hℓ hWRAM C encT (idsOf idA idB) (fsQ q) b0
            hqR32 hb32 (Γ := .prod (slotAdTy Pt ℓ) (.base .plain) :: .prod (.tbl slTy) (.tbl slTy) :: Γ_q)).post
            (.cons s0 (.cons (st.2 a.1) (.cons (slotAdV a, pm) (.cons st (.cons (Sum.inl (slotAdV a, pm)) .nil)))))
            (hWR.2 a.1) ⟨Computational.Proofs.WordRAM.Session.FsSimSlotBase.valFitsW_bv256 hWin.1 s0, hEnv.1.2 a.1 hEnv.2.1.1.1, hEnv.2.1, hEnv.1, hEnv.2.1, trivial⟩ kv hkv
          replace hyR2 := mem_gsupp_wireEval_congr (slotLiftC_ite_qFree hw0 C encT _ _ _ rfl) hyR2
          dsimp only [wireEval, slotCompileE, compilePureExpr, Expr.eval] at hyR2
          simp only [↓reduceIte] at hyR2
          replace hyR2 := mem_gsupp_wireEval_congr (slotLiftC_bind_eq hw0 C encT _ _) hyR2
          dsimp only [wireEval] at hyR2; obtain ⟨ct, _, hyR3⟩ := mem_gsupp_bind hyR2
          change yR ∈ gsupp I_pad A (pure (Option.some ct, (Option.some (slotAdV (ℓ := ℓ) (Pt := Pt) a, ct), kv.2.2))) at hyR3
          cases mem_gsupp_pure hyR3
          change (BitCodec.encode (Option.some (wireSaltCtOfV ct))).length ≤ fsSlotAnsCap ℓ .enc at hResp
          rw [encode_option_some_len, encode_wireSaltCtOfV_len (ℓ := ℓ) (Pt := Pt) ct] at hResp
          exact ⟨⟨hadB, by dsimp only [WireSaltCtBound]; clear * - hResp; omega⟩, hkvPost.2⟩
      refine ⟨fun i => hbEq ▸ saltSlotOK_mono (Nat.le_succ _) (hWR.1 i), fun i => ?_⟩
      dsimp only [Expr.eval, Env.get]; change SaltSlotOK (fsQ q - k) (if i = a.1 then yR.2 else st.2 i)
      split_ifs; exact hbEq ▸ hyR_ok; exact hbEq ▸ saltSlotOK_mono (Nat.le_succ _) (hWR.2 i)
    · replace hv0 := mem_gsupp_wireEval_congr ((slotLiftC_bind_eq hw0 C encT _ _).trans (congrArg (Comp.bind _) (slotLiftC_bind_eq hw0 C encT _ _))) hv0
      dsimp only [wireEval] at hv0
      obtain ⟨sl0, hsl0, hv1⟩ := mem_gsupp_bind hv0; cases mem_gsupp_pure hsl0
      obtain ⟨yL, hyL, hv2⟩ := mem_gsupp_bind hv1; cases mem_gsupp_pure hv2
      have hyL_ok := ((slotLiftC_slotSaltEncC_false_ok (n := n_red) hWin hw0 hPtLe hPtEq hℓ hWRAM C encT (idsOf idA idB)
        (fsQ q) b0 hqR32 hb32 (Γ := .prod (.tbl slTy) (.tbl slTy) :: Γ_q)).post
        (.cons (st.1 a.1) (.cons (slotAdV a, pm) (.cons st (.cons (Sum.inl (slotAdV a, pm)) .nil))))
        ⟨hWR.1 a.1, hadB⟩ ⟨hEnv.1.1 a.1 hEnv.2.1.1.1, hEnv.2.1, hEnv.1, hEnv.2.1, trivial⟩ yL hyL).1
      refine ⟨fun i => ?_, fun i => hbEq ▸ saltSlotOK_mono (Nat.le_succ _) (hWR.2 i)⟩
      dsimp only [Expr.eval, Env.get]; change SaltSlotOK (fsQ q - k) (if i = a.1 then yL.2 else st.1 i)
      split_ifs; exact hbEq ▸ hyL_ok; exact hbEq ▸ saltSlotOK_mono (Nat.le_succ _) (hWR.1 i)
  · have hbd := slotPairFit_dec_bounds a c htP
    dsimp only [wireEval, slotOtccaCodec, Expr.eval, env_get_succ, env_get_zero] at hv0
    have hDecOK := sessOK_to_opq hw0 C encT (slotLiftC_slotRedDecC_cap_ok (slTy := slTy) (srTy := slTy)
      hWin hw0 hℓ C encT (idsOf idA idB) (capFs ℓ n_red) (m / 2) hk32
      (SaltSlotOK b0) (SaltSlotOK (b0 + 1)) (SaltSlotOK b0) (SaltSlotOK (b0 + 1))
      (fun _ h => saltSlotOK_mono (Nat.le_succ _) h) (fun _ h => saltSlotOK_mono (Nat.le_succ _) h)
      (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 true false (fsQ q) (Γ := Γ))
      (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false true (fsQ q) (Γ := Γ))
      (BL := 340 * capFs ℓ n_red + 3000 * ℓ + fsQ q * 2 ^ 16 + 2 ^ 28)
      (BR := 340 * capFs ℓ n_red + 3000 * ℓ + fsQ q * 2 ^ 16 + 2 ^ 28) (Γ := Γ_q)
      (slotLiftC_slotSaltDecC_cap_ok (n := n_red) hWin hw0 hPtLe hPtEq hℓ hWRAM C encT (idsOf idA idB)
        (capFs ℓ n_red) (capFs_le_sessQueryMaxSlot ℓ n_red) true false (fsQ q) b0 hqR32 hb32 (Γ := .prod (.tbl slTy) (.tbl slTy) :: Γ_q))
      (slotLiftC_slotSaltDecC_cap_ok (n := n_red) hWin hw0 hPtLe hPtEq hℓ hWRAM C encT (idsOf idA idB)
        (capFs ℓ n_red) (capFs_le_sessQueryMaxSlot ℓ n_red) false true (fsQ q) b0 hqR32 hb32 (Γ := .prod (.tbl slTy) (.tbl slTy) :: Γ_q)))
    let ac0 := (slotAdV (ℓ := ℓ) (Pt := Pt) a, wireSaltCtV (ℓ := ℓ) (Pt := Pt) c)
    obtain ⟨hL, hR, _⟩ := hDecOK.post (.cons ac0 (.cons st (.cons (.inr ac0) .nil)))
      ⟨hWR.1, hWR.2, hbd.1, hbd.2.1, hbd.2.2⟩ ⟨hEnv.2.1, hEnv.1, hEnv.2.1, trivial⟩ v0 hv0
    exact ⟨fun i => hbEq ▸ hL i, fun i => hbEq ▸ hR i⟩

private theorem dynFsSlotWireRed_active_qout {ℓ w n_red q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6) (C : Crypto) (encT : Pt → PublicKey)
    (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    let R_dyn := SWLiftDynR hw0 C encT (wireExtExplicit ℓ Pt C encT q m)
    let A := fsSlotPadA ℓ Pt C encT w hw0 n_red; let Q_dom := slotQDom ℓ w n_red Pt hw0 C encT
    (∀ xIn, compQFit A Q_dom R_dyn.init (.cons xIn .nil)) ∧
    (∀ (idA idB : IdentityKey) (t : (SlotG Pt ℓ).Domain)
        (st : (Ty.prod (.tbl (saltSlotStAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt))).denote),
      SWQOk ℓ n_red Pt t → compQFit A Q_dom R_dyn.handle (.cons (st, (idA, idB)) (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
    (∀ (s : R_dyn.σ.denote) (b : Bool), compQFit A Q_dom R_dyn.finish (.cons s (.cons b .nil))) := by
  intro R_dyn A Q_dom; let R_ext := wireExtExplicit ℓ Pt C encT q m
  have hPh := fsLiftRest1_elimDynRed_phases hw0 C encT R_ext
  refine ⟨fun ⟨⟨idA, idB⟩, ⟨⟩⟩ => by
      rw [hPh.1]
      exact compQFit_dynInitWrap (rIn := .unit) A (slotDynLiftC hw0 C encT R_ext.init) idA idB ()
        (compQFit_of_noQueriesB A _ (slotDynLiftC hw0 C encT R_ext.init) rfl _),
    fun idA idB t st ht => by
      rw [hPh.2.1]; exact compQFit_dynHandleWrap A _ st _ idA idB
        (compQFit_slotDynLift_at (n_red := n_red) hw0 C encT idA idB R_ext.handle (wireExtExplicit_inst_hdl hℓ hm_le C encT idA idB) _
          (compQFit_slotRedHandleC hw0 C encT (idsOf idA idB) (m / 2)
            (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false (fsQ q) (Γ := Γ))
            (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 true false (fsQ q) (Γ := Γ))
            (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 true (fsQ q) (Γ := Γ))
            (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false true (fsQ q) (Γ := Γ))
            (fun {Γ} => queriesIn_noQueries_slotCompileC C encT (idsOf idA idB) _ rfl)
            (fun {Γ} => queriesIn_noQueries_slotCompileC C encT (idsOf idA idB) _ rfl)
            (fun {Γ} => queriesIn_noQueries_slotCompileC C encT (idsOf idA idB) _ rfl)
            (fun {Γ} => queriesIn_noQueries_slotCompileC C encT (idsOf idA idB) _ rfl) t ht st)),
    fun ⟨st, ⟨idA, idB⟩⟩ b => by
      rw [hPh.2.2]
      exact compQFit_dynFinishWrap A (slotDynLiftC hw0 C encT R_ext.finish) st b idA idB (compQFit_of_noQueriesB A _ (slotDynLiftC hw0 C encT R_ext.finish) rfl _)⟩

private theorem slotWire_encExt_le_actualXS (ℓ n_red q : ℕ) :
    10000 * ℓ + 2 ^ 30 ≤ fsSlotActualXS ℓ n_red q := by dsimp only [fsSlotActualXS]; omega

private theorem slotWire_encR_le_actualXS (ℓ n_red q : ℕ) :
    0 + (fsQ q * 2 ^ 16 + 18 + (1210000 * ℓ + 2 ^ 30)) ≤ fsSlotActualXS ℓ n_red q := by
      dsimp only [fsSlotActualXS]; omega

private theorem slotWire_encL_le_actualXS (ℓ n_red q : ℕ) :
    fsQ q * 2 ^ 16 + 40000 * ℓ + 2 ^ 29 ≤ fsSlotActualXS ℓ n_red q := by
      dsimp only [fsSlotActualXS]; omega

private theorem slotWire_dec_le_actualXS (ℓ n_red q : ℕ) :
    max (97 * LinkSlices.sessQueryMaxSlot ℓ n_red + 1000 * ℓ + 2 ^ 20)
      (max (340 * capFs ℓ n_red + 3000 * ℓ + fsQ q * 2 ^ 16 + 2 ^ 28)
        (340 * capFs ℓ n_red + 3000 * ℓ + fsQ q * 2 ^ 16 + 2 ^ 28)) ≤ fsSlotActualXS ℓ n_red q := by
  dsimp only [fsSlotActualXS, capFs, sessQueryMaxFs, LinkSlices.sessQueryMaxSlot]; omega

private theorem slotWire_maxLIds_key {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    maxLIdsC (reSampC (fsSampFn ℓ Pt w hw0) (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
      (slotKeyOfC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (fsQ q)
        (Γ := .prod (slotAdTy Pt ℓ) (.base .plain) :: .prod (.tbl (saltSlotStTy (Pt := Pt) ℓ)) (.tbl (saltSlotStTy (Pt := Pt) ℓ)) ::
          [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q])))) = 0 :=
  maxLIdsC_reSampC_slotSw_b hw0 C encT _

private theorem slotWire_maxLIds_decArm {ℓ w q m : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    maxLIdsC (reSampC (fsSampFn ℓ Pt w hw0) (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
      (slotRedDecC (slTy := saltSlotStTy (Pt := Pt) ℓ) (srTy := saltSlotStTy (Pt := Pt) ℓ)
        C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (m / 2)
        (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 true false (fsQ q) (Γ := Γ))
        (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false true (fsQ q) (Γ := Γ))
        (Γ := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q])))) = 0 :=
  maxLIdsC_reSampC_slotSw_b hw0 C encT _

private theorem slotWire_maxLIds_encL {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    let slTy := saltSlotStTy (Pt := Pt) ℓ
    let Γ_q := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]
    maxLIdsC (reSampC (fsSampFn ℓ Pt w hw0) (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
      (Γ := .prod (slotAdTy Pt ℓ) (.base .plain) :: .prod (.tbl slTy) (.tbl slTy) :: Γ_q)
      (t := .prod (CryptoGames.Ratchet.LibsignalInst.Costed.slotReplyTy (Pt := Pt) ℓ) (.prod (.tbl slTy) (.tbl slTy)))
      (.bind (.ret (.tget (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
        (.bind (slotSaltEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false (fsQ q) (Γ := .prod (.tbl slTy) (.tbl slTy) :: Γ_q))
          (.ret (.pair (.inl (.fst (.var .zero))) (.pair (.tset (.fst (.var (.succ (.succ (.succ .zero)))))
            (.fst (.fst (.var (.succ (.succ .zero)))))
            (.snd (.var .zero))) (.snd (.var (.succ (.succ (.succ .zero)))))))))))) = 0 :=
  maxLIdsC_reSampC_slotSw_b hw0 C encT _

private theorem wireExt_subInst {ℓ q m : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hℓ : ℓ < 10 ^ 6) (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1))
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) :
    let L := pureOpLiftFs ℓ Pt C encT
    let Γ_q := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]
    let slTy := saltSlotStTy (Pt := Pt) ℓ
    instDynComp L idA idB (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
        (Γ := .prod (slotAdTy Pt ℓ) (.base .plain) :: .prod (.tbl slTy) (.tbl slTy) :: Γ_q)
        (t := .prod (CryptoGames.Ratchet.LibsignalInst.Costed.slotReplyTy (Pt := Pt) ℓ) (.prod (.tbl slTy) (.tbl slTy)))
        (.bind (querySlotEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (.var .zero))
          (.ret (.pair (.inl (.var .zero)) (.var (.succ (.succ .zero))))))) =
      slotCompileC C ℓ encT (idsOf idA idB)
        (Γ := .prod (slotAdTy Pt ℓ) (.base .plain) :: .prod (.tbl slTy) (.tbl slTy) :: Γ_q)
        (.bind (querySlotEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (.var .zero))
          (.ret (.pair (.inl (.var .zero)) (.var (.succ (.succ .zero)))))) ∧
    instDynComp L idA idB (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
        (Γ := .prod (slotAdTy Pt ℓ) (.base .plain) :: .prod (.tbl slTy) (.tbl slTy) :: Γ_q)
        (t := .prod (CryptoGames.Ratchet.LibsignalInst.Costed.slotReplyTy (Pt := Pt) ℓ) (.prod (.tbl slTy) (.tbl slTy)))
        (.bind (.ret (.tget (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
          (.bind (slotSaltEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false (fsQ q) (Γ := .prod (.tbl slTy) (.tbl slTy) :: Γ_q))
            (.ret (.pair (.inl (.fst (.var .zero))) (.pair (.tset (.fst (.var (.succ (.succ (.succ .zero)))))
              (.fst (.fst (.var (.succ (.succ .zero)))))
              (.snd (.var .zero))) (.snd (.var (.succ (.succ (.succ .zero))))))))))) =
      slotCompileC C ℓ encT (idsOf idA idB)
        (Γ := .prod (slotAdTy Pt ℓ) (.base .plain) :: .prod (.tbl slTy) (.tbl slTy) :: Γ_q)
        (.bind (.ret (.tget (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
          (.bind (slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false (fsQ q) (Γ := .prod (.tbl slTy) (.tbl slTy) :: Γ_q))
            (.ret (.pair (.inl (.fst (.var .zero))) (.pair (.tset (.fst (.var (.succ (.succ (.succ .zero)))))
              (.fst (.fst (.var (.succ (.succ .zero)))))
              (.snd (.var .zero))) (.snd (.var (.succ (.succ (.succ .zero)))))))))) ∧
    instDynComp L idA idB (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
        (slotRedDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (m / 2)
          (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 true false (fsQ q) (Γ := Γ))
          (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false true (fsQ q) (Γ := Γ)) (Γ := Γ_q))) =
      slotCompileC C ℓ encT (idsOf idA idB)
        (slotRedDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (m / 2)
          (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 true false (fsQ q) (Γ := Γ))
          (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false true (fsQ q) (Γ := Γ)) (Γ := Γ_q)) ∧
    instDynComp L idA idB (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
        (slotKeyOfC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (fsQ q)
          (Γ := .prod (slotAdTy Pt ℓ) (.base .plain) :: .prod (.tbl slTy) (.tbl slTy) :: Γ_q))) =
      slotCompileC C ℓ encT (idsOf idA idB)
        (slotKeyOfC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (fsQ q)
          (Γ := .prod (slotAdTy Pt ℓ) (.base .plain) :: .prod (.tbl slTy) (.tbl slTy) :: Γ_q)) := by
  intro L Γ_q slTy
  have hEncDec :
      instDynComp L idA idB (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
        (slotRedEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (m / 2)
          (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false (fsQ q) (Γ := Γ))
          (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 true (fsQ q) (Γ := Γ)) (Γ := Γ_q))) =
      slotCompileC C ℓ encT (idsOf idA idB)
        (slotRedEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (m / 2)
          (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false (fsQ q) (Γ := Γ))
          (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 true (fsQ q) (Γ := Γ)) (Γ := Γ_q)) ∧
      instDynComp L idA idB (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
        (slotRedDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (m / 2)
          (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 true false (fsQ q) (Γ := Γ))
          (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false true (fsQ q) (Γ := Γ)) (Γ := Γ_q))) =
      slotCompileC C ℓ encT (idsOf idA idB)
        (slotRedDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (m / 2)
          (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 true false (fsQ q) (Γ := Γ))
          (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false true (fsQ q) (Γ := Γ)) (Γ := Γ_q)) :=
    comp_caseSum_inj (wireExtExplicit_inst_hdl hℓ hm_le C encT idA idB)
  obtain ⟨hExtB, hInB⟩ := comp_ite_inj hEncDec.1; obtain ⟨hRB, hLB⟩ := comp_ite_inj hInB
  obtain ⟨_, hRB2⟩ := comp_bind_inj hRB; obtain ⟨hER, _⟩ := comp_bind_inj hRB2
  obtain ⟨_, hElse⟩ := comp_ite_inj hER
  obtain ⟨_, hKB⟩ := comp_bind_inj hElse
  obtain ⟨hKey, _⟩ := comp_bind_inj hKB
  exact ⟨hExtB, hLB, hEncDec.2, hKey⟩

private theorem dynFsSlotWireRed_encRBody_eq {ℓ w q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    let I_pad := slotPadI ℓ Pt C encT w hw0
    let StT : Ty (atomicSig ℓ Pt) := .prod (.tbl (saltSlotStAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt))
    let Γ_q := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]
    let slTy := saltSlotStTy (Pt := Pt) ℓ
    let Γ_encD : List (Ty (atomicSig ℓ Pt)) := .prod slotAdT PlainT :: [StT, SWQ ℓ Pt, IdsT ℓ Pt]
    let Γ_srD := saltSlotStAT ℓ Pt :: Γ_encD
    let Γ_saltD := BV256 :: Γ_srD
    let Γ_mkD := .prod derivedMsgKeysT (saltSlotStAT ℓ Pt) :: Γ_saltD
    let C_encRBody : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_srD (.prod (.opt wireSaltCtT) (saltSlotStAT ℓ Pt)) :=
      slotDynLiftC hw0 C encT (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
        (slotSaltEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 true (fsQ q) (Γ := .prod (.tbl slTy) (.tbl slTy) :: Γ_q)))
    let saltE_D : Expr (atomicFsOps ℓ Pt C encT) Γ_srD BV256 :=
      .letE (.fst (.var (.succ .zero)))
        ((Expr.wkTop1 (Γ := saltSlotStAT ℓ Pt :: .prod slotAdT PlainT :: StT :: [SWQ ℓ Pt]) (saltOfSlotAdExpr ℓ Pt C encT (.var .zero))).renameM (wkBotVar _))
    let keyC_D : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_saltD (.prod derivedMsgKeysT (saltSlotStAT ℓ Pt)) :=
      slotDynLiftC hw0 C encT (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
        (slotKeyOfC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (fsQ q) (Γ := .prod (slotAdTy Pt ℓ) (.base .plain) :: .prod (.tbl slTy) (.tbl slTy) :: Γ_q)))
    let idealWkC : Comp (atomicFsOps ℓ Pt C encT) I_pad (slotAdT :: Γ_mkD) wireSaltCtT :=
      slotLiftC hw0 C encT (compWkTop1 (Γ := Γ_mkD) (sampleIdealComp ℓ Pt C encT
        (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit)))
    let idealArgD : Expr (atomicFsOps ℓ Pt C encT) Γ_mkD slotAdT :=
      .fst (.var (.succ (.succ (.succ .zero))))
    let idealRetD : Expr (atomicFsOps ℓ Pt C encT) (wireSaltCtT :: Γ_mkD) (.prod (.opt wireSaltCtT) (saltSlotStAT ℓ Pt)) :=
      .pair (.some (.var .zero)) (.pair (.some (.pair (.fst (.var (.succ (.succ (.succ (.succ .zero)))))) (.var .zero))) (.snd (.snd (.var (.succ .zero)))))
    let idealBrD : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_mkD (.prod (.opt wireSaltCtT) (saltSlotStAT ℓ Pt)) :=
      .bind (.bind (.ret idealArgD) idealWkC) (.ret idealRetD)
    ∃ deadRealBrD : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_mkD (.prod (.opt wireSaltCtT) (saltSlotStAT ℓ Pt)),
      C_encRBody = .ite (.caseOpt (.fst (.var .zero)) (.bool false) (.bool true)) (.ret (.pair .none (.var .zero)))
        (.bind (.ret saltE_D) (.bind keyC_D (.ite (.bool true) idealBrD deadRealBrD))) := by
  intro I_pad StT Γ_q slTy Γ_encD Γ_srD Γ_saltD Γ_mkD C_encRBody saltE_D keyC_D idealWkC idealArgD idealRetD idealBrD
  let deadRealExt := compilePureExpr (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
    (Γ := .prod (.base .msgKey) slTy :: .base .salt :: slTy :: .prod (slotAdTy Pt ℓ) (.base .plain) :: .prod (.tbl slTy) (.tbl slTy) :: Γ_q)
    (.pair (.some (encKE C clampedProtoSignalCodec ℓ encT defaultIdOf 1 (.fst (.var .zero)) (.fst (.var (.succ (.succ (.succ .zero))))) (.snd (.var (.succ (.succ (.succ .zero)))))))
      (.pair (.some (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
          (encKE C clampedProtoSignalCodec ℓ encT defaultIdOf 1 (.fst (.var .zero)) (.fst (.var (.succ (.succ (.succ .zero))))) (.snd (.var (.succ (.succ (.succ .zero))))))))
        (.snd (.snd (.var .zero)))))
  let deadRealBrD : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_mkD (.prod (.opt wireSaltCtT) (saltSlotStAT ℓ Pt)) :=
    slotDynLiftC hw0 C encT (.ret deadRealExt)
  refine ⟨deadRealBrD, ?_⟩
  have hSaltEq : slotDynLiftC hw0 C encT (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
        (.ret (saltOfE C clampedProtoSignalCodec ℓ encT defaultIdOf 1
          (Γ := slTy :: .prod (slotAdTy Pt ℓ) (.base .plain) :: .prod (.tbl slTy) (.tbl slTy) :: Γ_q)
          (.fst (.var (.succ .zero)))))) = .ret saltE_D :=
    slotDynLift_ret_qFree hw0 C encT _ rfl
  have hIdEq : slotDynLiftC hw0 C encT (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
        (sampleSlotIdealC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1
          (Γ := .prod (.base .msgKey) slTy :: .base .salt :: slTy :: .prod (slotAdTy Pt ℓ) (.base .plain) :: .prod (.tbl slTy) (.tbl slTy) :: Γ_q)
          (.fst (.var (.succ (.succ (.succ .zero))))))) = .bind (.ret idealArgD) idealWkC := by
    refine (slotDynLift_bind hw0 C encT _ _).trans (congrArg₂ Comp.bind (slotDynLift_ret_qFree hw0 C encT _ rfl) ?_)
    dsimp only [slotDynLiftC, SWLiftCore, sampleSlotIdealC, slotSwMacroBundleExt, slotSwMacroBundle, slotOtccaIface,
      Iface.withSamp, CryptoGames.OTCCA.Costed.otccaIface, CryptoGames.OTCCA.Costed.idealSamplers,
      ReductionDsl.Samplers.sum, Sum.elim, slotAdTy, lctTy, swBaseTy, mapTy, compilePureComp, compWkTop1]
    rw [← reSampC_elimDynComp, elimDynComp_renameM, elimDynComp_liftStaticC]
    change slotLiftC hw0 C encT (((sampleIdealComp ℓ Pt C encT _).renameM _).renameM _) = idealWkC
    dsimp only [idealWkC, compWkTop1, slotAdT]
    refine congrArg (slotLiftC hw0 C encT) ((Computational.Proofs.WordRAM.Session.FsSimSlotOps.comp_renameM_comp _ _ _).trans ?_)
    congr 1; funext _ v; cases v with | zero => rfl | succ w => cases w
  exact (slotDynLift_ite_qFree hw0 C encT _ _ _ rfl).trans (congrArg₂ (Comp.ite _) (slotDynLift_ret_qFree hw0 C encT _ rfl)
    ((slotDynLift_bind hw0 C encT _ _).trans (congrArg₂ Comp.bind hSaltEq
      ((slotDynLift_bind hw0 C encT _ _).trans (congrArg (Comp.bind keyC_D)
        ((slotDynLift_ite_qFree hw0 C encT _ _ _ rfl).trans (congrArg (fun x => Comp.ite (.bool true) x deadRealBrD)
          ((slotDynLift_bind hw0 C encT _ _).trans (congrArg₂ Comp.bind hIdEq (slotDynLift_ret_qFree hw0 C encT _ rfl))))))))))

private theorem dynFsSlotWireRed_iteTrue_sum {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_pad := slotPadI ℓ Pt C encT w hw0
    let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
    let E := slotE ℓ Pt C encT w; let EC := slotEC ℓ Pt C encT w hw0 n_red
    let StT : Ty (atomicSig ℓ Pt) := .prod (.tbl (saltSlotStAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt))
    let Γ_mkD : List (Ty (atomicSig ℓ Pt)) :=
      .prod derivedMsgKeysT (saltSlotStAT ℓ Pt) :: BV256 :: saltSlotStAT ℓ Pt :: .prod slotAdT PlainT :: [StT, SWQ ℓ Pt, IdsT ℓ Pt]
    let idealWkC : Comp (atomicFsOps ℓ Pt C encT) I_pad (slotAdT :: Γ_mkD) wireSaltCtT :=
      slotLiftC hw0 C encT (compWkTop1 (Γ := Γ_mkD) (sampleIdealComp ℓ Pt C encT
        (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit)))
    let idealArgD : Expr (atomicFsOps ℓ Pt C encT) Γ_mkD slotAdT :=
      .fst (.var (.succ (.succ (.succ .zero))))
    let idealRetD : Expr (atomicFsOps ℓ Pt C encT) (wireSaltCtT :: Γ_mkD) (.prod (.opt wireSaltCtT) (saltSlotStAT ℓ Pt)) :=
      .pair (.some (.var .zero)) (.pair (.some (.pair (.fst (.var (.succ (.succ (.succ (.succ .zero)))))) (.var .zero))) (.snd (.snd (.var (.succ .zero)))))
    let idealBrD : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_mkD (.prod (.opt wireSaltCtT) (saltSlotStAT ℓ Pt)) :=
      .bind (.bind (.ret idealArgD) idealWkC) (.ret idealRetD)
    ∀ deadBr : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_mkD (.prod (.opt wireSaltCtT) (saltSlotStAT ℓ Pt)),
      ∃ X_ite : Env Γ_mkD → ℕ,
        CompXBSum A E EC (.ite (.bool true) idealBrD deadBr) X_ite ∧
        ∀ ρ' : Env Γ_mkD,
          SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl (envTl (envTl ρ')))).1 →
          ValFitsW w (aEnc ℓ Pt) slotAdT (envHd (envTl (envTl (envTl ρ')))).1 →
          X_ite ρ' ≤ 1210000 * ℓ + 2 ^ 30 := by
  intro hw0 I_pad A E EC StT Γ_mkD idealWkC idealArgD idealRetD idealBrD deadBr
  have hfin : GsuppFiniteAll I_pad A :=
    slotPadA_gsuppFinite (Pt := Pt) (ℓ := ℓ) (n := n_red) hw0 hLaw C encT
  obtain ⟨X_wkD, hWkSumD, hWkLeD⟩ := compXBSum_slot_sampleIdealComp hWin hw0 hLaw hPtFixed hℓ hWRAM C encT (qep := qep) (q := q) (Γ := Γ_mkD)
  let P_idD : Env Γ_mkD → Prop := fun ρ' =>
    SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl (envTl (envTl ρ')))).1 ∧
      ValFitsW w (aEnc ℓ Pt) slotAdT (envHd (envTl (envTl (envTl ρ')))).1
  have hId1D := compXBSum_bind_of_finite hfin (.ret idealArgD _ fun _ => le_refl 0) hWkSumD P_idD
    (fun _ a => SlotAdBound (sessSendMaxSlot ℓ) a ∧ ValFitsW w (aEnc ℓ Pt) slotAdT a)
    (fun _ => 1210000 * ℓ + 2 ^ 30)
    (fun ρ' hp a ha => by cases mem_gsupp_pure ha; dsimp only [P_idD, Γ_mkD] at ρ' hp ⊢; cases ρ' with | cons _ r1 => cases r1 with | cons _ r2 => cases r2 with | cons _ r3 => cases r3 with | cons _ _ => exact hp)
    (fun ρ' _ a ha => hWkLeD (.cons a ρ') ha.1 ha.2)
  have hId2D := compXBSum_bind_of_finite hfin hId1D.1 (.ret idealRetD _ fun _ => le_refl 0) P_idD
    (fun _ _ => True) (fun _ => 0) (fun _ _ _ _ => trivial) (fun _ _ _ _ => le_refl 0)
  let X_iteTrue : Env Γ_mkD → ℕ := fun ρ' =>
    if (Expr.bool (O := atomicFsOps ℓ Pt C encT) true).eval ρ' then
      bindSumBound I_pad A (.bind (.ret idealArgD) idealWkC)
        (bindSumBound I_pad A (.ret idealArgD) (fun _ => 0) X_wkD P_idD (fun _ => 1210000 * ℓ + 2 ^ 30))
        (fun _ => 0) P_idD (fun _ => 0) ρ'
    else exactX A E EC deadBr ρ'
  refine ⟨X_iteTrue, .ite _ _ _ _ _ X_iteTrue hId2D.1 (compXBSum_of_compXB (compXB_exactX A E EC hfin deadBr))
    (fun ρ' => by change 0 + _ ≤ _; rw [Nat.zero_add]), fun ρ' h1 h2 => ?_⟩
  dsimp only [X_iteTrue, Expr.eval]; simp only [↓reduceIte]
  rw [hId2D.2 ρ' ⟨h1, h2⟩, hId1D.2 ρ' ⟨h1, h2⟩]; clear * -; omega

private theorem dynFsSlotWireRed_keyC_exactX_le {ℓ w n_red qep q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    let hw0 := pos_of_ramWordWindow hWin
    let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
    let E := slotE ℓ Pt C encT w; let EC := slotEC ℓ Pt C encT w hw0 n_red
    let StT : Ty (atomicSig ℓ Pt) := .prod (.tbl (saltSlotStAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt))
    let Γ_q := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]
    let slTy := saltSlotStTy (Pt := Pt) ℓ
    let keyExt := compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
      (slotKeyOfC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (fsQ q) (Γ := .prod (slotAdTy Pt ℓ) (.base .plain) :: .prod (.tbl slTy) (.tbl slTy) :: Γ_q))
    let keyC_D : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0)
        [BV256, saltSlotStAT ℓ Pt, .prod slotAdT PlainT, StT, SWQ ℓ Pt, IdsT ℓ Pt] (.prod derivedMsgKeysT (saltSlotStAT ℓ Pt)) :=
      slotDynLiftC hw0 C encT keyExt
    ∀ (bound : ℕ) (_ : bound < fsQ q)
      (s0 : BV256.denote) (sr : (saltSlotStAT ℓ Pt).denote) (am : (Ty.prod slotAdT PlainT).denote)
      (st : StT.denote) (qv : (SWQ ℓ Pt).denote) (idA idB : IdentityKey),
      SaltSlotOK bound sr → ValFitsW w (aEnc ℓ Pt) BV256 s0 →
      ValFitsW w (aEnc ℓ Pt) (saltSlotStAT ℓ Pt) sr → ValFitsW w (aEnc ℓ Pt) (.prod slotAdT PlainT) am →
      ValFitsW w (aEnc ℓ Pt) StT st → ValFitsW w (aEnc ℓ Pt) (SWQ ℓ Pt) qv →
      exactX A E EC keyC_D (.cons s0 (.cons sr (.cons am (.cons st (.cons qv (.cons (idA, idB) .nil)))))) ≤ fsQ q * 2 ^ 16 + 18 := by
  intro hw0 A E EC StT Γ_q slTy keyExt keyC_D bound hbnd s0 sr am st qv idA idB hsOK hs0F hsrF hamF hstF hqvF
  have hfsQ_le : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have hqR32 : fsQ q < 2 ^ 32 := by clear * - hfsQ_le hq32; omega
  let ρ_k : Env [BV256, saltSlotStAT ℓ Pt, .prod slotAdT PlainT, StT, SWQ ℓ Pt] :=
    .cons s0 (.cons sr (.cons am (.cons st (.cons qv .nil))))
  have htrK := (exactX_slotDynLift_le (n_red := n_red) hw0 hLaw C encT idA idB keyExt (slotWire_maxLIds_key (q := q) hw0 C encT) ρ_k).trans
    (congrArg (fun x => exactX A E EC (slotLiftC hw0 C encT x) ρ_k) (wireExt_subInst hℓ hm_le C encT idA idB).2.2.2).le
  have hkx := sessOK_exactX_le hw0 C encT (slotLiftC_slotKeyOfC_ok (n := n_red) hWin hw0 hℓ hWRAM C encT (idsOf idA idB) (fsQ q) bound hqR32 (by clear * - hbnd hqR32; omega)
    (Γ := .prod (slotAdTy Pt ℓ) (.base .plain) :: .prod (.tbl slTy) (.tbl slTy) :: Γ_q)) ρ_k hsOK ⟨hs0F, hsrF, hamF, hstF, hqvF, trivial⟩
  exact htrK.trans hkx

private theorem dynFsSlotWireRed_encRBody_sum {ℓ w n_red qep q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_pad := slotPadI ℓ Pt C encT w hw0
    let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
    let E := slotE ℓ Pt C encT w; let EC := slotEC ℓ Pt C encT w hw0 n_red
    let StT : Ty (atomicSig ℓ Pt) := .prod (.tbl (saltSlotStAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt))
    let Γ_q := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]
    let slTy := saltSlotStTy (Pt := Pt) ℓ
    let Γ_encD : List (Ty (atomicSig ℓ Pt)) := .prod slotAdT PlainT :: [StT, SWQ ℓ Pt, IdsT ℓ Pt]
    let Γ_srD := saltSlotStAT ℓ Pt :: Γ_encD
    let C_encRBody : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_srD (.prod (.opt wireSaltCtT) (saltSlotStAT ℓ Pt)) :=
      slotDynLiftC hw0 C encT (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
        (slotSaltEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 true (fsQ q) (Γ := .prod (.tbl slTy) (.tbl slTy) :: Γ_q)))
    ∃ X_body : Env Γ_srD → ℕ,
      CompXBSum A E EC C_encRBody X_body ∧
      ∀ ρ0 : Env Γ_srD,
        (∃ bound < fsQ q, SaltSlotOK bound (envHd ρ0) ∧ ValFitsW w (aEnc ℓ Pt) (saltSlotStAT ℓ Pt) (envHd ρ0) ∧
          ValFitsW w (aEnc ℓ Pt) (.prod slotAdT PlainT) (envHd (envTl ρ0)) ∧
            ValFitsW w (aEnc ℓ Pt) StT (envHd (envTl (envTl ρ0))) ∧
          ValFitsW w (aEnc ℓ Pt) (SWQ ℓ Pt) (envHd (envTl (envTl (envTl ρ0)))) ∧
            SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl ρ0)).1) →
        X_body ρ0 ≤ fsQ q * 2 ^ 16 + 18 + (1210000 * ℓ + 2 ^ 30) := by
  intro hw0 I_pad A E EC StT Γ_q slTy Γ_encD Γ_srD C_encRBody
  have hfin : GsuppFiniteAll I_pad A :=
    slotPadA_gsuppFinite (Pt := Pt) (ℓ := ℓ) (n := n_red) hw0 hLaw C encT
  let Γ_saltD := BV256 :: Γ_srD
  let saltE_D : Expr (atomicFsOps ℓ Pt C encT) Γ_srD BV256 :=
    .letE (.fst (.var (.succ .zero)))
      ((Expr.wkTop1 (Γ := saltSlotStAT ℓ Pt :: .prod slotAdT PlainT :: StT :: [SWQ ℓ Pt]) (saltOfSlotAdExpr ℓ Pt C encT (.var .zero))).renameM (wkBotVar _))
  let keyExt := compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
    (slotKeyOfC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (fsQ q) (Γ := .prod (slotAdTy Pt ℓ) (.base .plain) :: .prod (.tbl slTy) (.tbl slTy) :: Γ_q))
  let keyC_D : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_saltD (.prod derivedMsgKeysT (saltSlotStAT ℓ Pt)) := slotDynLiftC hw0 C encT keyExt
  obtain ⟨deadRealBrD, hEncRBodyEq⟩ := dynFsSlotWireRed_encRBody_eq (q := q) hw0 C encT
  obtain ⟨X_iteTrue, hIteTrueSum, hIteTrueLe⟩ :=
    dynFsSlotWireRed_iteTrue_sum (n_red := n_red) (qep := qep) (q := q) hWin hLaw hPtFixed hℓ hWRAM C encT deadRealBrD
  let P_saltD : Env Γ_saltD → Prop := fun ρ1 =>
    SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl (envTl ρ1))).1 ∧
      ValFitsW w (aEnc ℓ Pt) slotAdT (envHd (envTl (envTl ρ1))).1
  have hAfterSalt := compXBSum_bind_of_finite hfin (compXBSum_of_compXB (compXB_exactX A E EC hfin keyC_D)) hIteTrueSum P_saltD
    (fun _ _ => True) (fun _ => 1210000 * ℓ + 2 ^ 30) (fun _ _ _ _ => trivial)
    (fun ρ1 hp kv _ => hIteTrueLe (.cons kv ρ1) hp.1 hp.2)
  let P_srD : Env Γ_srD → Prop := fun ρ0 =>
    ∃ bound < fsQ q, SaltSlotOK bound (envHd ρ0) ∧
      ValFitsW w (aEnc ℓ Pt) (saltSlotStAT ℓ Pt) (envHd ρ0) ∧
    ValFitsW w (aEnc ℓ Pt) (.prod slotAdT PlainT) (envHd (envTl ρ0)) ∧
      ValFitsW w (aEnc ℓ Pt) StT (envHd (envTl (envTl ρ0))) ∧
    ValFitsW w (aEnc ℓ Pt) (SWQ ℓ Pt) (envHd (envTl (envTl (envTl ρ0)))) ∧
      SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl ρ0)).1
  have hSaltBind := compXBSum_bind_of_finite hfin (.ret saltE_D _ fun _ => le_refl 0) hAfterSalt.1 P_srD
    (fun ρ0 s0 => ValFitsW w (aEnc ℓ Pt) BV256 s0 ∧ P_saltD (.cons s0 ρ0))
    (fun _ => fsQ q * 2 ^ 16 + 18 + (1210000 * ℓ + 2 ^ 30))
    (fun ρ0 hp s0 hs0 => by cases mem_gsupp_pure hs0; obtain ⟨_, _, _, _, hamF, _, _, hadB⟩ := hp; exact ⟨Computational.Proofs.WordRAM.Session.FsSimSlotBase.valFitsW_bv256 hWin.1 _, hadB, hamF.1⟩)
    (fun ρ0 hp s0 ⟨hs0F, hps⟩ => by
      rw [hAfterSalt.2 (.cons s0 ρ0) hps]
      obtain ⟨bound, hbnd, hsOK, hsrF, hamF, hstF, hqvF, _⟩ := hp
      dsimp only [Γ_srD, Γ_encD] at ρ0 hsrF hamF hstF hqvF ⊢
      cases ρ0 with | cons sr r1 => cases r1 with | cons am r2 => cases r2 with | cons st r3 => cases r3 with | cons qv r4 => cases r4 with | cons ids r5 => cases r5 with | nil =>
        rcases ids with ⟨idA, idB⟩
        exact Nat.add_le_add_right (dynFsSlotWireRed_keyC_exactX_le (n_red := n_red) (qep := qep) (q := q) (m := m) hWin hLaw hℓ hq32 hWRAM C encT hm_le bound hbnd s0 sr am st qv idA idB hsOK hs0F hsrF hamF hstF hqvF) _)
  let X_encRBody : Env Γ_srD → ℕ := fun ρ0 =>
    if (Expr.caseOpt (.fst (.var .zero)) (.bool false) (.bool true) : Expr (atomicFsOps ℓ Pt C encT) Γ_srD .bool).eval ρ0 then 0
    else bindSumBound I_pad A (.ret saltE_D) (fun _ => 0)
      (bindSumBound I_pad A keyC_D (exactX A E EC keyC_D) X_iteTrue P_saltD (fun _ => 1210000 * ℓ + 2 ^ 30))
      P_srD (fun _ => fsQ q * 2 ^ 16 + 18 + (1210000 * ℓ + 2 ^ 30)) ρ0
  have hEncRBodySum : CompXBSum A E EC C_encRBody X_encRBody := by
    dsimp only [C_encRBody]; rw [hEncRBodyEq]; refine .ite _ _ _ _ _ X_encRBody (.ret _ _ fun _ => le_refl 0) hSaltBind.1 fun ρ0 => ?_
    have hex0 : exprExtra E (.caseOpt (.fst (.var .zero)) (.bool false) (.bool true) : Expr (atomicFsOps ℓ Pt C encT) Γ_srD .bool) ρ0 = 0 := by
      dsimp only [Γ_srD] at ρ0 ⊢; cases ρ0 with | cons sr _ => dsimp only [exprExtra, Expr.eval]; simp only [Env.get_cons_zero]; cases sr.1 <;> rfl
    rw [hex0, Nat.zero_add]
  refine ⟨X_encRBody, hEncRBodySum, fun ρ0 hsr => ?_⟩
  dsimp only [X_encRBody]; split_ifs
  · exact Nat.zero_le _
  · rw [hSaltBind.2 ρ0 hsr]; simp only [Nat.zero_add, le_rfl]

private theorem dynFsSlotWireRed_encR_sum {ℓ w n_red qep q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_pad := slotPadI ℓ Pt C encT w hw0
    let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
    let E := slotE ℓ Pt C encT w; let EC := slotEC ℓ Pt C encT w hw0 n_red
    let StT : Ty (atomicSig ℓ Pt) := .prod (.tbl (saltSlotStAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt))
    let Γ_q := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]
    let slTy := saltSlotStTy (Pt := Pt) ℓ
    let Γ_encD : List (Ty (atomicSig ℓ Pt)) := .prod slotAdT PlainT :: [StT, SWQ ℓ Pt, IdsT ℓ Pt]
    let Γ_srD := saltSlotStAT ℓ Pt :: Γ_encD
    let C_encRBody : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_srD (.prod (.opt wireSaltCtT) (saltSlotStAT ℓ Pt)) :=
      slotDynLiftC hw0 C encT (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
        (slotSaltEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 true (fsQ q) (Γ := .prod (.tbl slTy) (.tbl slTy) :: Γ_q)))
    let C_encR : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_encD (.prod (SWR ℓ Pt) StT) :=
      .bind (.ret (.tget (.snd (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
        (.bind C_encRBody (.ret (.pair (.inl (.fst (.var .zero))) (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
          (.tset (.snd (.var (.succ (.succ (.succ .zero))))) (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))))))
    ∃ X_encR : Env Γ_encD → ℕ,
      CompXBSum A E EC C_encR X_encR ∧
      ∀ ρ : Env Γ_encD,
        ((∃ bound < fsQ q, ∀ i, SaltSlotOK bound ((envHd (envTl ρ)).2 i)) ∧
          ValFitsW w (aEnc ℓ Pt) (.prod slotAdT PlainT) (envHd ρ) ∧
          ValFitsW w (aEnc ℓ Pt) StT (envHd (envTl ρ)) ∧
          ValFitsW w (aEnc ℓ Pt) (SWQ ℓ Pt) (envHd (envTl (envTl ρ))) ∧
          SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ).1) →
        X_encR ρ = 0 + (fsQ q * 2 ^ 16 + 18 + (1210000 * ℓ + 2 ^ 30)) := by
  intro hw0 I_pad A E EC StT Γ_q slTy Γ_encD Γ_srD C_encRBody C_encR
  have hfin : GsuppFiniteAll I_pad A :=
    slotPadA_gsuppFinite (Pt := Pt) (ℓ := ℓ) (n := n_red) hw0 hLaw C encT
  obtain ⟨X_body, hBodySum, hBodyLe⟩ :=
    dynFsSlotWireRed_encRBody_sum (n_red := n_red) (qep := qep) (q := q) (m := m) hWin hLaw hPtFixed hℓ hq32 hWRAM C encT hm_le
  let getSrE : Expr (atomicFsOps ℓ Pt C encT) Γ_encD (saltSlotStAT ℓ Pt) :=
    .tget (.snd (.var (.succ .zero))) (.fst (.fst (.var .zero)))
  let retEncR : Expr (atomicFsOps ℓ Pt C encT) (.prod (.opt wireSaltCtT) (saltSlotStAT ℓ Pt) :: Γ_srD) (.prod (SWR ℓ Pt) StT) :=
    .pair (.inl (.fst (.var .zero))) (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
      (.tset (.snd (.var (.succ (.succ (.succ .zero))))) (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero))))
  let P_srD : Env Γ_srD → Prop := fun ρ0 =>
    ∃ bound < fsQ q, SaltSlotOK bound (envHd ρ0) ∧
      ValFitsW w (aEnc ℓ Pt) (saltSlotStAT ℓ Pt) (envHd ρ0) ∧
    ValFitsW w (aEnc ℓ Pt) (.prod slotAdT PlainT) (envHd (envTl ρ0)) ∧
      ValFitsW w (aEnc ℓ Pt) StT (envHd (envTl (envTl ρ0))) ∧
    ValFitsW w (aEnc ℓ Pt) (SWQ ℓ Pt) (envHd (envTl (envTl (envTl ρ0)))) ∧
      SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl ρ0)).1
  let P_encD : Env Γ_encD → Prop := fun ρ =>
    (∃ bound < fsQ q, ∀ i, SaltSlotOK bound ((envHd (envTl ρ)).2 i)) ∧
      ValFitsW w (aEnc ℓ Pt) (.prod slotAdT PlainT) (envHd ρ) ∧
    ValFitsW w (aEnc ℓ Pt) StT (envHd (envTl ρ)) ∧
      ValFitsW w (aEnc ℓ Pt) (SWQ ℓ Pt) (envHd (envTl (envTl ρ))) ∧
      SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ).1
  have hEncR_mid := compXBSum_bind_of_finite hfin hBodySum (.ret retEncR (fun _ => 0) fun _ => le_refl 0) P_srD (fun _ _ => True) (fun _ => 0) (fun _ _ _ _ => trivial) (fun _ _ _ _ => le_refl 0)
  have hEncR_all := compXBSum_bind_of_finite hfin (.ret getSrE (fun _ => 0) fun _ => le_refl 0) hEncR_mid.1 P_encD (fun ρ sr => P_srD (.cons sr ρ))
    (fun _ => fsQ q * 2 ^ 16 + 18 + (1210000 * ℓ + 2 ^ 30))
    (fun ρ ⟨⟨bound, hbnd, hR⟩, hamF, hstF, hqvF, hadB⟩ sr hsr => by
      cases mem_gsupp_pure hsr; dsimp only [P_srD, Γ_srD, Γ_encD] at ρ hR hamF hstF hqvF hadB ⊢
      cases ρ with | cons am r1 => cases r1 with | cons st r2 => cases r2 with | cons qv r3 => cases r3 with | cons _ _ =>
        exact ⟨bound, hbnd, hR am.1.1, hstF.2 am.1.1 hamF.1.1, hamF, hstF, hqvF, hadB⟩)
    (fun ρ _ sr hsr => by rw [hEncR_mid.2 (.cons sr ρ) hsr, Nat.add_zero]; exact hBodyLe (.cons sr ρ) hsr)
  exact ⟨_, hEncR_all.1, hEncR_all.2⟩

private theorem dynFsSlotWireRed_active_XS {ℓ w n_red qep q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_ext := wireExtExplicit ℓ Pt C encT q m
    let R_dyn := SWLiftDynR hw0 C encT R_ext
    let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
    let E := slotE ℓ Pt C encT w
    let EC := slotEC ℓ Pt C encT w hw0 n_red
    let StT : Ty (atomicSig ℓ Pt) := .prod (.tbl (saltSlotStAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt))
    LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R_dyn.handle) ∧
    ∃ XS : Env [R_dyn.σ, SWQ ℓ Pt] → ℕ,
      CompXBSum A E EC R_dyn.handle XS ∧
      ∀ (idA idB : IdentityKey) (k : ℕ) (t : (SlotG Pt ℓ).Domain) (st : StT.denote),
        k < fsQ q → SWQOk ℓ n_red Pt t →
        ValFitsW w (aEnc ℓ Pt) StT st → SlotWireReach (fsQ q) (k + 1) st →
        XS (.cons (st, (idA, idB)) (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ≤ fsSlotActualXS ℓ n_red q := by
  intro hw0 R_ext R_dyn A E EC StT; obtain ⟨hPtLe, hPtEq⟩ := ptBitsOf_spec hPtFixed
  have hfin : GsuppFiniteAll (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red) :=
    slotPadA_gsuppFinite (Pt := Pt) (ℓ := ℓ) (n := n_red) hw0 hLaw C encT
  let I_pad := slotPadI ℓ Pt C encT w hw0
  have hfsQ_le : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have hmfj : maxForwardJumps = 25000 := rfl
  have hqR32 : fsQ q < 2 ^ 32 := by clear * - hfsQ_le hq32; omega
  have hk32 : m / 2 + 1 < 2 ^ 32 := by clear * - hm_le hfsQ_le hq32 hmfj; omega
  have hPh := fsLiftRest1_elimDynRed_phases hw0 C encT R_ext
  let Γ_q := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]
  let slTy := saltSlotStTy (Pt := Pt) ℓ
  let Γ_core : List (Ty (atomicSig ℓ Pt)) := [StT, SWQ ℓ Pt, IdsT ℓ Pt]
  let Γ_encD : List (Ty (atomicSig ℓ Pt)) := .prod slotAdT PlainT :: Γ_core
  let Γ_decD : List (Ty (atomicSig ℓ Pt)) := .prod slotAdT wireSaltCtT :: Γ_core
  let encArmExt := compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
    (slotRedEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (m / 2)
      (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false (fsQ q) (Γ := Γ))
      (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 true (fsQ q) (Γ := Γ)) (Γ := Γ_q))
  let decArmExt := compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
    (slotRedDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (m / 2)
      (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 true false (fsQ q) (Γ := Γ))
      (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false true (fsQ q) (Γ := Γ)) (Γ := Γ_q))
  let C_enc : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_encD (.prod (SWR ℓ Pt) StT) := slotDynLiftC hw0 C encT encArmExt
  let C_dec : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_decD (.prod (SWR ℓ Pt) StT) := slotDynLiftC hw0 C encT decArmExt
  let encExtBr := compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
    (Γ := .prod (slotAdTy Pt ℓ) (.base .plain) :: .prod (.tbl slTy) (.tbl slTy) :: Γ_q)
    (t := .prod (CryptoGames.Ratchet.LibsignalInst.Costed.slotReplyTy (Pt := Pt) ℓ) (.prod (.tbl slTy) (.tbl slTy)))
    (.bind (querySlotEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (.var .zero))
      (.ret (.pair (.inl (.var .zero)) (.var (.succ (.succ .zero))))))
  let encLBr := compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
    (Γ := .prod (slotAdTy Pt ℓ) (.base .plain) :: .prod (.tbl slTy) (.tbl slTy) :: Γ_q)
    (t := .prod (CryptoGames.Ratchet.LibsignalInst.Costed.slotReplyTy (Pt := Pt) ℓ) (.prod (.tbl slTy) (.tbl slTy)))
    (.bind (.ret (.tget (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
      (.bind (slotSaltEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false (fsQ q) (Γ := .prod (.tbl slTy) (.tbl slTy) :: Γ_q))
        (.ret (.pair (.inl (.fst (.var .zero))) (.pair (.tset (.fst (.var (.succ (.succ (.succ .zero)))))
          (.fst (.fst (.var (.succ (.succ .zero)))))
          (.snd (.var .zero))) (.snd (.var (.succ (.succ (.succ .zero))))))))))
  let C_encExt : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_encD (.prod (SWR ℓ Pt) StT) := slotDynLiftC hw0 C encT encExtBr
  let C_encL : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_encD (.prod (SWR ℓ Pt) StT) := slotDynLiftC hw0 C encT encLBr
  let Γ_srD := saltSlotStAT ℓ Pt :: Γ_encD
  let C_encRBody : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_srD (.prod (.opt wireSaltCtT) (saltSlotStAT ℓ Pt)) :=
    slotDynLiftC hw0 C encT (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
      (slotSaltEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 true (fsQ q) (Γ := .prod (.tbl slTy) (.tbl slTy) :: Γ_q)))
  let C_encR : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_encD (.prod (SWR ℓ Pt) StT) :=
    .bind (.ret (.tget (.snd (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
      (.bind C_encRBody (.ret (.pair (.inl (.fst (.var .zero))) (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
        (.tset (.snd (.var (.succ (.succ (.succ .zero))))) (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))))))
  have hCencEq : C_enc = .ite (.eqN (.fst (.fst (.var .zero))) (.nat (m / 2 + 1))) C_encExt
      (.ite (.and (.not (.lt (.fst (.fst (.var .zero))) (.nat 1))) (.not (.lt (.nat (m / 2)) (.fst (.fst (.var .zero)))))) C_encR C_encL) :=
    (slotDynLift_ite_qFree hw0 C encT _ _ _ rfl).trans
      (congrArg (Comp.ite (.eqN (.fst (.fst (.var .zero))) (.nat (m / 2 + 1))) C_encExt)
        ((slotDynLift_ite_qFree hw0 C encT _ _ _ rfl).trans
          (congrArg (fun x => Comp.ite (.and (.not (.lt (.fst (.fst (.var .zero))) (.nat 1))) (.not (.lt (.nat (m / 2)) (.fst (.fst (.var .zero)))))) x C_encL)
            ((slotDynLift_bind hw0 C encT _ _).trans
              (congrArg₂ Comp.bind (slotDynLift_ret_qFree hw0 C encT _ rfl)
                ((slotDynLift_bind hw0 C encT _ _).trans (congrArg (Comp.bind C_encRBody) (slotDynLift_ret_qFree hw0 C encT _ rfl))))))))
  obtain ⟨X_encR, hEncRSum, hEncR_eq⟩ :=
    dynFsSlotWireRed_encR_sum (n_red := n_red) (qep := qep) (q := q) (m := m) hWin hLaw hPtFixed hℓ hq32 hWRAM C encT hm_le
  let X_encInner : Env Γ_encD → ℕ := fun ρ =>
    if (Expr.and (.not (.lt (.fst (.fst (.var .zero))) (.nat 1))) (.not (.lt (.nat (m / 2)) (.fst (.fst (.var .zero))))) : Expr (atomicFsOps ℓ Pt C encT) Γ_encD .bool).eval ρ then
      X_encR ρ
    else exactX A E EC C_encL ρ
  let X_encD : Env Γ_encD → ℕ := fun ρ =>
    if (Expr.eqN (.fst (.fst (.var .zero))) (.nat (m / 2 + 1)) : Expr (atomicFsOps ℓ Pt C encT) Γ_encD .bool).eval ρ then exactX A E EC C_encExt ρ else X_encInner ρ
  have hCencSum : CompXBSum A E EC C_enc X_encD := by
    rw [hCencEq]
    exact .ite _ _ _ _ _ X_encD (compXBSum_of_compXB (compXB_exactX A E EC hfin C_encExt))
      (.ite _ _ _ _ _ X_encInner hEncRSum (compXBSum_of_compXB (compXB_exactX A E EC hfin C_encL)) fun _ => by change 0 + _ ≤ _; rw [Nat.zero_add])
      fun _ => by change 0 + _ ≤ _; rw [Nat.zero_add]
  let C_core : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_core (.prod (SWR ℓ Pt) StT) :=
    .caseSum (.var (.succ .zero)) C_enc C_dec
  let X_core : Env Γ_core → ℕ := fun ρ => match envHd (envTl ρ) with | .inl am => X_encD (.cons am ρ) | .inr ac => exactX A E EC C_dec (.cons ac ρ)
  have hCoreSum : CompXBSum A E EC C_core X_core :=
    .caseSum (.var (.succ .zero)) C_enc C_dec X_encD (exactX A E EC C_dec) X_core hCencSum (compXBSum_of_compXB (compXB_exactX A E EC hfin C_dec)) fun ρ => by
      dsimp only [X_core, Γ_core] at ρ ⊢; cases ρ with | cons _ r1 => cases r1 with | cons qv _ =>
        dsimp only [exprExtra, Expr.eval, envHd, envTl]
        simp only [Env.get_cons_zero, Env.get_cons_succ]
        cases qv <;> simp only [Sum.elim_inl, Sum.elim_inr, Nat.zero_add, le_rfl]
  have hHdlEq : R_dyn.handle = dynHandleWrap C_core := hPh.2.1
  have hLayH : LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R_dyn.handle) := by
    rw [hHdlEq]; have hArms := slotSw_four_dyn_arms_nodes (ℓ := ℓ) (q := q) (m := m) hw0 C encT
    exact mkSlotHandleLayoutOK hWin C encT C_enc C_dec hArms.2.2.1 hArms.2.2.2
  let XS : Env [R_dyn.σ, SWQ ℓ Pt] → ℕ :=
    fun ρ => X_core (.cons (envHd ρ).1 (.cons (envHd (envTl ρ)) (.cons (envHd ρ).2 .nil)))
  have hXSSum : CompXBSum A E EC R_dyn.handle XS :=
    hHdlEq ▸ compXBSum_dynHandleWrap C_core X_core hCoreSum
  have hQok_to_Qin : ∀ t : (SlotG Pt ℓ).Domain, SWQOk ℓ n_red Pt t →
      slotQueryFit ℓ n_red t ∧ natFieldsFit w (SWQ ℓ Pt) (slotOtccaCodec ℓ Pt).qenc t :=
    fun t ⟨⟨hqf, h60, _⟩, _⟩ => ⟨hqf, natFieldsFit_slot_of_natFit60 hWin.1 t h60⟩
  refine ⟨hLayH, XS, hXSSum, fun idA idB k t st hk ht hstFit hWR => ?_⟩
  have hQin := hQok_to_Qin t ht; have hqvFit := valFitsW_slotQenc hWin hℓ hWRAM t hQin.1 hQin.2
  let b0 := fsQ q - (k + 1); have hb32 : b0 + 1 < 2 ^ 32 := by dsimp only [b0]; clear * - hk hqR32; omega
  obtain ⟨hInstExt, hInstL, hInstDec, _⟩ := wireExt_subInst hℓ hm_le C encT idA idB
  rcases t with ⟨a, pm⟩ | ⟨a, c⟩
  · have hadB := slotQueryFit_enc_bound a pm hQin.1
    have hamLen : (BitCodec.encode (slotAdOfV (ℓ := ℓ) (slotAdV (ℓ := ℓ) a), pm)).length ≤ sessSendMaxSlot ℓ := by
      rw [slotAdOfV_slotAdV]
      have h1 := encode_sum_inl_len
        (α := (ℕ × (CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)) × Plain ℓ)
        (β := (ℕ × (CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)) × LibsignalCiphertextWithSalt32) (a, pm)
      have hqf0 : slotQueryFit ℓ n_red (.inl (a, pm)) := hQin.1
      dsimp only [slotQueryFit] at hqf0
      clear * - h1 hqf0
      omega
    change X_encD (.cons (slotAdV a, pm) (.cons st (.cons (.inl (slotAdV a, pm)) (.cons (idA, idB) .nil)))) ≤ fsSlotActualXS ℓ n_red q
    dsimp only [X_encD]; split_ifs
    · let ρ_s : Env [.prod slotAdT PlainT, StT, SWQ ℓ Pt] :=
      .cons (slotAdV a, pm) (.cons st (.cons (.inl (slotAdV a, pm)) .nil))
      have htr := (exactX_slotDynLift_le (n_red := n_red) hw0 hLaw C encT idA idB encExtBr (maxLIdsC_reSampC_slotSw_b hw0 C encT _) ρ_s).trans
        (congrArg (fun x => exactX A E EC (slotLiftC hw0 C encT x) ρ_s) hInstExt).le
      let PExt : Env [.prod slotAdT PlainT, StT, SWQ ℓ Pt] → Prop :=
        fun ρ => (BitCodec.encode (slotAdOfV (ℓ := ℓ) (envHd ρ).1, (envHd ρ).2)).length ≤ sessSendMaxSlot ℓ
      let retExtE : Expr (atomicFsOps ℓ Pt C encT) (.opt wireSaltCtT :: [.prod slotAdT PlainT, StT, SWQ ℓ Pt]) (.prod (SWR ℓ Pt) StT) :=
        .pair (.inl (.var .zero)) (.var (.succ (.succ .zero)))
      have hExtOK : SWSOK (n := n_red) hw0 C encT PExt
          (slotLiftC hw0 C encT (.bind (.bind (.ret (.var .zero)) (compWkTop1 (Comp.query (I := slotOtccaTargetIface ℓ Pt) OTCCATag.enc (.var .zero)))) (.ret retExtE)))
          (fun _ _ => True) (10000 * ℓ + 2 ^ 30) :=
        sessOK_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ (.ret retExtE))
          ((SessOK.bind (Qb := fun _ _ => True)
            (slotLiftC_querySlotEncC_ok (n := n_red) (P := PExt) hWin hw0 hℓ C encT (x := .var .zero) rfl (fun ρ hp _ => by cases ρ with | cons _ _ => exact ⟨trivial, rfl, hp⟩))
            (SessOK.ret (w := w) (enc := aEnc ℓ Pt) A (slotSiteD ℓ Pt C encT w hw0 n_red) (e := retExtE)
              (P := fun ρ' : Env (.opt wireSaltCtT :: [.prod slotAdT PlainT, StT, SWQ ℓ Pt]) => PExt (envTl ρ') ∧ (BitCodec.encode ((envHd ρ').map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc)
              (Q := fun _ _ => True) (B := 0) (fun _ _ _ => ⟨trivial, trivial⟩)
              (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0))).conseq
            (fun _ h => h) (fun _ _ _ _ => trivial) (by simp only [Nat.add_zero, le_rfl]))
      exact htr.trans ((sessOK_exactX_le hw0 C encT hExtOK ρ_s hamLen ⟨hqvFit, hstFit, hqvFit, trivial⟩).trans (slotWire_encExt_le_actualXS ℓ n_red q))
    · dsimp only [X_encInner]; split_ifs
      · let ρ_e : Env Γ_encD := .cons (slotAdV a, pm) (.cons st (.cons (.inl (slotAdV a, pm)) (.cons (idA, idB) .nil)))
        rw [hEncR_eq ρ_e ⟨⟨b0, Nat.sub_lt (Nat.zero_lt_of_lt hk) (Nat.succ_pos k), hWR.2⟩, hqvFit, hstFit, hqvFit, hadB⟩]
        exact slotWire_encR_le_actualXS ℓ n_red q
      · let ρ_s : Env [.prod slotAdT PlainT, StT, SWQ ℓ Pt] :=
        .cons (slotAdV a, pm) (.cons st (.cons (.inl (slotAdV a, pm)) .nil))
        have htr := (exactX_slotDynLift_le (n_red := n_red) hw0 hLaw C encT idA idB encLBr (slotWire_maxLIds_encL (q := q) hw0 C encT) ρ_s).trans
          (congrArg (fun x => exactX A E EC (slotLiftC hw0 C encT x) ρ_s) hInstL).le
        let PL : Env [.prod slotAdT PlainT, StT, SWQ ℓ Pt] → Prop :=
          fun ρ => (∀ i, SaltSlotOK b0 ((envHd (envTl ρ)).1 i)) ∧
          SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ).1
        let getSlE : Expr (atomicFsOps ℓ Pt C encT) [.prod slotAdT PlainT, StT, SWQ ℓ Pt] (saltSlotStAT ℓ Pt) :=
          .tget (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero)))
        let retLE : Expr (atomicFsOps ℓ Pt C encT) (.prod (.opt wireSaltCtT) (saltSlotStAT ℓ Pt) :: saltSlotStAT ℓ Pt :: [.prod slotAdT PlainT, StT, SWQ ℓ Pt]) (.prod (SWR ℓ Pt) StT) :=
          .pair (.inl (.fst (.var .zero))) (.pair (.tset (.fst (.var (.succ (.succ (.succ .zero))))) (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero))) (.snd (.var (.succ (.succ (.succ .zero))))))
        have hLOK : SWSOK (n := n_red) hw0 C encT PL
            (slotLiftC hw0 C encT (.bind (.ret getSlE) (.bind (slotCompileC C ℓ encT (idsOf idA idB)
                (slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false (fsQ q) (Γ := .prod (.tbl slTy) (.tbl slTy) :: Γ_q))) (.ret retLE))))
            (fun _ _ => True) (fsQ q * 2 ^ 16 + 40000 * ℓ + 2 ^ 29) :=
          sessOK_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT (.ret getSlE) _)
            ((SessOK.bind (Qb := fun _ _ => True)
              (SessOK.ret (w := w) (enc := aEnc ℓ Pt) A (slotSiteD ℓ Pt C encT w hw0 n_red) (e := getSlE) (P := PL) (Q := fun _ x => SaltSlotOK b0 x) (B := 0)
                (fun _ _ _ => ⟨trivial, trivial⟩)
                (fun ρ hp _ => by cases ρ with | cons _ r1 => cases r1 with | cons _ _ => exact hp.1 _) (fun _ _ _ => le_refl 0))
              (sessOK_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ (.ret retLE))
                (SessOK.bind (Qb := fun _ _ => True)
                  ((slotLiftC_slotSaltEncC_false_ok (n := n_red) hWin hw0 hPtLe hPtEq hℓ hWRAM C encT (idsOf idA idB) (fsQ q) b0 hqR32 hb32 (Γ := .prod (.tbl slTy) (.tbl slTy) :: Γ_q)).conseq
                    (P' := fun ρ' => PL (envTl ρ') ∧ SaltSlotOK b0 (envHd ρ'))
                    (fun _ h => ⟨h.2, h.1.2⟩) (fun _ _ _ _ => trivial) le_rfl)
                  (SessOK.ret (w := w) (enc := aEnc ℓ Pt) A (slotSiteD ℓ Pt C encT w hw0 n_red) (e := retLE)
                    (P := fun ρ'' => (PL (envTl (envTl ρ'')) ∧ SaltSlotOK b0 (envHd (envTl ρ''))) ∧ True)
                    (Q := fun _ _ => True) (B := 0)
                    (fun _ _ _ => ⟨trivial, ⟨⟨trivial, trivial, trivial⟩, trivial⟩⟩)
                    (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0))))).conseq
              (fun _ h => h) (fun _ _ _ _ => trivial)
              (by simp only [Nat.zero_add, Nat.add_zero, le_rfl]))
        exact htr.trans ((sessOK_exactX_le hw0 C encT hLOK ρ_s ⟨hWR.1, hadB⟩ ⟨hqvFit, hstFit, hqvFit, trivial⟩).trans (slotWire_encL_le_actualXS ℓ n_red q))
  · have hbd := slotPairFit_dec_bounds a c ht.1
    dsimp only [XS, X_core, slotOtccaCodec, envHd, envTl]
    let ac := (slotAdV (ℓ := ℓ) (Pt := Pt) a, wireSaltCtV (ℓ := ℓ) (Pt := Pt) c)
    let ρ_d : Env [.prod slotAdT wireSaltCtT, StT, SWQ ℓ Pt] :=
      .cons ac (.cons st (.cons (.inr ac) .nil))
    have htr := (exactX_slotDynLift_le (n_red := n_red) hw0 hLaw C encT idA idB decArmExt (slotWire_maxLIds_decArm (q := q) (m := m) hw0 C encT) ρ_d).trans
      (congrArg (fun x => exactX A E EC (slotLiftC hw0 C encT x) ρ_d) hInstDec).le
    have hDecOK := slotLiftC_slotRedDecC_cap_ok (slTy := slTy) (srTy := slTy) hWin hw0 hℓ C encT (idsOf idA idB)
      (capFs ℓ n_red) (m / 2) hk32 (SaltSlotOK b0)
      (SaltSlotOK (b0 + 1)) (SaltSlotOK b0) (SaltSlotOK (b0 + 1))
      (fun _ h => saltSlotOK_mono (Nat.le_succ _) h) (fun _ h => saltSlotOK_mono (Nat.le_succ _) h)
      (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 true false (fsQ q) (Γ := Γ))
      (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false true (fsQ q) (Γ := Γ))
      (BL := 340 * capFs ℓ n_red + 3000 * ℓ + fsQ q * 2 ^ 16 + 2 ^ 28)
      (BR := 340 * capFs ℓ n_red + 3000 * ℓ + fsQ q * 2 ^ 16 + 2 ^ 28) (Γ := Γ_q)
      (slotLiftC_slotSaltDecC_cap_ok (n := n_red) hWin hw0 hPtLe hPtEq hℓ hWRAM C encT (idsOf idA idB) (capFs ℓ n_red) (capFs_le_sessQueryMaxSlot ℓ n_red) true false (fsQ q) b0 hqR32 hb32 (Γ := .prod (.tbl slTy) (.tbl slTy) :: Γ_q))
      (slotLiftC_slotSaltDecC_cap_ok (n := n_red) hWin hw0 hPtLe hPtEq hℓ hWRAM C encT (idsOf idA idB) (capFs ℓ n_red) (capFs_le_sessQueryMaxSlot ℓ n_red) false true (fsQ q) b0 hqR32 hb32 (Γ := .prod (.tbl slTy) (.tbl slTy) :: Γ_q))
    exact htr.trans ((sessOK_exactX_le hw0 C encT hDecOK ρ_d ⟨hWR.1, hWR.2, hbd.1, hbd.2.1, hbd.2.2⟩ ⟨hqvFit, hstFit, hqvFit, trivial⟩).trans (slotWire_dec_le_actualXS ℓ n_red q))

private theorem dynFsSlotWireRed_active_bundle {ℓ w n_red qep q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    let hw0 := pos_of_ramWordWindow hWin
    SlotRuntimeBundle ℓ w n_red q Pt hw0 C encT
      (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
        (reSampR (fsSampFn ℓ Pt w hw0) (dynFsSlotWireRed (Pt := Pt) ℓ C encT (fsQ q) m))) := by
  intro hw0
  have hfin : GsuppFiniteAll (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red) :=
    slotPadA_gsuppFinite (Pt := Pt) (ℓ := ℓ) (n := n_red) hw0 hLaw C encT
  let L := pureOpLiftFs ℓ Pt C encT; let f := fsSampFn ℓ Pt w hw0
  let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
  let E := slotE ℓ Pt C encT w; let EC := slotEC ℓ Pt C encT w hw0 n_red
  let R_ext := wireExtExplicit ℓ Pt C encT q m; let R_dyn := SWLiftDynR hw0 C encT R_ext
  have hExtEq : dynFsSlotWireRedExt (Pt := Pt) ℓ C encT (fsQ q) m = R_ext := by
    simp only [dynFsSlotWireRedExt, hℓ, hm_le, and_self, ↓reduceIte]; rfl
  refine slotRuntimeBundle_congr hw0 C encT
    (congrArg (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0))
      ((congrArg (reSampR f) (congrArg (elimDynRed L) hExtEq)).trans (reSampR_elimDynRed L f R_ext))) ?_
  have hInstAt : ∀ idA idB, instDynRed L idA idB R_ext = fsSlotWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q) m := fun idA idB => by
    have h0 := dynFsSlotWireRedExt_inst_fs (Pt := Pt) ℓ C encT idA idB (fsQ q) m
    rw [hExtEq] at h0; rw [h0]; simp only [fsCostedRedsInst, hℓ, hm_le, and_self, ↓reduceIte]
  have hInstInit : ∀ idA idB : IdentityKey,
      instDynComp L idA idB R_ext.init = (fsSlotWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q) m).init :=
    fun idA idB => eq_of_heq (costedRed_heq_parts (hInstAt idA idB)).1
  have hInstHdl : ∀ idA idB : IdentityKey,
      instDynComp L idA idB R_ext.handle = (fsSlotWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q) m).handle :=
    fun idA idB => eq_of_heq (costedRed_heq_parts (hInstAt idA idB)).2.1
  have hPh := fsLiftRest1_elimDynRed_phases hw0 C encT R_ext
  obtain ⟨hCosts, ⟨hNodesI, hNodesF⟩, hQueries⟩ :=
    dynFsSlotWireRed_active_costs_nodes_queries hWin hℓ hq32 C encT hm_le
  obtain ⟨hLayH, XS, hXSSum, hXS_le⟩ :=
    dynFsSlotWireRed_active_XS (n_red := n_red) (qep := qep) (q := q) (m := m) hWin hLaw hPtFixed hℓ hq32 hWRAM C encT hm_le
  let StT : Ty (atomicSig ℓ Pt) := .prod (.tbl (saltSlotStAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt))
  let DynReach : ((IdentityKey × IdentityKey) × Unit) → ℕ → R_dyn.σ.denote → Prop :=
    fun xIn k s => s.2 = xIn.1 ∧
      k ≤ fsQ q ∧
      ValFitsW w (aEnc ℓ Pt) StT s.1 ∧
      SlotWireReach (fsQ q) k s.1 ∧
      (slotWire_atomic_runtime (n_red := n_red) (qep := qep) (q := q) hWin hLaw hPtFixed C xIn.1.1 xIn.1.2 encT hℓ hq32 hWRAM hm_le).choose k s.1
  have hQok_to_Qin : ∀ t : (SlotG Pt ℓ).Domain, SWQOk ℓ n_red Pt t → slotQueryFit ℓ n_red t ∧
    natFieldsFit w (SWQ ℓ Pt) (slotOtccaCodec ℓ Pt).qenc t :=
    fun t ⟨⟨hqf, h60, _⟩, _⟩ => ⟨hqf, natFieldsFit_slot_of_natFit60 hWin.1 t h60⟩
  have hWR_step := dynFsSlotWireRed_active_hWR_step (n_red := n_red) (qep := qep) (q := q) (m := m) hWin hPtFixed hℓ hq32 hWRAM C encT hm_le
  obtain ⟨hQOutI, hQOutS, hQOutF⟩ := dynFsSlotWireRed_active_qout (n_red := n_red) (q := q) (m := m) hw0 hℓ C encT hm_le
  refine ⟨hCosts, ⟨mkSlotLayoutOK hWin C encT _ hNodesI, hLayH, mkSlotLayoutOK hWin C encT _ hNodesF⟩, hQueries,
    DynReach, exactX A E EC R_dyn.init, XS, exactX A E EC R_dyn.finish,
    compXBSum_of_compXB (compXB_exactX A E EC hfin R_dyn.init),
    fun ⟨⟨idA, idB⟩, ⟨⟩⟩ => by
      rw [hPh.1]
      exact (exactX_dynInitWrap_le (rIn := .unit) A E EC (slotDynLiftC hw0 C encT R_ext.init) idA
        idB ()).trans (Nat.zero_le _),
    hXSSum, fun ⟨⟨idA, idB⟩, ⟨⟩⟩ k t ⟨st, ids⟩ hk ht ⟨hids, _, hstFit, hWR, _⟩ => by rcases hids with rfl; exact hXS_le idA idB k t st hk ht hstFit hWR,
    compXBSum_of_compXB (compXB_exactX A E EC hfin R_dyn.finish),
    fun _ _ ⟨st, ids⟩ b _ _ => by
      rw [hPh.2.2]
      exact (exactX_dynFinishWrap_le A E EC (slotDynLiftC hw0 C encT R_ext.finish) st b ids.1
        ids.2).trans (Nat.zero_le _),
    fun ⟨⟨idA, idB⟩, ⟨⟩⟩ v hv => ?_,
    fun ⟨⟨idA, idB⟩, ⟨⟩⟩ k t ⟨st, ids⟩ hk ht ⟨hids, _, hstFit, hWR, hRTst⟩ v hv => ?_,
    fun ⟨⟨idA, idB⟩, ⟨⟩⟩ _ => by rw [hPh.1]; exact compFitsW_dynInitWrap (rIn := .unit) hWin.1 A _ idA idB () trivial (compFitsW_wireInit hw0 C encT idA idB),
    fun ⟨⟨idA, idB⟩, ⟨⟩⟩ k t ⟨st, ids⟩ hk ht ⟨hids, _, hstFit, _, hRTst⟩ => ?_,
    fun _ _ ⟨st, ids⟩ b _ ⟨_, _, hstFit, _, _⟩ => by rw [hPh.2.2]; exact compFitsW_dynFinishWrap hWin.1 A _ st b ids.1 ids.2 hstFit trivial (compFitsW_wireFinish hw0 C encT st b ids.1 ids.2),
    hQOutI, fun ⟨⟨idA, idB⟩, ⟨⟩⟩ _ t ⟨st, ids⟩ _ ht ⟨hids, _, _, _, _⟩ => by rcases hids with rfl; exact hQOutS idA idB t st ht,
    fun _ _ s b _ _ => hQOutF s b⟩
  · let RT := slotWire_atomic_runtime (n_red := n_red) (qep := qep) (q := q) hWin hLaw hPtFixed C idA idB encT hℓ hq32 hWRAM hm_le
    rw [hPh.1] at hv
    obtain ⟨v0, hv0, rfl⟩ := mem_gsupp_dynInitWrap (rIn := .unit) A _ idA idB () hv
    have hv0' := mem_gsupp_slotDynLift_fsCov (n_red := n_red) hw0 C encT idA idB R_ext.init (hInstInit idA idB) _ v0 hv0
    have hR0 := RT.choose_spec.1 v0 hv0'
    dsimp only [fsSlotWireRedAtomic, compilePureRed, slotWireRedProg, emptySaltSlotStE,
      compilePureComp, compilePureExpr, reSampC, liftC, qFree, ↓reduceIte, Comp.inlR, wireEval] at hv0'
    cases mem_gsupp_pure hv0'
    exact ⟨rfl, le_rfl, ⟨fun _ _ => ⟨trivial, Nat.two_pow_pos w, fun _ h => nomatch h⟩, fun _ _ => ⟨trivial, Nat.two_pow_pos w, fun _ h => nomatch h⟩⟩,
      ⟨fun _ => ⟨trivial, Nat.zero_le _⟩, fun _ => ⟨trivial, Nat.zero_le _⟩⟩, hR0⟩
  · rcases hids with rfl; have hQin :=
    hQok_to_Qin t ht; have hqvFit := valFitsW_slotQenc hWin hℓ hWRAM t hQin.1 hQin.2
    let RT := slotWire_atomic_runtime (n_red := n_red) (qep := qep) (q := q) hWin hLaw hPtFixed C idA idB encT hℓ hq32 hWRAM hm_le
    rw [hPh.2.1] at hv
    obtain ⟨v0, hv0, rfl⟩ := mem_gsupp_dynHandleWrap A _ st ((slotOtccaCodec ℓ Pt).qenc t) idA idB hv
    have hv0' := mem_gsupp_slotDynLift_fsCov (n_red := n_red) hw0 C encT idA idB R_ext.handle (hInstHdl idA idB) (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) v0 hv0
    have hv0_adv := mem_gsupp_slotDynLift_at (n_red := n_red) hw0 C encT idA idB R_ext.handle (hInstHdl idA idB) (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) v0 hv0
    obtain ⟨hResp, htime, hRT'⟩ := RT.choose_spec.2.2 k t st hk hQin hRTst v0 hv0'
    have hv0Fit := compFitsW_val w (aEnc ℓ Pt) A _ (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ⟨hstFit, hqvFit, trivial⟩ (RT.choose_spec.2.1 k t st hQin hRTst) v0 hv0'
    exact ⟨htime, postStep_of_slotRespOK_shared hLaw t v0.1 hResp,
      ⟨rfl, Nat.le_of_lt hk, hv0Fit.2, hWR_step idA idB k t st v0 hk ht.1 ⟨hstFit, hqvFit, trivial⟩ hWR hv0_adv hResp, hRT'⟩⟩
  · rcases hids with rfl; have hQin :=
    hQok_to_Qin t ht; have hqvFit := valFitsW_slotQenc hWin hℓ hWRAM t hQin.1 hQin.2
    let RT := slotWire_atomic_runtime (n_red := n_red) (qep := qep) (q := q) hWin hLaw hPtFixed C idA idB encT hℓ hq32 hWRAM hm_le
    rw [hPh.2.1]
    exact compFitsW_dynHandleWrap hWin.1 A _ st ((slotOtccaCodec ℓ Pt).qenc t) idA idB hstFit hqvFit
      (compFitsW_slotDynLift_fsCov hWin hw0 C encT idA idB R_ext.handle (hInstHdl idA idB) (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) (RT.choose_spec.2.1 k t st hQin hRTst))

attribute [local semireducible] compFitsW compQFit

end WireActiveBundle

end RuntimeBundles

/-! ## §4. Unified `SlotG → SlotG` Closer & Exported `SessAdv1Spec` Theorems -/

section MainSpecs

private theorem slot_genCanonC_of {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hℓ : ℓ < 10 ^ 6) (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) :
    let hw0 := pos_of_ramWordWindow hWin; let hI := slotOtccaWireSurjR ℓ Pt w hw0
    let I_R := slotOtccaTargetIfaceR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) I_R hI
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) I_R hI
    let I_pad := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) I_R
    let e := WireSurjIso.WireIso.ofSurj (fsPadSurj ℓ Pt C encT (SlotG Pt ℓ) I_R hI)
    let A := fsSlotPadA ℓ Pt C encT w hw0 n_red; let E := slotE ℓ Pt C encT w
    let EC := asmExtCodeC (O := atomicFsOps ℓ Pt C encT) (fsAdvSampCode (J := I_R) ℓ Pt C encT (SlotG Pt ℓ) w hw0)
      (slotOtccaQC ℓ Pt C encT w hw0 n_red) concreteCompMapCfmCode
    let P_short := ShortAnsAt (wireSpec I_pad) (ansBudgetSum bPrim (sessSlotAnsCap ℓ) ∘ e.toQ)
    let qBuf := stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red)
    ∀ {Q_tgt : ∀ g : I_pad.Tag, (I_pad.dom g).denote → Prop}
      (_hQTgt : ∀ g₀ x₀, Q_tgt (.inl (.inr (.inr g₀))) x₀ → SWQOk ℓ n_red Pt (hI.toQ g₀ x₀))
      {Γ' t'} {cm : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ' t'} {X' : Env Γ' → ℕ},
      CompXBSum A E EC cm X' → CompOps fsOpB cm → QueriesIn (fun g : I_pad.Tag => Sum.isLeft g = true) cm →
      GenCanonC P_short Q_tgt qBuf w (aEnc ℓ Pt) A 35 (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) X' cm := by
  intro hw0 hI I_R _ _ I_pad e A E EC P_short qBuf Q_tgt hQTgt Γ' t' cm X' hXSum hOps hQL
  let _ := EC
  exact asmCompileComp_canonSum_on E (fsAdvSampCode (J := I_R) ℓ Pt C encT (SlotG Pt ℓ) w hw0)
    (slotOtccaQC ℓ Pt C encT w hw0 n_red)
    (fun ex hex => (compileExpr_fsEMF97_okT (B := 35) hWin.1 (by decide : 28 ≤ 35) (by have := hWin.2; omega) ex hex).toGenOK)
    (by rw [← sEnc_eq_aEnc]; exact fsAdvSampCode_ok35 ℓ Pt C encT (SlotG Pt ℓ) hWin.1 A rfl)
    (slotOtccaQC_canonOn (n := n_red) C encT hw0 hWin.1 hWin.2 hLaw hPtEq
      (fits_fsPrimAnsCap hWin hℓ hWRAM) (fits_fsSlotAnsCap hWin hℓ hWRAM) P_short Q_tgt qBuf
      (fun g x hL hQ => stageQBufOKWhere_of_fsPad (C := C) (encT := encT) (n_out := sessQueryMaxSlot ℓ n_red)
        (SlotG Pt ℓ) hI (sessSlotQPred ℓ n_red) g x hL
        (by rcases g with ((_ | ⟨_, hs⟩ | g₀) | _); exact trivial; exact nomatch hs; exact hQTgt g₀ x hQ; exact trivial)))
    le_rfl hXSum hOps hQL

private theorem slot_qOk_props {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (t : (SlotG Pt ℓ).Domain) (ht : SWQOk ℓ n_red Pt t) :
    InOK w (fsHB ℓ n_red) (BitCodec.encode t) ∧
      ValFitsW w (aEnc ℓ Pt) (SWQ ℓ Pt) ((slotOtccaCodec ℓ Pt).qenc t) ∧
    66 * (BitCodec.encode t).length + w + 4120 ≤ fsOtherTD ℓ n_red :=
  ⟨inOK_of_len_le_slot hWin hℓ hWRAM (BitCodec.encode t) ht.2,
   valFitsW_slotQenc hWin hℓ hWRAM t ht.1.1 (natFieldsFit_slot_of_natFit60 hWin.1 t ht.1.2.1),
   by have := ht.2; have := hWin.2; dsimp only [fsOtherTD, sessQueryMaxSlot,
     LinkSlices.sessQueryMaxSlot] at *; omega⟩

private abbrev Slot2SlotPhasesOK {ℓ w n_red q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) (T_orig : OracleRAMTransducer)
    (tI tS tF : ℕ) (Inv : ((IdentityKey × IdentityKey) × Unit) → ℕ → RAMSnapshot T_orig.r → Prop) : Prop :=
  let Q_init : PhaseQSpec := { qPrim := 0, qGame := 0, bPrimWords := 512, wPrimExtra := fsSlotActualXI q / 1536 }
  let Q_step : PhaseQSpec := { qPrim := 32, qGame := 1, bPrimWords := 512, wPrimExtra := fsSlotActualXS ℓ n_red q / 1536 }
  let Q_fin : PhaseQSpec := { qPrim := 0, qGame := 0, bPrimWords := 512, wPrimExtra := fsSlotActualXF / 1536 }
  let qBuf := stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red)
  let ans := ansBudgetSum bPrim (sessSlotAnsCap ℓ)
  ∀ xIn : (IdentityKey × IdentityKey) × Unit,
    (MainSecurity.RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w T_orig.initP tI Q_init.qTotal (bankSz w) ans (fun s => ∀ a ∈ s, a < bankSz w) (fun _ snap₀ => Inv xIn (fsQ q) snap₀) (RAMSnapshot.empty T_orig.r) (BitCodec.encode xIn) ∧
     MainSecurity.RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w qBuf T_orig.initP tI ans (RAMSnapshot.empty T_orig.r) (BitCodec.encode xIn) ∧
     StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w bPrim (sessSlotAnsCap ℓ) T_orig.initP tI Q_init (RAMSnapshot.empty T_orig.r) (BitCodec.encode xIn)) ∧
    (∀ k snap, Inv xIn (k + 1) snap → ∀ t : (SlotG Pt ℓ).Domain, SWQOk ℓ n_red Pt t →
      MainSecurity.RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w T_orig.handleP tS Q_step.qTotal (bankSz w) ans (fun s => ∀ a ∈ s, a < bankSz w) (fun outBits snap' => SWPostStep ℓ Pt t outBits ∧ Inv xIn k snap') snap (BitCodec.encode t) ∧
      MainSecurity.RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w qBuf T_orig.handleP tS ans snap (BitCodec.encode t) ∧
      StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w bPrim (sessSlotAnsCap ℓ) T_orig.handleP tS Q_step snap (BitCodec.encode t)) ∧
    (∀ k snap, Inv xIn k snap → ∀ b : Bool,
      MainSecurity.RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w T_orig.finishP tF Q_fin.qTotal (bankSz w) ans (fun s => ∀ a ∈ s, a < bankSz w) (fun _ _ => True) snap (BitCodec.encode b) ∧
      MainSecurity.RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w qBuf T_orig.finishP tF ans snap (BitCodec.encode b) ∧
      StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w bPrim (sessSlotAnsCap ℓ) T_orig.finishP tF Q_fin snap (BitCodec.encode b))

private theorem sessAdv1Spec_of_slot2slot_phases_closed {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] (hℓ : ℓ < 10 ^ 6)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp) {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (T_orig : OracleRAMTransducer) (hStat : SessStaticOK T_orig) (tI tS tF : ℕ)
    (hr : T_orig.r = numRegs) (htStepK : T_orig.tStepK = [])
    (htI : tI ≤ T_orig.tInit) (htS0 : tS ≤ T_orig.tStep) (htF : tF ≤ T_orig.tFin)
    (hTimeSum : tI + fsQ q * tS + tF ≤ sessPhaseTimeSlot ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red)
    (Inv : ((IdentityKey × IdentityKey) × Unit) → ℕ → RAMSnapshot T_orig.r → Prop)
    (hPhAll : Slot2SlotPhasesOK (ℓ := ℓ) (w := w) (n_red := n_red) (q := q) bPrim T_orig tI tS tF Inv) :
    SessAdv1Spec ℓ Pt (SlotG Pt ℓ) (SlotG Pt ℓ) (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
      (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red) ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimeSlot ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red)
      primImpl T_orig (sessSlotQPred ℓ n_red) (sessSlotQPred ℓ n_red) (fun _ _ => True) bPrim :=
  Computational.Proofs.WordRAM.Session.AutoSessBankedS2TwoStage.sessAdv1Spec_of_phases_closed
    (SlotG Pt ℓ) (SlotG Pt ℓ) primImpl T_orig (sessSlotQPred ℓ n_red) (sessSlotQPred ℓ n_red) bPrim
    tI tS tF
    { qPrim := 0, qGame := 0, bPrimWords := 512, wPrimExtra := fsSlotActualXI q / 1536 }
    { qPrim := 32, qGame := 1, bPrimWords := 512, wPrimExtra := fsSlotActualXS ℓ n_red q / 1536 }
    { qPrim := 0, qGame := 0, bPrimWords := 512, wPrimExtra := fsSlotActualXF / 1536 } Inv
    (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red))
    (by funext _ bs; rcases bs with _ | ⟨b, _⟩ <;> [rfl; cases b <;> rfl])
    (hr ▸ show 6 ≤ numRegs by decide) (hr ▸ show numRegs ≤ 256 by decide)
    hStat.1 hStat.2 htStepK htI htS0 htF hTimeSum
    (by change 0 + fsQ q * 1 + 0 ≤ fsQ q; omega)
    (by change 0 + fsQ q * 32 + 0 ≤ ratchetFsAdapterBudgetN (fsQ q) (qep + 1); unfold ratchetFsAdapterBudgetN; omega)
    (by change 0 ≤ 4; decide) (by change 1 ≤ 2; decide) (by change 0 ≤ 4; decide) le_rfl le_rfl le_rfl
    (fsSlot_wPrimExtra_sum_le (n_red := n_red) (qep := qep) (q := q) hℓ)
    (fun x => let ⟨hPI, hPS, hPF⟩ := hPhAll x; ⟨hPI, fun f s h g hp hl => hPS f s h g ⟨hp, hl⟩, hPF⟩)

private theorem dynFsSlotToSlot_sessAdv1Spec_of_bundle {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} (hbPrim : ∀ pq, bPrim pq ≤ sessAllPrimCap ℓ pq.1)
    (hNEPrim : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim)
    (R_dyn : SWPadRed ℓ w Pt (pos_of_ramWordWindow hWin) C encT)
    (hStat : SessStaticOK (compileRedB 35 w (slotE ℓ Pt C encT w) (slotEC ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red) R_dyn
      (nativeRC (slotE ℓ Pt C encT w) (slotEC ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red) R_dyn
        (dynFsSlotCC ℓ Pt w (pos_of_ramWordWindow hWin) n_red q) (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst
        (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q))))
    (hQSmall : QueriesIn (fun g => fsPadSmallTag g = true) R_dyn.init ∧
      QueriesIn (fun g => fsPadSmallTag g = true) R_dyn.handle ∧
        QueriesIn (fun g => fsPadSmallTag g = true) R_dyn.finish)
    (hROps : RedOps fsOpB R_dyn)
    (hGenAll :
      let hw0 := pos_of_ramWordWindow hWin
      let hI := slotOtccaWireSurjR ℓ Pt w hw0
      let I_R := slotOtccaTargetIfaceR ℓ Pt w hw0
      let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) I_R hI
      let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) I_R hI
      let I_pad := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) I_R
      let e := WireSurjIso.WireIso.ofSurj (fsPadSurj ℓ Pt C encT (SlotG Pt ℓ) I_R hI)
      RedGenOK1HTSum (ShortAnsAt (wireSpec I_pad) (ansBudgetSum bPrim (sessSlotAnsCap ℓ) ∘ e.toQ))
        35 w RAMMacros.none (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
        (slotE ℓ Pt C encT w) (slotEC ℓ Pt C encT w hw0 n_red) R_dyn)
    (hBundle : SlotRuntimeBundle ℓ w n_red q Pt (pos_of_ramWordWindow hWin) C encT R_dyn) :
    let hw0 := pos_of_ramWordWindow hWin
    SessAdv1Spec ℓ Pt (SlotG Pt ℓ) (SlotG Pt ℓ) (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
      (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red) ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimeSlot ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red) primImpl
      (compileRedB 35 w (slotE ℓ Pt C encT w) (slotEC ℓ Pt C encT w hw0 n_red) R_dyn
        (nativeRC (slotE ℓ Pt C encT w) (slotEC ℓ Pt C encT w hw0 n_red) R_dyn
          (dynFsSlotCC ℓ Pt w hw0 n_red q) (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst
          (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q)))
      (sessSlotQPred ℓ n_red) (sessSlotQPred ℓ n_red) (fun _ _ => True) bPrim := by
  intro hw0; obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtFixed
  let C_max := 2 ^ 28 + 2 ^ 20 * fsQ q
  let B := Hmax (fsHB ℓ n_red) (fsSlotTightDelta ℓ n_red q C_max) (fsQ q) + fsOtherTS ℓ q
  obtain ⟨hWH, hBank⟩ := fsSlotTight_bank_and_fits (C_max := C_max) hWin hℓ hWRAM le_rfl
  let hI := slotOtccaWireSurjR ℓ Pt w hw0; let I_R := slotOtccaTargetIfaceR ℓ Pt w hw0
  let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) I_R hI
  let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) I_R hI
  let I_pad := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) I_R
  let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
  let E := slotE ℓ Pt C encT w
  let sc := fsAdvSampCode (J := I_R) ℓ Pt C encT (SlotG Pt ℓ) w hw0
  let qc := slotOtccaQC ℓ Pt C encT w hw0 n_red
  obtain ⟨⟨hcI, hcS, hcF⟩, ⟨hLI, hLS, hLF⟩, ⟨hqPI, hqGI, hqPS, hqGS, hqPF, hqGF⟩,
    Reach, XI, XS, XF, hXISum, hXI_le, hXSSum, hXS_le, hXFSum, hXF_le,
    hInitReach, hRtime, hFitsI, hFitsS, hFitsF, hQOutI, hQOutS, hQOutF⟩ := hBundle
  have hQLeft : QueriesIn (fun g : I_pad.Tag => Sum.isLeft g = true) R_dyn.init ∧
      QueriesIn (fun g : I_pad.Tag => Sum.isLeft g = true) R_dyn.handle ∧
      QueriesIn (fun g : I_pad.Tag => Sum.isLeft g = true) R_dyn.finish :=
    ⟨queriesIn_isLeft_of_fsPadSmallTag _ hQSmall.1,
     queriesIn_isLeft_of_fsPadSmallTag _ hQSmall.2.1,
     queriesIn_isLeft_of_fsPadSmallTag _ hQSmall.2.2⟩
  have hbPrim' : ∀ pq, bPrim pq ≤
      Computational.Proofs.WordRAM.Session.SessionAllPrimCap.sessAllPrimCap ℓ pq.1 :=
    fun pq => (hbPrim pq).trans_eq (sessAllPrimCap_eq_local ℓ pq.1).symm
  have hPA_out := shortAnsAt_to_fsSlotPadA (n := n_red) C encT hw0 (ansG_out := sessSlotAnsCap ℓ)
    hbPrim' (fun g₀ _ => by cases g₀ <;> exact le_rfl)
  have hNEAll : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ)
      (ansBudgetSum bPrim (sessSlotAnsCap ℓ)) :=
    shortAnsNonemptyAt_sum_default (SlotG Pt ℓ) hNEPrim slotG_sigma_split (fun gq => by
      rcases gq with am | ac <;>
        (change (BitCodec.encode (none : Option _)).length ≤ _; rw [encode_option_none_len]
         exact sessSlotAnsCap_pos ℓ _))
  have castQ : ∀ {Γ' t'} {cm : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ' t'}
      {f₁ f₂ : I_pad.Tag → ℕ} {k : ℕ},
      cm.queries f₁ (fun _ => 0) ≤ k → (∀ g, f₁ g = f₂ g) → cm.queries f₂ (fun _ => 0) ≤ k := by
    intro _ _ _ f₁ f₂ _ h hf; rw [← funext hf]; exact h
  obtain ⟨⟨hr, htStepK, htI, htS0, htF⟩, Inv, hPhAll⟩ :=
    dynFsSlot1_phases_closed (ℓ := ℓ) (w := w) (n := n_red) (q := q) (C_max := C_max) (B := B)
      (SlotG Pt ℓ) hWin hLaw (lawful_slotG_domain Pt ℓ hLaw) hPtFixed C encT hI le_rfl hWH hBank
      A E qc R_dyn bPrim (sessSlotAnsCap ℓ) (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
      (sessSlotQPred ℓ n_red) (sessSlotQPred ℓ n_red) (SWPostStep ℓ Pt)
      hNEAll (fun _ h => h) (fun _ _ => le_rfl)
      (mul_1536_wtStageExtra_le_slotOtccaQC_XQ (n := n_red) C encT hWin.1 hw0 hbPrim')
      hQSmall hQLeft hcI hcS hcF sc hLI hLS hLF (Reach := Reach) (Q_ok := SWQOk ℓ n_red Pt)
      (slot_qOk_props hWin hℓ hWRAM)
      XI hXISum hXI_le XS hXSSum hXS_le XF hXFSum hXF_le
      (hGenAll.init hXISum) (hGenAll.handle hXSSum) (hGenAll.finish hXFSum)
      (slot_genCanonC_of hWin hLaw hPtEq hℓ hWRAM C encT bPrim (fun _ _ h => h.2) hXISum hROps.1 hQLeft.1)
      (slot_genCanonC_of hWin hLaw hPtEq hℓ hWRAM C encT bPrim (fun _ _ h => h.2) hXSSum hROps.2.1 hQLeft.2.1)
      (slot_genCanonC_of hWin hLaw hPtEq hℓ hWRAM C encT bPrim (fun _ _ h => h.2) hXFSum hROps.2.2 hQLeft.2.2)
      (fun g x y h hsa => hPA_out g x y h.1 hsa) hRtime hInitReach hFitsI hFitsS hFitsF
      (fun xIn => compQFit_mono A (by rintro ((_ | ⟨_, hs⟩ | _) | _) _ ⟨hL, hM⟩; exact ⟨hL, trivial⟩; exact nomatch hs; exact ⟨hL, hM⟩; exact ⟨hL, trivial⟩) _ _ (hQOutI xIn))
      (fun xIn k t s hk ht hR => compQFit_mono A (by rintro ((_ | ⟨_, hs⟩ | _) | _) _ ⟨hL, hM⟩; exact ⟨hL, trivial⟩; exact nomatch hs; exact ⟨hL, hM⟩; exact ⟨hL, trivial⟩) _ _ (hQOutS xIn k t s hk ht hR))
      (fun xIn k s b hk hR => compQFit_mono A (by rintro ((_ | ⟨_, hs⟩ | _) | _) _ ⟨hL, hM⟩; exact ⟨hL, trivial⟩; exact nomatch hs; exact ⟨hL, hM⟩; exact ⟨hL, trivial⟩) _ _ (hQOutF xIn k s b hk hR))
      { qPrim := 0, qGame := 0, bPrimWords := 512, wPrimExtra := fsSlotActualXI q / 1536 }
      { qPrim := 32, qGame := 1, bPrimWords := 512, wPrimExtra := fsSlotActualXS ℓ n_red q / 1536 }
      { qPrim := 0, qGame := 0, bPrimWords := 512, wPrimExtra := fsSlotActualXF / 1536 }
      ⟨rfl, Or.inl le_rfl, castQ hqPI (by rintro ((_ | _) | _) <;> rfl), castQ hqGI (by rintro ((_ | (_ | _)) | _) <;> rfl)⟩
      ⟨rfl, Or.inl le_rfl, castQ hqPS (by rintro ((_ | _) | _) <;> rfl), castQ hqGS (by rintro ((_ | (_ | _)) | _) <;> rfl)⟩
      ⟨rfl, Or.inl le_rfl, castQ hqPF (by rintro ((_ | _) | _) <;> rfl), castQ hqGF (by rintro ((_ | (_ | _)) | _) <;> rfl)⟩
  exact sessAdv1Spec_of_slot2slot_phases_closed hℓ primImpl _ hStat _ _ _
    hr htStepK htI htS0 htF (fsSlot_total_time_le_shared (Pt := Pt) hWin hℓ hcI hcS hcF) Inv hPhAll

/-- **Unconditional `SessAdv1Spec` at `bPrim := sessAllPrimCap` for `#22` Slice `s2` `D.fs.slotSaltRed`**
(matching `SessionRedsPhaseSpecs.slotSaltRed` verbatim with zero `Fits w (qep + 1)` binder). -/
theorem dynFsSlotSaltRed_sessAdv1Spec {ℓ w n_red qep q : ℕ} {Pt : Type}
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
    ∀ m < 2 * (fsQ q + maxForwardJumps + 2),
      SessAdv1Spec ℓ Pt (SlotG Pt ℓ) (SlotG Pt ℓ)
        (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
        (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
        ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
        w n_red (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1))
        (sessPhaseTimeSlot ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red)
        primImpl
        ((dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
          n_red qep q hop2PrgParams hop2PrfParams xSFig8).fs.slotSaltRed m)
        (sessSlotQPred ℓ n_red) (sessSlotQPred ℓ n_red) (fun _ _ => True)
        (fun pq => sessAllPrimCap ℓ pq.1) := by
  have _ := hnMin; intro m hm; let hw0 := pos_of_ramWordWindow hWin
  obtain ⟨k, hk, hkeq⟩ := hPtFixed; obtain ⟨hPtLe, hPtEq⟩ := ptBitsOf_spec ⟨k, hk, hkeq⟩
  obtain ⟨hQSmall, _⟩ := fsLiftRest1_reSampR_small_and_ops (fsSampFn ℓ Pt w hw0) _
    (dynFsSlotSaltRed_fsPreSmall (Pt := Pt) C encT)
  have hPA := shortAnsAt_to_fsSlotPadA (n := n_red) C encT hw0 (ansG_out := sessSlotAnsCap ℓ)
    (fun pq => (sessAllPrimCap_eq_local ℓ pq.1).symm.le) (fun g₀ _ => by cases g₀ <;> exact le_rfl)
  exact dynFsSlotToSlot_sessAdv1Spec_of_bundle hWin hLaw ⟨k, hk, hkeq⟩ hℓ hWRAM C encT primImpl
    (fun _ => le_rfl) (shortAnsNonemptyAt_sessAllPrimCap fun p => (hkeq p).le.trans hk) _
    ((dynFsCompiledReds_static C encT w hw0 n_red qep q hWin hℓ hWRAM hPtLe).2.2.2.1 m hm)
    ⟨hQSmall.init, hQSmall.handle, hQSmall.finish⟩
    (dynFsSlotSaltRedR_ops (Pt := Pt) ℓ C encT hw0 (fsQ q) m)
    (dynSlotSaltRed_genHTSum (n := n_red) (q := q) C encT hw0 hWin.1 hWin.2 hLaw hPtEq
      (fits_fsPrimAnsCap hWin hℓ hWRAM) (fits_fsSlotAnsCap hWin hℓ hWRAM) m _
      (fun o x r h => hPA (.inl (.inl o)) x r rfl h)
      (fun g₀ x r h => hPA (.inl (.inr (.inr g₀))) x r rfl h))
    (by by_cases hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)
        · exact dynFsSlotSaltRed_active_bundle hWin hLaw ⟨k, hk, hkeq⟩ hℓ hq32 hWRAM C encT hm_le
        · have hcond : ¬ (ℓ < 10 ^ 6 ∧ m ≤ 2 * (fsQ q + maxForwardJumps + 1)) := fun h => hm_le h.2
          have hEq : dynFsSlotSaltRed (Pt := Pt) ℓ C encT (fsQ q) m =
              elimDynRed (pureOpLiftFs ℓ Pt C encT) (liftStaticRed
                ⟨.unit, .ret (.pair .unit .unit), .ret (.pair (.inl .none) .unit), .ret (.bool false)⟩) := by
            dsimp only [dynFsSlotSaltRed, dynFsSlotSaltRedExt]
            simp only [hcond, ↓reduceIte]
            rfl
          rw [hEq]; exact dynFsSlotFallback_runtime_bundle hWin hLaw hℓ hWRAM C encT)

/-- **Unconditional `SessAdv1Spec` at `bPrim := sessAllPrimCap` for `#22` Slice `s2` `D.fs.slotWireRed`**
(matching `SessionRedsPhaseSpecs.slotWireRed` verbatim with zero `Fits w (qep + 1)` binder). -/
theorem dynFsSlotWireRed_sessAdv1Spec {ℓ w n_red qep q : ℕ} {Pt : Type}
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
    ∀ m < 2 * (fsQ q + maxForwardJumps + 2),
      SessAdv1Spec ℓ Pt (SlotG Pt ℓ) (SlotG Pt ℓ)
        (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
        (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
        ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
        w n_red (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1))
        (sessPhaseTimeSlot ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red)
        primImpl
        ((dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
          n_red qep q hop2PrgParams hop2PrfParams xSFig8).fs.slotWireRed m)
        (sessSlotQPred ℓ n_red) (sessSlotQPred ℓ n_red) (fun _ _ => True)
        (fun pq => sessAllPrimCap ℓ pq.1) := by
  have _ := hnMin; intro m hm; let hw0 := pos_of_ramWordWindow hWin
  obtain ⟨k, hk, hkeq⟩ := hPtFixed; obtain ⟨hPtLe, hPtEq⟩ := ptBitsOf_spec ⟨k, hk, hkeq⟩
  obtain ⟨hQSmall, _⟩ := fsLiftRest1_reSampR_small_and_ops (fsSampFn ℓ Pt w hw0) _
    (dynFsSlotWireRed_fsPreSmall (Pt := Pt) C encT)
  have hPA := shortAnsAt_to_fsSlotPadA (n := n_red) C encT hw0 (ansG_out := sessSlotAnsCap ℓ)
    (fun pq => (sessAllPrimCap_eq_local ℓ pq.1).symm.le) (fun g₀ _ => by cases g₀ <;> exact le_rfl)
  exact dynFsSlotToSlot_sessAdv1Spec_of_bundle hWin hLaw ⟨k, hk, hkeq⟩ hℓ hWRAM C encT primImpl
    (fun _ => le_rfl) (shortAnsNonemptyAt_sessAllPrimCap fun p => (hkeq p).le.trans hk) _
    ((dynFsCompiledReds_static C encT w hw0 n_red qep q hWin hℓ hWRAM hPtLe).2.2.2.2.2.1 m hm)
    ⟨hQSmall.init, hQSmall.handle, hQSmall.finish⟩
    (dynFsSlotWireRedR_ops (Pt := Pt) ℓ C encT hw0 (fsQ q) m)
    (dynSlotWireRed_genHTSum (n := n_red) (q := q) C encT hw0 hWin.1 hWin.2 hLaw hPtEq
      (fits_fsPrimAnsCap hWin hℓ hWRAM) (fits_fsSlotAnsCap hWin hℓ hWRAM) m _
      (fun o x r h => hPA (.inl (.inl o)) x r rfl h)
      (fun g₀ x r h => hPA (.inl (.inr (.inr g₀))) x r rfl h))
    (by by_cases hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)
        · exact dynFsSlotWireRed_active_bundle hWin hLaw ⟨k, hk, hkeq⟩ hℓ hq32 hWRAM C encT hm_le
        · have hcond : ¬ (ℓ < 10 ^ 6 ∧ m ≤ 2 * (fsQ q + maxForwardJumps + 1)) := fun h => hm_le h.2
          have hEq : dynFsSlotWireRed (Pt := Pt) ℓ C encT (fsQ q) m =
              elimDynRed (pureOpLiftFs ℓ Pt C encT) (liftStaticRed
                ⟨.unit, .ret (.pair .unit .unit), .ret (.pair (.inl .none) .unit), .ret (.bool false)⟩) := by
            dsimp only [dynFsSlotWireRed, dynFsSlotWireRedExt]
            simp only [hcond, ↓reduceIte]
            rfl
          rw [hEq]; exact dynFsSlotFallback_runtime_bundle hWin hLaw hℓ hWRAM C encT)

end MainSpecs

end Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1SlotSW
