/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.FsCongrClose  -- proof-setup: allow-public-import FsAdv2PhaseSimRW, FsCoin2PhaseSimRW, and RedHoles2NYBT appear in public signatures
public import Computational.Proofs.WordRAM.Session.FsIterSum  -- proof-setup: allow-public-import CompXBSum, RedGenOKSum, and sampleIdealBlocksC appear in public signatures
public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import GenOKC, ExtCodeC, compLen, compReq appear in RedHoles2NYBTSum
public import Computational.Proofs.WordRAM.Compile.CompileRed2  -- proof-setup: allow-public-import RedCode2 and PreRel appear in RedHoles2NYBTSum
public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import DesSerOKG, AllGameQueries, compQFit appear in RedHoles2NYBTSum and Fs*PhaseSimRW
public import Computational.Proofs.WordRAM.Compile.ExprCompileOn  -- proof-setup: allow-public-import ExtOKOn appears in RedHoles2NYBTSum
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.CostAlg.IoWork
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.FsAtomicBounds
import Computational.Proofs.ReductionDsl.FsAtomicBoundsStage
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQueryRest
import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompFoldM
import Computational.Proofs.WordRAM.Compile.CompGen
import Computational.Proofs.WordRAM.Compile.CompIter
import Computational.Proofs.WordRAM.Compile.CompLoop
import Computational.Proofs.WordRAM.Compile.CompLoops
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.CompileSim2On
import Computational.Proofs.WordRAM.Compile.Compose
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineBlobEq
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.SpecG
import Computational.Proofs.WordRAM.Compile.Templates.Comp
import Computational.Proofs.WordRAM.Compile.Templates.Scalar
import Computational.Proofs.WordRAM.Compile.TwoStage
import Computational.Proofs.WordRAM.Compile.UnifSampRand
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Native.Bits
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.RamLib.Instr
import Computational.Proofs.WordRAM.RamLib.Spec
import Computational.Proofs.WordRAM.Session.ElimDynTransferBase
import Computational.Proofs.WordRAM.Session.FsLiftCost
import Computational.Proofs.WordRAM.Session.FsPhaseCodec
import Computational.Proofs.WordRAM.Session.FsWireSurj
import Computational.Proofs.WordRAM.Session.NatFieldsFit
import Computational.Proofs.WordRAM.Session.SpkExtCode

/-!
# Phase-Granular 2-Stage FS Simulation & Concrete `HybridCosted` Instantiation (`FsSim2Inst`, SC2)

**Not trusted.** Discharges all four 2-stage simulation obligations of `FsSimW.FsInstSimRW` at
`FsCodeDefs.fsCompileCodeInst` (`prgRedZero`, `prgRedAuth`, `multiRed`, `multiRedAuth`) and exports
phase-granular 2-stage simulation bundles (`FsAdv2PhaseSimRW`, `FsCoin2PhaseSimRW`) shared with
`FsCongrInst` (`RamAdv2CongrAt` / `RamCoin2CongrAt`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain nBlocks)
open CryptoGames.FSAEAD.Thm5 (isLookaheadHop slotToHybridHopIndex)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (lAeadR lChainPRG lIdeal lPubOf)
open CryptoVerification.E2E (Bytes idsOf)
open CryptoVerification.E2E.RAM (FsPubG SessPrimArgs SlotG advDflt advWire2 coinDflt coinWire2
  fsQ gameOf sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (fsSlotCount)
open MainSecurity (BitCodec Fits GameWireCodec LawfulBitCodec OracleRangeCodec RAMCfg RAMMacros
  RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow TwoStageWireSpec)
open ReductionDsl (AtomicBaseUnif AtomicPureOp AtomicSymOp B BV256 Comp Env Expr GameCodec Iface
  OTCCATag Ops PK PlainT PtT Sig TwoStageCostedReduction Ty U32 U64 UniformSamplerTag anyML
  atomicFsOps atomicPureOps atomicSig coinOnlyBaseIface consumeFirstML fig8PubAdOfV fig8PubAdT
  findML foldML fsaeadRatchetCodec iterM lctT lpubOfV mapML slotAdOfV slotAdT slotOtccaTargetIface
  toLEBytes wireSaltCtOfV wireSaltCtT wireSignalHdrT)
open SessionPrim (SessOp SessPrimQuery instBitCodecSessCod instInhabitedSessCod sessPrimImpl
  sessPrimSpec symEval)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_bitVec lawfulBitCodec_bool
  lawfulBitCodec_list lawfulBitCodec_nat lawfulBitCodec_option lawfulBitCodec_prod
  lawfulBitCodec_unit lawfulBitCodec_vector)
open Computational.Proofs.ReductionDsl.FsAtomicBounds (chainGenExpr_size compCostBoundUB
  compCostBound_le_UB exprCostBoundUB exprWkTop1_size hybHandlePreC_cost_le hybOpCU
  hybOpMacro_cost_le hybOpMacro_size_le hybResumeC_cost_le lHeaderExpr_size multiQC
  multiQueryMacro_cost_le multiSC multiSampMacro_cost_le prgSC prgSampMacro_cost_le
  saltOfSlotAdExpr_size signalEncodeSerOnlyExpr_size)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst fsMultiRedAtomic
  fsMultiRedAuthAtomic fsPrgRedAuthAtomic fsPrgRedZeroAtomic hybBaseTy hybOpMacro
  multiMacroBundle prgZeroMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle castHandle castHandlePre
  castResume compCostBound compWkTop1 compilePureComp compilePureExpr compilePureTwoStageRed
  exprCostBound)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKDecExpr aeadKEncExpr aeadRDecExpr
  aeadREncExpr chainGenExpr clampedProtoSignalCodec eqFig8PubAdExpr eqLpubExpr eqPlainExpr
  eqWireSaltCtExpr eqWireSignalHdrExpr exprWkTop1 idKeyLitExpr lHeaderExpr opPtEncPk opPure opSym
  optBytesEqExpr optPtEqExpr pkLitExpr saltOfSlotAdExpr sampleIdealComp sampleU64Comp
  signalEncodeSerOnlyExpr)
open Computational.Proofs.ReductionDsl.MacroLift (dummyTwoStageRed guardTwoStageRed
  guardTwoStageRed_pos mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQ OpQTbl RestQ SampQTbl TEmbed
  guardQ inlRed2 inlRed2_eval1 inlRed2_eval2 inlRed2_totalCost liftC liftC_cost_le_add liftE
  liftE_cost_le_add liftRed2 ovC ovE ovG postC qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (SessCover coinEmb fsCov padRest padRestC
  padRestL primEmbR sessCodIn sessCodOut sessCodOut_in sessCodTy sessDomIn)
open Computational.Proofs.ReductionDsl.OpQuerySess (fsTbl noStbl symIn symOut symOutInv_symOut)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls foldrAll)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (mkExtCodeC_extRC)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR ExtRC compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC GenOKC compLen compReq
  compileComp genC_bind)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn genC_queryAt)
open Computational.Proofs.WordRAM.Compile.CompFoldM (genC_foldM)
open Computational.Proofs.WordRAM.Compile.CompGen (genC_caseOpt genC_caseSum genC_ite genC_sample)
open Computational.Proofs.WordRAM.Compile.CompIter (JSpec_loopN JSpec_ofPointwise codeIter
  finPost_mid_in fits_iter guard_loopN gsupp_iterM_succ iterDec iterDec_facts iterDec_length
  iterDec_safe iterInit iterInit_facts iterInit_length iterInit_safe iterM_succ' iterModel
  iterRound mid_upd wireEval_iter)
open Computational.Proofs.WordRAM.Compile.CompLoop (LoopExit loopT)
open Computational.Proofs.WordRAM.Compile.CompLoops (genC_anyM genC_findM)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFOpB compMFOpB_covers compMFTbl compSz)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK compilePhase phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries DesSerOKG WireQueriesWithin
  compQFit run_simulateQ_ansGuard_inl run_simulateQ_ansGuard_inr)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.Compose (FinPost FramePre.mono_head Mid disc_repr
  pre_of_mid seq_det straight_det)
open Computational.Proofs.WordRAM.Compile.DynSites (OpTableOKSize SiteD dynX exactX_le_dynX_size)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen GenOK blockAt_cast exprExtra
  exprReq loopX)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (CompMapCfmCode CompMapCfmOK QueryCode
  QueryR SampCode SampCodeOK asmExtCodeC asmExtRC concreteCompMapCfmCode concreteCompMapCfmCode_R
  concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll gsupp_finite_of_ansFinite)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_coins_subset gsupp_query_inr_subset
  mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW FrameDiscipline Repr Slots
  ValFitsW ansGuard exprFitsW gsupp numRegs regFp regHp wireBridge wireCoins wireEval wireEvalA
  wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono navCode)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK Hmax InOK InvN LayoutOK regX stStoreCode)
open Computational.Proofs.WordRAM.Compile.Prims (Repr_transfer SafeAll execs execs_append
  safeAll_append)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query regQ)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC reSampC reSampI reSampR2)
open Computational.Proofs.WordRAM.Compile.Spec (ExprOK FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (CompOKG CompOKGAt CompOKG_ret JSpec guardRun_obind
  guardRun_pure obind_pure_comp)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (JSpec_pre)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin copyFin_length copyFin_spec
  pre_fits r2 r3)
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel simulateQ_wireEval1
  simulateQ_wireEval2 wireChDone wireEval1 wireEval2 wireRun1 wireRunFuel)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampCodeR_XS)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampR_deq)
open Computational.Proofs.WordRAM.DslBitCodecProofs (atomicSig_lawful encode_nat_length_le
  encode_vector_const_length lawfulBitCodec_bytes lawfulBitCodec_publicKey lawfulBitCodec_via)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl slotOtccaCod_adm)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec sLayPt
  sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (bitCodec_slotAd flatSer flatSer_bits
  flatSer_time_le flatTimeConst otccaChalPrefix prefixedFlatSer prefixedFlatSer_bits
  prefixedFlatSer_time_le regQ_ge13 sEnc_eq_aEnc sessDomSer sessDomSer_bits sessDomTy sessOpTagBits
  slotOtccaChalSer tyFlat tyFlat_noTbl)
open Computational.Proofs.WordRAM.RamLib.Instr (condHolds goto_data)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockAt.singleton)
open Computational.Proofs.WordRAM.Session.FsAssembly (FsAdv2Code fsCovAdv fsCovCoin fsLiftRest2
  fsPadIface fsPadSurj fsTblAdv fsTblCoin)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (cdPCN fin2PCN fsCoinQC fsCompileCodeInst
  fsCovPrimCode fsDst fsFB fsHB fsOtherTD fsOtherTS fsOtherXMax fsPrimAnsCap fsRatchet2StageRC
  fsRatchetPreBitTSer fsRatchetPreBitTSer_bits_inl fsRatchetPreBitTSer_bits_inr fsSlotAnsCap
  fsWF_slot nativeRC2 prePCN resPCN serNatOKP_of_nwTSerCode slotOtccaQC)
open Computational.Proofs.WordRAM.Session.FsExtCode (ExtCode.sumInl compileExpr_sumInl_okOn
  fsAdvSampCode fsAdvSampCode_R fsAdvSampCode_ok35 fsCoinSampCode fsCoinSampCode_R
  fsCoinSampCode_ok35 fsEMF fsEMF0 fsEMF0_extR fsEMF0_opTableOKSize fsOpB multiRedAuthR_ops
  multiRedR_ops prgRedAuthR_ops prgRedZeroR_ops)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (assoc6Val assoc6Val_fsRatchetQLOfQ
  flatNSer flatNSer_bits fsCrOptTSer fsRatchetQL fsRatchetQLOfQ fsRatchetQL_adm fsRatchetQL_layEnc
  fsRatchetRTSer fsRatchetRTSer_bits_arm0 fsRatchetRTSer_bits_arm1 fsRatchetRTSer_bits_arm2
  fsRatchetRTSer_bits_arm3 fsRatchetRTSer_bits_inl_none fsRecvStTSer listTimeSum nwTSerCode
  nwTSerCode_length ofNSerI phaseDesAssoc6Code phaseDesAssoc6Code_length phaseDesAssoc6Len
  phaseDesCode phaseDesCode_length phaseDesLen singlePhaseCodecCode sumL6 tserList tserOpt
  tserPrefixed tserProd tserUntaggedSum)
open Computational.Proofs.WordRAM.Session.FsWireSurj (slotOtccaWireBij)
open Computational.Proofs.WordRAM.Session.FsReSamp (FsCoin2CodeR coinOnlyBaseIfaceR fsCoinBijR
  fsCoinPadIfaceR fsLiftCoin2R fsSampFn liftC_reSampC_cost liftRed2_reSampR2_totalCost
  slotOtccaTargetIfaceR slotOtccaWireSurjR)
open Computational.Proofs.WordRAM.Session.FsSimBase (blockAt_rc2_cd_des blockAt_rc2_cd_ser
  blockAt_rc2_fin_des blockAt_rc2_fin_ser blockAt_rc2_init_des blockAt_rc2_init_ser
  blockAt_rc2_post_des blockAt_rc2_post_ser blockAt_rc2_pre_des blockAt_rc2_pre_ser
  blockAt_rc2_res_des blockAt_rc2_res_ser coinDomCodecR coinPairCodecR desSerOKG_cdN
  desSerOKG_fin2N desSerOKG_preN desSerOKG_resN flatDesConst fsCoinPadA fsCoinQC_ok fsCovPrimAns
  fsEMF_extOKOn_false fsPure_extOK35 fsSlotPadA padDomCodec padPairCodec
  phaseDesAssoc6Code_desOK_flat phaseDesCode_desOK_flat redQueriesIn2_liftRestRed2_isLeft
  slotOtccaQC_ok slotOtcca_ans_layEnc valFitsW_of_fsCoinPadA valFitsW_of_fsSlotPadA)
open Computational.Proofs.WordRAM.Session.FsSimW (AllTargetQueries ReachOK2QYT RedHoles2NYBT)
open Computational.Proofs.WordRAM.Session.FsSliceInst (fits_fsPrimAnsCap fits_fsSlotAnsCap)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (pubQueryFit sessQueryMaxPub sessQueryMaxSlot
  sessQueryMaxSlot_fits_headroom sessSendMaxPub sessionClassesAbs)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (Ty.NatLeavesFit natFieldsFit)
open Computational.Proofs.WordRAM.Session.FsLiftCost (cleanC liftC_compilePureComp_cost_le5
  loopFreeE noOpE ovE_le_nine_mul_size postC_fsTbl qFree_renameM)
open Computational.Proofs.WordRAM.Session.SpkExtCode (SerNatOKP desSerOKG_handleN desSerOK_initN
  handlePCN initPCN sessionRAMTimeMax_fits_headroom)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireSurj)

open Computational.Proofs.WordRAM.Session.FsCongrClose (FsAdv2PhaseSimRW FsCoin2PhaseSimRW)
open Computational.Proofs.WordRAM.Session.FsIterSum (CompXBSum NatCodecHoles2RBTSum RedGenOKSum
  compXBSum_sampleIdealBlocksC envRen iterSum multiRedAuth_gen_sum_session multiRed_gen_sum_session
  prgRedAuth_gen_sum_session prgRedZero_gen_sum_session sampleIdealBlocksC sampleIdealBlocksC_gsupp_len
  sampleIdealBlocksC_iterM_len)

namespace Computational.Proofs.WordRAM.Session.FsSim2Base

/-! ## 2. Shared infrastructure: `fsEMF0` identity, `compQFit` / `AllTargetQueries`, answer fits -/

/-- `compMFTbl` already covers `.signalMsgParse`, so `orElse atomicSignalMsgParseTbl` is idempotent. -/
theorem compMFTbl_orElse_sigParse (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) :
    (compMFTbl ℓ Pt w).orElse (atomicSignalMsgParseTbl ℓ Pt w) = compMFTbl ℓ Pt w := by
  funext o
  cases o with
  | signalMsgParse | isValidSignalWire => rfl
  | _ =>
    dsimp only [InlineTbl.orElse, atomicSignalMsgParseTbl]
    cases compMFTbl ℓ Pt w _ <;> rfl

/-- `fsEMF` at `atomicSignalMsgParseTbl` coincides definitionally on all entries with `fsEMF0`. -/
theorem fsEMF_sigParse_eq_fsEMF0 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) :
    fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w) = fsEMF0 ℓ Pt C encT w := by
  dsimp only [fsEMF, fsEMF0]
  rw [compMFTbl_orElse_sigParse]
  rfl

/-- Any `Comp` whose static query tags all satisfy `U₀` satisfies `compQFit A Q` unconditionally
whenever `U₀ g → Q g x`. -/
theorem compQFit_of_queriesIn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {U₀ : I.Tag → Prop} (hUQ : ∀ g x, U₀ g → Q g x)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (hc : QueriesIn U₀ c) :
    ∀ ρ : Env Γ, compQFit A Q c ρ := by
  induction c with
  | ret _ | sample _ _ => intro _; trivial
  | query g a => intro ρ; exact hUQ g (a.eval ρ) hc
  | bind _ _ ih₁ ih₂ => intro ρ; exact ⟨ih₁ hc.1 ρ, fun _ _ => ih₂ hc.2 _⟩
  | ite b _ _ iht ihf =>
    intro ρ
    dsimp only [compQFit]
    cases b.eval ρ <;> [exact ihf hc.2 ρ; exact iht hc.1 ρ]
  | caseOpt e _ _ ihn ihs =>
    intro ρ
    dsimp only [compQFit]
    cases e.eval ρ <;> [exact ihn hc.1 ρ; exact ihs hc.2 _]
  | caseSum e _ _ ihl ihr =>
    intro ρ
    dsimp only [compQFit]
    cases e.eval ρ <;> [exact ihl hc.1 _; exact ihr hc.2 _]
  | iter _ _ _ ih => intro _ _ _ _ _; exact ih hc _
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
    intro _ _ _; exact ih hc _
  | foldM _ _ _ _ ih => intro _ _ _ _ _ _ _; exact ih hc _

theorem queriesIn_inlR_isLeft {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (L : RestQ S T) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    QueriesIn (fun (g : (Iface.addRest I L).Tag) => g.isLeft = true) (Comp.inlR I L c) := by
  induction c with
  | ret _ | sample _ _ | query _ _ => trivial
  | bind _ _ ih₁ ih₂ | ite _ _ _ ih₁ ih₂ | caseOpt _ _ _ ih₁ ih₂ | caseSum _ _ _ ih₁ ih₂ =>
    exact ⟨ih₁, ih₂⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih
  | foldM _ _ _ _ ih =>
    exact ih

theorem compQFit_inlR_isLeft {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (L : RestQ S T) (A : AnsPred (Iface.addRest I L))
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ) :
    compQFit A (fun g' _ => g'.isLeft = true) (Comp.inlR I L c) ρ :=
  compQFit_of_queriesIn A (fun g' _ => g'.isLeft = true) (fun _ _ h => h)
    (Comp.inlR I L c) (queriesIn_inlR_isLeft L c) ρ

private theorem allTargetQueries_pure {ι : Type} {T : OracleSpec ι} {QT : ι → Prop}
    {α : Type} (a : α) : AllTargetQueries (T := T) QT (pure a) := by
  simp [AllTargetQueries, construct_pure]

private theorem allTargetQueries_bind {ι : Type} {T : OracleSpec ι} {QT : ι → Prop}
    {α β : Type} {oa : OracleComp T α} {k : α → OracleComp T β}
    (h₁ : AllTargetQueries QT oa) (h₂ : ∀ a, AllTargetQueries QT (k a)) :
    AllTargetQueries QT (oa >>= k) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa using h₂ a
  | query_bind i mx ih =>
    simp only [AllTargetQueries, construct_query_bind] at h₁
    rw [bind_assoc]; simp only [AllTargetQueries, construct_query_bind]
    exact ⟨h₁.1, fun u => ih u (h₁.2 u)⟩

private theorem allTargetQueries_query {ι : Type} {T : OracleSpec ι} {QT : ι → Prop}
    (i : ι) (hi : QT i) : AllTargetQueries QT (liftM (T.query i) : OracleComp T (T i)) := by
  simp [AllTargetQueries, hi]

private theorem wqw_pure {S : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {α : Type} (a : α) :
    WireQueriesWithin I Q (fun _ => 0) (pure a) 0 := by
  simp [WireQueriesWithin]

private theorem wqw_bind {S : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {α β : Type}
    {oa : OracleComp (unifSpec + wireSpec I) α}
    {k : α → OracleComp (unifSpec + wireSpec I) β}
    (h₁ : WireQueriesWithin I Q (fun _ => 0) oa 0)
    (h₂ : ∀ a, WireQueriesWithin I Q (fun _ => 0) (k a) 0) :
    WireQueriesWithin I Q (fun _ => 0) (oa >>= k) 0 :=
  WireQueriesWithin.bind h₁ fun a _ => h₂ a

private theorem wqw_inl {S : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} (u : ℕ) :
    WireQueriesWithin I Q (fun _ => 0)
      (liftM ((unifSpec + wireSpec I).query (.inl u)) :
        OracleComp (unifSpec + wireSpec I) (unifSpec.Range u)) 0 := by
  unfold WireQueriesWithin
  rw [← bind_pure (liftM ((unifSpec + wireSpec I).query (.inl u))), construct_query_bind]
  intro v; simp [construct_pure]

private theorem wqw_wireEval_of_queriesIn {S : Sig} {O : Ops S} {ι : Type}
    {T : OracleSpec ι} {I : Iface S T} {U₀ : I.Tag → Prop}
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (hc : QueriesIn U₀ c) :
    ∀ ρ : Env Γ, WireQueriesWithin I (fun g _ => U₀ g) (fun _ => 0) (wireEval c ρ) 0 := by
  induction c with
  | ret _ => intro _; exact wqw_pure _
  | bind _ _ ih₁ ih₂ => intro ρ; exact wqw_bind (ih₁ hc.1 ρ) fun x => ih₂ hc.2 (.cons x ρ)
  | ite b _ _ iht ihf =>
    intro ρ; dsimp only [wireEval]; cases b.eval ρ <;> [exact ihf hc.2 ρ; exact iht hc.1 ρ]
  | caseOpt e _ _ ihn ihs =>
    intro ρ; dsimp only [wireEval]; cases e.eval ρ <;> [exact ihn hc.1 ρ; exact ihs hc.2 _]
  | caseSum e _ _ ihl ihr =>
    intro ρ; dsimp only [wireEval]; cases e.eval ρ <;> [exact ihl hc.1 _; exact ihr hc.2 _]
  | sample s a =>
    intro ρ; dsimp only [wireEval]
    generalize I.smp.samp s (a.eval ρ) = p
    induction p using OracleComp.inductionOn with
    | pure x => simpa using wqw_pure x
    | query_bind u _ ih =>
      rw [simulateQ_bind, simulateQ_spec_query]; exact wqw_bind (wqw_inl u) ih
  | query g a =>
    intro ρ
    change WireQueriesWithin I (fun g' _ => U₀ g') (fun _ => 0)
      (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, a.eval ρ⟩))) 0
    unfold WireQueriesWithin
    rw [← bind_pure (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, a.eval ρ⟩))),
      construct_query_bind]
    exact ⟨le_rfl, hc, fun _ => by simp [construct_pure]⟩
  | iter n init body ih =>
    intro ρ; dsimp only [wireEval]
    have hloop : ∀ k, WireQueriesWithin I (fun g _ => U₀ g) (fun _ => 0)
        (iterM (fun a => wireEval body (.cons a ρ)) k (init.eval ρ)) 0 := by
      intro k; induction k with
      | zero => exact wqw_pure _
      | succ k' ihk =>
        rw [Computational.Proofs.WordRAM.Compile.CompIter.iterM_succ']
        exact wqw_bind ihk fun a => ih hc (.cons a ρ)
    exact hloop n
  | findM K l _ ih | anyM K l _ ih =>
    intro ρ; dsimp only [wireEval]
    induction (l.eval ρ).take K with
    | nil => exact wqw_pure _
    | cons x _ ihxs =>
      refine wqw_bind (ih hc (.cons x ρ)) fun b => ?_
      cases b <;> [exact ihxs; exact wqw_pure _]
  | mapM K l _ ih =>
    intro ρ; dsimp only [wireEval]
    induction (l.eval ρ).take K with
    | nil => exact wqw_pure _
    | cons x _ ihxs =>
      exact wqw_bind (ih hc (.cons x ρ)) fun y => wqw_bind ihxs fun ys => wqw_pure (y :: ys)
  | consumeFirstM K l _ _ ih =>
    intro ρ; dsimp only [wireEval]
    induction (l.eval ρ).take K with
    | nil => exact wqw_pure _
    | cons x _ ihxs =>
      refine wqw_bind (ih hc (.cons x ρ)) fun b => ?_
      cases b <;> [exact wqw_bind ihxs fun _ => wqw_pure _; exact wqw_pure _]
  | foldM K l z _ ih =>
    intro ρ; dsimp only [wireEval]
    generalize (l.eval ρ).take K = xs; generalize z.eval ρ = acc
    induction xs generalizing acc with
    | nil => exact wqw_pure _
    | cons x _ ihxs => exact wqw_bind (ih hc (.cons x (.cons acc ρ))) ihxs

private theorem allTargetQueries_map {ι : Type} {T : OracleSpec ι} {QT : ι → Prop}
    {α β : Type} (f : α → β) {oa : OracleComp T α} (h : AllTargetQueries QT oa) :
    AllTargetQueries QT (f <$> oa) := by
  rw [map_eq_bind_pure_comp]
  exact allTargetQueries_bind h fun a => allTargetQueries_pure (f a)

private theorem allTargetQueries_simulateQ_wireBridge {S : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {QT : ι → Prop} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (hU : ∀ u, AllTargetQueries QT (I.fwdU u))
    (hQ : ∀ g x, Q g x → QT (I.enc g x))
    {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α)
    (hw : WireQueriesWithin I Q (fun _ => 0) oa 0) :
    AllTargetQueries QT (simulateQ (wireBridge I) oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa using allTargetQueries_pure a
  | query_bind qy _ ih =>
    simp only [WireQueriesWithin, construct_query_bind] at hw
    rw [simulateQ_bind, simulateQ_spec_query]
    rcases qy with u | ⟨g, x⟩
    · exact allTargetQueries_bind (hU u) fun v => ih v (hw v)
    · refine allTargetQueries_bind
        (allTargetQueries_map _ (allTargetQueries_query (I.enc g x) (hQ g x hw.2.1)))
        fun y => ih y (hw.2.2 y)

private theorem allTargetQueries_twoStage {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι}
    {J : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O J G Cd rIn aIn aOut ch rIn2 out)
    {QT : ι → Prop} {U₀ : J.Tag → Prop}
    (hU : ∀ u, AllTargetQueries QT (J.fwdU u))
    (hQ : ∀ g x, U₀ g → QT (J.enc g x))
    (hInit : QueriesIn U₀ R.init) (hPre : QueriesIn U₀ R.handlePre)
    (hCD : QueriesIn U₀ R.chDone) (hRes : QueriesIn U₀ R.resume)
    (hPost : QueriesIn U₀ R.handlePost) (hFin : QueriesIn U₀ R.finish)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (x : rIn.denote) (y : rIn2.denote) (q₁ q₂ : ℕ) (d : aOut.denote) :
    AllTargetQueries QT (R.eval1 A x q₁ d >>= fun o => R.eval2 o.2 y q₂ d) := by
  rw [← simulateQ_wireEval1]
  conv => enter [2, 2, o]; rw [← simulateQ_wireEval2]
  rw [← simulateQ_bind]
  refine allTargetQueries_simulateQ_wireBridge hU hQ _ ?_
  have hS2 : ∀ (oa : OracleComp (unifSpec + G) aOut.denote) (fuel : ℕ) (s : R.σ.denote),
      WireQueriesWithin J (fun g _ => U₀ g) (fun _ => 0)
        (wireRunFuel R.handlePost d oa fuel s) 0 := by
    intro oa; induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _; exact wqw_pure _
    | query_bind qy _ ih =>
      intro fuel s; rcases qy with u | t
      · rw [Computational.Proofs.WordRAM.Compile.TwoStage.wireRunFuel_inl]
        exact wqw_bind (wqw_inl u) fun v => ih v fuel s
      · cases fuel with
        | zero =>
          rw [Computational.Proofs.WordRAM.Compile.TwoStage.wireRunFuel_inr_zero]
          exact wqw_pure _
        | succ fuel' =>
          rw [Computational.Proofs.WordRAM.Compile.TwoStage.wireRunFuel_inr_succ,
            map_eq_bind_pure_comp, bind_assoc]
          exact wqw_bind (wqw_wireEval_of_queriesIn R.handlePost hPost _)
            fun p => by simpa using ih (Cd.rdec t p.1) fuel' p.2
  have hS1 : ∀ (oa : OracleComp (unifSpec + G) aOut.denote) (fuel : ℕ) (s : R.σ.denote),
      WireQueriesWithin J (fun g _ => U₀ g) (fun _ => 0) (wireRun1 R d oa fuel s) 0 := by
    intro oa; induction oa using OracleComp.inductionOn with
    | pure _ =>
      intro _ _; rw [Computational.Proofs.WordRAM.Compile.TwoStage.wireRun1_pure]; exact wqw_pure _
    | query_bind qy _ ih =>
      intro fuel s; rcases qy with u | t
      · rw [Computational.Proofs.WordRAM.Compile.TwoStage.wireRun1_inl]
        exact wqw_bind (wqw_inl u) fun v => ih v fuel s
      · cases fuel with
        | zero =>
          rw [Computational.Proofs.WordRAM.Compile.TwoStage.wireRun1_inr_zero]; exact wqw_pure _
        | succ fuel' =>
          rw [Computational.Proofs.WordRAM.Compile.TwoStage.wireRun1_inr_succ]
          refine wqw_bind (wqw_wireEval_of_queriesIn R.handlePre hPre _) fun r => ?_
          rcases r with ⟨ans, s'⟩ | ⟨_, _, _⟩
          · exact ih (Cd.rdec t ans) fuel' s'
          · exact wqw_pure _
  refine wqw_bind ?_ fun o => ?_
  · refine wqw_bind (wqw_wireEval_of_queriesIn R.init hInit _) fun p =>
      wqw_bind (hS1 (A p.1) q₁ p.2) fun m => ?_
    rcases m with ⟨_, _⟩ | ⟨_, _, _, _, _⟩
    · exact wqw_bind (wqw_wireEval_of_queriesIn R.chDone hCD _) fun _ => wqw_pure _
    · exact wqw_pure _
  · rcases o.2 with ⟨_, _⟩ | ⟨t, _, _, _, k⟩
    · dsimp only [wireEval2]; rw [pure_bind]; exact wqw_wireEval_of_queriesIn R.finish hFin _
    · dsimp only [wireEval2]; rw [map_eq_bind_pure_comp, bind_assoc]
      refine wqw_bind (wqw_wireEval_of_queriesIn R.resume hRes _) fun p => ?_
      dsimp only [Function.comp_apply]; rw [pure_bind]
      exact wqw_bind (hS2 (k (Cd.rdec t p.1)) q₂ p.2) fun _ =>
        wqw_wireEval_of_queriesIn R.finish hFin _

private theorem fsCov_sigma_ne {ℓ : ℕ} {Pt : Type} {op₁ op₂ : SessOp}
    {x₁ : SessionPrim.SessOp.Dom ℓ Pt op₁} {x₂ : SessionPrim.SessOp.Dom ℓ Pt op₂}
    (h1 : fsCov op₁ = true) (h2 : fsCov op₂ = false)
    (he : (⟨op₁, x₁⟩ : (sessPrimSpec ℓ Pt).Domain) = ⟨op₂, x₂⟩) : False := by
  have hop : op₁ = op₂ := congrArg Sigma.fst he
  rw [hop, h2] at h1; cases h1

theorem allTargetQueries_fsLiftRest2_isLeft {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ιW κ : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I G Cd .unit .unit .bool .unit .unit
      .bool)
    (X : OracleComp (unifSpec + G) Bool) (qF : ℕ) :
    let J := fsPadIface ℓ Pt C encT W I
    let R_lift := fsLiftRest2 ℓ Pt C encT W I R
    AllTargetQueries (fun i => ∀ g' x', J.enc g' x' = i → g'.isLeft = true)
      (R_lift.eval1 (fun _ => X) () qF false >>= fun o => R_lift.eval2 o.2 () qF false) := by
  intro J R_lift
  let L := padRestL ℓ Pt W fsCov
  have hU : ∀ u, AllTargetQueries (fun i => ∀ g' x', J.enc g' x' = i → g'.isLeft = true)
      (J.fwdU u) := fun u => by
    have hfwd : J.fwdU u =
        (liftM ((unifSpec + (sessPrimSpec ℓ Pt + W)).query (.inl u)) :
          OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) (unifSpec.Range u)) := by
      change simulateQ (TEmbed.mid (sessPrimSpec ℓ Pt) W).impl (I.fwdU u) = _
      rw [hIU u]; simp [TEmbed.impl, TEmbed.mid]
    rw [hfwd]; refine allTargetQueries_query (Sum.inl u) fun g' _ he => ?_
    rcases g' with _ | _ <;> [rfl; cases he]
  have hTagQ : ∀ g' x', g'.isLeft = true →
      ∀ g'' x'', J.enc g'' x'' = J.enc g' x' → g''.isLeft = true := by
    rintro ((o | ⟨_, hs⟩ | g₀) | _) x' hg (_ | r) x'' he
    · rfl
    · have ho := (fsCovAdv ℓ Pt C encT W).q_eq o.1 o.2 x'
      change J.enc (.inl (.inl o)) x' = _ at ho
      have hr : J.enc (.inr r) x'' = .inr (.inl ⟨r.1, sessDomIn ℓ Pt r.1 x''⟩) := rfl
      rw [ho, hr] at he; injection he with h1; injection h1 with h2
      exact (fsCov_sigma_ne ((fsCovAdv ℓ Pt C encT W).cov_toP o.1 o.2 x') r.2 h2.symm).elim
    · exact nomatch hs
    · exact nomatch hs
    · rfl
    · have hr : J.enc (.inr r) x'' = .inr (.inl ⟨r.1, sessDomIn ℓ Pt r.1 x''⟩) := rfl
      have hne : (TEmbed.mid (sessPrimSpec ℓ Pt) W).emb (I.enc g₀ x') ≠
          .inr (.inl ⟨r.1, sessDomIn ℓ Pt r.1 x''⟩) := by
        rcases I.enc g₀ x' with _ | _ <;> simp [TEmbed.mid]
      exact (hne (he.symm.trans hr)).elim
    · cases hg
    · cases hg
  exact allTargetQueries_twoStage R_lift hU hTagQ
    (queriesIn_inlR_isLeft L _) (queriesIn_inlR_isLeft L _)
    (queriesIn_inlR_isLeft L _) (queriesIn_inlR_isLeft L _)
    (queriesIn_inlR_isLeft L _) (queriesIn_inlR_isLeft L _)
    (fun _ => X) () () qF qF false

theorem allTargetQueries_fsLiftCoin2R_isLeft {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {κ : Type} {w : ℕ} {hw : 0 < w}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIfaceR ℓ Pt w hw) G Cd
      (.prod BV256 BV256) .unit .bool .unit .unit .bool)
    (rc : BitVec 256 × BitVec 256) (X : OracleComp (unifSpec + G) Bool) (qF : ℕ) :
    let J := fsCoinPadIfaceR ℓ Pt C encT w hw
    let R_lift := fsLiftCoin2R ℓ Pt C encT w hw R
    AllTargetQueries (fun i => ∀ g' x', J.enc g' x' = i → g'.isLeft = true)
      (R_lift.eval1 (fun _ => X) rc qF false >>= fun o => R_lift.eval2 o.2 () qF false) := by
  intro J R_lift
  let L := padRestC ℓ Pt fsCov
  have hU : ∀ u, AllTargetQueries (fun i => ∀ g' x', J.enc g' x' = i → g'.isLeft = true)
      (J.fwdU u) := fun u => by
    have hfwd : J.fwdU u =
        (liftM ((unifSpec + sessPrimSpec ℓ Pt).query (.inl u)) :
          OracleComp (unifSpec + sessPrimSpec ℓ Pt) (unifSpec.Range u)) := by
      change simulateQ (coinEmb (sessPrimSpec ℓ Pt)).impl
        (liftM (unifSpec.query u) : OracleComp unifSpec (unifSpec.Range u)) = _
      simp [TEmbed.impl, coinEmb]
    rw [hfwd]; refine allTargetQueries_query (Sum.inl u) fun g' _ he => ?_
    rcases g' with _ | _ <;> [rfl; cases he]
  have hTagQ : ∀ g' x', g'.isLeft = true →
      ∀ g'' x'', J.enc g'' x'' = J.enc g' x' → g''.isLeft = true := by
    rintro ((o | ⟨_, hs⟩ | g₀) | _) x' hg (_ | r) x'' he
    · rfl
    · have ho := (fsCovCoin ℓ Pt C encT).q_eq o.1 o.2 x'
      change J.enc (.inl (.inl o)) x' = _ at ho
      have hr : J.enc (.inr r) x'' = .inr ⟨r.1, sessDomIn ℓ Pt r.1 x''⟩ := rfl
      rw [ho, hr] at he; injection he with h1
      exact (fsCov_sigma_ne ((fsCovCoin ℓ Pt C encT).cov_toP o.1 o.2 x') r.2 h1.symm).elim
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch g₀
    · exact nomatch g₀
    · cases hg
    · cases hg
  exact allTargetQueries_twoStage R_lift hU hTagQ
    (queriesIn_inlR_isLeft L _) (queriesIn_inlR_isLeft L _)
    (queriesIn_inlR_isLeft L _) (queriesIn_inlR_isLeft L _)
    (queriesIn_inlR_isLeft L _) (queriesIn_inlR_isLeft L _)
    (fun _ => X) rc () qF qF false

/-! ### Unconditional primitive/challenger answer-fit & `GsuppFiniteAll` lemmas -/

private theorem bitvec_encode_length {k : ℕ} (v : BitVec k) :
    (BitCodec.encode v).length = k :=
  List.length_ofFn

private theorem bytes_bv8_encode_length : ∀ bs : Bytes,
    (BitCodec.encode bs).length = 9 * bs.length + 1
  | [] => rfl
  | b :: bs => by
    change (true :: (BitCodec.encode b ++ BitCodec.encode bs)).length = 9 * (b :: bs).length + 1
    simp only [List.length_cons, List.length_append, bitvec_encode_length b,
      bytes_bv8_encode_length bs]
    omega

private theorem plain_encode_length (ℓ : ℕ) (m : CryptoGames.CBC.Plain ℓ) :
    (BitCodec.encode m).length = 8 * ℓ :=
  (encode_vector_const_length 8 bitvec_encode_length ℓ m).trans (Nat.mul_comm ℓ 8)

private theorem sessCod_ptEnc_fit (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (n : ℕ) (pk : PublicKey) :
    ((instBitCodecSessCod ℓ Pt .ptEnc).encode pk).length ≤ fsPrimAnsCap ℓ n .ptEnc := by
  have h := plain_encode_length 32 pk.bytes
  change (BitCodec.encode pk.bytes).length ≤ 2 ^ 12
  omega

private theorem sessCod_sym_dflt_fit (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt] (n : ℕ)
    (symOp : AtomicSymOp) :
    letI : Inhabited (SessionPrim.SessOp.Cod ℓ Pt (.sym symOp)) :=
      instInhabitedSessCod ℓ Pt (.sym symOp)
    ((instBitCodecSessCod ℓ Pt (.sym symOp)).encode
      (default : SessionPrim.SessOp.Cod ℓ Pt (.sym symOp))).length ≤
      fsPrimAnsCap ℓ n (.sym symOp) := by
  cases symOp with
  | sessionKeyPairGen =>
    rcases (default : PublicKey × BitVec 256) with ⟨pk, sk⟩
    change (BitCodec.encode pk.bytes ++ BitCodec.encode sk).length ≤ 2 ^ 12
    rw [List.length_append, plain_encode_length 32 pk.bytes, bitvec_encode_length]; decide
  | deriveMsgKeys =>
    rcases (default : BitVec 256 × BitVec 256 × BitVec 128 × BitVec 32) with ⟨k1, k2, iv, ctr⟩
    change (BitCodec.encode k1 ++ (BitCodec.encode k2 ++
      (BitCodec.encode iv ++ BitCodec.encode ctr))).length ≤ 2 ^ 12
    simp only [List.length_append, bitvec_encode_length]; decide
  | aes256CbcEnc | signalMsgEncode =>
    change (BitCodec.encode ([] : Bytes)).length ≤ 24 * ℓ + 2 ^ 16
    have : (BitCodec.encode ([] : Bytes)).length = 1 := rfl; omega
  | aes256CbcDec =>
    change (BitCodec.encode (none : Option (CryptoGames.CBC.Plain ℓ))).length ≤ 9 * ℓ + 2 ^ 12
    have : (BitCodec.encode (none : Option (CryptoGames.CBC.Plain ℓ))).length = 1 := rfl; omega
  | sessionRootCreateChain | chainStep | signalMsgVerifyMac => change 1 ≤ 2 ^ 12; decide
  | hmacSha256Op _ | aes256EncBlock | aes256DecBlock =>
    change (BitCodec.encode _).length ≤ 2 ^ 12; rw [bitvec_encode_length]; decide

private theorem sessCod_symEval_fit (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (n : ℕ) (C : Crypto)
    (symOp : AtomicSymOp) (x : SessionPrim.symDom ℓ symOp) :
    ((instBitCodecSessCod ℓ Pt (.sym symOp)).encode (symEval ℓ C symOp x)).length ≤
      fsPrimAnsCap ℓ n (.sym symOp) := by
  cases symOp with
  | sessionKeyPairGen =>
    rcases symEval ℓ C .sessionKeyPairGen x with ⟨pk, sk⟩
    change (BitCodec.encode pk.bytes ++ BitCodec.encode sk).length ≤ 2 ^ 12
    rw [List.length_append, plain_encode_length 32 pk.bytes, bitvec_encode_length]; decide
  | sessionRootCreateChain =>
    rcases symEval ℓ C .sessionRootCreateChain x with _ | ⟨rk, ck⟩
    · change 1 ≤ 2 ^ 12; decide
    · change (true :: (BitCodec.encode rk ++ BitCodec.encode ck)).length ≤ 2 ^ 12
      simp only [List.length_cons, List.length_append, bitvec_encode_length]; decide
  | chainStep =>
    rcases symEval ℓ C .chainStep x with _ | ⟨⟨ck, idx⟩, sd⟩
    · change 1 ≤ 2 ^ 12; decide
    · change (true :: ((BitCodec.encode ck ++ BitCodec.encode idx) ++
        BitCodec.encode sd)).length ≤ 2 ^ 12
      simp only [List.length_cons, List.length_append, bitvec_encode_length]; decide
  | deriveMsgKeys =>
    rcases symEval ℓ C .deriveMsgKeys x with ⟨k1, k2, iv, ctr⟩
    change (BitCodec.encode k1 ++ (BitCodec.encode k2 ++
      (BitCodec.encode iv ++ BitCodec.encode ctr))).length ≤ 2 ^ 12
    simp only [List.length_append, bitvec_encode_length]; decide
  | aes256CbcEnc =>
    rcases x with ⟨k, iv, pt⟩
    have htake : (symEval ℓ C .aes256CbcEnc (k, (iv, pt))).length ≤ 32 * (ℓ / 32 + 2) :=
      List.length_take_le _ _
    have hlen := bytes_bv8_encode_length (symEval ℓ C .aes256CbcEnc (k, (iv, pt)))
    change (BitCodec.encode _).length ≤ 24 * ℓ + 2 ^ 16; omega
  | aes256CbcDec =>
    rcases symEval ℓ C .aes256CbcDec x with _ | m
    · change 1 ≤ 9 * ℓ + 2 ^ 12; omega
    · change (true :: BitCodec.encode m).length ≤ 9 * ℓ + 2 ^ 12
      rw [List.length_cons, plain_encode_length ℓ m]; omega
  | signalMsgEncode =>
    rcases x with ⟨⟨msgVer, senderRk, ctr, prevCtr⟩, ct, pqMsg, addr?, idS, idR, macKey⟩
    dsimp only [symEval, fsPrimAnsCap]
    set bs := (CryptoGames.LibsignalSession.SignalMessage.new C.F protoSignalCodec msgVer macKey
      addr? senderRk ctr prevCtr ct idS idR pqMsg).serialized.take (32 * (2 * (ℓ / 32) + 24))
    have htake : bs.length ≤ 32 * (2 * (ℓ / 32) + 24) := List.length_take_le _ _
    have hlen := bytes_bv8_encode_length bs
    change (BitCodec.encode bs).length ≤ 24 * ℓ + 2 ^ 16; omega
  | signalMsgVerifyMac =>
    rcases symEval ℓ C .signalMsgVerifyMac x with _ | _ <;> (change 1 ≤ 2 ^ 12; decide)
  | hmacSha256Op _ | aes256EncBlock | aes256DecBlock =>
    change (BitCodec.encode _).length ≤ 2 ^ 12; rw [bitvec_encode_length]; decide

private theorem sessCod_sym_dflt_out_fit (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (n : ℕ) (symOp : AtomicSymOp) :
    let d₀ : SessionPrim.SessOp.Cod ℓ Pt (.sym symOp) :=
      @default _ (instInhabitedSessCod ℓ Pt (.sym symOp))
    ((instBitCodecSessCod ℓ Pt (.sym symOp)).encode
        (sessCodIn ℓ Pt (.sym symOp) (symOut ℓ Pt symOp d₀))).length ≤
      fsPrimAnsCap ℓ n (.sym symOp) := by
  intro d₀
  have hinv : sessCodIn ℓ Pt (.sym symOp) (symOut ℓ Pt symOp d₀) = d₀ :=
    symOutInv_symOut ℓ Pt symOp d₀
  rw [hinv]; exact sessCod_sym_dflt_fit ℓ Pt n symOp

private theorem sessCod_sym_sim_fit {ℓ n : ℕ} {Pt : Type} [BitCodec Pt]
    {ι : Type} {T : OracleSpec ι} (C : Crypto) (symOp : AtomicSymOp)
    (x₀ : (AtomicSymOp.dom ℓ Pt symOp).denote) (u₀ : SessionPrim.symCod ℓ symOp)
    (hu : u₀ ∈ support (liftM (pure (symEval ℓ C symOp (symIn ℓ Pt symOp x₀)) : ProbComp _) :
      OracleComp (unifSpec + T) (SessionPrim.symCod ℓ symOp))) :
    ((instBitCodecSessCod ℓ Pt (.sym symOp)).encode
        (sessCodIn ℓ Pt (.sym symOp) (symOut ℓ Pt symOp u₀))).length ≤
      fsPrimAnsCap ℓ n (.sym symOp) := by
  have hu' : u₀ = symEval ℓ C symOp (symIn ℓ Pt symOp x₀) :=
    Set.mem_singleton_iff.mp (by simpa [liftM, monadLift_pure, support_pure] using hu)
  have hinv : sessCodIn ℓ Pt (.sym symOp) (symOut ℓ Pt symOp u₀) = u₀ :=
    symOutInv_symOut ℓ Pt symOp u₀
  rw [hinv, hu']
  exact sessCod_symEval_fit ℓ Pt n C symOp (symIn ℓ Pt symOp x₀)

theorem fsSlotPadA_advDflt {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw : 0 < w)
    (g' : (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)).Tag)
    (x' : ((fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)).dom g').denote)
    (hq : g'.isLeft = true) :
    let J := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
    fsSlotPadA ℓ Pt C encT w hw n g' x' (J.dec g' x' (advDflt ℓ Pt (SlotG Pt ℓ) (J.enc g' x'))) := by
  intro J
  rcases g' with (⟨_ | ptOp | symOp, ho⟩ | ⟨_, hs⟩ | g₀) | _
  · exact nomatch ho
  · cases ptOp; exact sessCod_ptEnc_fit ℓ Pt n default
  · exact sessCod_sym_dflt_out_fit ℓ Pt n symOp
  · exact nomatch hs
  · rcases g₀ with _ | _ <;> rcases x' with ⟨a, m⟩
    · change (layEnc (aEnc ℓ Pt)
          (sLayPt ℓ Pt ((slotOtccaTargetIface ℓ Pt).cod .enc) _) none).length ≤ fsSlotAnsCap ℓ .enc
      rw [slotOtcca_ans_layEnc .enc (a, m) none]; change 1 ≤ fsSlotAnsCap ℓ .enc
      dsimp only [fsSlotAnsCap]; omega
    · change (layEnc (aEnc ℓ Pt)
          (sLayPt ℓ Pt ((slotOtccaTargetIface ℓ Pt).cod .dec) _) none).length ≤ fsSlotAnsCap ℓ .dec
      rw [slotOtcca_ans_layEnc .dec (a, m) none]; change 1 ≤ fsSlotAnsCap ℓ .dec
      dsimp only [fsSlotAnsCap]; omega
  · cases hq

theorem fsSlotPadA_simAdv {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (P : SessPrimArgs ℓ Pt) (hw : 0 < w)
    (o : { o : (atomicFsOps ℓ Pt P.C P.encT).Op //
      (fsTblAdv ℓ Pt P.C P.encT (SlotG Pt ℓ) o).isSome = true })
    (x' : ((fsPadIface ℓ Pt P.C P.encT (SlotG Pt ℓ)
      (slotOtccaTargetIfaceR ℓ Pt w hw)).dom (.inl (.inl o))).denote)
    (u : (unifSpec + (sessPrimSpec ℓ Pt + SlotG Pt ℓ))
      ((fsPadIface ℓ Pt P.C P.encT (SlotG Pt ℓ)
        (slotOtccaTargetIfaceR ℓ Pt w hw)).enc (.inl (.inl o)) x'))
    (hu : u ∈ support (P.simAdv (SlotG Pt ℓ)
      ((fsPadIface ℓ Pt P.C P.encT (SlotG Pt ℓ)
        (slotOtccaTargetIfaceR ℓ Pt w hw)).enc (.inl (.inl o)) x'))) :
    fsSlotPadA ℓ Pt P.C P.encT w hw n (.inl (.inl o)) x'
      ((fsPadIface ℓ Pt P.C P.encT (SlotG Pt ℓ)
        (slotOtccaTargetIfaceR ℓ Pt w hw)).dec (.inl (.inl o)) x' u) := by
  rcases o with ⟨_ | ptOp | symOp, ho⟩
  · exact nomatch ho
  · cases ptOp; exact sessCod_ptEnc_fit ℓ Pt n _
  · exact sessCod_sym_sim_fit (T := sessPrimSpec ℓ Pt + SlotG Pt ℓ) P.C symOp x' u hu

theorem fsSlotPadA_chal {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw : 0 < w)
    (g₀ : OTCCATag)
    (x' : ((slotOtccaTargetIfaceR ℓ Pt w hw).dom g₀).denote)
    (y : (SlotG Pt ℓ).Range ((slotOtccaWireSurjR ℓ Pt w hw).toQ g₀ x'))
    (hwf : fsWF_slot Pt ℓ w ((slotOtccaWireSurjR ℓ Pt w hw).toQ g₀ x') y) :
    fsSlotPadA ℓ Pt C encT w hw n (.inl (.inr (.inr g₀))) x'
      ((slotOtccaWireSurjR ℓ Pt w hw).ansBack g₀ x' y) := by
  change (layEnc (aEnc ℓ Pt)
      (sLayPt ℓ Pt ((slotOtccaTargetIface ℓ Pt).cod g₀)
        (adm_noTbl _ (slotOtccaCod_adm (ℓ := ℓ) (Pt := Pt) g₀)))
      ((slotOtccaWireBij ℓ Pt).ansBack g₀ x' y)).length ≤
    fsSlotAnsCap ℓ g₀
  rw [slotOtcca_ans_layEnc g₀ x', (slotOtccaWireBij ℓ Pt).fwd_back g₀ x' y]
  have h2 := hwf.2
  change ((OracleRangeCodec.codec (G := SlotG Pt ℓ) ((slotOtccaWireBij ℓ Pt).toQ g₀ x')).encode
      y).length ≤
    fsSlotAnsCap ℓ ((slotOtccaWireBij ℓ Pt).ofQ ((slotOtccaWireBij ℓ Pt).toQ g₀ x')).1 at h2
  rwa [(slotOtccaWireBij ℓ Pt).ofQ_toQ g₀ x'] at h2

theorem fsCoinPadA_coinDflt {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw : 0 < w)
    (g' : (fsCoinPadIfaceR ℓ Pt C encT w hw).Tag)
    (x' : ((fsCoinPadIfaceR ℓ Pt C encT w hw).dom g').denote)
    (hq : g'.isLeft = true) :
    let J := fsCoinPadIfaceR ℓ Pt C encT w hw
    fsCoinPadA ℓ Pt C encT w hw n g' x' (J.dec g' x' (coinDflt ℓ Pt (J.enc g' x'))) := by
  intro J
  rcases g' with (⟨_ | ptOp | symOp, ho⟩ | ⟨_, hs⟩ | g₀) | _
  · exact nomatch ho
  · cases ptOp; exact sessCod_ptEnc_fit ℓ Pt n default
  · exact sessCod_sym_dflt_out_fit ℓ Pt n symOp
  · exact nomatch hs
  · exact nomatch g₀
  · cases hq

theorem fsCoinPadA_simCoin {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (P : SessPrimArgs ℓ Pt) (hw : 0 < w)
    (g' : (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).Tag)
    (x' : ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).dom g').denote)
    (hq : g'.isLeft = true)
    (u : (unifSpec + sessPrimSpec ℓ Pt) ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).enc g' x'))
    (hu : u ∈ support (P.simCoin ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).enc g' x'))) :
    fsCoinPadA ℓ Pt P.C P.encT w hw n g' x'
      ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).dec g' x' u) := by
  rcases g' with (⟨_ | ptOp | symOp, ho⟩ | ⟨_, hs⟩ | g₀) | _
  · exact nomatch ho
  · cases ptOp; exact sessCod_ptEnc_fit ℓ Pt n _
  · exact sessCod_sym_sim_fit (T := sessPrimSpec ℓ Pt) P.C symOp x' u hu
  · exact nomatch hs
  · exact nomatch g₀
  · cases hq

private theorem finite_bool_lists_le : ∀ k : ℕ, {bs : List Bool | bs.length ≤ k}.Finite
  | 0 => (Set.finite_singleton []).subset fun _ h =>
      List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)
  | k + 1 =>
    have ih := finite_bool_lists_le k
    ((Set.finite_singleton []).union ((ih.image (false :: ·)).union (ih.image (true :: ·)))).subset
      fun bs hbs => by
        rcases bs with _ | ⟨b, tl⟩
        · exact Or.inl rfl
        · have htl : tl.length ≤ k := by change (b :: tl).length ≤ k + 1 at hbs; simp only [List.length_cons] at hbs; omega
          cases b <;> [exact Or.inr (Or.inl ⟨tl, htl, rfl⟩); exact Or.inr (Or.inr ⟨tl, htl, rfl⟩)]

private theorem finite_of_inj_encode {α : Type} (enc : α → List Bool)
    (hinj : Function.Injective enc) (cap : ℕ) : {y : α | (enc y).length ≤ cap}.Finite :=
  (finite_bool_lists_le cap).preimage hinj.injOn

private theorem inj_of_lawfulBitCodec {α : Type} [c : BitCodec α] (hL : @LawfulBitCodec α c) :
    Function.Injective c.encode := fun x y hxy => by
  have hx := hL x []; have hy := hL y []
  rw [List.append_nil] at hx hy; rw [hxy, hy] at hx
  exact (Prod.mk.inj (Option.some.inj hx)).1.symm

private theorem symCod_lawful (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (symOp : AtomicSymOp) :
    @LawfulBitCodec (SessionPrim.SessOp.Cod ℓ Pt (.sym symOp))
      (instBitCodecSessCod ℓ Pt (.sym symOp)) := by
  cases symOp with
  | sessionKeyPairGen => exact lawfulBitCodec_prod lawfulBitCodec_publicKey (lawfulBitCodec_bitVec 256)
  | sessionRootCreateChain =>
    exact lawfulBitCodec_option (lawfulBitCodec_prod (lawfulBitCodec_bitVec 256) (lawfulBitCodec_bitVec 256))
  | chainStep =>
    exact lawfulBitCodec_option (lawfulBitCodec_prod
      (lawfulBitCodec_prod (lawfulBitCodec_bitVec 256) (lawfulBitCodec_bitVec 32))
      (lawfulBitCodec_bitVec 256))
  | deriveMsgKeys =>
    exact lawfulBitCodec_prod (lawfulBitCodec_bitVec 256) (lawfulBitCodec_prod
      (lawfulBitCodec_bitVec 256) (lawfulBitCodec_prod (lawfulBitCodec_bitVec 128)
        (lawfulBitCodec_bitVec 32)))
  | aes256CbcEnc | signalMsgEncode => exact lawfulBitCodec_bytes
  | aes256CbcDec => exact lawfulBitCodec_option (lawfulBitCodec_vector ℓ (lawfulBitCodec_bitVec 8))
  | signalMsgVerifyMac => exact lawfulBitCodec_bool
  | hmacSha256Op _ => exact lawfulBitCodec_bitVec 256
  | aes256EncBlock | aes256DecBlock => exact lawfulBitCodec_bitVec 128

private theorem fsCovPrimAns_finite {ℓ n : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'}
    {pe : TEmbed (sessPrimSpec ℓ Pt) T'}
    (o : { o : (atomicFsOps ℓ Pt C encT).Op // (fsTbl ℓ Pt pe C encT o).isSome = true }) :
    {y | fsCovPrimAns ℓ Pt n o y}.Finite := by
  rcases o with ⟨_ | ptOp | symOp, ho⟩
  · exact nomatch ho
  · cases ptOp
    exact finite_of_inj_encode (BitCodec.encode (α := PublicKey))
      (inj_of_lawfulBitCodec lawfulBitCodec_publicKey) _
  · refine finite_of_inj_encode
      (fun y => (instBitCodecSessCod ℓ Pt (.sym symOp)).encode (sessCodIn ℓ Pt (.sym symOp) y)) ?_ _
    intro y₁ y₂ heq
    have h := congrArg (sessCodOut ℓ Pt (.sym symOp))
      (inj_of_lawfulBitCodec (symCod_lawful ℓ Pt symOp) heq)
    rwa [sessCodOut_in, sessCodOut_in] at h

theorem gsuppFiniteAll_fsSlotPadA {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw : 0 < w) :
    GsuppFiniteAll (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw))
      (fsSlotPadA ℓ Pt C encT w hw n) := by
  refine gsupp_finite_of_ansFinite _ fun g _ => ?_
  rcases g with (o | ⟨_, hs⟩ | g₀) | _
  · exact fsCovPrimAns_finite o
  · exact nomatch hs
  · refine finite_of_inj_encode
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((slotOtccaTargetIface ℓ Pt).cod g₀)
        (adm_noTbl _ (slotOtccaCod_adm (ℓ := ℓ) (Pt := Pt) g₀)))) ?_ _
    intro y₁ y₂ heq
    have hfl : tyFlat ((slotOtccaTargetIface ℓ Pt).cod g₀) = true := by cases g₀ <;> rfl
    rw [sLayPt_layEnc_eq_sLay, sLay_layEnc _ (tyFlat_noTbl _ hfl),
      sLayPt_layEnc_eq_sLay, sLay_layEnc _ (tyFlat_noTbl _ hfl)] at heq
    cases g₀ with
    | enc =>
      exact inj_of_lawfulBitCodec (lawfulBitCodec_option (lawfulBitCodec_prod
        (lawfulBitCodec_prod lawfulBitCodec_bytes (lawfulBitCodec_bitVec 64))
        (lawfulBitCodec_bitVec 256))) heq
    | dec =>
      exact inj_of_lawfulBitCodec
        (lawfulBitCodec_option (lawfulBitCodec_vector ℓ (lawfulBitCodec_bitVec 8))) heq
  · exact Set.finite_empty

theorem gsuppFiniteAll_fsCoinPadA {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw : 0 < w) :
    GsuppFiniteAll (fsCoinPadIfaceR ℓ Pt C encT w hw) (fsCoinPadA ℓ Pt C encT w hw n) := by
  refine gsupp_finite_of_ansFinite _ fun g _ => ?_
  rcases g with (o | ⟨_, hs⟩ | g₀) | _
  · exact fsCovPrimAns_finite o
  · exact nomatch hs
  · exact nomatch g₀
  · exact Set.finite_empty

/-! ## 2b. Compiler Holes Infrastructure (`eDepth`/`cDepth`, `fsEMF_eq_fsEMF0`, `inlR`/`reSampC`, Codecs) -/

section HolesInfra

theorem fsOpB_imp_covers {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto} {encT : Pt → PublicKey}
    (hw : 64 ≤ w) (o : (atomicFsOps ℓ Pt C encT).Op) (ho : fsOpB o) :
    Sum.elim (compMFTbl ℓ Pt w).Covers (fun _ => False) o := by
  rcases o with o₁ | _
  · cases o₁ <;> exact compMFOpB_covers ℓ Pt w hw _ (by first | rfl | exact ho)
  · exact ho

private theorem foldrAll_of_forall {α β : Type} (f : α → β → β) {Q : α → β → Prop}
    (hQ : ∀ x acc, Q x acc) : ∀ (xs : List α) (z : β), foldrAll f Q xs z
  | [], _ => trivial
  | x :: xs, z => ⟨hQ x (xs.foldr f z), foldrAll_of_forall f hQ xs z⟩

private theorem exprOps_imp_calls {S : Sig} {O : Ops S} {P : O.Op → Prop} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), ExprOps P e → ∀ (ρ : Env Γ),
      ExprCalls (fun o _ => P o) e ρ
  | _, _, .var _, _, _ | _, _, .unit, _, _ | _, _, .bool _, _, _ | _, _, .nat _, _, _
  | _, _, .none, _, _ | _, _, .nil, _, _ => trivial
  | _, _, .mulK _ a, h, ρ | _, _, .divK _ a, h, ρ | _, _, .modK _ a, h, ρ | _, _, .not a, h, ρ
  | _, _, .fst a, h, ρ | _, _, .snd a, h, ρ | _, _, .inl a, h, ρ | _, _, .inr a, h, ρ
  | _, _, .some a, h, ρ | _, _, .len a, h, ρ | _, _, .tconst a, h, ρ =>
    exprOps_imp_calls a h ρ
  | _, _, .op _ a, h, ρ => ⟨exprOps_imp_calls a h.2 ρ, h.1⟩
  | _, _, .add a b, h, ρ | _, _, .sub a b, h, ρ | _, _, .lt a b, h, ρ | _, _, .eqN a b, h, ρ
  | _, _, .and a b, h, ρ | _, _, .pair a b, h, ρ | _, _, .cons a b, h, ρ | _, _, .take a b, h, ρ
  | _, _, .appendL _ a b, h, ρ | _, _, .tget a b, h, ρ =>
    ⟨exprOps_imp_calls a h.1 ρ, exprOps_imp_calls b h.2 ρ⟩
  | _, _, .letE a b, h, ρ =>
    ⟨exprOps_imp_calls a h.1 ρ, exprOps_imp_calls b h.2 (.cons (a.eval ρ) ρ)⟩
  | _, _, .ite c a b, h, ρ =>
    ⟨exprOps_imp_calls c h.1 ρ, exprOps_imp_calls a h.2.1 ρ, exprOps_imp_calls b h.2.2 ρ⟩
  | _, _, .caseOpt c a b, h, ρ => by
    refine ⟨exprOps_imp_calls c h.1 ρ, ?_⟩
    cases c.eval ρ with
    | none => exact exprOps_imp_calls a h.2.1 ρ
    | some v => exact exprOps_imp_calls b h.2.2 (.cons v ρ)
  | _, _, .caseSum c a b, h, ρ => by
    refine ⟨exprOps_imp_calls c h.1 ρ, ?_⟩
    cases c.eval ρ with
    | inl v => exact exprOps_imp_calls a h.2.1 (.cons v ρ)
    | inr v => exact exprOps_imp_calls b h.2.2 (.cons v ρ)
  | _, _, .findB _ l q, h, ρ | _, _, .anyB _ l q, h, ρ | _, _, .mapB _ l q, h, ρ =>
    ⟨exprOps_imp_calls l h.1 ρ, fun x _ => exprOps_imp_calls q h.2 (.cons x ρ)⟩
  | _, _, .foldrB _ l z f, h, ρ =>
    ⟨exprOps_imp_calls l h.1 ρ, exprOps_imp_calls z h.2.1 ρ,
      foldrAll_of_forall _ (fun x acc => exprOps_imp_calls f h.2.2 (.cons x (.cons acc ρ))) _ _⟩
  | _, _, .tset m k v, h, ρ =>
    ⟨exprOps_imp_calls m h.1 ρ, exprOps_imp_calls k h.2.1 ρ, exprOps_imp_calls v h.2.2 ρ⟩

private theorem compOps_imp_sitesOK {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) {P : O.Op → Prop} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t), CompOps P cm → ∀ (ρ : Env Γ),
      SitesOK A (fun e _ => ExprOps P e) cm ρ
  | _, _, .ret _, h, _ => h
  | _, _, .bind c k, h, ρ =>
    ⟨compOps_imp_sitesOK A c h.1 ρ, fun x _ => compOps_imp_sitesOK A k h.2 (.cons x ρ)⟩
  | _, _, .ite _ c d, h, ρ =>
    ⟨h.1, fun _ => compOps_imp_sitesOK A c h.2.1 ρ, fun _ => compOps_imp_sitesOK A d h.2.2 ρ⟩
  | _, _, .caseOpt e n s, h, ρ => by
    refine ⟨h.1, ?_⟩
    cases e.eval ρ with
    | none => exact compOps_imp_sitesOK A n h.2.1 ρ
    | some v => exact compOps_imp_sitesOK A s h.2.2 (.cons v ρ)
  | _, _, .caseSum e l r, h, ρ => by
    refine ⟨h.1, ?_⟩
    cases e.eval ρ with
    | inl v => exact compOps_imp_sitesOK A l h.2.1 (.cons v ρ)
    | inr v => exact compOps_imp_sitesOK A r h.2.2 (.cons v ρ)
  | _, _, .sample _ _, h, _ | _, _, .query _ _, h, _ => h
  | _, _, .iter _ _ body, h, ρ =>
    ⟨h.1, fun _ _ a _ => compOps_imp_sitesOK A body h.2 (.cons a ρ)⟩
  | _, _, .findM _ _ p, h, ρ | _, _, .anyM _ _ p, h, ρ | _, _, .mapM _ _ p, h, ρ =>
    ⟨h.1, fun x _ => compOps_imp_sitesOK A p h.2 (.cons x ρ)⟩
  | _, _, .consumeFirstM _ _ p _, h, ρ =>
    ⟨h.1, fun x _ => ⟨compOps_imp_sitesOK A p h.2.1 (.cons x ρ), h.2.2⟩⟩
  | _, _, .foldM _ _ _ body, h, ρ =>
    ⟨h.1, h.2.1, fun _ _ x _ acc _ => compOps_imp_sitesOK A body h.2.2 (.cons x (.cons acc ρ))⟩

/-- Site-weight bundle on any FS target interface `J` using `compSz` (`κc = κw = 1377`). -/
@[expose] def fsSiteD {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) J) : SiteD (atomicFsOps ℓ Pt C encT) J :=
  SiteD.ofSize 1377 1377
    (fun o => match o with | .inl o₁ => compSz ℓ Pt w o₁ | .inr _ => fun _ => 0)
    EC.sampX EC.queryX

/-- Unconditional `CompXB` + `X ρ ≤ dynX` for any phase `cm` satisfying `CompOps fsOpB cm`. -/
theorem compXB_le_dynX_of_fsOpB {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto}
    {encT : Pt → PublicKey} (hw : 64 ≤ w) {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} (A : AnsPred J) (hfin : GsuppFiniteAll J A)
    (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) J)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicFsOps ℓ Pt C encT) J Γ t) (hOps : CompOps fsOpB cm) :
    ∃ X, CompXB A (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC cm X ∧
      ∀ ρ, X ρ ≤ dynX A (fsSiteD (w := w) EC) cm ρ := by
  rw [fsEMF_sigParse_eq_fsEMF0 ℓ Pt C encT w]
  have hCov : CompOps (Sum.elim (compMFTbl ℓ Pt w).Covers (fun _ => False)) cm :=
    CompOps.mono (fsOpB_imp_covers hw) cm hOps
  refine ⟨exactX A (fsEMF0 ℓ Pt C encT w) EC cm,
    compXB_exactX A (fsEMF0 ℓ Pt C encT w) EC hfin cm, fun ρ => ?_⟩
  exact exactX_le_dynX_size A (fsEMF0 ℓ Pt C encT w) EC hfin
    (fsEMF0_opTableOKSize ℓ Pt C encT w hw) EC.sampX EC.queryX
    (fun e _ => ExprOps (Sum.elim (compMFTbl ℓ Pt w).Covers (fun _ => False)) e)
    (fun e ρ he => exprOps_imp_calls e he ρ)
    (by intros; exact le_rfl) (by intros; exact le_rfl)
    cm ρ (compOps_imp_sitesOK A cm hCov ρ)

/-- Tree-depth measure for `exprReq` (`max` on built-ins, `+` only on `findB`/`anyB`/`mapB`/`foldrB`). -/
@[expose] def eDepth {S : Sig} {O : Ops S} : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 1
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a | _, _, .snd a
  | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a | _, _, .op _ a =>
      eDepth a + 1
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b => max (eDepth a) (eDepth b) + 1
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      max (eDepth c) (max (eDepth a) (eDepth b)) + 1
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => eDepth a + eDepth b + 1
  | _, _, .foldrB _ a b c => eDepth a + eDepth b + eDepth c + 1

/-- Tree-depth measure for `compReq` (`max` over sequential `.bind` and all `asmExtCodeC` holes!). -/
@[expose] def cDepth {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => eDepth e + 1
  | _, _, .bind c k => max (cDepth c) (cDepth k) + 1
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      max (eDepth b) (max (cDepth c) (cDepth d)) + 1
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
      max (eDepth e) (cDepth b) + 1
  | _, _, .consumeFirstM _ l p m => max (eDepth l) (max (cDepth p) (eDepth m)) + 1
  | _, _, .foldM _ l z f => max (eDepth l) (max (eDepth z) (cDepth f)) + 1

private theorem eDepth_eq_elim {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      eDepth e = ElimDynTransferBase.eDepth e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a | _, _, .snd a
  | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a | _, _, .op _ a => by
      simp only [eDepth, ElimDynTransferBase.eDepth, eDepth_eq_elim]
  | _, _, .add _ _ | _, _, .sub _ _ | _, _, .lt _ _ | _, _, .eqN _ _ | _, _, .and _ _
  | _, _, .pair _ _ | _, _, .letE _ _ | _, _, .cons _ _ | _, _, .take _ _ | _, _, .appendL _ _ _
  | _, _, .tget _ _ | _, _, .ite _ _ _ | _, _, .caseOpt _ _ _ | _, _, .caseSum _ _ _ | _, _, .tset _ _ _
  | _, _, .findB _ _ _ | _, _, .anyB _ _ _ | _, _, .mapB _ _ _ | _, _, .foldrB _ _ _ _ => by
      simp only [eDepth, ElimDynTransferBase.eDepth, eDepth_eq_elim]

private theorem cDepth_eq_elim {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      cDepth c = ElimDynTransferBase.cDepth c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ | _, _, .bind _ _
  | _, _, .ite _ _ _ | _, _, .caseOpt _ _ _ | _, _, .caseSum _ _ _
  | _, _, .iter _ _ _ | _, _, .findM _ _ _ | _, _, .anyM _ _ _ | _, _, .mapM _ _ _
  | _, _, .consumeFirstM _ _ _ _ | _, _, .foldM _ _ _ _ => by
      simp only [cDepth, ElimDynTransferBase.cDepth, eDepth_eq_elim, cDepth_eq_elim]

theorem exprReq_le_eDepth {S : Sig} {O : Ops S} (E : ExtCode O) (hR : ExtR 7 E) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), exprReq E e ≤ 7 * eDepth e := by
  intro Γ t e; rw [eDepth_eq_elim]; exact ElimDynTransferBase.exprReq_le_eDepth E hR e

theorem compReq_asm_le_cDepth {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (E : ExtCode O) (hR : ExtR 7 E) (sc : SampCode I) (qc : QueryCode I)
    (hsc : ∀ s, sc.rS s ≤ 5) (hqc : ∀ g, qc.rQ g ≤ 5) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      compReq E (asmExtCodeC sc qc concreteCompMapCfmCode) cm ≤ 7 * cDepth cm := by
  intro Γ t cm; rw [cDepth_eq_elim]
  exact ElimDynTransferBase.compReq_asm_le_cDepth E hR sc qc hsc hqc cm

theorem eDepth_renameM {S : Sig} {O : Ops S} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
      (f : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u),
      eDepth (e.renameM f) = eDepth e := by
  intro Γ Δ t e f; rw [eDepth_eq_elim, eDepth_eq_elim]; exact ElimDynTransferBase.eDepth_renameM f e

theorem cDepth_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t)
      (f : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u),
      cDepth (c.renameM f) = cDepth c := by
  intro Γ Δ t c f; rw [cDepth_eq_elim, cDepth_eq_elim]; exact ElimDynTransferBase.cDepth_renameM f c

theorem cDepth_inlR {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (r : RestQ S T) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), cDepth (Comp.inlR I r c) = cDepth c := by
  intro Γ t c; rw [cDepth_eq_elim, cDepth_eq_elim]; exact ElimDynTransferBase.cDepth_inlR I r c

theorem cDepth_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (f : SampFn I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), cDepth (reSampC f c) = cDepth c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k => by dsimp only [reSampC, cDepth]; rw [cDepth_reSampC f c, cDepth_reSampC f k]
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
      dsimp only [reSampC, cDepth]; rw [cDepth_reSampC f c, cDepth_reSampC f d]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [reSampC, cDepth]; rw [cDepth_reSampC f b]

theorem eDepth_pos {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), 1 ≤ eDepth e := by
  intro Γ t e
  cases e <;> simp only [eDepth] <;> omega

theorem cDepth_liftE_le {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (hpost : ∀ o (h : (tbl o).isSome = true) Γ, eDepth (((tbl o).get h).postE Γ) ≤ 2) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      cDepth (liftE I E tbl (noStbl I) e) ≤ 5 * eDepth e := by
  have hguard : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
      (c : Comp O (withOpQ I E tbl (noStbl I)) Γ t),
      cDepth c ≤ 5 * eDepth e → cDepth (guardQ tbl e c) ≤ 5 * eDepth e := by
    intro _ _ e _ hc; have := eDepth_pos e; unfold guardQ; split_ifs
    · simp only [cDepth]; omega
    · exact hc
  intro _ _ e
  induction e with
  | @op Γ' o a iha =>
    have := eDepth_pos a; dsimp only [liftE]
    split_ifs with h
    · have hp : eDepth (Γ := (withOpQ I E tbl (noStbl I)).cod (.inl ⟨o, h⟩) :: O.dom o :: Γ')
          (((tbl o).get h).postE Γ') ≤ 2 := hpost o h Γ'
      simp only [cDepth, eDepth, Nat.mul_add, Nat.mul_one]; omega
    · exact hguard _ _ (by simp only [cDepth, eDepth]; omega)
  | var _ | unit | bool _ | nat _ | none | nil => simp only [liftE, cDepth, eDepth]; omega
  | foldrB _ a b c _ _ _ | tset a b c _ _ _ =>
    have := eDepth_pos a; have := eDepth_pos b; have := eDepth_pos c
    exact hguard _ _ (by simp only [cDepth, eDepth, Comp.wk1, Comp.wk2, cDepth_renameM]; omega)
  | _ =>
    exact hguard _ _ (by simp only [cDepth, eDepth, Comp.wk1, cDepth_renameM]; omega)

theorem cDepth_liftC_le {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (hpost : ∀ o (h : (tbl o).isSome = true) Γ, eDepth (((tbl o).get h).postE Γ) ≤ 2) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      cDepth (liftC I E tbl (noStbl I) c) ≤ 5 * cDepth c := by
  intro _ _ c
  induction c with
  | ret e => have := cDepth_liftE_le I E tbl hpost e; simp only [liftC, cDepth]; omega
  | bind _ _ _ _ => simp only [liftC, cDepth]; omega
  | sample _ e =>
    have := cDepth_liftE_le I E tbl hpost e; have := eDepth_pos e
    simp only [liftC, noStbl, Option.isSome_none, Bool.false_eq_true, ↓reduceDIte]
    by_cases hq : qFree tbl e = true
    · simp only [hq, ↓reduceIte]; change eDepth e + 1 ≤ 5 * (eDepth e + 1); omega
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, cDepth, eDepth, Nat.mul_add, Nat.mul_one]; omega
  | query _ e =>
    have := cDepth_liftE_le I E tbl hpost e; have := eDepth_pos e; dsimp only [liftC]
    by_cases hq : qFree tbl e = true
    · simp only [hq, ↓reduceIte]; change eDepth e + 1 ≤ 5 * (eDepth e + 1); omega
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, cDepth, eDepth, Nat.mul_add, Nat.mul_one]; omega
  | ite b _ _ _ _ | caseOpt b _ _ _ _ | caseSum b _ _ _ _
  | iter _ b _ _ | findM _ b _ _ | anyM _ b _ _ | mapM _ b _ _ =>
    have := cDepth_liftE_le I E tbl hpost b; dsimp only [liftC]
    split_ifs <;> simp only [cDepth, eDepth, Comp.wk1, cDepth_renameM] <;> omega
  | consumeFirstM _ l _ m _ | foldM _ l m _ _ =>
    have := cDepth_liftE_le I E tbl hpost l; have := cDepth_liftE_le I E tbl hpost m
    have := eDepth_pos l; have := eDepth_pos m; dsimp only [liftC]
    split_ifs <;> simp only [cDepth, eDepth, Comp.wk1, cDepth_renameM] <;> omega

/-- Per-phase heap step `Δ` for all 4 two-stage ratchet reductions. -/
@[expose] def fsRatchetDelta (ℓ n q : ℕ) : ℕ :=
  fsOtherTD ℓ n + 35 * (2 ^ 29 * (fsQ q + 1)) + fsOtherXMax ℓ n q + 16

theorem fits_hmax_fsRatchetDelta {ℓ w n qep q tS : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (htS : tS ≤ fsOtherTS ℓ q) :
    Fits w (Hmax (fsHB ℓ n) (fsRatchetDelta ℓ n q) (fsQ q + fsQ q + 2) + tS) := by
  have hhead : Fits w (2 ^ 43 * (q + 3) ^ 2 + 2048 * (w + 1) * (q + 3) * (n + 1)) :=
    sessionRAMTimeMax_fits_headroom hW
  have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have hw64 : 64 ≤ w := hWin.1
  have hwn : 65 * ((q + 3) * (n + 1)) ≤ (w + 1) * ((q + 3) * (n + 1)) :=
    Nat.mul_le_mul_right _ (by omega)
  refine fits_mono hhead ?_
  dsimp only [Hmax, fsFB, fsHB,
    Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxSlot,
    fsRatchetDelta, fsOtherTD, fsOtherXMax, fsOtherTS] at htS ⊢
  nlinarith

theorem mem_gsupp_bind_iff {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {α β : Type} {m : OracleComp (unifSpec + wireSpec I) α}
    {k : α → OracleComp (unifSpec + wireSpec I) β} {v : β} :
    v ∈ gsupp I A (m >>= k) ↔ ∃ x ∈ gsupp I A m, v ∈ gsupp I A (k x) := by
  refine ⟨mem_gsupp_bind, fun ⟨x, hx, hv⟩ => ?_⟩
  change some v ∈ support (simulateQ (ansGuard I A) (m >>= k)).run
  simp only [simulateQ_bind, OptionT.run_bind, Option.elimM, mem_support_bind_iff]
  exact ⟨some x, hx, hv⟩

/-- Exact `gsupp` of coin-only `simulateQ (wireCoins I) p`. -/
theorem gsupp_wireCoins_eq {S : Sig} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (A : AnsPred I) {α : Type} (p : ProbComp α) :
    gsupp I A (simulateQ (wireCoins I) p) = support p := by
  apply Set.Subset.antisymm (gsupp_coins_subset A p)
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro y hy
    cases Set.mem_singleton_iff.mp (by simpa [support_pure] using hy)
    simp [gsupp]
  | query_bind u mx ih =>
    intro y hy
    rw [mem_support_bind_iff] at hy
    obtain ⟨v, _, hy'⟩ := hy
    change some y ∈ support (simulateQ (ansGuard I A)
      (liftM ((unifSpec + wireSpec I).query (.inl u)) >>=
        fun z => simulateQ (wireCoins I) (mx z))).run
    rw [run_simulateQ_ansGuard_inl, mem_support_bind_iff]
    exact ⟨v, by simp [support_liftM], ih v hy'⟩

/-- Semireducible answer-predicate pullback across `Iface.addRest` (keeps `implicit`-transparency
tactics well-typed without exposing `Iface.addRest.Tag`). -/
@[expose] def AnsPred.inl {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {r : RestQ S T} (A : AnsPred (Iface.addRest I r)) : AnsPred I :=
  fun g x y => A (.inl g) x y

/-- Semireducible answer-predicate pullback across `reSampI`. -/
@[expose] def AnsPred.reSamp {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (f : SampFn I) (A : AnsPred I) : AnsPred (reSampI I f) :=
  fun g x y => A g x y

theorem mem_gsupp_query_iff {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) {Γ : List (Ty S)} (g : I.Tag) (e : Expr O Γ (I.dom g)) (ρ : Env Γ)
    (y : (I.cod g).denote) :
    y ∈ gsupp I A (wireEval (.query g e : Comp O I Γ _) ρ) ↔ A g (e.eval ρ) y :=
  ⟨fun h => gsupp_query_inr_subset A g (e.eval ρ) h, mem_gsupp_query A g (e.eval ρ) y⟩

/-- Exact `gsupp` transfer across `Comp.inlR`. -/
theorem gsupp_inlR_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (r : RestQ S T) (A : AnsPred (Iface.addRest I r)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      gsupp (Iface.addRest I r) A (wireEval (Comp.inlR I r c) ρ) =
        gsupp I (AnsPred.inl A) (wireEval c ρ) :=
  ElimDynTransferBase.gsupp_inlR_eq I r A

/-- Exact `compFitsW` transfer across `Comp.inlR`. -/
theorem compFitsW_inlR_iff {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    (I : Iface S T) (r : RestQ S T) (A : AnsPred (Iface.addRest I r)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      compFitsW w enc A (Comp.inlR I r c) ρ ↔
        compFitsW w enc (AnsPred.inl A) c ρ :=
  ElimDynTransferBase.compFitsW_inlR_iff I r w enc A


theorem reSampC_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (f : SampFn I) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t)
      (ξ : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u),
      reSampC f (c.renameM ξ) = (reSampC f c).renameM ξ :=
  fun c ξ => ElimDynTransferBase.reSampC_renameM f ξ c

/-- Exact `gsupp` transfer across `reSampC` whenever `f` preserves sampler `support`. -/
theorem gsupp_reSampC_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (f : SampFn I) (hsupp : ∀ s x, support (f s x) = support (I.smp.samp s x))
    (A : AnsPred I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      gsupp (reSampI I f) (AnsPred.reSamp f A) (wireEval (reSampC f c) ρ) =
        gsupp I A (wireEval c ρ) := by
  have hPure : ∀ {α : Type} (a : α),
      gsupp (reSampI I f) (AnsPred.reSamp f A) (pure a) = gsupp I A (pure a) := fun _ => by
    ext _; simp [gsupp]
  have hBind : ∀ {α β : Type} {m₁ : OracleComp (unifSpec + wireSpec (reSampI I f)) α}
      {m₂ : OracleComp (unifSpec + wireSpec I) α}
      {k₁ : α → OracleComp (unifSpec + wireSpec (reSampI I f)) β}
      {k₂ : α → OracleComp (unifSpec + wireSpec I) β},
      gsupp (reSampI I f) (AnsPred.reSamp f A) m₁ = gsupp I A m₂ →
      (∀ x, gsupp (reSampI I f) (AnsPred.reSamp f A) (k₁ x) = gsupp I A (k₂ x)) →
      gsupp (reSampI I f) (AnsPred.reSamp f A) (m₁ >>= k₁) = gsupp I A (m₂ >>= k₂) :=
    fun hm hk => by ext v; simp only [mem_gsupp_bind_iff, hm, hk]
  intro _ _ c; induction c with
  | ret e => intro ρ; exact hPure (e.eval ρ)
  | bind _ _ ihc ihk => intro ρ; exact hBind (ihc ρ) fun x => ihk (.cons x ρ)
  | ite b _ _ ihc ihd => intro ρ; dsimp only [reSampC, wireEval]; cases b.eval ρ <;> [exact ihd ρ; exact ihc ρ]
  | caseOpt e _ _ ihn ihs => intro ρ; dsimp only [reSampC, wireEval]; cases e.eval ρ <;> [exact ihn ρ; exact ihs _]
  | caseSum e _ _ ihl ihr => intro ρ; dsimp only [reSampC, wireEval]; cases e.eval ρ <;> [exact ihl _; exact ihr _]
  | sample s e =>
    intro ρ
    exact (gsupp_wireCoins_eq (reSampI I f) (AnsPred.reSamp f A) (f s (e.eval ρ))).trans
      ((hsupp s (e.eval ρ)).trans (gsupp_wireCoins_eq I A (I.smp.samp s (e.eval ρ))).symm)
  | query _ _ => intro _; rfl
  | iter n e _ ih =>
    intro ρ; dsimp only [reSampC, wireEval]; generalize e.eval ρ = x0
    induction n generalizing x0 with
    | zero => exact hPure x0
    | succ _ ihk => exact hBind (ih (.cons x0 ρ)) ihk
  | findM K l _ ih | anyM K l _ ih =>
    intro ρ; dsimp only [reSampC, wireEval]
    induction (l.eval ρ).take K with
    | nil => exact hPure _
    | cons x _ ihxs => exact hBind (ih (.cons x ρ)) fun b => by cases b <;> [exact ihxs; exact hPure _]
  | mapM K l _ ih =>
    intro ρ; dsimp only [reSampC, wireEval]
    induction (l.eval ρ).take K with
    | nil => exact hPure []
    | cons x _ ihxs => exact hBind (ih (.cons x ρ)) fun y => hBind ihxs fun ys => hPure (y :: ys)
  | consumeFirstM K l _ _ ih =>
    intro ρ; dsimp only [reSampC, wireEval]
    induction (l.eval ρ).take K with
    | nil => exact hPure _
    | cons x _ ihxs =>
      exact hBind (ih (.cons x ρ)) fun b => by
        cases b <;> [exact hBind ihxs fun _ => hPure _; exact hPure _]
  | foldM K l z _ ih =>
    intro ρ; dsimp only [reSampC, wireEval]; generalize (l.eval ρ).take K = xs; generalize z.eval ρ = acc
    induction xs generalizing acc with
    | nil => exact hPure acc
    | cons x _ ihxs => exact hBind (ih (.cons x (.cons acc ρ))) ihxs

private theorem gsupp_reSampC_iter {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (hsupp : ∀ s x, support (f s x) = support (I.smp.samp s x))
    (A : AnsPred I) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (b : Comp O I (t :: Γ) t)
    (ρ : Env Γ) (j : ℕ) :
    gsupp (reSampI I f) (AnsPred.reSamp f A)
        (iterM (fun a => wireEval (reSampC f b) (.cons a ρ)) j (e.eval ρ)) =
      gsupp I A (iterM (fun a => wireEval b (.cons a ρ)) j (e.eval ρ)) := by
  simpa [reSampC, wireEval] using gsupp_reSampC_eq f hsupp A (.iter j e b) ρ

private theorem gsupp_reSampC_fold {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (hsupp : ∀ s x, support (f s x) = support (I.smp.samp s x))
    (A : AnsPred I) {Γ : List (Ty S)} {a u : Ty S} (l : Expr O Γ (.list a)) (z : Expr O Γ u)
    (b : Comp O I (a :: u :: Γ) u) (ρ : Env Γ) (j : ℕ) :
    gsupp (reSampI I f) (AnsPred.reSamp f A)
        (foldML (fun x acc => wireEval (reSampC f b) (.cons x (.cons acc ρ)))
          (z.eval ρ) ((l.eval ρ).take j)) =
      gsupp I A (foldML (fun x acc => wireEval b (.cons x (.cons acc ρ)))
        (z.eval ρ) ((l.eval ρ).take j)) := by
  simpa [reSampC, wireEval] using gsupp_reSampC_eq f hsupp A (.foldM j l z b) ρ

/-- Exact `compFitsW` transfer across `reSampC` whenever `f` preserves sampler `support`. -/
theorem compFitsW_reSampC_iff {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    (f : SampFn I) (hsupp : ∀ s x, support (f s x) = support (I.smp.samp s x))
    (A : AnsPred I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      compFitsW (I := reSampI I f) w enc (AnsPred.reSamp f A) (reSampC f c) ρ ↔
        compFitsW w enc A c ρ := by
  intro _ _ c; induction c with
  | ret _ | query _ _ => intro _; exact Iff.rfl
  | sample s e => intro ρ; dsimp only [reSampC, compFitsW, reSampI]; rw [hsupp s (e.eval ρ)]
  | bind c _ ihc ihk =>
    intro ρ; simp only [reSampC, compFitsW, gsupp_reSampC_eq f hsupp A c ρ, ihc ρ,
      forall_congr' fun x => imp_congr_right fun _ => and_congr_right fun _ => ihk (.cons x ρ)]
  | ite b _ _ ihc ihd => intro ρ; dsimp only [reSampC, compFitsW]; cases b.eval ρ <;> simp [ihc ρ, ihd ρ]
  | caseOpt e _ _ ihn ihs => intro ρ; dsimp only [reSampC, compFitsW]; cases e.eval ρ <;> simp [ihn ρ, ihs]
  | caseSum e _ _ ihl ihr => intro ρ; dsimp only [reSampC, compFitsW]; cases e.eval ρ <;> simp [ihl, ihr]
  | iter _ e b ih => intro ρ; simp only [reSampC, compFitsW, gsupp_reSampC_iter f hsupp A e b ρ, ih]
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
    intro ρ; simp only [reSampC, compFitsW, ih]
  | foldM _ l z b ih =>
    intro ρ; simp only [reSampC, compFitsW, gsupp_reSampC_fold f hsupp A l z b ρ, ih]

/-- Exact `dynX` transfer across `reSampC` whenever `f` preserves sampler `support`. -/
theorem dynX_reSampC_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (f : SampFn I) (hsupp : ∀ s x, support (f s x) = support (I.smp.samp s x))
    (A : AnsPred I) (W : SiteD O (reSampI I f)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      dynX (I := reSampI I f) (AnsPred.reSamp f A) W (reSampC f c) ρ =
        dynX A ⟨W.f, W.s, W.q⟩ c ρ := by
  intro _ _ c; induction c with
  | ret _ | sample _ _ | query _ _ => intro _; rfl
  | bind c _ ihc ihk =>
    intro ρ; simp only [reSampC, dynX, ihc ρ, gsupp_reSampC_eq f hsupp A c ρ, ihk]
  | ite b _ _ ihc ihd => intro ρ; dsimp only [reSampC, dynX]; cases b.eval ρ <;> simp [ihc ρ, ihd ρ]
  | caseOpt e _ _ ihn ihs => intro ρ; dsimp only [reSampC, dynX]; cases e.eval ρ <;> simp [ihn ρ, ihs]
  | caseSum e _ _ ihl ihr => intro ρ; dsimp only [reSampC, dynX]; cases e.eval ρ <;> simp [ihl, ihr]
  | iter _ e b ih => intro ρ; simp only [reSampC, dynX, gsupp_reSampC_iter f hsupp A e b ρ, ih]
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
    intro ρ; simp only [reSampC, dynX, ih]
  | foldM _ l z b ih =>
    intro ρ; simp only [reSampC, dynX, gsupp_reSampC_fold f hsupp A l z b ρ, ih]

/-- Every `qFree` expression lifts syntactically to `.ret e`. -/
theorem liftE_of_qFree {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t} (hq : qFree tbl e = true) :
    liftE I E tbl (noStbl I) e = .ret e := by
  cases e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ =>
    have hnone : (tbl o).isSome = false := by
      simp only [qFree, Bool.and_eq_true, Bool.not_eq_true'] at hq; exact hq.1
    simp only [liftE, hnone, Bool.false_eq_true, ↓reduceDIte, guardQ, hq, ↓reduceIte]
  | _ => simp only [liftE, guardQ, hq, ↓reduceIte]

theorem qFree_of_noOpE {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t}, noOpE e = true → qFree tbl e = true := by
  intro _ _ e; induction e <;> intro h <;> simp_all [noOpE, qFree]

theorem exprWork_of_noOpE {S : Sig} {O : Ops S} (opX : (o : O.Op) → (O.dom o).denote → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t} (ρ : Env Γ),
      noOpE e = true → exprWork opX e ρ = 0 := by
  have hloop : ∀ {α : Type} (xs : List α) (g : α → ℕ), (∀ x ∈ xs, g x = 0) →
      (xs.map g).sum = 0 := by
    intro _ xs _ hg; induction xs with
    | nil => rfl
    | cons x _ ih => rw [List.map_cons, List.sum_cons, hg x List.mem_cons_self, Nat.zero_add]
                     exact ih fun y hy => hg y (List.mem_cons_of_mem x hy)
  have hfold : ∀ {α β : Type} (step : α → β → β) (g : α → β → ℕ) (xs : List α) (z : β),
      (∀ x acc, g x acc = 0) →
      Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX step g xs z = 0 := by
    intro _ _ _ _ xs _ hg; induction xs with
    | nil => rfl
    | cons _ _ ih => dsimp only [Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX]
                     rw [hg, Nat.zero_add]; exact ih
  intro _ _ e; induction e with
  | op _ _ _ => intro _ h; exact Bool.noConfusion h
  | caseOpt c _ _ ihc iha ihb =>
    intro ρ h; simp only [noOpE, Bool.and_eq_true] at h
    simp only [exprWork, ihc ρ h.1.1]; cases c.eval ρ <;> simp [iha ρ h.1.2, ihb _ h.2]
  | caseSum c _ _ ihc iha ihb =>
    intro ρ h; simp only [noOpE, Bool.and_eq_true] at h
    simp only [exprWork, ihc ρ h.1.1]; cases c.eval ρ <;> simp [iha _ h.1.2, ihb _ h.2]
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp | mapB _ _ _ ihl ihp =>
    intro ρ h; simp only [noOpE, Bool.and_eq_true] at h
    simp only [exprWork, ihl ρ h.1, Nat.zero_add,
      Computational.Proofs.ReductionDsl.CostAlg.Work.loopX]
    exact hloop _ _ fun _ _ => ihp _ h.2
  | foldrB _ _ _ _ ihl ihz ihf =>
    intro ρ h; simp only [noOpE, Bool.and_eq_true] at h
    simp only [exprWork, ihl ρ h.1.1, ihz ρ h.1.2, Nat.zero_add]
    exact hfold _ _ _ _ fun _ _ => ihf _ h.2
  | _ => intro ρ h; simp_all [noOpE, exprWork]

private theorem max_mul_le_of {a b c d m : ℕ} (h1 : a ≤ m * c) (h2 : b ≤ m * d) :
    max a b ≤ m * max c d :=
  Nat.max_le.mpr ⟨h1.trans (Nat.mul_le_mul_left m (Nat.le_max_left c d)),
    h2.trans (Nat.mul_le_mul_left m (Nat.le_max_right c d))⟩

theorem eDepth_compilePureExpr_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) {D : ℕ} (hD : 1 ≤ D)
    (hOp : ∀ o, eDepth (M.opMacro o) ≤ D) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      eDepth (compilePureExpr M e) ≤ (D + 1) * eDepth e := by
  intro _ _ e; induction e with
  | op o a _ =>
    have := hOp o; have := Nat.mul_le_mul_left (D + 1) (eDepth_pos a)
    simp only [compilePureExpr, eDepth, Expr.wkTop1, eDepth_renameM, Nat.mul_add, Nat.mul_one] at *
    omega
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb | letE _ _ iha ihb =>
    have := max_mul_le_of iha ihb
    simp only [compilePureExpr, eDepth, Nat.mul_add, Nat.mul_one]; omega
  | ite _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb
  | tset _ _ _ ihc iha ihb =>
    have := max_mul_le_of ihc (max_mul_le_of iha ihb)
    simp only [compilePureExpr, eDepth, Nat.mul_add, Nat.mul_one]; omega
  | _ => simp only [compilePureExpr, eDepth, Nat.mul_add, Nat.mul_one]; omega

theorem cDepth_compilePureComp_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) {D : ℕ} (hD : 1 ≤ D)
    (hOp : ∀ o, eDepth (M.opMacro o) ≤ D)
    (hSamp : ∀ s, cDepth (M.sampMacro s) ≤ D)
    (hQuery : ∀ g, cDepth (M.queryMacro g) ≤ D) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      cDepth (compilePureComp M c) ≤ (D + 2) * cDepth c := by
  have he : ∀ {Γ₀ : List (Ty S₁)} {t₀ : Ty S₁} (e : Expr O₁ Γ₀ t₀),
      eDepth (compilePureExpr M e) ≤ (D + 2) * eDepth e :=
    fun e => (eDepth_compilePureExpr_le M hD hOp e).trans (Nat.mul_le_mul_right _ (by omega))
  intro _ _ c; induction c with
  | ret e => have := he e; simp only [compilePureComp, cDepth, Nat.mul_add, Nat.mul_one]; omega
  | bind _ _ ihc ihk =>
    have := max_mul_le_of ihc ihk
    simp only [compilePureComp, cDepth, Nat.mul_add, Nat.mul_one]; omega
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
    have := max_mul_le_of (he b) (max_mul_le_of ihc ihd)
    simp only [compilePureComp, cDepth, Nat.mul_add, Nat.mul_one]; omega
  | sample s e =>
    have := eDepth_compilePureExpr_le M hD hOp e; have := hSamp s; have := eDepth_pos e
    have : (D + 1) * eDepth e + eDepth e = (D + 2) * eDepth e := by ring
    simp only [compilePureComp, cDepth, compWkTop1, cDepth_renameM, Nat.mul_add, Nat.mul_one]; omega
  | query g e =>
    have := eDepth_compilePureExpr_le M hD hOp e; have := hQuery g; have := eDepth_pos e
    have : (D + 1) * eDepth e + eDepth e = (D + 2) * eDepth e := by ring
    simp only [compilePureComp, cDepth, compWkTop1, cDepth_renameM, Nat.mul_add, Nat.mul_one]; omega
  | iter _ e _ ihb | findM _ e _ ihb | anyM _ e _ ihb | mapM _ e _ ihb =>
    have := max_mul_le_of (he e) ihb
    simp only [compilePureComp, cDepth, Nat.mul_add, Nat.mul_one]; omega
  | consumeFirstM _ l _ m ihp =>
    have := max_mul_le_of (he l) (max_mul_le_of ihp (he m))
    simp only [compilePureComp, cDepth, Nat.mul_add, Nat.mul_one]; omega
  | foldM _ l z _ ihf =>
    have := max_mul_le_of (he l) (max_mul_le_of (he z) ihf)
    simp only [compilePureComp, cDepth, Nat.mul_add, Nat.mul_one]; omega

/-! ### `dynX` upper-bound combinators -/

theorem dynX_bind_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {t u : Ty S}
    {c : Comp O I Γ t} {k : Comp O I (t :: Γ) u} {ρ : Env Γ} {B₁ B₂ : ℕ}
    (hc : dynX A W c ρ ≤ B₁)
    (hk : ∀ x ∈ gsupp I A (wireEval c ρ), dynX A W k (.cons x ρ) ≤ B₂) :
    dynX A W (.bind c k) ρ ≤ B₁ + B₂ := by
  dsimp only [dynX]
  refine Nat.add_le_add hc (csSup_le' ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact hk x hx


theorem dynX_ite_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t} {ρ : Env Γ} {B₀ B₁ : ℕ}
    (hb : exprWork W.f b ρ ≤ B₀)
    (hc : b.eval ρ = true → dynX A W c ρ ≤ B₁)
    (hd : b.eval ρ = false → dynX A W d ρ ≤ B₁) :
    dynX A W (.ite b c d) ρ ≤ B₀ + B₁ := by
  dsimp only [dynX]
  cases h : b.eval ρ <;> [have := hd h; have := hc h] <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

theorem dynX_caseOpt_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {t u : Ty S}
    {e : Expr O Γ (.opt t)} {n : Comp O I Γ u} {s : Comp O I (t :: Γ) u} {ρ : Env Γ} {B₀ B₁ : ℕ}
    (he : exprWork W.f e ρ ≤ B₀)
    (hn : e.eval ρ = none → dynX A W n ρ ≤ B₁)
    (hs : ∀ x, e.eval ρ = some x → dynX A W s (.cons x ρ) ≤ B₁) :
    dynX A W (.caseOpt e n s) ρ ≤ B₀ + B₁ := by
  dsimp only [dynX]
  rcases h : e.eval ρ with _ | x <;> [have := hn h; have := hs x h] <;> dsimp only [Option.elim] <;> omega

theorem dynX_caseSum_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {t₁ t₂ u : Ty S}
    {e : Expr O Γ (.sum t₁ t₂)} {l : Comp O I (t₁ :: Γ) u} {r : Comp O I (t₂ :: Γ) u}
    {ρ : Env Γ} {B₀ B₁ : ℕ}
    (he : exprWork W.f e ρ ≤ B₀)
    (hl : ∀ x, e.eval ρ = .inl x → dynX A W l (.cons x ρ) ≤ B₁)
    (hr : ∀ y, e.eval ρ = .inr y → dynX A W r (.cons y ρ) ≤ B₁) :
    dynX A W (.caseSum e l r) ρ ≤ B₀ + B₁ := by
  dsimp only [dynX]
  rcases h : e.eval ρ with x | y <;> [have := hl x h; have := hr y h] <;> dsimp only [Sum.elim] <;> omega

theorem dynX_iter_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S}
    {n : ℕ} {e : Expr O Γ t} {body : Comp O I (t :: Γ) t} {ρ : Env Γ} {B₀ B₁ : ℕ}
    (he : exprWork W.f e ρ ≤ B₀)
    (hb : ∀ k < n, ∀ a ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)),
      dynX A W body (.cons a ρ) ≤ B₁) :
    dynX A W (.iter n e body) ρ ≤ B₀ + n * B₁ := by
  dsimp only [dynX]
  refine Nat.add_le_add he (Nat.mul_le_mul_left n (csSup_le' ?_))
  rintro _ ⟨k, hk, a, ha, rfl⟩
  exact hb k hk a ha

private theorem sum_map_le_const {α : Type} (g : α → ℕ) (B : ℕ) :
    ∀ (xs : List α), (∀ x ∈ xs, g x ≤ B) → (xs.map g).sum ≤ xs.length * B
  | [], _ => by simp
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have hxs := sum_map_le_const g B xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

theorem dynX_findM_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S}
    {K : ℕ} {l : Expr O Γ (.list t)} {p : Comp O I (t :: Γ) .bool} {ρ : Env Γ} {B₀ B₁ : ℕ}
    (hl : exprWork W.f l ρ ≤ B₀)
    (hp : ∀ x ∈ (l.eval ρ).take K, dynX A W p (.cons x ρ) ≤ B₁) :
    dynX A W (.findM K l p) ρ ≤ B₀ + ((l.eval ρ).take K).length * B₁ :=
  Nat.add_le_add hl (sum_map_le_const _ B₁ _ hp)

theorem dynX_foldM_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {t u : Ty S}
    {K : ℕ} {l : Expr O Γ (.list t)} {z : Expr O Γ u} {f : Comp O I (t :: u :: Γ) u}
    {ρ : Env Γ} {Bl Bz Bf : ℕ}
    (hl : exprWork W.f l ρ ≤ Bl) (hz : exprWork W.f z ρ ≤ Bz)
    (hf : ∀ k < K, ∀ x ∈ (l.eval ρ).take K, ∀ acc ∈ gsupp I A
      (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take k)),
      dynX A W f (.cons x (.cons acc ρ)) ≤ Bf) :
    dynX A W (.foldM K l z f) ρ ≤ Bl + Bz + K * Bf := by
  dsimp only [dynX]
  refine Nat.add_le_add (Nat.add_le_add hl hz) (Nat.mul_le_mul_left K (csSup_le' ?_))
  rintro _ ⟨k, hk, x, hx, acc, hacc, rfl⟩
  exact hf k hk x hx acc hacc

end HolesInfra

/-! ## 2c. 6-phase `fsRatchet2StageRC` deserializers and serializers -/

section Ratchet2StageCodecs

/-- Combined per-query predicate on `FsPubG Pt ℓ` provided by `(sessionClassesAbs Pt ℓ w n q).pub`. -/
@[expose] def PubQIn (Pt : Type) [BitCodec Pt] (ℓ w n : ℕ) (t : (FsPubG Pt ℓ).Domain) : Prop :=
  pubQueryFit ℓ n t ∧
    natFieldsFit 60 (fsaeadRatchetCodec ℓ Pt).Q (fsaeadRatchetCodec ℓ Pt).qenc t ∧
    natFieldsFit w (fsaeadRatchetCodec ℓ Pt).Q (fsaeadRatchetCodec ℓ Pt).qenc t

private theorem allGameQueries_and_iff {κ α : Type} {G : OracleSpec κ}
    {P Q : G.Domain → Prop} {oa : OracleComp (unifSpec + G) α} :
    AllGameQueries (fun t => P t ∧ Q t) oa ↔ AllGameQueries P oa ∧ AllGameQueries Q oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [AllGameQueries]
  | query_bind qy mx ih =>
    rcases qy with u | t
    · exact ⟨fun h => ⟨fun v => ((ih v).mp (h v)).1, fun v => ((ih v).mp (h v)).2⟩,
        fun ⟨h1, h2⟩ v => (ih v).mpr ⟨h1 v, h2 v⟩⟩
    · exact ⟨fun ⟨⟨hp, hq⟩, hm⟩ => ⟨⟨hp, fun y => ((ih y).mp (hm y)).1⟩,
        ⟨hq, fun y => ((ih y).mp (hm y)).2⟩⟩,
        fun ⟨⟨hp, hm1⟩, ⟨hq, hm2⟩⟩ => ⟨⟨hp, hq⟩, fun y => (ih y).mpr ⟨hm1 y, hm2 y⟩⟩⟩

theorem allGameQueries_pubQIn {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n q : ℕ}
    {X : OracleComp (unifSpec + FsPubG Pt ℓ) Bool}
    (hX : (sessionClassesAbs Pt ℓ w n q).pub X) :
    AllGameQueries (PubQIn Pt ℓ w n) X := by
  rcases hX with ⟨⟨_, hNatW⟩, ⟨hFit, hNat60⟩⟩
  exact allGameQueries_and_iff.mpr ⟨hFit, allGameQueries_and_iff.mpr ⟨hNat60, hNatW⟩⟩

theorem pubQueryFit_encode_le {Pt : Type} [BitCodec Pt] {ℓ n : ℕ} {t : (FsPubG Pt ℓ).Domain}
    (h : pubQueryFit ℓ n t) :
    (BitCodec.encode t).length ≤ sessQueryMaxPub ℓ n := by
  rcases t with (((((_ | _) | _) | _) | _) | _) <;>
    { simp only [pubQueryFit, sessSendMaxPub, sessQueryMaxPub] at h ⊢; omega }

theorem valFitsW_of_layEnc_flat {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl), tyFlat t = true →
      ∀ v : t.denote,
        Fits w (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h) v).length →
        Ty.NatLeavesFit w t v →
        ValFitsW w (aEnc ℓ Pt) t v
  | .base _, _, _, _, hfit, _ => by simpa [sLayPt, layEnc, ValFitsW] using hfit
  | .unit, _, _, _, _, _ | .bool, _, _, _, _, _ | .opt _, _, _, none, _, _ => trivial
  | .nat, _, _, _, _, hnat => hnat
  | .opt t, h, hf, some a, hfit, hnat =>
    valFitsW_of_layEnc_flat t h hf a (fits_mono hfit (by simp [sLayPt, layEnc])) hnat
  | .prod t u, h, hf, (a, b), hfit, hnat => by
    obtain ⟨hft, hfu⟩ := Bool.and_eq_true_iff.mp hf
    exact ⟨valFitsW_of_layEnc_flat t h.1 hft a (fits_mono hfit (by simp [sLayPt, layEnc])) hnat.1,
      valFitsW_of_layEnc_flat u h.2 hfu b (fits_mono hfit (by simp [sLayPt, layEnc])) hnat.2⟩
  | .sum t _, h, hf, .inl a, hfit, hnat =>
    valFitsW_of_layEnc_flat t h.1 (Bool.and_eq_true_iff.mp hf).1 a
      (fits_mono hfit (by simp [sLayPt, layEnc])) hnat
  | .sum _ u, h, hf, .inr b, hfit, hnat =>
    valFitsW_of_layEnc_flat u h.2 (Bool.and_eq_true_iff.mp hf).2 b
      (fits_mono hfit (by simp [sLayPt, layEnc])) hnat
  | .list _, _, hf, _, _, _ | .tbl _, _, hf, _, _, _ => Bool.noConfusion hf

private theorem natLeavesFit_fsRatchetQLOfQ {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (t : (FsPubG Pt ℓ).Domain)
    (h : natFieldsFit w (fsaeadRatchetCodec ℓ Pt).Q (fsaeadRatchetCodec ℓ Pt).qenc t) :
    Ty.NatLeavesFit w (fsRatchetQL ℓ Pt) (fsRatchetQLOfQ t) := by
  rcases t with (((((_ | _) | _) | _) | _) | _) <;> exact h

private theorem fsRatchetQL_flat {ℓ : ℕ} {Pt : Type} :
    tyFlat (fsRatchetQL ℓ Pt) = true := rfl

private theorem flatDesConst_fsRatchetQL_le {ℓ : ℕ} {Pt : Type} :
    flatDesConst (fsRatchetQL ℓ Pt) ≤ 4096 := by
  dsimp only [fsRatchetQL, sumL6, ReductionDsl.fig8PubAdT, ReductionDsl.fig8HdrT,
    ReductionDsl.lpubT, ReductionDsl.lctT, ReductionDsl.wireSaltCtT,
    PlainT, B, BV256, U32, U64, PtT, flatDesConst]
  omega

/-- Tag-arm alignment between `t : (FsPubG Pt ℓ).Domain` and `r : (fsaeadRatchetCodec ℓ Pt).R.denote`
(including `.inl none`, which encodes to `[false]` and decodes to `none` on every arm). -/
@[expose] def RatchetTagMatch {ℓ : ℕ} {Pt : Type}
    (t : (FsPubG Pt ℓ).Domain) (r : (fsaeadRatchetCodec ℓ Pt).R.denote) : Prop :=
  r = .inl none ∨
  match t with
  | .inl (.inl (.inl (.inl (.inl _)))) => ∃ o, r = .inl o
  | .inl (.inl (.inl (.inl (.inr _)))) => ∃ o, r = .inl o
  | .inl (.inl (.inl (.inr _))) => ∃ o, r = .inr (.inl o)
  | .inl (.inl (.inr _)) => ∃ o, r = .inr (.inr (.inl o))
  | .inl (.inr _) => ∃ o, r = .inr (.inr (.inr o))
  | .inr _ => ∃ o, r = .inr (.inr (.inr o))

/-- Serializer time-budget guard on `r : (fsaeadRatchetCodec ℓ Pt).R.denote`:
Arm 0 (`lctT`) ciphertext `ser` has `≤ 6 * ℓ + 2 ^ 20` bytes (`n`-independent!);
Arm 2 (`fsRecvStT`) `skippedKeys` list has `≤ 25001 * qR` entries; and all `.nat` indices are
`< 2 ^ 64` (`≤ 130` unary-binary bits). -/
@[expose] def RatchetSizeOK (ℓ qR : ℕ) {Pt : Type}
    (r : (fsaeadRatchetCodec ℓ Pt).R.denote) : Prop :=
  match r with
  | .inl (some (idx, ((ser, _), _))) => idx < 2 ^ 64 ∧ ser.length ≤ 6 * ℓ + 2 ^ 20
  | .inr (.inl (some (_, sIdx))) => sIdx < 2 ^ 64
  | .inr (.inr (.inl (some ((_, sIdx), (_, (rIdx, sk)))))) =>
      sIdx < 2 ^ 64 ∧ rIdx < 2 ^ 64 ∧ sk.length ≤ 25001 * qR ∧ ∀ p ∈ sk, p.1 < 2 ^ 64
  | .inr (.inr (.inr (some (.inr (idx, _))))) => idx < 2 ^ 64
  | _ => True

private theorem nativeWire_decodeOut_encode {α : Type} [BitCodec α] (hα : LawfulBitCodec α)
    (d x : α) :
    (MainSecurity.nativeWire d).decodeOut (BitCodec.encode x) = x := by
  have h := hα x []; rw [List.append_nil] at h
  simp [MainSecurity.WireCodec.decodeOut, MainSecurity.nativeWire, h]

private theorem lawfulBitCodec_lct :
    LawfulBitCodec (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32) :=
  lawfulBitCodec_prod lawfulBitCodec_nat
    (lawfulBitCodec_prod (lawfulBitCodec_prod lawfulBitCodec_bytes (lawfulBitCodec_bitVec 64))
      (lawfulBitCodec_vector 32 (lawfulBitCodec_bitVec 8)))

private theorem lawfulBitCodec_ratchetSenderState :
    LawfulBitCodec (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256)) := by
  unfold MainSecurity.instBitCodecRatchetSenderState
  exact lawfulBitCodec_via _ _ (fun ⟨_, _⟩ => rfl)
    (lawfulBitCodec_prod (lawfulBitCodec_bitVec 256) lawfulBitCodec_nat)

private theorem lawfulBitCodec_ratchetReceiverState :
    LawfulBitCodec (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256)) := by
  unfold MainSecurity.instBitCodecRatchetReceiverState
  exact lawfulBitCodec_via _ _ (fun ⟨_, _, _⟩ => rfl)
    (lawfulBitCodec_prod (lawfulBitCodec_bitVec 256)
      (lawfulBitCodec_prod lawfulBitCodec_nat
        (lawfulBitCodec_list (lawfulBitCodec_prod lawfulBitCodec_nat (lawfulBitCodec_bitVec 256)))))

private theorem lawfulBitCodec_receiveResult_plain {ℓ : ℕ} :
    LawfulBitCodec (CryptoGames.FSAEAD.ReceiveResult (CryptoGames.CBC.Plain ℓ)) := by
  unfold MainSecurity.instBitCodecFSAEADReceiveResult
  exact lawfulBitCodec_via _ _ (fun r => by cases r <;> rfl)
    (lawfulBitCodec_option
      (lawfulBitCodec_prod lawfulBitCodec_nat
        (lawfulBitCodec_option (lawfulBitCodec_vector ℓ (lawfulBitCodec_bitVec 8)))))

theorem fsRatchetRTSer_decR_inl_none {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (w : ℕ) (π : List Bool) (t : (FsPubG Pt ℓ).Domain) :
    (gameOf (FsPubG Pt ℓ)).decR t ((fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w π).bits (.inl none)) =
      (fsaeadRatchetCodec ℓ Pt).rdec t (.inl none) := by
  rw [fsRatchetRTSer_bits_inl_none]
  have hnone : ∀ {α : Type} [BitCodec α] (hα : LawfulBitCodec α) (d : Option α),
      (MainSecurity.nativeWire d).decodeOut [false] = none :=
    fun hα d => nativeWire_decodeOut_encode (lawfulBitCodec_option hα) d none
  rcases t with (((((_ | _) | ⟨⟩) | ⟨⟩) | _) | _)
  · exact hnone lawfulBitCodec_lct none
  · exact hnone lawfulBitCodec_lct none
  · exact hnone lawfulBitCodec_ratchetSenderState none
  · exact hnone (lawfulBitCodec_prod lawfulBitCodec_ratchetSenderState
      lawfulBitCodec_ratchetReceiverState) none
  · exact hnone lawfulBitCodec_receiveResult_plain none
  · exact hnone lawfulBitCodec_receiveResult_plain none

theorem fsRatchetRTSer_decR_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (w : ℕ) (π : List Bool) (t : (FsPubG Pt ℓ).Domain)
    (r : (fsaeadRatchetCodec ℓ Pt).R.denote) (hm : RatchetTagMatch t r) :
    (gameOf (FsPubG Pt ℓ)).decR t ((fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w π).bits r) =
      (fsaeadRatchetCodec ℓ Pt).rdec t r := by
  rcases hm with rfl | hm
  · exact fsRatchetRTSer_decR_inl_none w π t
  rcases t with (((((_ | _) | ⟨⟩) | ⟨⟩) | _) | _) <;> obtain ⟨o, rfl⟩ := hm
  · rw [fsRatchetRTSer_bits_arm0]
    exact nativeWire_decodeOut_encode (lawfulBitCodec_option lawfulBitCodec_lct) _ _
  · rw [fsRatchetRTSer_bits_arm0]
    exact nativeWire_decodeOut_encode (lawfulBitCodec_option lawfulBitCodec_lct) _ _
  · rw [fsRatchetRTSer_bits_arm1]
    exact nativeWire_decodeOut_encode (lawfulBitCodec_option lawfulBitCodec_ratchetSenderState) _ _
  · rw [fsRatchetRTSer_bits_arm2]
    exact nativeWire_decodeOut_encode
      (lawfulBitCodec_option (lawfulBitCodec_prod lawfulBitCodec_ratchetSenderState
        lawfulBitCodec_ratchetReceiverState)) _ _
  · rw [fsRatchetRTSer_bits_arm3]
    exact nativeWire_decodeOut_encode (lawfulBitCodec_option lawfulBitCodec_receiveResult_plain) _ _
  · rw [fsRatchetRTSer_bits_arm3]
    exact nativeWire_decodeOut_encode (lawfulBitCodec_option lawfulBitCodec_receiveResult_plain) _ _

private theorem nat_encode_length_le_130 {k : ℕ} (hk : k < 2 ^ 64) :
    (BitCodec.encode k).length ≤ 130 := by
  have h1 := encode_nat_length_le k
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · exact Nat.le_trans h1 (by decide)
  · have hlog : Nat.log 2 k < 64 := Nat.log_lt_of_lt_pow (by omega) hk
    have hb : ReductionDsl.bits k = Nat.log 2 k + 1 := rfl
    omega

private def tyFlatConstBound {S : Sig} : Ty S → ℕ → ℕ
  | .unit, _ => 0
  | .bool, k | .nat, k | .base _, k => 2 * k + 45
  | .opt t, k => 2 * k + 20 + tyFlatConstBound t (k + 1)
  | .prod t u, k => tyFlatConstBound t (k + 1) + tyFlatConstBound u (k + 1)
  | .sum t u, k => 2 * k + 20 + max (tyFlatConstBound t (k + 1)) (tyFlatConstBound u (k + 1))
  | .list _, _ | .tbl _, _ => 0

private theorem navCode_length_le (p : List Bool) : (navCode p).length ≤ 2 * p.length + 1 := by
  have := Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navSteps_length_le p
  simp only [navCode, List.length_cons]; omega

private theorem flatTimeConst_le_bound {S : Sig} :
    ∀ (t : Ty S) (π : List Bool), flatTimeConst t π ≤ tyFlatConstBound t π.length
  | .unit, _ | .list _, _ | .tbl _, _ => le_rfl
  | .bool, π | .nat, π | .base _, π => by
    have := navCode_length_le π; simp only [flatTimeConst, tyFlatConstBound]; omega
  | .opt t, π => by
    have ih := flatTimeConst_le_bound t (π ++ [false]); have := navCode_length_le π
    simp only [flatTimeConst, tyFlatConstBound, List.length_append, List.length_singleton] at ih ⊢
    omega
  | .prod t u, π => by
    have ih1 := flatTimeConst_le_bound t (π ++ [false])
    have ih2 := flatTimeConst_le_bound u (π ++ [true])
    simp only [flatTimeConst, tyFlatConstBound, List.length_append, List.length_singleton] at ih1 ih2 ⊢
    omega
  | .sum t u, π => by
    have ih1 := flatTimeConst_le_bound t (π ++ [true])
    have ih2 := flatTimeConst_le_bound u (π ++ [true])
    have := navCode_length_le π; have hm := max_le_max ih1 ih2
    simp only [flatTimeConst, tyFlatConstBound, List.length_append, List.length_singleton] at ih1 ih2 ⊢
    omega

private theorem flatSer_time_le_of {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (t : Ty (atomicSig ℓ Pt)) (hf : tyFlat t = true) (π : List Bool) (v : t.denote)
    {fc bl : ℕ} (hfc : tyFlatConstBound t π.length ≤ fc)
    (hbl : ((t.bitCodec (tyFlat_noTbl t hf)).encode v).length ≤ bl) :
    (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 t hf π).time v ≤ 48 * bl + fc := by
  have ht := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 t hf π v
  have h1 := flatTimeConst_le_bound t π
  rw [flatSer_bits] at ht; omega

private theorem prefixedFlatSer_time_le_of {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (pre : List Bool) (t : Ty (atomicSig ℓ Pt)) (hf : tyFlat t = true) (x : t.denote)
    {fc bl : ℕ} (hfc : tyFlatConstBound t 0 ≤ fc)
    (hbl : (pre ++ (t.bitCodec (tyFlat_noTbl t hf)).encode x).length ≤ bl) :
    (prefixedFlatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 pre t hf).time x ≤ 48 * bl + fc ∧
      ((prefixedFlatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 pre t hf).bits x).length ≤ bl := by
  have ht := prefixedFlatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 pre t hf x
  have h1 := flatTimeConst_le_bound t []
  rw [prefixedFlatSer_bits] at ht ⊢; simp only [List.length_nil] at h1; exact ⟨by omega, hbl⟩

private theorem listTimeSum_pair_nat_bv256_le (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) :
    ∀ sk : List (ℕ × BitVec 256), (∀ p ∈ sk, p.1 < 2 ^ 64) →
      listTimeSum
        (flatNSer (ℓ := ℓ) (Pt := Pt) w (.prod .nat BV256) (rfl : tyFlat _ = true) [false]).time sk ≤
        16 + 20000 * sk.length
  | [], _ => by simp [listTimeSum]
  | (idx, kv) :: sk, hsk => by
    have ih := listTimeSum_pair_nat_bv256_le ℓ Pt w sk fun p hp => hsk p (List.mem_cons_of_mem _ hp)
    have ht := flatSer_time_le_of (ℓ := ℓ) (Pt := Pt) (w := w) (.prod .nat BV256) rfl [false] (idx, kv)
      (fc := 500) (bl := 386)
      (by dsimp only [tyFlatConstBound, BV256, List.length_singleton]; omega)
      (by
        change (BitCodec.encode idx ++ BitCodec.encode kv).length ≤ 386
        rw [List.length_append, bitvec_encode_length kv]
        have := nat_encode_length_le_130 (k := idx) (hsk (idx, kv) List.mem_cons_self); omega)
    change 16 + (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 (.prod .nat BV256) rfl [false]).time
        (idx, kv) + 3 + 2 +
      listTimeSum (flatNSer (ℓ := ℓ) (Pt := Pt) w (.prod .nat BV256) rfl [false]).time sk ≤ _
    simp only [List.length_cons]; omega

theorem fsRatchetRTSer_time_le {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt]
    {π : List Bool} (hπ : π.length ≤ 1)
    {r : (fsaeadRatchetCodec ℓ Pt).R.denote} (hr : RatchetSizeOK ℓ (fsQ q) r) :
    (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w π).time r ≤ 4096 * ℓ + 2 ^ 30 * (fsQ q + 1) := by
  have hn0 := navCode_length_le π
  have hn1 := navCode_length_le (π ++ [true])
  have hn2 := navCode_length_le ((π ++ [true]) ++ [true])
  have hn3 := navCode_length_le (((π ++ [true]) ++ [true]) ++ [true])
  rcases r with o0 | o1 | o2 | o3
  · dsimp only [fsRatchetRTSer, tserUntaggedSum, ofNSerI, flatNSer]
    have ht := flatSer_time_le_of (ℓ := ℓ) (Pt := Pt) (w := w) (.opt ReductionDsl.lctT) rfl
      (π ++ [true]) o0 (fc := 2000) (bl := 54 * ℓ + 9 * 2 ^ 20 + 500)
      (by simp only [List.length_append, List.length_singleton]
          dsimp only [tyFlatConstBound, ReductionDsl.lctT, ReductionDsl.wireSaltCtT, B, BV256, U64]
          omega)
      (by
        rcases o0 with _ | ⟨idx, ⟨⟨ser, tag⟩, salt⟩⟩
        · change ([false] : List Bool).length ≤ _; simp
        · dsimp only [RatchetSizeOK] at hr
          change (true :: (BitCodec.encode idx ++
            ((BitCodec.encode ser ++ BitCodec.encode tag) ++ BitCodec.encode salt))).length ≤ _
          simp only [List.length_cons, List.length_append, bytes_bv8_encode_length ser,
            bitvec_encode_length tag, bitvec_encode_length salt]
          have := nat_encode_length_le_130 hr.1; have := hr.2; omega)
    omega
  · dsimp only [fsRatchetRTSer, tserUntaggedSum, ofNSerI, flatNSer]
    have ht := flatSer_time_le_of (ℓ := ℓ) (Pt := Pt) (w := w) (.opt ReductionDsl.fsSendStT) rfl
      ((π ++ [true]) ++ [true]) o1 (fc := 2000) (bl := 400)
      (by simp only [List.length_append, List.length_singleton]
          dsimp only [tyFlatConstBound, ReductionDsl.fsSendStT, BV256]; omega)
      (by
        rcases o1 with _ | ⟨ck, idx⟩
        · change ([false] : List Bool).length ≤ _; simp
        · change (true :: (BitCodec.encode ck ++ BitCodec.encode idx)).length ≤ 400
          rw [List.length_cons, List.length_append, bitvec_encode_length ck]
          have := nat_encode_length_le_130 hr; omega)
    simp only [List.length_append, List.length_singleton] at hn1; omega
  · dsimp only [fsRatchetRTSer, tserUntaggedSum, fsCrOptTSer, tserOpt, tserProd, fsRecvStTSer,
      tserList]
    rcases o2 with _ | ⟨⟨sCk, sIdx⟩, ⟨rCk, ⟨rIdx, sk⟩⟩⟩
    · simp only [List.length_append, List.length_singleton] at hn0 hn1 hn2 hn3 ⊢; omega
    · obtain ⟨hsIdx, hrIdx, hskL, hskP⟩ := hr
      have h1 := flatSer_time_le_of (ℓ := ℓ) (Pt := Pt) (w := w) ReductionDsl.fsSendStT rfl
        ((((π ++ [true]) ++ [true]) ++ [true] ++ [false]) ++ [false]) (sCk, sIdx)
        (fc := 200) (bl := 386)
        (by simp only [List.length_append, List.length_singleton]
            dsimp only [tyFlatConstBound, ReductionDsl.fsSendStT, BV256]; omega)
        (by change (BitCodec.encode sCk ++ BitCodec.encode sIdx).length ≤ 386
            rw [List.length_append, bitvec_encode_length sCk]
            have := nat_encode_length_le_130 hsIdx; omega)
      have h2 := flatSer_time_le_of (ℓ := ℓ) (Pt := Pt) (w := w) BV256 rfl
        (((((π ++ [true]) ++ [true]) ++ [true] ++ [false]) ++ [true]) ++ [false]) rCk
        (fc := 100) (bl := 256)
        (by simp only [List.length_append, List.length_singleton]
            dsimp only [tyFlatConstBound, BV256]; omega)
        (by rw [show _ = (BitCodec.encode rCk).length from rfl, bitvec_encode_length rCk])
      have h3 := flatSer_time_le_of (ℓ := ℓ) (Pt := Pt) (w := w) .nat rfl
        ((((((π ++ [true]) ++ [true]) ++ [true] ++ [false]) ++ [true]) ++ [true]) ++ [false]) rIdx
        (fc := 100) (bl := 130)
        (by simp only [List.length_append, List.length_singleton]
            dsimp only [tyFlatConstBound]; omega)
        (nat_encode_length_le_130 hrIdx)
      have hsk := listTimeSum_pair_nat_bv256_le ℓ Pt w sk hskP
      have hn4 := navCode_length_le
        (((((π ++ [true]) ++ [true]) ++ [true] ++ [false]) ++ [true]) ++ [true] ++ [true])
      dsimp only [flatNSer] at h1 h2 h3 hsk ⊢
      simp only [List.length_append, List.length_singleton] at hn1 hn2 hn3 hn4
      have hmul := Nat.mul_le_mul_left 20000 hskL
      omega
  · dsimp only [fsRatchetRTSer, tserUntaggedSum, ofNSerI, flatNSer]
    have ht := flatSer_time_le_of (ℓ := ℓ) (Pt := Pt) (w := w)
      (.opt (ReductionDsl.fsRrT PlainT)) rfl (((π ++ [true]) ++ [true]) ++ [true]) o3
      (fc := 2000) (bl := 8 * ℓ + 300)
      (by simp only [List.length_append, List.length_singleton]
          dsimp only [tyFlatConstBound, ReductionDsl.fsRrT, PlainT]; omega)
      (by
        rcases o3 with _ | (_ | ⟨idx, om⟩)
        · change ([false] : List Bool).length ≤ _; simp
        · change ([true, false] : List Bool).length ≤ _; simp
        · rcases om with _ | m
          · change (true :: (true :: (BitCodec.encode idx ++ [false]))).length ≤ _
            simp only [List.length_cons, List.length_append, List.length_nil]
            have := nat_encode_length_le_130 hr; omega
          · change (true :: (true :: (BitCodec.encode idx ++ (true :: BitCodec.encode m)))).length ≤ _
            simp only [List.length_cons, List.length_append, plain_encode_length ℓ m]
            have := nat_encode_length_le_130 hr; omega)
    simp only [List.length_append, List.length_singleton] at hn1 hn2; omega

theorem fsRatchetRTSer_tS_ok {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt]
    {r : (fsaeadRatchetCodec ℓ Pt).R.denote} (hr : RatchetSizeOK ℓ (fsQ q) r) :
    2 * (5 + (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).time r + 5) ≤ fsOtherTS ℓ q := by
  have ht := fsRatchetRTSer_time_le (ℓ := ℓ) (Pt := Pt) (w := w) (q := q) (π := []) (by simp) hr
  dsimp only [fsOtherTS]; omega

theorem fsRatchetPreBitTSer_tS_ok {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt]
    {v : (Ty.sum (fsaeadRatchetCodec ℓ Pt).R .unit).denote}
    (hv : match v with | .inl r => RatchetSizeOK ℓ (fsQ q) r | .inr () => True) :
    2 * (5 + (fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w).time v + 5) ≤ fsOtherTS ℓ q := by
  have hn0 := navCode_length_le []
  rcases v with r | ⟨⟩
  · have ht := fsRatchetRTSer_time_le (ℓ := ℓ) (Pt := Pt) (w := w) (q := q)
      (π := [true]) (by simp) hv
    dsimp only [fsRatchetPreBitTSer, tserUntaggedSum, tserPrefixed, fsOtherTS]
    simp only [List.length_cons, List.length_nil] at hn0 ⊢; omega
  · have ht : (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .unit rfl [true]).time () = 0 := rfl
    dsimp only [fsRatchetPreBitTSer, tserUntaggedSum, tserPrefixed, ofNSerI, flatNSer, fsOtherTS]
    rw [ht]; simp only [List.length_cons, List.length_nil] at hn0 ⊢; omega

/-- Helper for `InOK w (fsHB ℓ n) bs` whenever `bs.length ≤ sessQueryMaxPub ℓ n`. -/
theorem inOK_fsHB_of_le {ℓ w n : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    {qep q : ℕ} (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {bs : List Bool} (hbs : bs.length ≤ sessQueryMaxPub ℓ n) :
    InOK w (fsHB ℓ n) bs := by
  have hw0 : 0 < w := pos_of_ramWordWindow hWin
  have hfit := sessQueryMaxSlot_fits_headroom hWin hℓ hW
  have hmax : sessQueryMaxPub ℓ n ≤ sessQueryMaxSlot ℓ n := by
    dsimp only [sessQueryMaxPub, sessQueryMaxSlot]; omega
  have hpk := Computational.Proofs.WordRAM.Native.Bits.packBits_length_le' hw0 bs
  refine ⟨fits_mono hfit (by have := hWin.1; nlinarith), ?_⟩
  dsimp only [fsHB, fsFB]; omega

/-- General `RedHoles2NYBT` constructor for all two-stage `fsRatchet2StageRC` reductions
(static and dynamic: `flatDesConst ≤ 2048`, `hx_len ≤ 1024`, `+64` req slack, `+100` cost slack,
and direct `CompXBSum` bounds on all 6 phases). -/
theorem redHoles2NYBT_fsRatchet_dyn {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : J.Tag, (J.dom g).denote)]
    [BitCodec (Σ qy : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range qy)]
    {A : AnsPred J}
    (rIn : Ty (atomicSig ℓ Pt)) (hrIn : rIn.NoTbl)
    (haIn : adm ℓ Pt rIn = true) (hfIn : tyFlat rIn = true) (hDesIn : flatDesConst rIn ≤ 2048)
    (w : ℕ) (hWin : RAMWordWindow w) (n qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) J)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) J (FsPubG Pt ℓ)
      (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (ws : MainSecurity.TwoStageWireSpec (FsPubG Pt ℓ) (wireSpec J) (wireSpec J) T
      rIn.denote Unit Unit Unit Bool Bool)
    (x : rIn.denote) [BitCodec rIn.denote]
    (hws_cIn1 : ws.cIn₁.encode x = BitCodec.encode x)
    (hws_cAIn : ∀ bs, bs = [] → ws.cAIn.decodeOut bs = ())
    (hws_cAOut : ∀ b, ws.cAOut.encode b = [b])
    (hws_cCh : ∀ bs, bs = [] → ws.cCh.decodeOut bs = ())
    (hws_cIn2 : ∀ y : Unit, ws.cIn₂.encode y = [])
    (hws_cOut : ∀ b, ws.cOut.decodeOut [b] = b)
    (hws_encQ : ∀ t, ws.game.encQ t = BitCodec.encode t)
    (hws_decR : ∀ t bs, ws.game.decR t bs = (gameOf (FsPubG Pt ℓ)).decR t bs)
    (hx_fit : ValFitsW w (aEnc ℓ Pt) rIn x)
    (hx_len : (BitCodec.encode x).length ≤ 1024)
    (hx_enc : BitCodec.encode x = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt rIn (adm_noTbl rIn haIn)) x)
    (Reach1 Reach2 : ℕ → R.σ.denote → Prop)
    (ReachP : (FsPubG Pt ℓ).Domain → R.π.denote → R.σ.denote → Prop)
    (hgen : RedGenOKSum 35 w RAMMacros.none (aEnc ℓ Pt) A
      (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R)
    (hReq :
      compReq (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R.init ≤ 2 ^ 14 + 64 ∧
      compReq (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R.handlePre ≤ 2 ^ 14 + 64 ∧
      compReq (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R.chDone ≤ 2 ^ 14 + 64 ∧
      compReq (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R.resume ≤ 2 ^ 14 + 64 ∧
      compReq (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R.handlePost ≤ 2 ^ 14 + 64 ∧
      compReq (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R.finish ≤ 2 ^ 14 + 64)
    (hCost :
      R.init.cost ≤ 5 * (500 + fsQ q) + 100 ∧
      R.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) + 100 ∧
      R.chDone.cost ≤ 150 ∧
      R.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) + 100 ∧
      R.handlePost.cost ≤ 200 ∧
      R.finish.cost ≤ 600)
    (hxInit : ∃ XI, CompXBSum A (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R.init XI ∧
      XI (.cons x .nil) ≤ fsOtherXMax ℓ n q)
    (hxPre : ∃ XP, CompXBSum A (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R.handlePre XP ∧
      ∀ m t s, PubQIn Pt ℓ w n t → m < fsQ q → Reach1 (m + 1) s →
        XP (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) ≤ fsOtherXMax ℓ n q)
    (hxCD : ∃ XC, CompXBSum A (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R.chDone XC ∧
      ∀ m s b, m ≤ fsQ q → Reach1 m s → XC (.cons s (.cons b .nil)) ≤ fsOtherXMax ℓ n q)
    (hxRes : ∃ XR, CompXBSum A (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R.resume XR ∧
      ∀ t pv s y, PubQIn Pt ℓ w n t → ReachP t pv s →
        XR (.cons s (.cons pv (.cons y .nil))) ≤ fsOtherXMax ℓ n q)
    (hxPost : ∃ XO, CompXBSum A (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R.handlePost XO ∧
      ∀ m t s, PubQIn Pt ℓ w n t → m < fsQ q → Reach2 (m + 1) s →
        XO (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) ≤ fsOtherXMax ℓ n q)
    (hxFin : ∃ XF, CompXBSum A (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R.finish XF ∧
      ∀ m s b y, m ≤ fsQ q → Reach2 m s →
        XF (.cons s (.cons b (.cons y .nil))) ≤ fsOtherXMax ℓ n q)
    (hFits :
      compFitsW w (aEnc ℓ Pt) A R.init (.cons x .nil) ∧
      (∀ m t s, PubQIn Pt ℓ w n t → m < fsQ q → Reach1 (m + 1) s →
        compFitsW w (aEnc ℓ Pt) A R.handlePre
          (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil))) ∧
      (∀ m s b, m ≤ fsQ q → Reach1 m s →
        compFitsW w (aEnc ℓ Pt) A R.chDone (.cons s (.cons b .nil))) ∧
      (∀ t pv s y, PubQIn Pt ℓ w n t → ReachP t pv s →
        compFitsW w (aEnc ℓ Pt) A R.resume (.cons s (.cons pv (.cons y .nil)))) ∧
      (∀ m t s, PubQIn Pt ℓ w n t → m < fsQ q → Reach2 (m + 1) s →
        compFitsW w (aEnc ℓ Pt) A R.handlePost
          (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil))) ∧
      (∀ m s b y, m ≤ fsQ q → Reach2 m s →
        compFitsW w (aEnc ℓ Pt) A R.finish (.cons s (.cons b (.cons y .nil)))))
    (hPreOut : ∀ m t s r s', PubQIn Pt ℓ w n t → m < fsQ q → Reach1 (m + 1) s →
      .inl (r, s') ∈ gsupp J A
        (wireEval R.handlePre (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil))) →
      RatchetTagMatch t r ∧ RatchetSizeOK ℓ (fsQ q) r)
    (hResOut : ∀ t pv s y v, PubQIn Pt ℓ w n t → ReachP t pv s →
      v ∈ gsupp J A (wireEval R.resume (.cons s (.cons pv (.cons y .nil)))) →
      RatchetTagMatch t v.1 ∧ RatchetSizeOK ℓ (fsQ q) v.1)
    (hPostOut : ∀ m t s v, PubQIn Pt ℓ w n t → m < fsQ q → Reach2 (m + 1) s →
      v ∈ gsupp J A
        (wireEval R.handlePost (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil))) →
      v.1 = .inl none)
    (hReach : ReachOK2QYT R A (PubQIn Pt ℓ w n) (fun _ : Unit => True)
      Reach1 Reach2 ReachP (fsQ q) (fsQ q) x) :
    ∃ Inv1 Inv2 InvP,
      RedHoles2NYBT 35 w RAMMacros.none (aEnc ℓ Pt) A (PubQIn Pt ℓ w n) (fun _ : Unit => True)
        (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R
        (fsRatchet2StageRC rIn hrIn w (pos_of_ramWordWindow hWin) n q
          (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R)
        ws Inv1 Inv2 InvP Reach1 Reach2 ReachP (fsQ q) (fsQ q) x := by
  have hw0 : 0 < w := pos_of_ramWordWindow hWin
  have hw192 : w ≤ 192 := hWin.2
  have hPt := (ptBitsOf_spec hPtF).2
  have hhrIn : hrIn = adm_noTbl rIn haIn := Subsingleton.elim _ _
  subst hhrIn
  set E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
  obtain ⟨XI, hXI, hXI_le⟩ := hxInit; obtain ⟨XP, hXP, hXP_le⟩ := hxPre
  obtain ⟨XC, hXC, hXC_le⟩ := hxCD; obtain ⟨XR, hXR, hXR_le⟩ := hxRes
  obtain ⟨XO, hXO, hXO_le⟩ := hxPost; obtain ⟨XF, hXF, hXF_le⟩ := hxFin
  have hlI := (hgen.init hXI).1; have hlP := (hgen.handlePre hXP).1
  have hlC := (hgen.chDone hXC).1; have hlR := (hgen.resume hXR).1
  have hlO := (hgen.handlePost hXO).1; have hlF := (hgen.finish hXF).1
  have hlay : ∀ {rm : ℕ}, rm ≤ 2 ^ 14 + 64 → LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst rm :=
    fun hrm => by dsimp only [LayoutOK, fsHB, fsFB, fsDst]; omega
  have hts0 : 2 ^ 16 ≤ fsOtherTS ℓ q := by dsimp only [fsOtherTS]; omega
  let sUnit := ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit (rfl : tyFlat _ = true) [])
  let sBool := ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool (rfl : tyFlat _ = true) [])
  let sPre := fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w
  let sR := fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []
  have hUnitTime : ∀ v : Unit, 2 * (5 + sUnit.time v + 5) ≤ 2 ^ 16 := by
    rintro ⟨⟩
    have ht : (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .unit rfl []).time () = 0 := rfl
    dsimp only [sUnit, ofNSerI, flatNSer]; rw [ht]; omega
  have hBoolTime : ∀ b : Bool, 2 * (5 + sBool.time b + 5) ≤ 2 ^ 16 := fun b => by
    have ht := flatSer_time_le_of (ℓ := ℓ) (Pt := Pt) (w := w) .bool rfl [] b (fc := 50) (bl := 1)
      (by dsimp only [tyFlatConstBound, List.length_nil]; omega)
      (by cases b <;> (change 1 ≤ 1; omega))
    dsimp only [sBool, ofNSerI, flatNSer]; omega
  let hntQ := adm_noTbl _ (fsRatchetQL_adm (ℓ := ℓ) (Pt := Pt))
  let mkCC {tO : Ty (atomicSig ℓ Pt)} {lenR : Fin numRegs}
      (dC : ℕ → List (MainSecurity.RAMInstr numRegs)) (dL : ℕ)
      (hdL : ∀ o, (dC o).length = dL)
      (s : Computational.Proofs.WordRAM.Session.FsPhaseCodec.TSerI w (aEnc ℓ Pt) lenR tO [])
      (tD tS : ℕ) :=
    singlePhaseCodecCode (S := atomicSig ℓ Pt) dC dL hdL
      (nwTSerCode s regX) (5 + s.len + 5) (nwTSerCode_length s regX) tD tS
  let mkFlat {tI tO : Ty (atomicSig ℓ Pt)} {lenR : Fin numRegs} (htI : tI.NoTbl)
      (s : Computational.Proofs.WordRAM.Session.FsPhaseCodec.TSerI w (aEnc ℓ Pt) lenR tO [])
      (tS : ℕ) :=
    mkCC (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw0 tI htI)
      (phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 tI htI)
      (phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw0 tI htI) s (2 ^ 20) tS
  let mkAssoc6 {tO : Ty (atomicSig ℓ Pt)} {lenR : Fin numRegs}
      (s : Computational.Proofs.WordRAM.Session.FsPhaseCodec.TSerI w (aEnc ℓ Pt) lenR tO []) :=
    mkCC (phaseDesAssoc6Code (ℓ := ℓ) (Pt := Pt) w hw0 _ _ _ _ _ _ hntQ)
      (phaseDesAssoc6Len (ℓ := ℓ) (Pt := Pt) w hw0 _ _ _ _ _ _ hntQ)
      (phaseDesAssoc6Code_length (ℓ := ℓ) (Pt := Pt) w hw0 _ _ _ _ _ _ hntQ)
      s (fsOtherTD ℓ n) (fsOtherTS ℓ q)
  let ccI := mkFlat (adm_noTbl rIn haIn) sUnit (2 ^ 16)
  let ccP := mkAssoc6 sPre
  let ccC := mkFlat (tI := .bool) trivial sUnit (2 ^ 16)
  let ccR := mkFlat (tI := .unit) trivial sR (fsOtherTS ℓ q)
  let ccO := mkAssoc6 sR
  let ccF := mkFlat (tI := .prod .bool .unit) ⟨trivial, trivial⟩ sBool (2 ^ 16)
  have hDesQIn : ∀ (bs : List Bool) (qv : (fsaeadRatchetCodec ℓ Pt).Q.denote),
      (∃ t, PubQIn Pt ℓ w n t ∧ bs = BitCodec.encode t ∧ qv = (fsaeadRatchetCodec ℓ Pt).qenc t) →
      ∃ vL : (fsRatchetQL ℓ Pt).denote, assoc6Val vL = qv ∧
        bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (fsRatchetQL ℓ Pt) (adm_noTbl _ fsRatchetQL_adm)) vL ∧
        ValFitsW w (aEnc ℓ Pt) (fsRatchetQL ℓ Pt) vL ∧
        1 + (66 * bs.length + flatDesConst (fsRatchetQL ℓ Pt) + w + 16) + 104 ≤ fsOtherTD ℓ n - 3 := by
    rintro bs qv ⟨t, ht, rfl, rfl⟩
    have hbs := pubQueryFit_encode_le ht.1
    have hin := inOK_fsHB_of_le hWin hℓ hW hbs
    have hlay_eq := fsRatchetQL_layEnc t
    have hvf := valFitsW_of_layEnc_flat (fsRatchetQL ℓ Pt) _ (fsRatchetQL_flat (ℓ := ℓ) (Pt := Pt))
      (fsRatchetQLOfQ t) (by rw [hlay_eq]; exact hin.1) (natLeavesFit_fsRatchetQLOfQ t ht.2.2)
    have hdc := flatDesConst_fsRatchetQL_le (ℓ := ℓ) (Pt := Pt)
    refine ⟨fsRatchetQLOfQ t, assoc6Val_fsRatchetQLOfQ t, hlay_eq.symm, hvf, ?_⟩
    dsimp only [sessQueryMaxPub, fsOtherTD] at hbs ⊢; omega
  have hT20 : 3 + (2 ^ 20 - 3) = 2 ^ 20 := by omega
  have hTtd : 3 + (fsOtherTD ℓ n - 3) = fsOtherTD ℓ n := by unfold fsOtherTD; omega
  let xm := fsOtherXMax ℓ n q
  have hH : NatCodecHoles2RBTSum 35 w RAMMacros.none (aEnc ℓ Pt) A (PubQIn Pt ℓ w n)
      (fun _ : Unit => True) E EC R ccI ccP ccC ccR ccO ccF
      (fsFB ℓ n) (fsHB ℓ n) fsDst xm xm xm xm xm xm
      (fsRatchetDelta ℓ n q) ws Reach1 Reach2 ReachP (fsQ q) (fsQ q) x :=
    { hw0 := hw0
      hdst2 := by decide
      extOK := fsEMF_extOKOn_false ℓ Pt C encT (atomicSignalMsgParseTbl ℓ Pt w) (by decide)
      gen := fun _ _ => hgen
      xInit := ⟨XI, hXI, hXI_le⟩
      xPre := ⟨XP, hXP, fun m t _ s ht hm _ hr => hXP_le m t s ht hm hr⟩
      xCD := ⟨XC, hXC, fun m _ s b hm _ hr => hXC_le m s b hm hr⟩
      xRes := ⟨XR, hXR, fun t _ pv s y ht _ _ hr => hXR_le t pv s y ht hr⟩
      xPost := ⟨XO, hXO, fun m t _ s ht hm _ hr => hXO_le m t s ht hm hr⟩
      xFin := ⟨XF, hXF, fun m _ s b y _ hm _ hr => hXF_le m s b y hm hr⟩
      layInit := hlay hReq.1, layPre := hlay hReq.2.1, layCD := hlay hReq.2.2.1
      layRes := hlay hReq.2.2.2.1, layPost := hlay hReq.2.2.2.2.1, layFin := hlay hReq.2.2.2.2.2
      widthI := fits_hmax_fsRatchetDelta hWin hℓ hW hts0
      widthP := fits_hmax_fsRatchetDelta hWin hℓ hW le_rfl
      widthC := fits_hmax_fsRatchetDelta hWin hℓ hW hts0
      widthR := fits_hmax_fsRatchetDelta hWin hℓ hW le_rfl
      widthO := fits_hmax_fsRatchetDelta hWin hℓ hW le_rfl
      widthF := fits_hmax_fsRatchetDelta hWin hℓ hW hts0
      ΔInit := by have := hCost.1; change 2 ^ 20 + (35 * R.init.cost + xm) ≤ _; dsimp only [xm, fsRatchetDelta, fsOtherTD]; omega
      ΔPre := by have := hCost.2.1; change fsOtherTD ℓ n + (35 * R.handlePre.cost + xm) + 2 ≤ _; dsimp only [xm, fsRatchetDelta, fsOtherTD]; omega
      ΔCD := by have := hCost.2.2.1; change 2 ^ 20 + (35 * R.chDone.cost + xm) ≤ _; dsimp only [xm, fsRatchetDelta, fsOtherTD]; omega
      ΔRes := by have := hCost.2.2.2.1; change 2 ^ 20 + (35 * R.resume.cost + xm) ≤ _; dsimp only [xm, fsRatchetDelta, fsOtherTD]; omega
      ΔPost := by have := hCost.2.2.2.2.1; change fsOtherTD ℓ n + (35 * R.handlePost.cost + xm) ≤ _; dsimp only [xm, fsRatchetDelta, fsOtherTD]; omega
      ΔFin := by have := hCost.2.2.2.2.2; change 2 ^ 20 + (35 * R.finish.cost + xm) ≤ _; dsimp only [xm, fsRatchetDelta, fsOtherTD]; omega
      desInit := by
        refine ⟨fun bs v => bs = BitCodec.encode x ∧ v = x, ?_, ⟨hws_cIn1, rfl⟩, ?_⟩
        · have hb := blockAt_rc2_init_des w E EC R ccI ccP ccC ccR ccO ccF (fsFB ℓ n) (fsHB ℓ n) fsDst xm xm xm xm xm xm
          dsimp only [ccI, mkFlat, mkCC, singlePhaseCodecCode] at hb ⊢; rw [← hT20]
          exact phaseDesCode_desOK_flat hw0 hPt rIn haIn hfIn RAMMacros.none _ 1 (fsHB ℓ n) (2 ^ 20 - 3) _
            (fun bs v ⟨hbs, hv⟩ => by subst hbs; subst hv; exact ⟨hx_enc, hx_fit, by omega⟩) hb
        · rw [hws_cIn1]; exact inOK_fsHB_of_le hWin hℓ hW (hx_len.trans (by dsimp [sessQueryMaxPub]; omega))
      desPre := by
        refine ⟨fun bs qv => ∃ t, PubQIn Pt ℓ w n t ∧ bs = BitCodec.encode t ∧ qv = (fsaeadRatchetCodec ℓ Pt).qenc t, ?_, fun t ht => ?_⟩
        · have hb := blockAt_rc2_pre_des w E EC R ccI ccP ccC ccR ccO ccF (fsFB ℓ n) (fsHB ℓ n) fsDst xm xm xm xm xm xm
          dsimp only [ccP, mkAssoc6, mkCC, singlePhaseCodecCode] at hb ⊢
          have key := phaseDesAssoc6Code_desOK_flat (spec := wireSpec J) hw0 hPt _ _ _ _ _ _ fsRatchetQL_adm
            (fsRatchetQL_flat (ℓ := ℓ) (Pt := Pt)) RAMMacros.none _ 0 (fsHB ℓ n) (fsOtherTD ℓ n - 3) _ hDesQIn hb
          rwa [hTtd] at key
        · rw [hws_encQ t]; exact ⟨⟨t, ht, rfl, rfl⟩, inOK_fsHB_of_le hWin hℓ hW (pubQueryFit_encode_le ht.1)⟩
      desCD := by
        refine ⟨fun bs b => bs = [b], ?_, fun b => ?_⟩
        · have hb := blockAt_rc2_cd_des w E EC R ccI ccP ccC ccR ccO ccF (fsFB ℓ n) (fsHB ℓ n) fsDst xm xm xm xm xm xm
          dsimp only [ccC, mkFlat, mkCC, singlePhaseCodecCode] at hb ⊢; rw [← hT20]
          exact phaseDesCode_desOK_flat hw0 hPt .bool rfl rfl RAMMacros.none _ 0 (fsHB ℓ n) (2 ^ 20 - 3) _
            (fun bs b hbs => by subst hbs; exact ⟨by simp [sLayPt, layEnc], trivial, by dsimp [flatDesConst]; omega⟩) hb
        · rw [hws_cAOut b]; exact ⟨rfl, inOK_fsHB_of_le hWin hℓ hW (by dsimp [sessQueryMaxPub]; simp)⟩
      desRes := by
        refine ⟨fun bs _ => bs = [], ?_, fun y _ => ?_⟩
        · have hb := blockAt_rc2_res_des w E EC R ccI ccP ccC ccR ccO ccF (fsFB ℓ n) (fsHB ℓ n) fsDst xm xm xm xm xm xm
          dsimp only [ccR, mkFlat, mkCC, singlePhaseCodecCode] at hb ⊢; rw [← hT20]
          exact phaseDesCode_desOK_flat hw0 hPt .unit rfl rfl RAMMacros.none _ 0 (fsHB ℓ n) (2 ^ 20 - 3) _
            (fun bs ⟨⟩ hbs => by subst hbs; exact ⟨by simp [sLayPt, layEnc], trivial, by dsimp [flatDesConst]; omega⟩) hb
        · rw [hws_cIn2 y]; exact ⟨rfl, inOK_fsHB_of_le hWin hℓ hW (by simp)⟩
      desPost := by
        refine ⟨fun bs qv => ∃ t, PubQIn Pt ℓ w n t ∧ bs = BitCodec.encode t ∧ qv = (fsaeadRatchetCodec ℓ Pt).qenc t, ?_, fun t ht => ?_⟩
        · have hb := blockAt_rc2_post_des w E EC R ccI ccP ccC ccR ccO ccF (fsFB ℓ n) (fsHB ℓ n) fsDst xm xm xm xm xm xm
          dsimp only [ccO, mkAssoc6, mkCC, singlePhaseCodecCode] at hb ⊢
          have key := phaseDesAssoc6Code_desOK_flat (spec := wireSpec J) hw0 hPt _ _ _ _ _ _ fsRatchetQL_adm
            (fsRatchetQL_flat (ℓ := ℓ) (Pt := Pt)) RAMMacros.none _ 0 (fsHB ℓ n) (fsOtherTD ℓ n - 3) _ hDesQIn hb
          rwa [hTtd] at key
        · rw [hws_encQ t]; exact ⟨⟨t, ht, rfl, rfl⟩, inOK_fsHB_of_le hWin hℓ hW (pubQueryFit_encode_le ht.1)⟩
      desFin := by
        refine ⟨fun bs byv => bs = [byv.1], ?_, fun b y _ => ?_⟩
        · have hb := blockAt_rc2_fin_des w E EC R ccI ccP ccC ccR ccO ccF (fsFB ℓ n) (fsHB ℓ n) fsDst xm xm xm xm xm xm
          dsimp only [ccF, mkFlat, mkCC, singlePhaseCodecCode] at hb ⊢; rw [← hT20]
          exact phaseDesCode_desOK_flat hw0 hPt (.prod .bool .unit) rfl rfl RAMMacros.none _ 0 (fsHB ℓ n) (2 ^ 20 - 3) _
            (fun bs ⟨b, ⟨⟩⟩ hbs => by subst hbs; exact ⟨by simp [sLayPt, layEnc], ⟨trivial, trivial⟩, by dsimp [flatDesConst]; omega⟩) hb
        · rw [hws_cAOut b, hws_cIn2 y, List.append_nil]
          exact ⟨rfl, inOK_fsHB_of_le hWin hℓ hW (by dsimp [sessQueryMaxPub]; simp)⟩
      serInit := by
        have hb := blockAt_rc2_init_ser w E EC R ccI ccP ccC ccR ccO ccF (fsFB ℓ n) (fsHB ℓ n) fsDst xm xm xm xm xm xm (hlI [1] fsDst _)
        dsimp only [ccI, mkFlat, mkCC, singlePhaseCodecCode] at hb ⊢
        exact ⟨_, serNatOKP_of_nwTSerCode hw0 sUnit (fun v _ => hUnitTime v) hb, fun bs ⟨⟩ hbs => hws_cAIn bs hbs⟩
      serPre := fun m t s ht hm hr => by
        have hb := blockAt_rc2_pre_ser w E EC R ccI ccP ccC ccR ccO ccF (fsFB ℓ n) (fsHB ℓ n) fsDst xm xm xm xm xm xm (hlP [0, 1] fsDst _)
        dsimp only [ccP, mkAssoc6, mkCC, singlePhaseCodecCode] at hb ⊢
        refine ⟨fun v => match v with | .inl r => RatchetSizeOK ℓ (fsQ q) r | .inr () => True,
          _, fun r s' hg => (hPreOut m t s r s' ht hm hr hg).2, fun _ _ _ _ => trivial,
          serNatOKP_of_nwTSerCode hw0 sPre (fun _ hv => fsRatchetPreBitTSer_tS_ok hv) hb,
          fun bs r s' hg hbs => by
            rw [hbs, fsRatchetPreBitTSer_bits_inl]
            exact ⟨_, rfl, (hws_decR t _).trans (fsRatchetRTSer_decR_eq w [true] t r (hPreOut m t s r s' ht hm hr hg).1)⟩,
          fun bs ⟨⟩ _ _ _ hbs => by rw [hbs, fsRatchetPreBitTSer_bits_inr]; exact ⟨[], rfl, hws_cCh [] rfl⟩⟩
      serCD := fun _ _ _ _ _ => by
        have hb := blockAt_rc2_cd_ser w E EC R ccI ccP ccC ccR ccO ccF (fsFB ℓ n) (fsHB ℓ n) fsDst xm xm xm xm xm xm (hlC [0, 1] fsDst _)
        dsimp only [ccC, mkFlat, mkCC, singlePhaseCodecCode] at hb ⊢
        exact ⟨fun _ => True, _, fun _ _ => trivial, serNatOKP_of_nwTSerCode hw0 sUnit (fun v _ => hUnitTime v) hb,
          fun bs ⟨⟩ _ hbs => hws_cCh bs hbs⟩
      serRes := fun t pv s y ht _ hr => by
        have hb := blockAt_rc2_res_ser w E EC R ccI ccP ccC ccR ccO ccF (fsFB ℓ n) (fsHB ℓ n) fsDst xm xm xm xm xm xm (hlR [0, 1, 2] fsDst _)
        dsimp only [ccR, mkFlat, mkCC, singlePhaseCodecCode] at hb ⊢
        exact ⟨RatchetSizeOK ℓ (fsQ q), _, fun v hv => (hResOut t pv s y v ht hr hv).2,
          serNatOKP_of_nwTSerCode hw0 sR (fun _ hv => fsRatchetRTSer_tS_ok hv) hb,
          fun bs v hv hbs => by rw [hbs, hws_decR t]; exact fsRatchetRTSer_decR_eq w [] t v.1 (hResOut t pv s y v ht hr hv).1⟩
      serPost := fun m t s ht hm hr => by
        have hb := blockAt_rc2_post_ser w E EC R ccI ccP ccC ccR ccO ccF (fsFB ℓ n) (fsHB ℓ n) fsDst xm xm xm xm xm xm (hlO [0, 1] fsDst _)
        dsimp only [ccO, mkAssoc6, mkCC, singlePhaseCodecCode] at hb ⊢
        exact ⟨fun r => r = .inl none, _, fun v hv => hPostOut m t s v ht hm hr hv,
          serNatOKP_of_nwTSerCode hw0 sR (fun r hv => by subst hv; exact fsRatchetRTSer_tS_ok trivial) hb,
          fun bs v hv hbs => by rw [hbs, hPostOut m t s v ht hm hr hv, hws_decR t]; exact fsRatchetRTSer_decR_inl_none w [] t⟩
      serFin := fun _ _ _ _ _ _ _ => by
        have hb := blockAt_rc2_fin_ser w E EC R ccI ccP ccC ccR ccO ccF (fsFB ℓ n) (fsHB ℓ n) fsDst xm xm xm xm xm xm (hlF [0, 1, 2] fsDst _)
        dsimp only [ccF, mkFlat, mkCC, singlePhaseCodecCode] at hb ⊢
        exact ⟨fun _ => True, _, fun _ _ => trivial, serNatOKP_of_nwTSerCode hw0 sBool (fun v _ => hBoolTime v) hb,
          fun bs v _ hbs => by
            have hbits : sBool.bits v = [v] := by cases v <;> rfl
            rw [hbs, hbits]; exact hws_cOut v⟩
      fitsInit := hFits.1
      fitsPre := fun m t _ s ht hm _ hr => hFits.2.1 m t s ht hm hr
      fitsCD := fun m _ s b hm _ hr => hFits.2.2.1 m s b hm hr
      fitsRes := fun t _ pv s y ht _ _ hr => hFits.2.2.2.1 t pv s y ht hr
      fitsPost := fun m t _ s ht hm _ hr => hFits.2.2.2.2.1 m t s ht hm hr
      fitsFin := fun m _ s b y _ hm _ hr => hFits.2.2.2.2.2 m s b y hm hr
      reach := hReach }
  dsimp only [fsRatchet2StageRC]
  exact ⟨_, _, _, hH.toRYBT (by decide) (by omega)⟩

end Ratchet2StageCodecs

/-! ## 3. Shared parametric `HybridCosted` verification (`hReq`, `hCost`, `hX`, `hFits`, `hReach`) -/

section HybridCostedShared

/-! ### 3.1 `reSampC` / `liftC` commutation, `renameM` transfers, `cMaxE` (`hReq`), and `hCost` -/


theorem cDepth_liftE_reSampI {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (f : SampFn I) (E : TEmbed T T') (tbl : OpQTbl O T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      cDepth (liftE (reSampI I f) E tbl (noStbl (reSampI I f)) e) =
        cDepth (liftE I E tbl (noStbl I) e) := by
  intro Γ t e
  induction e with
  | op o a iha =>
    simp only [liftE]
    by_cases h : (tbl o).isSome = true
    · simp only [h, ↓reduceDIte, cDepth, iha]; rfl
    · simp only [h, Bool.false_eq_true, ↓reduceDIte, guardQ]
      split_ifs <;> simp only [cDepth, iha]
  | _ =>
    simp only [liftE, guardQ]
    try split_ifs
    all_goals
      simp only [cDepth, Comp.wk1, Comp.wk2, cDepth_renameM, *]

private theorem cDepth_liftC_noStbl_sample {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I' : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    {Γ : List (Ty S)} (s : I'.smp.Samp) (e : Expr O Γ (I'.smp.sDom s)) :
    cDepth (liftC I' E tbl (noStbl I') (.sample s e)) =
      if qFree tbl e = true then eDepth e + 1 else
        max (cDepth (liftE I' E tbl (noStbl I') e)) 2 + 1 := by
  dsimp only [liftC, noStbl]
  cases qFree tbl e <;> rfl

private theorem cDepth_liftC_noStbl_query {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I' : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    {Γ : List (Ty S)} (g : I'.Tag) (e : Expr O Γ (I'.dom g)) :
    cDepth (liftC I' E tbl (noStbl I') (.query g e)) =
      if qFree tbl e = true then eDepth e + 1 else
        max (cDepth (liftE I' E tbl (noStbl I') e)) 2 + 1 := by
  dsimp only [liftC]
  cases qFree tbl e <;> rfl

theorem cDepth_liftC_reSampC {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (f : SampFn I) (E : TEmbed T T') (tbl : OpQTbl O T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      cDepth (liftC (reSampI I f) E tbl (noStbl (reSampI I f)) (reSampC f c)) =
        cDepth (liftC I E tbl (noStbl I) c) := by
  intro Γ t c
  induction c with
  | ret e => exact cDepth_liftE_reSampI I f E tbl e
  | sample s e =>
    exact (cDepth_liftC_noStbl_sample (reSampI I f) E tbl s e).trans
      ((congrArg (fun x => if qFree tbl e = true then eDepth e + 1 else max x 2 + 1)
        (cDepth_liftE_reSampI I f E tbl e)).trans
        (cDepth_liftC_noStbl_sample I E tbl s e).symm)
  | query g e =>
    exact (cDepth_liftC_noStbl_query (reSampI I f) E tbl g e).trans
      ((congrArg (fun x => if qFree tbl e = true then eDepth e + 1 else max x 2 + 1)
        (cDepth_liftE_reSampI I f E tbl e)).trans
        (cDepth_liftC_noStbl_query I E tbl g e).symm)
  | _ =>
    simp only [reSampC, liftC]
    try split_ifs
    all_goals simp only [cDepth, Comp.wk1, cDepth_renameM, cDepth_liftE_reSampI, *]

private theorem liftRen_comp {S : Sig} {Γ₁ Γ₂ Γ₃ : List (Ty S)} {a : Ty S}
    (ξ₁ : ∀ ⦃u⦄, ReductionDsl.Var Γ₁ u → ReductionDsl.Var Γ₂ u)
    (ξ₂ : ∀ ⦃u⦄, ReductionDsl.Var Γ₂ u → ReductionDsl.Var Γ₃ u) :
    (fun ⦃_u⦄ (v : ReductionDsl.Var (a :: Γ₁) _u) =>
      ReductionDsl.liftRen ξ₂ (ReductionDsl.liftRen ξ₁ v)) =
      ReductionDsl.liftRen (fun ⦃_u⦄ v => ξ₂ (ξ₁ v)) := by
  funext u v; cases v <;> rfl

private theorem liftRen2_comp {S : Sig} {Γ₁ Γ₂ Γ₃ : List (Ty S)} {a b : Ty S}
    (ξ₁ : ∀ ⦃u⦄, ReductionDsl.Var Γ₁ u → ReductionDsl.Var Γ₂ u)
    (ξ₂ : ∀ ⦃u⦄, ReductionDsl.Var Γ₂ u → ReductionDsl.Var Γ₃ u) :
    (fun ⦃_u⦄ (v : ReductionDsl.Var (a :: b :: Γ₁) _u) =>
      ReductionDsl.liftRen (ReductionDsl.liftRen ξ₂)
        (ReductionDsl.liftRen (ReductionDsl.liftRen ξ₁) v)) =
      ReductionDsl.liftRen (ReductionDsl.liftRen (fun ⦃_u⦄ v => ξ₂ (ξ₁ v))) := by
  funext u v; cases v with | zero => rfl | succ v' => cases v' <;> rfl

private theorem expr_renameM_comp {S : Sig} {O' : Ops S} :
    ∀ {Γ₁ Γ₂ Γ₃ : List (Ty S)} {t : Ty S} (e : Expr O' Γ₁ t)
      (ξ₁ : ∀ ⦃u⦄, ReductionDsl.Var Γ₁ u → ReductionDsl.Var Γ₂ u)
      (ξ₂ : ∀ ⦃u⦄, ReductionDsl.Var Γ₂ u → ReductionDsl.Var Γ₃ u),
      (e.renameM ξ₁).renameM ξ₂ = e.renameM (fun ⦃_u⦄ v => ξ₂ (ξ₁ v)) := by
  intro Γ₁ Γ₂ Γ₃ t e
  induction e generalizing Γ₂ Γ₃ with
  | caseOpt _ _ _ ih1 ih2 ih3 =>
    intro ξ₁ ξ₂; dsimp only [Expr.renameM]; rw [ih1, ih2, ih3, liftRen_comp]
  | caseSum _ _ _ ih1 ih2 ih3 =>
    intro ξ₁ ξ₂; dsimp only [Expr.renameM]; rw [ih1, ih2, ih3, liftRen_comp, liftRen_comp]
  | letE _ _ ih1 ih2 | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 =>
    intro ξ₁ ξ₂; dsimp only [Expr.renameM]; rw [ih1, ih2, liftRen_comp]
  | foldrB _ _ _ _ ih1 ih2 ih3 =>
    intro ξ₁ ξ₂; dsimp only [Expr.renameM]; rw [ih1, ih2, ih3, liftRen2_comp]
  | _ => intros; simp only [Expr.renameM, *]

private theorem comp_renameM_congr {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} {t : Ty S} {c : Comp O I Γ t}
    {ξ₁ ξ₂ : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u}
    (h : ∀ ⦃u⦄ (v : ReductionDsl.Var Γ u), ξ₁ v = ξ₂ v) :
    c.renameM ξ₁ = c.renameM ξ₂ := by
  have heq : ξ₁ = ξ₂ := funext fun _ => funext fun v => h v
  subst heq; rfl

private theorem postE_renameM {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {o : O.Op} (q : OpQ O T' o) {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u) :
    q.postE Δ = (q.postE Γ).renameM (ReductionDsl.liftRen (ReductionDsl.liftRen ξ)) := by
  unfold OpQ.postE
  rw [expr_renameM_comp]
  refine congrArg (Expr.renameM · q.post) (funext fun _ => funext fun v => ?_)
  rcases v with _ | v
  · rfl
  · rcases v with _ | v
    · rfl
    · exact nomatch v

theorem comp_renameM_comp {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ₁ Γ₂ Γ₃ : List (Ty S)} {t : Ty S} (c : Comp O I Γ₁ t)
    (ξ₁ : ∀ ⦃u⦄, ReductionDsl.Var Γ₁ u → ReductionDsl.Var Γ₂ u)
    (ξ₂ : ∀ ⦃u⦄, ReductionDsl.Var Γ₂ u → ReductionDsl.Var Γ₃ u) :
    (c.renameM ξ₁).renameM ξ₂ = c.renameM (fun ⦃_u⦄ v => ξ₂ (ξ₁ v)) := by
  induction c generalizing Γ₂ Γ₃ with
  | ret _ | sample _ _ | query _ _ => simp only [Comp.renameM, expr_renameM_comp]
  | bind _ _ ih1 ih2 => dsimp only [Comp.renameM]; rw [ih1, ih2, liftRen_comp]
  | ite _ _ _ ih1 ih2 => dsimp only [Comp.renameM]; rw [expr_renameM_comp, ih1, ih2]
  | caseOpt _ _ _ ih1 ih2 => dsimp only [Comp.renameM]; rw [expr_renameM_comp, ih1, ih2, liftRen_comp]
  | caseSum _ _ _ ih1 ih2 => dsimp only [Comp.renameM]; rw [expr_renameM_comp, ih1, ih2, liftRen_comp, liftRen_comp]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
    dsimp only [Comp.renameM]; rw [expr_renameM_comp, ih, liftRen_comp]
  | consumeFirstM _ _ _ _ ih =>
    dsimp only [Comp.renameM]; rw [expr_renameM_comp, ih, expr_renameM_comp, liftRen_comp]
  | foldM _ _ _ _ ih => dsimp only [Comp.renameM]; rw [expr_renameM_comp, expr_renameM_comp, ih, liftRen2_comp]

theorem liftE_renameM_gen {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T') :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
      (ξ : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u),
      liftE I E tbl stbl (e.renameM ξ) = (liftE I E tbl stbl e).renameM ξ := by
  have hguard : ∀ {Γ Δ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
      (c : Comp O (withOpQ I E tbl stbl) Γ t)
      (ξ : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u),
      guardQ tbl (e.renameM ξ) (c.renameM ξ) = (guardQ tbl e c).renameM ξ := fun e c ξ => by
    unfold guardQ; rw [qFree_renameM]; split_ifs <;> rfl
  have hL1 : ∀ {Γ Δ : List (Ty S)} {a b t : Ty S} (ξ : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u)
      (c : Comp O (withOpQ I E tbl stbl) (a :: Γ) t),
      (c.renameM (ReductionDsl.liftRen ξ)).renameM (ReductionDsl.liftRen (fun ⦃_⦄ (v : ReductionDsl.Var Δ _) => (ReductionDsl.Var.succ v : ReductionDsl.Var (b :: Δ) _))) =
        (c.renameM (ReductionDsl.liftRen (fun ⦃_⦄ (v : ReductionDsl.Var Γ _) => (ReductionDsl.Var.succ v : ReductionDsl.Var (b :: Γ) _)))).renameM (ReductionDsl.liftRen (ReductionDsl.liftRen ξ)) :=
    fun ξ c => by rw [comp_renameM_comp, comp_renameM_comp]; exact comp_renameM_congr fun _ v => by cases v <;> rfl
  intro Γ Δ t e
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; rfl
  | op o a iha =>
    intro ξ; dsimp only [Expr.renameM, liftE]
    by_cases h : (tbl o).isSome = true
    · simp only [h, ↓reduceDIte, Comp.renameM, iha, postE_renameM ((tbl o).get h) ξ]; rfl
    · simp only [h, Bool.false_eq_true, ↓reduceDIte]; rw [iha, ← hguard]; rfl
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
    intro ξ; dsimp only [Expr.renameM, liftE]; rw [iha, ← hguard]; rfl
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
    intro ξ; dsimp only [Expr.renameM, liftE]; rw [iha, ← hguard]
    congr 1; dsimp only [Comp.renameM, Comp.wk1]; rw [ihb, comp_renameM_comp, comp_renameM_comp]; rfl
  | letE a b iha ihb => intro ξ; dsimp only [Expr.renameM, liftE]; rw [iha, ihb, ← hguard]; rfl
  | ite c a b ihc iha ihb =>
    intro ξ; dsimp only [Expr.renameM, liftE]; rw [ihc, ← hguard]
    congr 1; dsimp only [Comp.renameM, Comp.wk1]
    rw [iha, ihb, comp_renameM_comp, comp_renameM_comp, comp_renameM_comp, comp_renameM_comp]; rfl
  | caseOpt e n s ihe ihn ihs =>
    intro ξ; dsimp only [Expr.renameM, liftE]; rw [ihe, ← hguard]
    congr 1; dsimp only [Comp.renameM, Expr.renameM, Comp.wk1]
    rw [ihn, ihs, hL1, comp_renameM_comp, comp_renameM_comp, comp_renameM_comp]; rfl
  | caseSum e l r ihe ihl ihr =>
    intro ξ; dsimp only [Expr.renameM, liftE]; rw [ihe, ← hguard]
    congr 1; dsimp only [Comp.renameM, Expr.renameM]; rw [ihl, ihr, hL1, hL1]; rfl
  | findB K l p ihl ihp | anyB K l p ihl ihp | mapB K l p ihl ihp =>
    intro ξ; dsimp only [Expr.renameM, liftE]; rw [ihl, ← hguard]
    congr 1; dsimp only [Comp.renameM, Expr.renameM]; rw [ihp, hL1]; rfl
  | foldrB K l z f ihl ihz ihf =>
    intro ξ; dsimp only [Expr.renameM, liftE]; rw [ihl, ← hguard]
    congr 1; dsimp only [Comp.renameM, Expr.renameM, Comp.wk2]
    rw [ihz, ihf, comp_renameM_comp, comp_renameM_comp, comp_renameM_comp, comp_renameM_comp]
    congr 1; congr 1; congr 1
    exact congrArg (Comp.foldM K _ _) (comp_renameM_congr fun _ v => by cases v with | zero => rfl | succ v' => cases v' <;> rfl)
  | tset m i a ihm ihi iha =>
    intro ξ; dsimp only [Expr.renameM, liftE]; rw [ihm, ← hguard]
    congr 1; dsimp only [Comp.renameM, Comp.wk1, Comp.wk2]
    rw [ihi, iha, comp_renameM_comp, comp_renameM_comp, comp_renameM_comp, comp_renameM_comp]; rfl

theorem liftE_renameM_eq {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    {Γ Δ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
    (ξ : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u) :
    liftE I E tbl (noStbl I) (e.renameM ξ) = (liftE I E tbl (noStbl I) e).renameM ξ :=
  liftE_renameM_gen I E tbl (noStbl I) e ξ

theorem wireEval_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ Δ : List (Ty S)} {ξ : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u}
    {t : Ty S} (c : Comp O I Γ t) {ρ₁ : Env Γ} {ρ₂ : Env Δ}
    (hξ : ∀ ⦃u⦄ (v : ReductionDsl.Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) :
    wireEval (c.renameM ξ) ρ₂ = wireEval c ρ₁ :=
  ElimDynTransferBase.wireEval_renameM_eq ξ c hξ

theorem exprFitsW_renameM_iff {S : Sig} {O : Ops S} (w : ℕ)
    (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ {Γ Δ : List (Ty S)} {ξ : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u}
      {t : Ty S} (e : Expr O Γ t) {ρ₁ : Env Γ} {ρ₂ : Env Δ},
      (∀ ⦃u⦄ (v : ReductionDsl.Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) →
      (exprFitsW w enc (e.renameM ξ) ρ₂ ↔ exprFitsW w enc e ρ₁) :=
  fun {_ _ ξ _} e {_ _} hξ => ElimDynTransferBase.exprFitsW_renameM_iff w enc ξ e hξ

theorem compFitsW_renameM_iff {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I) :
    ∀ {Γ Δ : List (Ty S)} {ξ : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u}
      {t : Ty S} (c : Comp O I Γ t) {ρ₁ : Env Γ} {ρ₂ : Env Δ},
      (∀ ⦃u⦄ (v : ReductionDsl.Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) →
      (compFitsW w enc A (c.renameM ξ) ρ₂ ↔ compFitsW w enc A c ρ₁) :=
  fun {_ _ ξ _} c {_ _} hξ => ElimDynTransferBase.compFitsW_renameM_iff w enc A ξ c hξ


/-- Count of additive list-combinator branches (`findB`/`anyB`/`mapB`/`foldrB`) in `e`. -/
@[expose] def eBranches {S : Sig} {O : Ops S} : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 1
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a | _, _, .snd a
  | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a | _, _, .op _ a =>
      eBranches a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b => max (eBranches a) (eBranches b)
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      max (eBranches c) (max (eBranches a) (eBranches b))
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => eBranches a + eBranches b
  | _, _, .foldrB _ a b c => eBranches a + eBranches b + eBranches c

theorem eBranches_pos {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), 1 ≤ eBranches e := by
  intro Γ t e
  induction e <;> simp only [eBranches] <;> omega

/-- Max of `eBranches` across all embedded expressions in `c`. -/
@[expose] def cBranches {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => eBranches e
  | _, _, .bind c k => max (cBranches c) (cBranches k)
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      max (eBranches b) (max (cBranches c) (cBranches d))
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
      max (eBranches e) (cBranches b)
  | _, _, .consumeFirstM _ l p m => max (eBranches l) (max (cBranches p) (eBranches m))
  | _, _, .foldM _ l z f => max (eBranches l) (max (eBranches z) (cBranches f))

private theorem max_add_mul_le {k D a₁ b₁ a₂ b₂ x y : ℕ}
    (h1 : x ≤ k * a₁ + D * b₁) (h2 : y ≤ k * a₂ + D * b₂) :
    max x y ≤ k * max a₁ a₂ + D * max b₁ b₂ :=
  Nat.max_le.mpr
    ⟨h1.trans (Nat.add_le_add (Nat.mul_le_mul_left k (Nat.le_max_left ..))
        (Nat.mul_le_mul_left D (Nat.le_max_left ..))),
     h2.trans (Nat.add_le_add (Nat.mul_le_mul_left k (Nat.le_max_right ..))
        (Nat.mul_le_mul_left D (Nat.le_max_right ..)))⟩

private theorem max_add_mul1_le {D a₁ b₁ a₂ b₂ x y : ℕ}
    (h1 : x ≤ a₁ + D * b₁) (h2 : y ≤ a₂ + D * b₂) :
    max x y ≤ max a₁ a₂ + D * max b₁ b₂ := by
  simpa [Nat.one_mul] using max_add_mul_le (k := 1)
    (by simpa [Nat.one_mul] using h1) (by simpa [Nat.one_mul] using h2)

theorem eDepth_compilePureExpr_le_branches {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) {D : ℕ}
    (hOp : ∀ o, eDepth (M.opMacro o) ≤ D) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      eDepth (compilePureExpr M e) ≤ eDepth e + D * eBranches e := by
  intro _ _ e; induction e with
  | op o a iha =>
    have := hOp o; have := Nat.mul_le_mul_left D (eBranches_pos a)
    simp only [compilePureExpr, eDepth, eBranches, Expr.wkTop1, eDepth_renameM, Nat.mul_one] at *
    omega
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb | letE _ _ iha ihb =>
    have := max_add_mul1_le iha ihb
    simp only [compilePureExpr, eDepth, eBranches] at *; omega
  | ite _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb
  | tset _ _ _ ihc iha ihb =>
    have := max_add_mul1_le ihc (max_add_mul1_le iha ihb)
    simp only [compilePureExpr, eDepth, eBranches] at *; omega
  | _ => simp only [compilePureExpr, eDepth, eBranches, Nat.mul_one, Nat.mul_add]; omega

theorem cDepth_compilePureComp_le_branches {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) {D : ℕ}
    (hOp : ∀ o, eDepth (M.opMacro o) ≤ D)
    (hSamp : ∀ s, cDepth (M.sampMacro s) ≤ D)
    (hQuery : ∀ g, cDepth (M.queryMacro g) ≤ D) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      cDepth (compilePureComp M c) ≤ 2 * cDepth c + D * cBranches c := by
  have he : ∀ {Γ₀ : List (Ty S₁)} {t₀ : Ty S₁} (e : Expr O₁ Γ₀ t₀),
      eDepth (compilePureExpr M e) ≤ 2 * eDepth e + D * eBranches e :=
    fun e => by have := eDepth_compilePureExpr_le_branches M hOp e; omega
  intro _ _ c; induction c with
  | ret e => have := he e; simp only [compilePureComp, cDepth, cBranches]; omega
  | bind _ _ ihc ihk =>
    have := max_add_mul_le ihc ihk; simp only [compilePureComp, cDepth, cBranches]; omega
  | sample s e =>
    have := eDepth_compilePureExpr_le_branches M hOp e; have := hSamp s
    have := Nat.mul_le_mul_left D (eBranches_pos e)
    simp only [compilePureComp, cDepth, cBranches, compWkTop1, cDepth_renameM, Nat.mul_one] at *
    omega
  | query g e =>
    have := eDepth_compilePureExpr_le_branches M hOp e; have := hQuery g
    have := Nat.mul_le_mul_left D (eBranches_pos e)
    simp only [compilePureComp, cDepth, cBranches, compWkTop1, cDepth_renameM, Nat.mul_one] at *
    omega
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
    have := max_add_mul_le (he b) (max_add_mul_le ihc ihd)
    simp only [compilePureComp, cDepth, cBranches]; omega
  | iter _ e _ ihb | findM _ e _ ihb | anyM _ e _ ihb | mapM _ e _ ihb =>
    have := max_add_mul_le (he e) ihb; simp only [compilePureComp, cDepth, cBranches]; omega
  | consumeFirstM _ l _ m ihp =>
    have := max_add_mul_le (he l) (max_add_mul_le ihp (he m))
    simp only [compilePureComp, cDepth, cBranches]; omega
  | foldM _ l z _ ihf =>
    have := max_add_mul_le (he l) (max_add_mul_le (he z) ihf)
    simp only [compilePureComp, cDepth, cBranches]; omega

/-! ### 3.2 `hCost`, `hReq ≤ 2 ^ 14`, width headroom, and `XQ` / `compSz` site bounds -/

theorem cost_inlR {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (r : RestQ S T) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), (Comp.inlR I r c).cost = c.cost :=
  ElimDynTransferBase.cost_inlR I r

theorem cost_inlR_liftC_reSampC {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (f : SampFn I) (E : TEmbed T T') (tbl : OpQTbl O T')
    (r : RestQ S T') {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    (Comp.inlR (withOpQ (reSampI I f) E tbl (noStbl (reSampI I f))) r
      (liftC (reSampI I f) E tbl (noStbl (reSampI I f)) (reSampC f c))).cost =
      (liftC I E tbl (noStbl I) c).cost := by
  rw [cost_inlR, liftC_reSampC_cost]

private theorem fsTbl_inl_isSome_false {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T') (o) :
    (fsTbl ℓ Pt pe C encT (.inl o)).isSome = false := rfl

private theorem fsTbl_ptEnc_isSome {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    (fsTbl ℓ Pt pe C encT (.inr (.inl .ptEncPk))).isSome = true := rfl

private theorem postC_fsTbl_ptEnc {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    postC (fsTbl ℓ Pt pe C encT) (.inr (.inl .ptEncPk)) = 1 := rfl

private theorem ovE_eqFig8PubAd_le {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    ovE (fsTbl ℓ Pt pe C encT)
      (eqFig8PubAdExpr ℓ Pt C encT (Γ := [.prod fig8PubAdT fig8PubAdT])
        (.fst (.var .zero)) (.snd (.var .zero))) ≤ 60 := by
  simp [eqFig8PubAdExpr, optPtEqExpr, eqLpubExpr, optBytesEqExpr, opPure, opPtEncPk, ovE, qFree,
    fsTbl_inl_isSome_false C encT pe, fsTbl_ptEnc_isSome C encT pe, postC_fsTbl_ptEnc C encT pe]

private theorem ovC_sampleIdealComp_le {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'} {I : Iface (atomicSig ℓ Pt) T}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (sampU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif),
      Comp (atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (hU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif),
      ovC (fsTbl ℓ Pt pe C encT) (sampU (Γ := Γ) b) = 0) :
    ovC (fsTbl ℓ Pt pe C encT) (sampleIdealComp ℓ Pt C encT sampU) ≤ 2500 := by
  have hret :
      ovE (fsTbl ℓ Pt pe C encT)
        (let a : Expr (atomicFsOps ℓ Pt C encT) [U64, B 32, slotAdT] slotAdT :=
          .var (.succ (.succ .zero))
         let hdr := lHeaderExpr ℓ Pt C encT a
         let ser := .letE (.pair hdr (.var (.succ .zero)))
           (exprWkTop1 ℓ Pt C encT (signalEncodeSerOnlyExpr ℓ Pt C encT))
         .pair (.pair ser (.var .zero)) (saltOfSlotAdExpr ℓ Pt C encT a)) ≤ 2500 := by
    refine (ovE_le_nine_mul_size (postC_fsTbl C encT pe) rfl).trans ?_
    have hhdr := lHeaderExpr_size C ℓ encT (Γ := [U64, B 32, slotAdT])
      (.var (.succ (.succ .zero)))
    have hser := signalEncodeSerOnlyExpr_size C ℓ encT
    have hsalt := saltOfSlotAdExpr_size C ℓ encT (Γ := [U64, B 32, slotAdT])
      (.var (.succ (.succ .zero)))
    simp only [Expr.size] at hhdr hsalt
    simp only [Expr.size, exprWkTop1_size]
    omega
  dsimp only [sampleIdealComp, sampleU64Comp]
  simp only [ovC, ovG, qFree, opPure, fsTbl_inl_isSome_false C encT pe, hU, Bool.not_false,
    Bool.and_self, ↓reduceIte, Nat.zero_add]
  exact hret

private theorem hybOpMacro_ovE_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T') (o) :
    ovE (fsTbl ℓ Pt pe C encT) (hybOpMacro (Pt := Pt) C ℓ encT idOf o) + 3 ≤ 4 * hybOpCU o := by
  have hsz := hybOpMacro_size_le (Pt := Pt) C ℓ encT idOf o
  have hlf : loopFreeE (hybOpMacro (Pt := Pt) C ℓ encT idOf o) = true := by
    rcases o with ⟨⟩ | (_ | _ | _ | _ | _ | _ | _) <;> rfl
  have h9 := ovE_le_nine_mul_size (postC_fsTbl C encT pe) hlf
  rcases o with ⟨⟩ | (_ | _ | _ | _ | _ | _ | _)
  · have hcg := chainGenExpr_size C ℓ encT (Γ := [.prod .nat BV256]) (.snd (.var .zero))
    dsimp only [hybOpMacro, Ops.sum, Sum.elim, CryptoGames.PRG.Costed.prgOps, mapTy,
      hybBaseTy] at h9 ⊢
    simp only [Expr.size] at hcg h9
    dsimp only [hybOpCU]; omega
  · dsimp only [hybOpCU]; omega
  · dsimp only [hybOpCU]; omega
  · simp [hybOpMacro, hybOpCU, ovE]
  · exact (Nat.add_le_add_right (ovE_eqFig8PubAd_le C encT pe) 3).trans (by dsimp [hybOpCU]; omega)
  · simp [hybOpMacro, eqPlainExpr, opPure, hybOpCU, ovE, qFree, fsTbl_inl_isSome_false C encT pe]
  · simp [hybOpMacro, eqWireSaltCtExpr, opPure, hybOpCU, ovE, qFree,
      fsTbl_inl_isSome_false C encT pe]
  · simp [hybOpMacro, hybOpCU, ovE]

private theorem hybOpMacro_lift_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'}
    {I : Iface (atomicSig ℓ Pt) T} (E : TEmbed T T') (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (hℓ : ℓ < 10 ^ 6) (o) :
    (liftE I E (fsTbl ℓ Pt pe C encT) (noStbl I) (hybOpMacro (Pt := Pt) C ℓ encT idOf o)).cost +
      3 ≤ 5 * hybOpCU o := by
  have hc := hybOpMacro_cost_le (Pt := Pt) C ℓ encT idOf hℓ o
  have hl := liftE_cost_le_add (I := I) (E := E) (tbl := fsTbl ℓ Pt pe C encT) (stbl := noStbl I)
    (hybOpMacro (Pt := Pt) C ℓ encT idOf o)
  have hov := hybOpMacro_ovE_le C encT idOf pe o
  omega

private theorem prgSampMacro_lift_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hℓ : ℓ < 10 ^ 6) (s) :
    (liftC (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT)
      (noStbl (coinOnlyBaseIface ℓ Pt))
      ((prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s)).cost + 2 ≤ 5 * prgSC s := by
  have hc := prgSampMacro_cost_le (Pt := Pt) C ℓ encT idOf hℓ s
  have hl := liftC_cost_le_add (I := coinOnlyBaseIface ℓ Pt) (E := coinEmb (sessPrimSpec ℓ Pt))
    (tbl := fsTblCoin ℓ Pt C encT) (stbl := noStbl (coinOnlyBaseIface ℓ Pt))
    ((prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s)
  rcases s with (e | u) | (_ | N | (_ | _))
  · exact nomatch e
  · cases u
    have hov := ovC_sampleIdealComp_le (I := coinOnlyBaseIface ℓ Pt) C encT
      (primEmbR (sessPrimSpec ℓ Pt))
      (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (UniformSamplerTag.base b) .unit)
      (fun _ => rfl)
    have hl' := hl.trans (Nat.add_le_add_left hov _)
    dsimp only [prgSC] at hc ⊢; omega
  · change _ ≤ _ + 0 at hl; omega
  · change _ ≤ _ + 0 at hl; omega
  · change _ ≤ _ + 0 at hl; omega
  · change _ ≤ _ + 0 at hl; omega

private theorem multiSampMacro_lift_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hℓ : ℓ < 10 ^ 6) (s) :
    (liftC (slotOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIface ℓ Pt))
      ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s)).cost + 2 ≤ 5 * multiSC s := by
  have hc := multiSampMacro_cost_le (Pt := Pt) C ℓ encT idOf hℓ s
  have hl := liftC_cost_le_add (I := slotOtccaTargetIface ℓ Pt)
    (E := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
    (tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
    (stbl := noStbl (slotOtccaTargetIface ℓ Pt))
    ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s)
  rcases s with u | (_ | N | (_ | _))
  · cases u
    have hov := ovC_sampleIdealComp_le (I := slotOtccaTargetIface ℓ Pt) C encT
      (TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit)
      (fun _ => rfl)
    have hl' := hl.trans (Nat.add_le_add_left hov _)
    dsimp only [multiSC] at hc ⊢; omega
  · change _ ≤ _ + 0 at hl; omega
  · change _ ≤ _ + 0 at hl; omega
  · change _ ≤ _ + 0 at hl; omega
  · change _ ≤ _ + 0 at hl; omega

private theorem multiQueryMacro_lift_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hℓ : ℓ < 10 ^ 6) (g) :
    (liftC (slotOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIface ℓ Pt))
      ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro g)).cost + 2 ≤ 5 * multiQC g := by
  have hc := multiQueryMacro_cost_le (Pt := Pt) C ℓ encT idOf hℓ g
  have hl := liftC_cost_le_add (I := slotOtccaTargetIface ℓ Pt)
    (E := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
    (tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
    (stbl := noStbl (slotOtccaTargetIface ℓ Pt))
    ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro g)
  have hov : ovC (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro g) = 0 := by cases g <;> rfl
  omega

private theorem cost_liftC_castHandlePre {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T')
    (tbl : OpQTbl O T') {σ π ch Q₁ R₁ Q₂ R₂ : Ty S} (hQ : Q₁ = Q₂) (hR : R₁ = R₂)
    (c : Comp O I [σ, Q₁] (.sum (.prod R₁ σ) (.prod ch (.prod π σ)))) :
    (liftC I E tbl (noStbl I) (castHandlePre hQ hR c)).cost = (liftC I E tbl (noStbl I) c).cost := by
  cases hQ; cases hR; rfl

private theorem cost_liftC_castResume {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T')
    (tbl : OpQTbl O T') {σ π rIn2 R₁ R₂ : Ty S} (hR : R₁ = R₂)
    (c : Comp O I [σ, π, rIn2] (.prod R₁ σ)) :
    (liftC I E tbl (noStbl I) (castResume hR c)).cost = (liftC I E tbl (noStbl I) c).cost := by
  cases hR; rfl

private theorem cost_liftC_castHandle {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T')
    (tbl : OpQTbl O T') {σ Q₁ R₁ Q₂ R₂ : Ty S} (hQ : Q₁ = Q₂) (hR : R₁ = R₂)
    (c : Comp O I [σ, Q₁] (.prod R₁ σ)) :
    (liftC I E tbl (noStbl I) (castHandle hQ hR c)).cost = (liftC I E tbl (noStbl I) c).cost := by
  cases hQ; cases hR; rfl

private theorem cDepth_castHandlePre {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I : Iface S T} {σ π ch Q₁ R₁ Q₂ R₂ : Ty S} (hQ : Q₁ = Q₂) (hR : R₁ = R₂)
    (c : Comp O I [σ, Q₁] (.sum (.prod R₁ σ) (.prod ch (.prod π σ)))) :
    cDepth (castHandlePre hQ hR c) = cDepth c := by cases hQ; cases hR; rfl

private theorem cDepth_castResume {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I : Iface S T} {σ π rIn2 R₁ R₂ : Ty S} (hR : R₁ = R₂)
    (c : Comp O I [σ, π, rIn2] (.prod R₁ σ)) :
    cDepth (castResume hR c) = cDepth c := by cases hR; rfl

private theorem cDepth_castHandle {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I : Iface S T} {σ Q₁ R₁ Q₂ R₂ : Ty S} (hQ : Q₁ = Q₂) (hR : R₁ = R₂)
    (c : Comp O I [σ, Q₁] (.prod R₁ σ)) :
    cDepth (castHandle hQ hR c) = cDepth c := by cases hQ; cases hR; rfl

private theorem prgRed_phase_costs_of_fin {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (hw : 0 < w) (hℓ : ℓ < 10 ^ 6) {m : ℕ} (hm : m ≤ 2 * (fsQ q + maxForwardJumps + 1))
    (fin : Comp (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
      (Computational.Proofs.ReductionDsl.FsAtomicBounds.PrgRedZeroIface' C ℓ encT)
      [CryptoGames.FSAEAD.Thm5.Costed.stTy, .bool, .unit] .bool)
    (hQ : mapTy (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
      CryptoGames.FSAEAD.Costed.ratchetCodec.Q = (fsaeadRatchetCodec ℓ Pt).Q)
    (hR : mapTy (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
      CryptoGames.FSAEAD.Costed.ratchetCodec.R = (fsaeadRatchetCodec ℓ Pt).R)
    (hfClean : cleanC fin = true)
    (hfCost : compCostBound hybOpCU prgSC Empty.elim fin ≤ 100) :
    let P₀ := CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps m
    let R₀ : TwoStageCostedReduction _ _ _ CryptoGames.FSAEAD.Costed.ratchetCodec
      (.prod (CryptoGames.FSAEAD.Costed.bt .ss) (CryptoGames.FSAEAD.Costed.bt .rs))
      .unit .bool .unit .unit .bool :=
      { σ := CryptoGames.FSAEAD.Thm5.Costed.stTy, π := .unit, init := P₀.init,
        handlePre := P₀.handlePre, chDone := P₀.chDone, resume := P₀.resume,
        handlePost := P₀.handlePost, finish := fin }
    let RL := fsLiftCoin2R ℓ Pt C encT w hw
      (reSampR2 (fsSampFn ℓ Pt w hw)
        (compilePureTwoStageRed (fsaeadRatchetCodec ℓ Pt)
          (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) R₀ hQ hR))
    RL.init.cost ≤ 5 * (500 + fsQ q) ∧ RL.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) ∧
    RL.chDone.cost ≤ 50 ∧ RL.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) ∧
    RL.handlePost.cost ≤ 100 ∧ RL.finish.cost ≤ 500 := by
  have hmfj : maxForwardJumps = 25000 := rfl
  have hm2 : m / 2 ≤ fsQ q + 25002 := by omega
  have hbJ := Computational.Proofs.ReductionDsl.FsAtomicBounds.bits_le_qR_add_15 hm2
  have hb0 : ReductionDsl.bits 0 = 1 := rfl
  let I₀' := Iface.withSamp
    (CryptoGames.PRG.Costed.prgIface (Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ))
    (CryptoGames.OTCCA.Costed.idealSamplers (.prod .nat (.base .ad)) (.base .ct)
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
  have hh := hybHandlePreC_cost_le (Pt := Pt) C ℓ encT idOf (I₀ := I₀') (sC := prgSC)
    (qC := Empty.elim) (by dsimp [prgSC]; omega) (by dsimp [prgSC]; omega) (mSlot := 0) hm2
    (Nat.zero_le _) (isLookaheadHop m)
    (fun {Δ} ia => Comp.sample (O := Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
      (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.PrgRedZeroIface' C ℓ encT)
      (Sum.inl (Sum.inr ()) : (Empty ⊕ Unit) ⊕ UniformSamplerTag Bool) ia)
    none none (fun ia => by
      change exprCostBoundUB hybOpCU ia + 2190000 ≤ exprCostBoundUB hybOpCU ia + 2500000; omega)
    trivial trivial
  have hr := hybResumeC_cost_le (Pt := Pt) C ℓ encT idOf (I₀ := I₀') (sC := prgSC)
    (qC := Empty.elim) (by dsimp [prgSC]; omega) (fsQ q) (isLookaheadHop m)
  intro P₀ R₀ RL
  have h5 : ∀ {Γ t} (c : Comp _ _ Γ t), cleanC c = true →
      (liftC (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT)
        (noStbl (coinOnlyBaseIface ℓ Pt))
        (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) c)).cost ≤
      5 * compCostBound hybOpCU prgSC Empty.elim c := fun c hc =>
    liftC_compilePureComp_cost_le5 _ _ _ _ _ _ (hybOpMacro_cost_le C ℓ encT idOf hℓ)
      (hybOpMacro_lift_le C encT idOf _ (primEmbR (sessPrimSpec ℓ Pt)) hℓ)
      (prgSampMacro_lift_le C encT idOf hℓ) (fun e => nomatch e) hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (cost_inlR_liftC_reSampC ..).trans_le ((h5 _ rfl).trans (Nat.mul_le_mul_left 5 ?_))
    dsimp only [R₀, P₀, CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg,
      CryptoGames.FSAEAD.Thm5.Costed.initHSE, CryptoGames.FSAEAD.Thm5.Costed.mkHS,
      Expr.v0, Expr.v1, compCostBound, exprCostBound, prgSC]; simp only [hb0]; omega
  · exact (cost_inlR_liftC_reSampC ..).trans_le ((cost_liftC_castHandlePre _ _ _ hQ hR _).trans_le
      ((h5 _ rfl).trans (Nat.mul_le_mul_left 5 hh)))
  · refine (cost_inlR_liftC_reSampC ..).trans_le ((h5 _ rfl).trans ?_)
    have : compCostBound hybOpCU prgSC Empty.elim R₀.chDone ≤ 10 := by
      dsimp only [R₀, P₀, CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg,
        CryptoGames.FSAEAD.Thm5.Costed.hybChDoneC, compCostBound, exprCostBound]; omega
    omega
  · exact (cost_inlR_liftC_reSampC ..).trans_le ((cost_liftC_castResume _ _ _ hR _).trans_le
      ((h5 _ rfl).trans (Nat.mul_le_mul_left 5 hr)))
  · refine (cost_inlR_liftC_reSampC ..).trans_le ((cost_liftC_castHandle _ _ _ hQ hR _).trans_le
      ((h5 _ rfl).trans ?_))
    have : compCostBound hybOpCU prgSC Empty.elim R₀.handlePost ≤ 20 := by
      dsimp only [R₀, P₀, CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg,
        CryptoGames.FSAEAD.Thm5.Costed.hybHandlePostC, Expr.v0, compCostBound, exprCostBound]; omega
    omega
  · exact (cost_inlR_liftC_reSampC ..).trans_le ((h5 _ hfClean).trans (Nat.mul_le_mul_left 5 hfCost))

private theorem multiRed_phase_costs_of_fin {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (hw : 0 < w) (hℓ : ℓ < 10 ^ 6) (la : Bool)
    (fin : Comp (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
      (Computational.Proofs.ReductionDsl.FsAtomicBounds.MultiRedIface' C ℓ encT)
      [CryptoGames.FSAEAD.Thm5.Costed.stTy, .bool, .unit] .bool)
    (hQ : mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
      CryptoGames.FSAEAD.Costed.ratchetCodec.Q = (fsaeadRatchetCodec ℓ Pt).Q)
    (hR : mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
      CryptoGames.FSAEAD.Costed.ratchetCodec.R = (fsaeadRatchetCodec ℓ Pt).R)
    (hfClean : cleanC fin = true)
    (hfCost : compCostBound hybOpCU multiSC multiQC fin ≤ 100) :
    let P₀ := CryptoGames.FSAEAD.Thm5.Costed.multiRedProg
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps
      (if la then fsQ q + (maxForwardJumps + 1) else fsQ q) la
    let R₀ : TwoStageCostedReduction _ _ _ CryptoGames.FSAEAD.Costed.ratchetCodec
      .unit .unit .bool .unit .unit .bool :=
      { σ := CryptoGames.FSAEAD.Thm5.Costed.stTy, π := .unit, init := P₀.init,
        handlePre := P₀.handlePre, chDone := P₀.chDone, resume := P₀.resume,
        handlePost := P₀.handlePost, finish := fin }
    let RL := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
      (reSampR2 (fsSampFn ℓ Pt w hw)
        (compilePureTwoStageRed (fsaeadRatchetCodec ℓ Pt)
          (multiMacroBundle (Pt := Pt) C ℓ encT idOf) R₀ hQ hR))
    RL.init.cost ≤ 5 * (500 + fsQ q) ∧ RL.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) ∧
    RL.chDone.cost ≤ 50 ∧ RL.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) ∧
    RL.handlePost.cost ≤ 100 ∧ RL.finish.cost ≤ 500 := by
  have hmfj : maxForwardJumps = 25000 := rfl
  have hN : (if la then fsQ q + (maxForwardJumps + 1) else fsQ q) ≤ fsQ q + 25002 := by
    split_ifs <;> omega
  have hb0 : ReductionDsl.bits 0 = 1 := rfl
  let I₀' := CryptoGames.OTCCA.Costed.otccaIface
    (S := Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ)
    (.prod .nat (.base .ad)) (.base .msg) (.base .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1
  have hh := hybHandlePreC_cost_le (Pt := Pt) C ℓ encT idOf (I₀ := I₀') (sC := multiSC)
    (qC := multiQC) (by dsimp [multiSC]; omega) (by dsimp [multiSC]; omega) hN hN la
    (fun {Δ} ia => Comp.sample (O := Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
      (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.MultiRedIface' C ℓ encT)
      (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) ia)
    (some (CryptoGames.FSAEAD.Thm5.Costed.otSpecialEncC
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
    (some (CryptoGames.FSAEAD.Thm5.Costed.otSpecialDecC
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
    (fun ia => by
      change exprCostBoundUB hybOpCU ia + 2190000 ≤ exprCostBoundUB hybOpCU ia + 2500000; omega)
    (fun _ => by
      dsimp only [I₀', CryptoGames.FSAEAD.Thm5.Costed.otSpecialEncC,
        CryptoGames.FSAEAD.Thm5.Costed.callC,
        Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps',
        Computational.Proofs.ReductionDsl.FsAtomicBounds.MultiRedIface',
        Ops.sum, CryptoGames.PRG.Costed.prgOps, CryptoGames.OTCCA.Costed.otccaOps,
        CryptoGames.OTCCA.Costed.otccaIface, Iface.withSamp, Expr.v0, Expr.v1,
        compCostBoundUB, exprCostBoundUB, multiSC, multiQC]; omega)
    (fun x => by
      change exprCostBoundUB hybOpCU x + 63000 ≤ exprCostBoundUB hybOpCU x + 70000; omega)
  have hr := hybResumeC_cost_le (Pt := Pt) C ℓ encT idOf (I₀ := I₀') (sC := multiSC)
    (qC := multiQC) (by dsimp [multiSC]; omega) (fsQ q) la
  intro P₀ R₀ RL
  have h5 : ∀ {Γ t} (c : Comp _ _ Γ t), cleanC c = true →
      (liftC (slotOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
        (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIface ℓ Pt))
        (compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf) c)).cost ≤
      5 * compCostBound hybOpCU multiSC multiQC c := fun c hc =>
    liftC_compilePureComp_cost_le5 _ _ _ _ _ _ (hybOpMacro_cost_le C ℓ encT idOf hℓ)
      (hybOpMacro_lift_le C encT idOf _ (TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)) hℓ)
      (multiSampMacro_lift_le C encT idOf hℓ) (multiQueryMacro_lift_le C encT idOf hℓ) hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (cost_inlR_liftC_reSampC ..).trans_le ((h5 _ rfl).trans (Nat.mul_le_mul_left 5 ?_))
    dsimp only [R₀, P₀, CryptoGames.FSAEAD.Thm5.Costed.multiRedProg,
      CryptoGames.FSAEAD.Thm5.Costed.initHSE, CryptoGames.FSAEAD.Thm5.Costed.mkHS,
      Expr.v0, compCostBound, exprCostBound, multiSC]; simp only [hb0]; omega
  · exact (cost_inlR_liftC_reSampC ..).trans_le ((cost_liftC_castHandlePre _ _ _ hQ hR _).trans_le
      ((h5 _ rfl).trans (Nat.mul_le_mul_left 5 hh)))
  · refine (cost_inlR_liftC_reSampC ..).trans_le ((h5 _ rfl).trans ?_)
    have : compCostBound hybOpCU multiSC multiQC R₀.chDone ≤ 10 := by
      dsimp only [R₀, P₀, CryptoGames.FSAEAD.Thm5.Costed.multiRedProg,
        CryptoGames.FSAEAD.Thm5.Costed.hybChDoneC, compCostBound, exprCostBound]; omega
    omega
  · exact (cost_inlR_liftC_reSampC ..).trans_le ((cost_liftC_castResume _ _ _ hR _).trans_le
      ((h5 _ rfl).trans (Nat.mul_le_mul_left 5 hr)))
  · refine (cost_inlR_liftC_reSampC ..).trans_le ((cost_liftC_castHandle _ _ _ hQ hR _).trans_le
      ((h5 _ rfl).trans ?_))
    have : compCostBound hybOpCU multiSC multiQC R₀.handlePost ≤ 20 := by
      dsimp only [R₀, P₀, CryptoGames.FSAEAD.Thm5.Costed.multiRedProg,
        CryptoGames.FSAEAD.Thm5.Costed.hybHandlePostC, Expr.v0, compCostBound, exprCostBound]; omega
    omega
  · exact (cost_inlR_liftC_reSampC ..).trans_le ((h5 _ hfClean).trans (Nat.mul_le_mul_left 5 hfCost))

theorem fsTbl_postE_eDepth_le {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    ∀ o (h : (fsTbl ℓ Pt pe C encT o).isSome = true) Γ,
      eDepth (((fsTbl ℓ Pt pe C encT o).get h).postE Γ) ≤ 2 := by
  rintro (o₁ | (⟨⟩ | o₃)) h Γ
  · exact nomatch h
  · unfold OpQ.postE; rw [eDepth_renameM]
    dsimp only [fsTbl, ReductionDsl.OpQuerySess.OpQTbl.sum, ReductionDsl.OpQuerySess.ptEncTbl,
      Option.map, Option.get, Expr.inlOps, Expr.inrOps, eDepth]; omega
  · cases o₃ <;> (
      unfold OpQ.postE; rw [eDepth_renameM]
      dsimp only [fsTbl, ReductionDsl.OpQuerySess.OpQTbl.sum, ReductionDsl.OpQuerySess.symTbl,
        Option.map, Option.get, Expr.inlOps, Expr.inrOps, eDepth]; omega)

private theorem aeadK_eDepth_le {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    eDepth (aeadKEncExpr ℓ Pt C encT idOf) ≤ 25 ∧
    eDepth (aeadKDecExpr ℓ Pt C encT idOf) ≤ 25 := by
  have hr : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (y : Expr (atomicFsOps ℓ Pt C encT) Γ (.opt (B 32))),
      eDepth (Expr.renameM (Δ := B 32 :: Γ) (fun ⦃_⦄ v => ReductionDsl.Var.succ v) y) = eDepth y :=
    fun y => eDepth_renameM y _
  refine ⟨by dsimp only [aeadKEncExpr, saltOfSlotAdExpr, pkLitExpr, idKeyLitExpr, opPure, opPtEncPk,
      opSym, eDepth]; omega, ?_⟩
  dsimp only [aeadKDecExpr, eqWireSignalHdrExpr, lHeaderExpr, optBytesEqExpr, pkLitExpr,
    idKeyLitExpr, opPure, opPtEncPk, opSym, eDepth]
  simp only [hr, eDepth]; omega

private theorem signalEncodeSerOnlyExpr_eDepth_le {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (encT : Pt → PublicKey) :
    eDepth (signalEncodeSerOnlyExpr ℓ Pt C encT) ≤ 20 := by
  dsimp only [signalEncodeSerOnlyExpr, idKeyLitExpr, opPure, opSym, eDepth]; omega

private theorem hybOpMacro_eDepth_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (o) :
    eDepth (hybOpMacro (Pt := Pt) C ℓ encT idOf o) ≤ 35 := by
  have ⟨hkE, hkD⟩ := aeadK_eDepth_le (ℓ := ℓ) (Pt := Pt) C encT idOf
  rcases o with ⟨⟩ | (_ | _ | _ | _ | _ | _ | _)
  · dsimp only [hybOpMacro, chainGenExpr, opPure, opSym, eDepth]; omega
  · dsimp only [hybOpMacro]; unfold aeadREncExpr
    dsimp only [saltOfSlotAdExpr, opPure, opSym, exprWkTop1, eDepth]
    erw [eDepth_renameM (aeadKEncExpr ℓ Pt C encT idOf)]; omega
  · dsimp only [hybOpMacro]; unfold aeadRDecExpr
    dsimp only [saltOfSlotAdExpr, opPure, opSym, exprWkTop1, eDepth]
    erw [eDepth_renameM (aeadKDecExpr ℓ Pt C encT idOf)]; omega
  · dsimp only [hybOpMacro, eDepth]; omega
  · have hr : ∀ {Δ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
        (z : Expr (atomicFsOps ℓ Pt C encT) Δ b),
        eDepth (Expr.renameM (Δ := a :: Δ) (fun ⦃_⦄ v => ReductionDsl.Var.succ v) z) = eDepth z :=
      fun z => eDepth_renameM z _
    dsimp only [hybOpMacro, eqFig8PubAdExpr, optPtEqExpr, eqLpubExpr, optBytesEqExpr,
      opPure, opPtEncPk, eDepth]
    simp only [hr, eDepth]; omega
  · dsimp only [hybOpMacro, eqPlainExpr, opPure, eDepth]; omega
  · dsimp only [hybOpMacro, eqWireSaltCtExpr, opPure, eDepth]; omega
  · dsimp only [hybOpMacro, eDepth]; omega

private theorem sampleIdealComp_cDepth_le {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (encT : Pt → PublicKey) {ι : Type} {T : OracleSpec.{0, 0} ι}
    {J : Iface (atomicSig ℓ Pt) T}
    (sampU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : ReductionDsl.AtomicBaseUnif),
      Comp (atomicFsOps ℓ Pt C encT) J Γ (.base b.sort))
    (hsamp : ∀ {Γ} b, cDepth (sampU (Γ := Γ) b) ≤ 3) :
    cDepth (sampleIdealComp ℓ Pt C encT (I := J) sampU) ≤ 35 := by
  have hsE := signalEncodeSerOnlyExpr_eDepth_le (ℓ := ℓ) (Pt := Pt) C encT
  have h128 := hsamp (Γ := [B 32, slotAdT (ℓ := ℓ) (Pt := Pt)]) .bv128
  unfold sampleIdealComp
  dsimp only [sampleU64Comp, lHeaderExpr, saltOfSlotAdExpr, pkLitExpr, opPure, opPtEncPk,
    cDepth, eDepth]
  rw [show ∀ {Δ}, eDepth (exprWkTop1 ℓ Pt C encT (Γ := Δ) (signalEncodeSerOnlyExpr ℓ Pt C encT)) =
      eDepth (signalEncodeSerOnlyExpr ℓ Pt C encT) from fun {_} => eDepth_renameM _ _]
  omega

private theorem prgSampMacro_cDepth_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (s) :
    cDepth ((prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s) ≤ 35 := by
  rcases s with (e | ⟨⟨⟩⟩) | (_ | _ | b)
  · exact nomatch e
  · dsimp only [prgZeroMacroBundle]
    exact sampleIdealComp_cDepth_le C encT _ fun _ => by dsimp only [cDepth, eDepth]; omega
  · dsimp only [prgZeroMacroBundle, cDepth, eDepth]; omega
  · dsimp only [prgZeroMacroBundle, cDepth, eDepth]; omega
  · cases b <;> (dsimp only [prgZeroMacroBundle, cDepth, eDepth]; omega)

private theorem multiSampMacro_cDepth_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (s) :
    cDepth ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s) ≤ 35 := by
  rcases s with ⟨⟨⟩⟩ | (_ | _ | b)
  · dsimp only [multiMacroBundle]
    exact sampleIdealComp_cDepth_le C encT _ fun _ => by dsimp only [cDepth, eDepth]; omega
  · dsimp only [multiMacroBundle, cDepth, eDepth]; omega
  · dsimp only [multiMacroBundle, cDepth, eDepth]; omega
  · cases b <;> (dsimp only [multiMacroBundle, cDepth, eDepth]; omega)

private theorem multiQueryMacro_cDepth_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (g) :
    cDepth ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro g) ≤ 35 := by
  cases g <;> dsimp only [multiMacroBundle, cDepth, eDepth] <;> omega

section HybDepthBounds

open CryptoGames.FSAEAD.Thm5.Costed (aeadDecE aeadEncE anyInTransitBody anyInTransitE
  anyUncompInTransitBody anyUncompInTransitE appendKcE beqBoolE callC callE challengeBody
  chainFromBody chainFromC challsContainsBody corruptReceiverDBody corruptReceiverResumeBody
  corruptSenderBody decIdxBody deliverBody encIdxBody eqAdE eqCE eqME findInTransitBody
  findInTransitE genStepKcBody genUpToBody genUpToC hsB hsChalls hsCorrAt hsCorrKey hsEnded
  hsInTransit hsKeysT hsLastSent hsLf hsNKeys hsRecvIdx hsSkipped hsTy hsWin hybHandlePreC
  hybResumeC injectBody isCompromisedBody isCompromisedE isSomeE maxNatE mkHS orE
  prependNewSkippedBody prgGenE recAd recCt recIdx recMatchesE recMsg recTy receiveBody
  removeFromTransitBody removeFromTransitE revealBody senderKeyBody skippedContainsE
  skippedRemoveBody skippedRemoveE stTy transmitBody withKcE withSkippedE)

private theorem max_add_right_nat (a b k : ℕ) : max a b + k = max (a + k) (b + k) := by omega
private theorem add_max_right_nat (k a b : ℕ) : k + max a b = max (k + a) (k + b) := by omega

private abbrev HybOps (Pt : Type) [DecidableEq Pt] (C : Crypto) (ℓ : ℕ)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :=
  Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf

private abbrev HybI {Pt : Type} {ℓ : ℕ} {ι : Type} {T : OracleSpec ι}
    (I₀ : Iface (Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ) T) :=
  I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))

private abbrev HybSI {Pt : Type} [DecidableEq Pt] (C : Crypto) (ℓ : ℕ)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) {ι : Type} {T : OracleSpec ι}
    (I₀ : Iface (Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ) T) :=
  ∀ {Δ}, Expr (HybOps Pt C ℓ encT idOf) Δ (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) →
    Comp (HybOps Pt C ℓ encT idOf) (HybI I₀) Δ (CryptoGames.FSAEAD.Costed.bt .ct)

private abbrev HybSE {Pt : Type} [DecidableEq Pt] (C : Crypto) (ℓ : ℕ)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) {ι : Type} {T : OracleSpec ι}
    (I₀ : Iface (Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ) T) :=
  Option (∀ {Δ}, Expr (HybOps Pt C ℓ encT idOf) Δ
    (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) (CryptoGames.FSAEAD.Costed.bt .msg)) →
    Comp (HybOps Pt C ℓ encT idOf) (HybI I₀) Δ (CryptoGames.FSAEAD.Costed.bt .ct))

private abbrev HybSD {Pt : Type} [DecidableEq Pt] (C : Crypto) (ℓ : ℕ)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) {ι : Type} {T : OracleSpec ι}
    (I₀ : Iface (Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ) T) :=
  Option (∀ {Δ}, Expr (HybOps Pt C ℓ encT idOf) Δ
    (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) (CryptoGames.FSAEAD.Costed.bt .ct)) →
    Comp (HybOps Pt C ℓ encT idOf) (HybI I₀) Δ (.opt (CryptoGames.FSAEAD.Costed.bt .msg)))

private abbrev HybSIB {Pt : Type} [DecidableEq Pt] {C : Crypto} {ℓ : ℕ}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ) T}
    (sI : HybSI C ℓ encT idOf I₀) : Prop :=
  ∀ {Δ} (x : Expr (HybOps Pt C ℓ encT idOf) Δ _),
    cDepth (sI x) ≤ eDepth x + 5 ∧ cBranches (sI x) ≤ eBranches x

private abbrev HybOptB {Pt : Type} [DecidableEq Pt] {C : Crypto} {ℓ : ℕ}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ) T}
    {t u : Ty (Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ)}
    (opt : Option (∀ {Δ}, Expr (HybOps Pt C ℓ encT idOf) Δ t →
      Comp (HybOps Pt C ℓ encT idOf) (HybI I₀) Δ u)) : Prop :=
  match opt with
  | none => True
  | some f => ∀ {Δ} (x : Expr (HybOps Pt C ℓ encT idOf) Δ t),
      cDepth (f x) ≤ eDepth x + 10 ∧ cBranches (f x) ≤ eBranches x

local macro "hyb_db_close" : tactic =>
  `(tactic| (
    dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7]
    refine ⟨?_, ?_⟩
    · simp only [cDepth, eDepth, max_add_right_nat, add_max_right_nat, Nat.add_assoc,
        Nat.reduceAdd, Nat.max_le, Nat.reduceLeDiff, true_and, and_true] <;> omega
    · simp only [cBranches, eBranches, add_max_right_nat,
        Nat.reduceAdd, Nat.max_le, Nat.reduceLeDiff, true_and, and_true] <;> omega))

private abbrev HybIf (Pt : Type) (ℓ : ℕ) {ι : Type} (T : OracleSpec ι) :=
  Iface (Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ) T

variable {Pt : Type} [DecidableEq Pt] (C : Crypto) (ℓ : ℕ)
  (encT : Pt → PublicKey) (idOf : Party → IdentityKey)

private theorem hybGenStepKc_db {ι : Type} {T : OracleSpec ι} {I₀ : HybIf Pt ℓ T} {Δ} :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf; let G := lChainPRG C.F
    cDepth (genStepKcBody (I₀ := I₀) ae G 1 1 (Γ := Δ)) ≤ 20 ∧
    cBranches (genStepKcBody (I₀ := I₀) ae G 1 1 (Γ := Δ)) ≤ 1 := by
  intro ae G; dsimp only [genStepKcBody, appendKcE, prgGenE]; hyb_db_close

private theorem hybGenUpTo_db {ι : Type} {T : OracleSpec ι} {I₀ : HybIf Pt ℓ T} (maxSkip jPos : ℕ) {Δ}
    (i : Expr (HybOps Pt C ℓ encT idOf) Δ .nat) (s : Expr (HybOps Pt C ℓ encT idOf) Δ stTy) :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf; let G := lChainPRG C.F
    cDepth (genUpToC (I₀ := I₀) ae G 1 1 maxSkip jPos i s) ≤ max (eDepth i) (eDepth s) + 25 ∧
    cBranches (genUpToC (I₀ := I₀) ae G 1 1 maxSkip jPos i s) ≤ max (eBranches i) (eBranches s) := by
  intro ae G; have := eDepth_pos s; have := eBranches_pos s
  dsimp only [genUpToC, genUpToBody, withKcE, hsNKeys, hsKeysT, callC]
  generalize hbs : genStepKcBody (I₀ := I₀) ae G 1 1 (Γ := _) = bs
  have hbs_b : cDepth bs ≤ 20 ∧ cBranches bs ≤ 1 := by
    rw [← hbs]; exact hybGenStepKc_db C ℓ encT idOf
  dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, cDepth, eDepth,
    cBranches, eBranches]; exact ⟨by omega, by omega⟩

private theorem hybDecIdx_db {ι : Type} {T : OracleSpec ι} {I₀ : HybIf Pt ℓ T}
    (mSlot : ℕ) (specialDec : HybSD C ℓ encT idOf I₀)
    (hSD : HybOptB specialDec) {Δ} :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf; let G := lChainPRG C.F
    cDepth (decIdxBody (I := HybI I₀) ae G 1 1 mSlot specialDec (Γ := Δ)) ≤ 25 ∧
    cBranches (decIdxBody (I := HybI I₀) ae G 1 1 mSlot specialDec (Γ := Δ)) ≤ 1 := by
  intro ae G
  cases specialDec with
  | none =>
    dsimp only [decIdxBody, hsKeysT, isCompromisedE, isCompromisedBody, hsCorrAt, aeadDecE, callE]
    hyb_db_close
  | some sD =>
    have hs := hSD (Δ := .prod (.prod (.opt (CryptoGames.FSAEAD.Costed.bt .msg))
        (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
          (CryptoGames.FSAEAD.Costed.bt .ct)))) hsTy :: Δ)
      (.pair (.pair (.fst (.snd (.fst .v0))) (.fst (.snd (.snd (.fst .v0)))))
        (.snd (.snd (.snd (.fst .v0)))))
    dsimp only [Expr.v0, eDepth, eBranches] at hs
    unfold decIdxBody; dsimp only [Expr.v0]
    set sub := sD (Δ := _) _
    dsimp only [hsKeysT, isCompromisedE, isCompromisedBody, hsCorrAt, aeadDecE, callE]; hyb_db_close

private theorem hybEncIdx_db {ι : Type} {T : OracleSpec ι} {I₀ : HybIf Pt ℓ T}
    (mSlot : ℕ) (sampleIdeal : HybSI C ℓ encT idOf I₀)
    (specialEnc : HybSE C ℓ encT idOf I₀)
    (hSI : HybSIB sampleIdeal) (hSE : HybOptB specialEnc) {Δ} :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf; let G := lChainPRG C.F
    cDepth (encIdxBody (I := HybI I₀) ae G 1 1 mSlot sampleIdeal specialEnc (Γ := Δ)) ≤ 25 ∧
    cBranches (encIdxBody (I := HybI I₀) ae G 1 1 mSlot sampleIdeal specialEnc (Γ := Δ)) ≤ 1 := by
  intro ae G
  have hsi1 := hSI (Δ := .prod (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
    (CryptoGames.FSAEAD.Costed.bt .msg))) hsTy :: Δ)
    (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0))))
  have hsi2 := hSI (Δ := CryptoGames.FSAEAD.Costed.bt .rs ::
    .prod (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
      (CryptoGames.FSAEAD.Costed.bt .msg))) hsTy :: Δ)
    (.pair (.fst (.fst .v1)) (.fst (.snd (.fst .v1))))
  dsimp only [Expr.v0, Expr.v1, eDepth, eBranches] at hsi1 hsi2
  cases specialEnc with
  | none =>
    unfold encIdxBody; dsimp only [Expr.v0, Expr.v1]
    set si1 := sampleIdeal (Δ := _) _; set si2 := sampleIdeal (Δ := _) _
    dsimp only [hsKeysT, isCompromisedE, isCompromisedBody, hsCorrAt, aeadEncE, callE]; hyb_db_close
  | some sE =>
    have hs := hSE (Δ := .prod (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
        (CryptoGames.FSAEAD.Costed.bt .msg))) hsTy :: Δ)
      (.pair (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0)))) (.snd (.snd (.fst .v0))))
    dsimp only [Expr.v0, eDepth, eBranches] at hs
    unfold encIdxBody; dsimp only [Expr.v0, Expr.v1]
    set si1 := sampleIdeal (Δ := _) _; set si2 := sampleIdeal (Δ := _) _
    set sub := sE (Δ := _) _
    dsimp only [hsKeysT, isCompromisedE, isCompromisedBody, hsCorrAt, aeadEncE, callE]; hyb_db_close

private theorem hybPrependSkipped_db {ι : Type} {T : OracleSpec ι} {I₀ : HybIf Pt ℓ T}
    (maxSkip : ℕ) {Δ'} :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf; let G := lChainPRG C.F
    cDepth (prependNewSkippedBody (I := HybI I₀) ae G 1 1 maxSkip (Γ := Δ')) ≤ 15 ∧
    cBranches (prependNewSkippedBody (I := HybI I₀) ae G 1 1 maxSkip (Γ := Δ')) ≤ 1 := by
  intro ae G; dsimp only [prependNewSkippedBody]; hyb_db_close

private theorem hybReceive_db {ι : Type} {T : OracleSpec ι} {I₀ : HybIf Pt ℓ T}
    (maxSkip jPos mSlot : ℕ) (la : Bool)
    (specialDec : HybSD C ℓ encT idOf I₀) (hSD : HybOptB specialDec) {Δ} :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf; let G := lChainPRG C.F
    cDepth (receiveBody (I₀ := I₀) ae G 1 1 maxSkip jPos mSlot la specialDec (Γ := Δ)) ≤ 45 ∧
    cBranches (receiveBody (I₀ := I₀) ae G 1 1 maxSkip jPos mSlot la specialDec (Γ := Δ)) ≤ 2 := by
  intro ae G; unfold receiveBody
  dsimp only [skippedContainsE, skippedRemoveE, skippedRemoveBody, withSkippedE,
    hsSkipped, hsRecvIdx, hsLastSent, isCompromisedE, isCompromisedBody, hsCorrAt, orE, callE, callC]
  generalize hg0 : genUpToC (I₀ := I₀) ae G 1 1 maxSkip jPos
    (.fst (.snd (.snd (.fst .v0)))) (.snd .v0) = g0
  generalize hd0 : decIdxBody (I := HybI I₀) ae G 1 1 mSlot specialDec (Γ := _) = d0
  generalize hd0' : decIdxBody (I := HybI I₀) ae G 1 1 mSlot specialDec (Γ := _) = d0'
  generalize hp0 : prependNewSkippedBody (I := HybI I₀) ae G 1 1 maxSkip (Γ := _) = p0
  have hg0_b : cDepth g0 ≤ 31 ∧ cBranches g0 ≤ 1 := by
    rw [← hg0]
    refine ⟨(hybGenUpTo_db C ℓ encT idOf (I₀ := I₀) maxSkip jPos _ _).1.trans ?_,
      (hybGenUpTo_db C ℓ encT idOf (I₀ := I₀) maxSkip jPos _ _).2.trans ?_⟩
    · simp only [Expr.v0, eDepth, max_add_right_nat, Nat.reduceAdd, Nat.max_le]; omega
    · simp only [Expr.v0, eBranches, Nat.max_le]; omega
  have hd0_b : cDepth d0 ≤ 25 ∧ cBranches d0 ≤ 1 := by rw [← hd0]; exact hybDecIdx_db C ℓ encT idOf mSlot specialDec hSD
  have hd0'_b : cDepth d0' ≤ 25 ∧ cBranches d0' ≤ 1 := by rw [← hd0']; exact hybDecIdx_db C ℓ encT idOf mSlot specialDec hSD
  have hp0_b : cDepth p0 ≤ 15 ∧ cBranches p0 ≤ 1 := by rw [← hp0]; exact hybPrependSkipped_db C ℓ encT idOf maxSkip
  hyb_db_close

private theorem hybSenderKey_db {ι : Type} {T : OracleSpec ι} {I₀ : HybIf Pt ℓ T} (q : ℕ) {Δ} :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf; let G := lChainPRG C.F
    cDepth (senderKeyBody (I₀ := I₀) ae G 1 1 q (Γ := Δ)) ≤ 25 ∧
    cBranches (senderKeyBody (I₀ := I₀) ae G 1 1 q (Γ := Δ)) ≤ 1 := by
  intro ae G
  dsimp only [senderKeyBody, revealBody, chainFromC, chainFromBody, hsCorrAt, hsCorrKey,
    hsLastSent, prgGenE, callC]; hyb_db_close

private theorem hybCorruptSender_db {ι : Type} {T : OracleSpec ι} {I₀ : HybIf Pt ℓ T}
    (q : ℕ) (la : Bool) {Δ} :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf; let G := lChainPRG C.F
    cDepth (corruptSenderBody (I₀ := I₀) ae G 1 1 q la (Γ := Δ)) ≤ 35 ∧
    cBranches (corruptSenderBody (I₀ := I₀) ae G 1 1 q la (Γ := Δ)) ≤ 2 := by
  intro ae G; unfold corruptSenderBody
  generalize hsk0 : senderKeyBody (I₀ := I₀) ae G 1 1 q (Γ := _) = sk0
  have hsk0_b : cDepth sk0 ≤ 25 ∧ cBranches sk0 ≤ 1 := by rw [← hsk0]; exact hybSenderKey_db C ℓ encT idOf q
  dsimp only [mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded, hsWin,
    hsLf, hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped]; hyb_db_close

private theorem hybTransmit_db {ι : Type} {T : OracleSpec ι} {I₀ : HybIf Pt ℓ T}
    (maxSkip jPos mSlot : ℕ) (sampleIdeal : HybSI C ℓ encT idOf I₀)
    (specialEnc : HybSE C ℓ encT idOf I₀)
    (hSI : HybSIB sampleIdeal) (hSE : HybOptB specialEnc) {Δ} :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf; let G := lChainPRG C.F
    cDepth (transmitBody (I₀ := I₀) ae G 1 1 maxSkip jPos mSlot sampleIdeal specialEnc (Γ := Δ)) ≤ 45 ∧
    cBranches (transmitBody (I₀ := I₀) ae G 1 1 maxSkip jPos mSlot sampleIdeal specialEnc (Γ := Δ)) ≤ 2 := by
  intro ae G; unfold transmitBody
  dsimp only [mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded, hsWin, hsLf,
    hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped, callC]
  generalize hg0 : genUpToC (I₀ := I₀) ae G 1 1 maxSkip jPos _ _ = g0
  generalize he0 : encIdxBody (I := HybI I₀) ae G 1 1 mSlot sampleIdeal specialEnc (Γ := _) = e0
  have hg0_b : cDepth g0 ≤ 33 ∧ cBranches g0 ≤ 1 := by
    rw [← hg0]
    refine ⟨(hybGenUpTo_db C ℓ encT idOf (I₀ := I₀) maxSkip jPos _ _).1.trans ?_,
      (hybGenUpTo_db C ℓ encT idOf (I₀ := I₀) maxSkip jPos _ _).2.trans ?_⟩
    · simp only [Expr.v0, eDepth, max_add_right_nat, Nat.reduceAdd, Nat.max_le]; omega
    · simp only [Expr.v0, eBranches, Nat.max_le]; omega
  have he0_b : cDepth e0 ≤ 25 ∧ cBranches e0 ≤ 1 := by
    rw [← he0]; exact hybEncIdx_db C ℓ encT idOf mSlot sampleIdeal specialEnc hSI hSE
  hyb_db_close

private theorem hybChallenge_db {ι : Type} {T : OracleSpec ι} {I₀ : HybIf Pt ℓ T}
    (maxSkip jPos mSlot : ℕ) (sampleIdeal : HybSI C ℓ encT idOf I₀)
    (specialEnc : HybSE C ℓ encT idOf I₀)
    (hSI : HybSIB sampleIdeal) (hSE : HybOptB specialEnc) {Δ} :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf; let G := lChainPRG C.F
    cDepth (challengeBody (I₀ := I₀) ae G 1 1 maxSkip jPos mSlot sampleIdeal specialEnc (Γ := Δ)) ≤ 45 ∧
    cBranches (challengeBody (I₀ := I₀) ae G 1 1 maxSkip jPos mSlot sampleIdeal specialEnc (Γ := Δ)) ≤ 2 := by
  intro ae G; unfold challengeBody
  dsimp only [mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded, hsWin, hsLf,
    hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped, orE, isSomeE, callC]
  generalize hg0 : genUpToC (I₀ := I₀) ae G 1 1 maxSkip jPos _ _ = g0
  generalize he0 : encIdxBody (I := HybI I₀) ae G 1 1 mSlot sampleIdeal specialEnc (Γ := _) = e0
  have hg0_b : cDepth g0 ≤ 33 ∧ cBranches g0 ≤ 1 := by
    rw [← hg0]
    refine ⟨(hybGenUpTo_db C ℓ encT idOf (I₀ := I₀) maxSkip jPos _ _).1.trans ?_,
      (hybGenUpTo_db C ℓ encT idOf (I₀ := I₀) maxSkip jPos _ _).2.trans ?_⟩
    · simp only [Expr.v0, eDepth, max_add_right_nat, Nat.reduceAdd, Nat.max_le]; omega
    · simp only [Expr.v0, eBranches, Nat.max_le]; omega
  have he0_b : cDepth e0 ≤ 25 ∧ cBranches e0 ≤ 1 := by
    rw [← he0]; exact hybEncIdx_db C ℓ encT idOf mSlot sampleIdeal specialEnc hSI hSE
  hyb_db_close

private theorem hybDeliver_db {ι : Type} {T : OracleSpec ι} {I₀ : HybIf Pt ℓ T}
    (maxSkip q jPos mSlot : ℕ) (la : Bool)
    (specialDec : HybSD C ℓ encT idOf I₀) (hSD : HybOptB specialDec) {Δ} :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf; let G := lChainPRG C.F
    cDepth (deliverBody (I₀ := I₀) ae G 1 1 maxSkip q jPos mSlot la specialDec (Γ := Δ)) ≤ 60 ∧
    cBranches (deliverBody (I₀ := I₀) ae G 1 1 maxSkip q jPos mSlot la specialDec (Γ := Δ)) ≤ 5 := by
  intro ae G; unfold deliverBody
  dsimp only [findInTransitE, findInTransitBody, recMatchesE, eqAdE, eqCE, eqME,
    recIdx, recAd, recMsg, recCt, isCompromisedE, isCompromisedBody, challsContainsBody,
    removeFromTransitE, removeFromTransitBody, maxNatE, orE, mkHS, hsB, hsLastSent, hsCorrAt,
    hsRecvIdx, hsEnded, hsWin, hsLf, hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey,
    hsSkipped, callE, callC]
  generalize hr0 : receiveBody (I₀ := I₀) ae G 1 1 maxSkip jPos mSlot la specialDec (Γ := _) = r0
  have hr0_b : cDepth r0 ≤ 45 ∧ cBranches r0 ≤ 2 := by
    rw [← hr0]; exact hybReceive_db C ℓ encT idOf maxSkip jPos mSlot la specialDec hSD
  hyb_db_close

private theorem hybInject_db {ι : Type} {T : OracleSpec ι} {I₀ : HybIf Pt ℓ T}
    (maxSkip q jPos mSlot : ℕ) (la : Bool)
    (specialDec : HybSD C ℓ encT idOf I₀) (hSD : HybOptB specialDec) {Δ} :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf; let G := lChainPRG C.F
    cDepth (injectBody (I₀ := I₀) ae G 1 1 maxSkip q jPos mSlot la specialDec (Γ := Δ)) ≤ 60 ∧
    cBranches (injectBody (I₀ := I₀) ae G 1 1 maxSkip q jPos mSlot la specialDec (Γ := Δ)) ≤ 5 := by
  intro ae G; unfold injectBody
  dsimp only [anyInTransitE, anyInTransitBody, recMatchesE, eqAdE, eqCE,
    recIdx, recAd, recCt, isCompromisedE, isCompromisedBody, removeFromTransitE,
    removeFromTransitBody, maxNatE, orE, mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded,
    hsWin, hsLf, hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped, callE, callC]
  generalize hr0 : receiveBody (I₀ := I₀) ae G 1 1 maxSkip jPos mSlot la specialDec (Γ := _) = r0
  have hr0_b : cDepth r0 ≤ 45 ∧ cBranches r0 ≤ 2 := by
    rw [← hr0]; exact hybReceive_db C ℓ encT idOf maxSkip jPos mSlot la specialDec hSD
  hyb_db_close

private theorem hybSub_depth_branches {ι : Type} {T : OracleSpec ι} {I₀ : HybIf Pt ℓ T}
    (maxSkip q jPos mSlot : ℕ) (la : Bool)
    (sampleIdeal : HybSI C ℓ encT idOf I₀) (specialEnc : HybSE C ℓ encT idOf I₀)
    (specialDec : HybSD C ℓ encT idOf I₀)
    (hSI : HybSIB sampleIdeal) (hSE : HybOptB specialEnc) (hSD : HybOptB specialDec) :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf; let G := lChainPRG C.F
    cDepth (hybHandlePreC (I₀ := I₀) ae G 1 1 maxSkip q jPos mSlot la
      sampleIdeal specialEnc specialDec) ≤ 70 ∧
    cBranches (hybHandlePreC (I₀ := I₀) ae G 1 1 maxSkip q jPos mSlot la
      sampleIdeal specialEnc specialDec) ≤ 5 ∧
    cDepth (hybResumeC (I₀ := I₀) ae G 1 1 maxSkip q la) ≤ 45 ∧
    cBranches (hybResumeC (I₀ := I₀) ae G 1 1 maxSkip q la) ≤ 3 := by
  intro ae G
  have hPre :
      cDepth (hybHandlePreC (I₀ := I₀) ae G 1 1 maxSkip q jPos mSlot la
        sampleIdeal specialEnc specialDec) ≤ 70 ∧
      cBranches (hybHandlePreC (I₀ := I₀) ae G 1 1 maxSkip q jPos mSlot la
        sampleIdeal specialEnc specialDec) ≤ 5 := by
    unfold hybHandlePreC
    dsimp only [anyUncompInTransitE, anyUncompInTransitBody, isCompromisedE,
      isCompromisedBody, recIdx, hsEnded, hsChalls, hsInTransit, hsCorrAt, orE, callE, callC]
    generalize htr0 : transmitBody (I₀ := I₀) ae G 1 1 maxSkip jPos mSlot sampleIdeal specialEnc (Γ := _) = tr0
    generalize hch0 : challengeBody (I₀ := I₀) ae G 1 1 maxSkip jPos mSlot sampleIdeal specialEnc (Γ := _) = ch0
    generalize hcs0 : corruptSenderBody (I₀ := I₀) ae G 1 1 q la (Γ := _) = cs0
    generalize hdl0 : deliverBody (I₀ := I₀) ae G 1 1 maxSkip q jPos mSlot la specialDec (Γ := _) = dl0
    generalize hij0 : injectBody (I₀ := I₀) ae G 1 1 maxSkip q jPos mSlot la specialDec (Γ := _) = ij0
    have htr0_b : cDepth tr0 ≤ 45 ∧ cBranches tr0 ≤ 2 := by rw [← htr0]; exact hybTransmit_db C ℓ encT idOf maxSkip jPos mSlot sampleIdeal specialEnc hSI hSE
    have hch0_b : cDepth ch0 ≤ 45 ∧ cBranches ch0 ≤ 2 := by rw [← hch0]; exact hybChallenge_db C ℓ encT idOf maxSkip jPos mSlot sampleIdeal specialEnc hSI hSE
    have hcs0_b : cDepth cs0 ≤ 35 ∧ cBranches cs0 ≤ 2 := by rw [← hcs0]; exact hybCorruptSender_db C ℓ encT idOf q la
    have hdl0_b : cDepth dl0 ≤ 60 ∧ cBranches dl0 ≤ 5 := by rw [← hdl0]; exact hybDeliver_db C ℓ encT idOf maxSkip q jPos mSlot la specialDec hSD
    have hij0_b : cDepth ij0 ≤ 60 ∧ cBranches ij0 ≤ 5 := by rw [← hij0]; exact hybInject_db C ℓ encT idOf maxSkip q jPos mSlot la specialDec hSD
    hyb_db_close
  have hRes :
      cDepth (hybResumeC (I₀ := I₀) ae G 1 1 maxSkip q la) ≤ 45 ∧
      cBranches (hybResumeC (I₀ := I₀) ae G 1 1 maxSkip q la) ≤ 3 := by
    unfold hybResumeC corruptReceiverResumeBody
    dsimp only [corruptReceiverDBody, chainFromC, chainFromBody, prgGenE,
      mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded, hsWin, hsLf,
      hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped, callC]
    generalize hsk0 : senderKeyBody (I₀ := I₀) ae G 1 1 q (Γ := _) = sk0
    have hsk0_b : cDepth sk0 ≤ 25 ∧ cBranches sk0 ≤ 1 := by rw [← hsk0]; exact hybSenderKey_db C ℓ encT idOf q
    hyb_db_close
  exact ⟨hPre.1, hPre.2, hRes.1, hRes.2⟩

end HybDepthBounds

private theorem compReq_hyb_le_2pow14 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw64 : 64 ≤ w)
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (f : SampFn I)
    (E' : TEmbed T T') (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (r : RestQ (atomicSig ℓ Pt) T')
    (sc : SampCode (Iface.addRest (withOpQ (reSampI I f) E' (fsTbl ℓ Pt pe C encT) (noStbl (reSampI I f))) r))
    (qc : QueryCode (Iface.addRest (withOpQ (reSampI I f) E' (fsTbl ℓ Pt pe C encT) (noStbl (reSampI I f))) r))
    (hsc : ∀ s, sc.rS s ≤ 5) (hqc : ∀ g, qc.rQ g ≤ 5)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT) I Γ t) (hc : cDepth c ≤ 400) :
    compReq (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w))
      (asmExtCodeC sc qc concreteCompMapCfmCode)
      (Comp.inlR _ r (liftC (reSampI I f) E' (fsTbl ℓ Pt pe C encT)
        (noStbl (reSampI I f)) (reSampC f c))) ≤ 2 ^ 14 := by
  rw [fsEMF_sigParse_eq_fsEMF0 ℓ Pt C encT w]
  refine (compReq_asm_le_cDepth (fsEMF0 ℓ Pt C encT w) (fsEMF0_extR ℓ Pt C encT w hw64)
    _ _ hsc hqc _).trans ?_
  rw [cDepth_inlR, cDepth_liftC_reSampC]
  have hl := cDepth_liftC_le I E' (fsTbl ℓ Pt pe C encT) (fsTbl_postE_eDepth_le C encT pe) c
  omega

private theorem hybRed_phase_req_of_lift {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw64 : 64 ≤ w)
    {S₁ : Sig} {O₁ : Ops S₁} {ι₁ ι₃ : Type}
    {T₁ : OracleSpec.{0, 0} ι₁} {T₃ : OracleSpec ι₃}
    {I₁ : Iface S₁ T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    {κ : Type} {G : OracleSpec κ} {C₁ : GameCodec S₁ G} {C₂ : GameCodec (atomicSig ℓ Pt) G}
    (M : PureMacroBundle O₁ (atomicFsOps ℓ Pt C encT) I₁ I₂) {rIn : Ty S₁}
    (R₀ : TwoStageCostedReduction O₁ I₁ G C₁ rIn .unit .bool .unit .unit .bool)
    (hQ : mapTy M.baseTy C₁.Q = C₂.Q) (hR : mapTy M.baseTy C₁.R = C₂.R)
    (f : SampFn I₂) (E' : TEmbed T₁ T₃) (pe : TEmbed (sessPrimSpec ℓ Pt) T₃)
    (r' : RestQ (atomicSig ℓ Pt) T₃)
    (sc : SampCode (Iface.addRest (withOpQ (reSampI I₂ f) E' (fsTbl ℓ Pt pe C encT) (noStbl (reSampI I₂ f))) r'))
    (qc : QueryCode (Iface.addRest (withOpQ (reSampI I₂ f) E' (fsTbl ℓ Pt pe C encT) (noStbl (reSampI I₂ f))) r'))
    (hsc : ∀ s, sc.rS s ≤ 5) (hqc : ∀ g, qc.rQ g ≤ 5)
    (hM : ∀ {Γ t} (c : Comp O₁ I₁ Γ t),
      cDepth (compilePureComp M c) ≤ 2 * cDepth c + 35 * cBranches c)
    (hI : 2 * cDepth R₀.init + 35 * cBranches R₀.init ≤ 400)
    (hP : 2 * cDepth R₀.handlePre + 35 * cBranches R₀.handlePre ≤ 400)
    (hC : 2 * cDepth R₀.chDone + 35 * cBranches R₀.chDone ≤ 400)
    (hRe : 2 * cDepth R₀.resume + 35 * cBranches R₀.resume ≤ 400)
    (hO : 2 * cDepth R₀.handlePost + 35 * cBranches R₀.handlePost ≤ 400)
    (hF : 2 * cDepth R₀.finish + 35 * cBranches R₀.finish ≤ 400) :
    let RL := inlRed2 _ r' (liftRed2 (reSampI I₂ f) E' (fsTbl ℓ Pt pe C encT)
      (noStbl (reSampI I₂ f)) (reSampR2 f (compilePureTwoStageRed C₂ M R₀ hQ hR)))
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC sc qc concreteCompMapCfmCode
    compReq E EC RL.init ≤ 2 ^ 14 ∧ compReq E EC RL.handlePre ≤ 2 ^ 14 ∧
    compReq E EC RL.chDone ≤ 2 ^ 14 ∧ compReq E EC RL.resume ≤ 2 ^ 14 ∧
    compReq E EC RL.handlePost ≤ 2 ^ 14 ∧ compReq E EC RL.finish ≤ 2 ^ 14 := by
  intro RL E EC
  have hreq : ∀ {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) I₂ Γ t), cDepth c ≤ 400 →
      compReq E EC (Comp.inlR _ r' (liftC (reSampI I₂ f) E' (fsTbl ℓ Pt pe C encT)
        (noStbl (reSampI I₂ f)) (reSampC f c))) ≤ 2 ^ 14 :=
    fun c hc => compReq_hyb_le_2pow14 C encT hw64 I₂ f E' pe r' sc qc hsc hqc c hc
  exact ⟨hreq _ ((hM _).trans hI),
    hreq _ ((cDepth_castHandlePre hQ hR _).trans_le ((hM _).trans hP)),
    hreq _ ((hM _).trans hC),
    hreq _ ((cDepth_castResume hR _).trans_le ((hM _).trans hRe)),
    hreq _ ((cDepth_castHandle hQ hR _).trans_le ((hM _).trans hO)),
    hreq _ ((hM _).trans hF)⟩

private theorem prgRed_phase_req_of_fin {ℓ w n q m : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hw : 0 < w) (hw64 : 64 ≤ w)
    (fin : Comp (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
      (Computational.Proofs.ReductionDsl.FsAtomicBounds.PrgRedZeroIface' C ℓ encT)
      [CryptoGames.FSAEAD.Thm5.Costed.stTy, .bool, .unit] .bool)
    (hQ : mapTy (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
      CryptoGames.FSAEAD.Costed.ratchetCodec.Q = (fsaeadRatchetCodec ℓ Pt).Q)
    (hR : mapTy (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
      CryptoGames.FSAEAD.Costed.ratchetCodec.R = (fsaeadRatchetCodec ℓ Pt).R)
    (hfinD : cDepth fin ≤ 20) (hfinB : cBranches fin ≤ 2) :
    let P₀ := CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps m
    let R₀ : TwoStageCostedReduction _ _ _ CryptoGames.FSAEAD.Costed.ratchetCodec
      (.prod (CryptoGames.FSAEAD.Costed.bt .ss) (CryptoGames.FSAEAD.Costed.bt .rs))
      .unit .bool .unit .unit .bool :=
      { σ := CryptoGames.FSAEAD.Thm5.Costed.stTy, π := .unit, init := P₀.init,
        handlePre := P₀.handlePre, chDone := P₀.chDone, resume := P₀.resume,
        handlePost := P₀.handlePost, finish := fin }
    let RL := fsLiftCoin2R ℓ Pt C encT w hw
      (reSampR2 (fsSampFn ℓ Pt w hw)
        (compilePureTwoStageRed (fsaeadRatchetCodec ℓ Pt)
          (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) R₀ hQ hR))
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC (fsCoinSampCode ℓ Pt C encT w hw) (fsCoinQC ℓ Pt C encT w hw n)
      concreteCompMapCfmCode
    compReq E EC RL.init ≤ 2 ^ 14 ∧ compReq E EC RL.handlePre ≤ 2 ^ 14 ∧
    compReq E EC RL.chDone ≤ 2 ^ 14 ∧ compReq E EC RL.resume ≤ 2 ^ 14 ∧
    compReq E EC RL.handlePost ≤ 2 ^ 14 ∧ compReq E EC RL.finish ≤ 2 ^ 14 := by
  let I₀' := Iface.withSamp
    (CryptoGames.PRG.Costed.prgIface (Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ))
    (CryptoGames.OTCCA.Costed.idealSamplers (.prod .nat (.base .ad)) (.base .ct)
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
  obtain ⟨hdP, hbP, hdR, hbR⟩ := hybSub_depth_branches (Pt := Pt) C ℓ encT idOf (I₀ := I₀')
    maxForwardJumps (fsQ q) (m / 2) 0 (isLookaheadHop m)
    (fun {Δ} ia => Comp.sample (O := Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
      (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.PrgRedZeroIface' C ℓ encT)
      (Sum.inl (Sum.inr ()) : (Empty ⊕ Unit) ⊕ UniformSamplerTag Bool) ia)
    none none (fun ia => ⟨show eDepth ia + 1 ≤ eDepth ia + 5 by omega, le_rfl⟩) trivial trivial
  have hscR := (fsCoinSampCode_R ℓ Pt C encT (C_R := 7) hw (by decide)).req_le
  intro P₀ R₀
  exact hybRed_phase_req_of_lift C encT hw64 (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) R₀ hQ hR
    (fsSampFn ℓ Pt w hw) (coinEmb (sessPrimSpec ℓ Pt)) (primEmbR (sessPrimSpec ℓ Pt)) _
    (fsCoinSampCode ℓ Pt C encT w hw) (fsCoinQC ℓ Pt C encT w hw n)
    (fun s => by have := hscR s; omega)
    (by rintro ((_ | ⟨_, hs⟩ | g₀) | _); · change 1 ≤ 5; omega
        · exact nomatch hs
        · exact nomatch g₀
        · change 1 ≤ 5; omega)
    (cDepth_compilePureComp_le_branches _ (hybOpMacro_eDepth_le C encT idOf)
      (prgSampMacro_cDepth_le C encT idOf) fun g => nomatch g)
    (by dsimp only [R₀, P₀, CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg,
      CryptoGames.FSAEAD.Thm5.Costed.initHSE, CryptoGames.FSAEAD.Thm5.Costed.mkHS,
      Expr.v0, Expr.v1, cDepth, eDepth, cBranches, eBranches]; omega)
    (by have hd : cDepth R₀.handlePre ≤ 70 := hdP
        have hb : cBranches R₀.handlePre ≤ 5 := hbP; omega)
    (by dsimp only [R₀, P₀, CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg,
      CryptoGames.FSAEAD.Thm5.Costed.hybChDoneC, cDepth, eDepth, cBranches, eBranches]; omega)
    (by have hd : cDepth R₀.resume ≤ 45 := hdR
        have hb : cBranches R₀.resume ≤ 3 := hbR; omega)
    (by dsimp only [R₀, P₀, CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg,
      CryptoGames.FSAEAD.Thm5.Costed.hybHandlePostC, Expr.v0, cDepth, eDepth, cBranches, eBranches]; omega)
    (by dsimp only [R₀]; omega)

private theorem multiRed_phase_req_of_fin {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hw : 0 < w) (hw64 : 64 ≤ w)
    (la : Bool)
    (fin : Comp (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
      (Computational.Proofs.ReductionDsl.FsAtomicBounds.MultiRedIface' C ℓ encT)
      [CryptoGames.FSAEAD.Thm5.Costed.stTy, .bool, .unit] .bool)
    (hQ : mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
      CryptoGames.FSAEAD.Costed.ratchetCodec.Q = (fsaeadRatchetCodec ℓ Pt).Q)
    (hR : mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
      CryptoGames.FSAEAD.Costed.ratchetCodec.R = (fsaeadRatchetCodec ℓ Pt).R)
    (hfinD : cDepth fin ≤ 20) (hfinB : cBranches fin ≤ 2) :
    let P₀ := CryptoGames.FSAEAD.Thm5.Costed.multiRedProg
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps
      (if la then fsQ q + (maxForwardJumps + 1) else fsQ q) la
    let R₀ : TwoStageCostedReduction _ _ _ CryptoGames.FSAEAD.Costed.ratchetCodec
      .unit .unit .bool .unit .unit .bool :=
      { σ := CryptoGames.FSAEAD.Thm5.Costed.stTy, π := .unit, init := P₀.init,
        handlePre := P₀.handlePre, chDone := P₀.chDone, resume := P₀.resume,
        handlePost := P₀.handlePost, finish := fin }
    let RL := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
      (reSampR2 (fsSampFn ℓ Pt w hw)
        (compilePureTwoStageRed (fsaeadRatchetCodec ℓ Pt)
          (multiMacroBundle (Pt := Pt) C ℓ encT idOf) R₀ hQ hR))
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC
      (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) (J := slotOtccaTargetIfaceR ℓ Pt w hw) w hw)
      (slotOtccaQC ℓ Pt C encT w hw n) concreteCompMapCfmCode
    compReq E EC RL.init ≤ 2 ^ 14 ∧ compReq E EC RL.handlePre ≤ 2 ^ 14 ∧
    compReq E EC RL.chDone ≤ 2 ^ 14 ∧ compReq E EC RL.resume ≤ 2 ^ 14 ∧
    compReq E EC RL.handlePost ≤ 2 ^ 14 ∧ compReq E EC RL.finish ≤ 2 ^ 14 := by
  let I₀' := CryptoGames.OTCCA.Costed.otccaIface
    (S := Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ)
    (.prod .nat (.base .ad)) (.base .msg) (.base .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1
  obtain ⟨hdP, hbP, hdR, hbR⟩ := hybSub_depth_branches (Pt := Pt) C ℓ encT idOf (I₀ := I₀')
    maxForwardJumps (fsQ q) (if la then fsQ q + (maxForwardJumps + 1) else fsQ q)
    (if la then fsQ q + (maxForwardJumps + 1) else fsQ q) la
    (fun {Δ} ia => Comp.sample (O := Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
      (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.MultiRedIface' C ℓ encT)
      (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) ia)
    (some (CryptoGames.FSAEAD.Thm5.Costed.otSpecialEncC
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
    (some (CryptoGames.FSAEAD.Thm5.Costed.otSpecialDecC
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
    (fun ia => ⟨show eDepth ia + 1 ≤ eDepth ia + 5 by omega, le_rfl⟩)
    (fun x => ⟨show max (eDepth x + 1) (max (1 + 1) (max 1 (max (1 + 1 + 1) (1 + 1)) + 1) + 1) + 1 ≤
        eDepth x + 10 by omega,
      show max (eBranches x) (max 1 (max 1 (max 1 1))) ≤ eBranches x by
        have := eBranches_pos x; omega⟩)
    (fun x => ⟨show eDepth x + 1 ≤ eDepth x + 10 by omega, le_rfl⟩)
  have hscR := (fsAdvSampCode_R ℓ Pt C encT (SlotG Pt ℓ)
    (J := slotOtccaTargetIfaceR ℓ Pt w hw) (C_R := 7) hw (by decide) rfl).req_le
  intro P₀ R₀
  exact hybRed_phase_req_of_lift C encT hw64 (multiMacroBundle (Pt := Pt) C ℓ encT idOf) R₀ hQ hR
    (fsSampFn ℓ Pt w hw) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
    (TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)) _
    (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) (J := slotOtccaTargetIfaceR ℓ Pt w hw) w hw)
    (slotOtccaQC ℓ Pt C encT w hw n)
    (fun s => by have := hscR s; omega)
    (by rintro ((_ | ⟨_, hs⟩ | _) | _); · change 1 ≤ 5; omega
        · exact nomatch hs
        · change 1 ≤ 5; omega
        · change 1 ≤ 5; omega)
    (cDepth_compilePureComp_le_branches _ (hybOpMacro_eDepth_le C encT idOf)
      (multiSampMacro_cDepth_le C encT idOf) (multiQueryMacro_cDepth_le C encT idOf))
    (by dsimp only [R₀, P₀, CryptoGames.FSAEAD.Thm5.Costed.multiRedProg,
      CryptoGames.FSAEAD.Thm5.Costed.initHSE, CryptoGames.FSAEAD.Thm5.Costed.mkHS,
      Expr.v0, cDepth, eDepth, cBranches, eBranches]; omega)
    (by have hd : cDepth R₀.handlePre ≤ 70 := hdP
        have hb : cBranches R₀.handlePre ≤ 5 := hbP; omega)
    (by dsimp only [R₀, P₀, CryptoGames.FSAEAD.Thm5.Costed.multiRedProg,
      CryptoGames.FSAEAD.Thm5.Costed.hybChDoneC, cDepth, eDepth, cBranches, eBranches]; omega)
    (by have hd : cDepth R₀.resume ≤ 45 := hdR
        have hb : cBranches R₀.resume ≤ 3 := hbR; omega)
    (by dsimp only [R₀, P₀, CryptoGames.FSAEAD.Thm5.Costed.multiRedProg,
      CryptoGames.FSAEAD.Thm5.Costed.hybHandlePostC, Expr.v0, cDepth, eDepth, cBranches, eBranches]; omega)
    (by dsimp only [R₀]; omega)

private theorem hybFinishC_cost_le {Pt : Type} [DecidableEq Pt] {ℓ : ℕ}
    {C : Crypto} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {ι : Type} {T : OracleSpec ι}
    {I : Iface (Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ) T}
    {sC : I.smp.Samp → ℕ} {qC : I.Tag → ℕ} (la : Bool) :
    compCostBound (O := Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
      (I := I) hybOpCU sC qC
      (CryptoGames.FSAEAD.Thm5.Costed.hybFinishC (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
        (lChainPRG C.F) 1 1 (I := I) la) ≤ 100 := by
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.hybFinishC, CryptoGames.FSAEAD.Thm5.Costed.hsLf,
    CryptoGames.FSAEAD.Thm5.Costed.hsB, CryptoGames.FSAEAD.Thm5.Costed.hsWin,
    CryptoGames.FSAEAD.Thm5.Costed.orE, CryptoGames.FSAEAD.Thm5.Costed.beqBoolE,
    Expr.v0, Expr.v1, compCostBound, exprCostBound]; omega

private theorem hybFinishAuthC_cost_le {Pt : Type} [DecidableEq Pt] {ℓ : ℕ}
    {C : Crypto} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {ι : Type} {T : OracleSpec ι}
    {I : Iface (Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ) T}
    {sC : I.smp.Samp → ℕ} {qC : I.Tag → ℕ} :
    compCostBound (O := Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
      (I := I) hybOpCU sC qC
      (CryptoGames.FSAEAD.Thm5.Costed.hybFinishAuthC (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
        (lChainPRG C.F) 1 1 (I := I)) ≤ 100 := by
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.hybFinishAuthC, compCostBound, exprCostBound]; omega

private theorem hybFinishC_db {Pt : Type} [DecidableEq Pt] {ℓ : ℕ}
    {C : Crypto} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {ι : Type} {T : OracleSpec ι}
    {I : Iface (Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ) T} (la : Bool) :
    cDepth (CryptoGames.FSAEAD.Thm5.Costed.hybFinishC
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (I := I) la) ≤ 20 ∧
    cBranches (CryptoGames.FSAEAD.Thm5.Costed.hybFinishC
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (I := I) la) ≤ 2 := by
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.hybFinishC, CryptoGames.FSAEAD.Thm5.Costed.hsLf,
    CryptoGames.FSAEAD.Thm5.Costed.hsB, CryptoGames.FSAEAD.Thm5.Costed.hsWin,
    CryptoGames.FSAEAD.Thm5.Costed.orE, CryptoGames.FSAEAD.Thm5.Costed.beqBoolE,
    Expr.v0, Expr.v1, cDepth, eDepth, cBranches, eBranches]; exact ⟨by omega, by omega⟩

private theorem hybFinishAuthC_db {Pt : Type} [DecidableEq Pt] {ℓ : ℕ}
    {C : Crypto} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {ι : Type} {T : OracleSpec ι}
    {I : Iface (Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ) T} :
    cDepth (CryptoGames.FSAEAD.Thm5.Costed.hybFinishAuthC
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (I := I)) ≤ 20 ∧
    cBranches (CryptoGames.FSAEAD.Thm5.Costed.hybFinishAuthC
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (I := I)) ≤ 2 := by
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.hybFinishAuthC, cDepth, eDepth, cBranches, eBranches]
  exact ⟨by omega, by omega⟩

theorem prgRedZero_phase_costs {ℓ w q m : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (hw : 0 < w) (hℓ : ℓ < 10 ^ 6) (hm : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    let RL := fsLiftCoin2R ℓ Pt C encT w hw
      (reSampR2 (fsSampFn ℓ Pt w hw) (fsPrgRedZeroAtomic C ℓ encT idOf (fsQ q) m))
    RL.init.cost ≤ 5 * (500 + fsQ q) ∧ RL.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) ∧
    RL.chDone.cost ≤ 50 ∧ RL.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) ∧
    RL.handlePost.cost ≤ 100 ∧ RL.finish.cost ≤ 500 :=
  prgRed_phase_costs_of_fin C encT idOf hw hℓ hm _ rfl rfl rfl (hybFinishC_cost_le _)

theorem prgRedAuth_phase_costs {ℓ w q m : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (hw : 0 < w) (hℓ : ℓ < 10 ^ 6) (hm : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    let RL := fsLiftCoin2R ℓ Pt C encT w hw
      (reSampR2 (fsSampFn ℓ Pt w hw) (fsPrgRedAuthAtomic C ℓ encT idOf (fsQ q) m))
    RL.init.cost ≤ 5 * (500 + fsQ q) ∧ RL.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) ∧
    RL.chDone.cost ≤ 50 ∧ RL.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) ∧
    RL.handlePost.cost ≤ 100 ∧ RL.finish.cost ≤ 500 :=
  prgRed_phase_costs_of_fin C encT idOf hw hℓ hm _ rfl rfl rfl hybFinishAuthC_cost_le

theorem multiRed_phase_costs {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (hw : 0 < w) (hℓ : ℓ < 10 ^ 6) (la : Bool) :
    let RL := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
      (reSampR2 (fsSampFn ℓ Pt w hw) (fsMultiRedAtomic C ℓ encT idOf (fsQ q) la))
    RL.init.cost ≤ 5 * (500 + fsQ q) ∧ RL.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) ∧
    RL.chDone.cost ≤ 50 ∧ RL.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) ∧
    RL.handlePost.cost ≤ 100 ∧ RL.finish.cost ≤ 500 :=
  multiRed_phase_costs_of_fin C encT idOf hw hℓ la _ rfl rfl rfl (hybFinishC_cost_le la)

theorem multiRedAuth_phase_costs {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (hw : 0 < w) (hℓ : ℓ < 10 ^ 6) (la : Bool) :
    let RL := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
      (reSampR2 (fsSampFn ℓ Pt w hw) (fsMultiRedAuthAtomic C ℓ encT idOf (fsQ q) la))
    RL.init.cost ≤ 5 * (500 + fsQ q) ∧ RL.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) ∧
    RL.chDone.cost ≤ 50 ∧ RL.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) ∧
    RL.handlePost.cost ≤ 100 ∧ RL.finish.cost ≤ 500 :=
  multiRed_phase_costs_of_fin C encT idOf hw hℓ la _ rfl rfl rfl hybFinishAuthC_cost_le

theorem prgRedZero_phase_req {ℓ w n q m : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (hw : 0 < w) (hw64 : 64 ≤ w) :
    let RL := fsLiftCoin2R ℓ Pt C encT w hw
      (reSampR2 (fsSampFn ℓ Pt w hw) (fsPrgRedZeroAtomic C ℓ encT idOf (fsQ q) m))
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC (fsCoinSampCode ℓ Pt C encT w hw) (fsCoinQC ℓ Pt C encT w hw n)
      concreteCompMapCfmCode
    compReq E EC RL.init ≤ 2 ^ 14 ∧ compReq E EC RL.handlePre ≤ 2 ^ 14 ∧
    compReq E EC RL.chDone ≤ 2 ^ 14 ∧ compReq E EC RL.resume ≤ 2 ^ 14 ∧
    compReq E EC RL.handlePost ≤ 2 ^ 14 ∧ compReq E EC RL.finish ≤ 2 ^ 14 :=
  prgRed_phase_req_of_fin C encT idOf hw hw64 _ rfl rfl (hybFinishC_db _).1 (hybFinishC_db _).2

theorem prgRedAuth_phase_req {ℓ w n q m : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (hw : 0 < w) (hw64 : 64 ≤ w) :
    let RL := fsLiftCoin2R ℓ Pt C encT w hw
      (reSampR2 (fsSampFn ℓ Pt w hw) (fsPrgRedAuthAtomic C ℓ encT idOf (fsQ q) m))
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC (fsCoinSampCode ℓ Pt C encT w hw) (fsCoinQC ℓ Pt C encT w hw n)
      concreteCompMapCfmCode
    compReq E EC RL.init ≤ 2 ^ 14 ∧ compReq E EC RL.handlePre ≤ 2 ^ 14 ∧
    compReq E EC RL.chDone ≤ 2 ^ 14 ∧ compReq E EC RL.resume ≤ 2 ^ 14 ∧
    compReq E EC RL.handlePost ≤ 2 ^ 14 ∧ compReq E EC RL.finish ≤ 2 ^ 14 :=
  prgRed_phase_req_of_fin C encT idOf hw hw64 _ rfl rfl hybFinishAuthC_db.1 hybFinishAuthC_db.2

theorem multiRed_phase_req {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (hw : 0 < w) (hw64 : 64 ≤ w) (la : Bool) :
    let RL := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
      (reSampR2 (fsSampFn ℓ Pt w hw) (fsMultiRedAtomic C ℓ encT idOf (fsQ q) la))
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC
      (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) (J := slotOtccaTargetIfaceR ℓ Pt w hw) w hw)
      (slotOtccaQC ℓ Pt C encT w hw n) concreteCompMapCfmCode
    compReq E EC RL.init ≤ 2 ^ 14 ∧ compReq E EC RL.handlePre ≤ 2 ^ 14 ∧
    compReq E EC RL.chDone ≤ 2 ^ 14 ∧ compReq E EC RL.resume ≤ 2 ^ 14 ∧
    compReq E EC RL.handlePost ≤ 2 ^ 14 ∧ compReq E EC RL.finish ≤ 2 ^ 14 :=
  multiRed_phase_req_of_fin C encT idOf hw hw64 la _ rfl rfl (hybFinishC_db la).1 (hybFinishC_db la).2

theorem multiRedAuth_phase_req {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (hw : 0 < w) (hw64 : 64 ≤ w) (la : Bool) :
    let RL := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
      (reSampR2 (fsSampFn ℓ Pt w hw) (fsMultiRedAuthAtomic C ℓ encT idOf (fsQ q) la))
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC
      (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) (J := slotOtccaTargetIfaceR ℓ Pt w hw) w hw)
      (slotOtccaQC ℓ Pt C encT w hw n) concreteCompMapCfmCode
    compReq E EC RL.init ≤ 2 ^ 14 ∧ compReq E EC RL.handlePre ≤ 2 ^ 14 ∧
    compReq E EC RL.chDone ≤ 2 ^ 14 ∧ compReq E EC RL.resume ≤ 2 ^ 14 ∧
    compReq E EC RL.handlePost ≤ 2 ^ 14 ∧ compReq E EC RL.finish ≤ 2 ^ 14 :=
  multiRed_phase_req_of_fin C encT idOf hw hw64 la _ rfl rfl hybFinishAuthC_db.1 hybFinishAuthC_db.2

/-! #### Width headroom & `XQ` / `compSz` site-weight bounds -/

theorem fits_of_lt_2pow64 {w k : ℕ} (hWin : RAMWordWindow w) (hk : k < 2 ^ 64) :
    Fits w k :=
  lt_of_lt_of_le hk (Nat.pow_le_pow_right (by omega) hWin.1)

theorem fsQ_lt_pow31 {q : ℕ} (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) :
    fsQ q < 2 ^ 31 ∧ 25001 * fsQ q + 25005 < 2 ^ 47 := by
  have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  exact ⟨by omega, by omega⟩

private theorem sessOpTagBits_ptEnc_le : (sessOpTagBits .ptEnc).length ≤ 260 := by
  change (BitCodec.encode (3 : Nat)).length ≤ 260
  have := nat_encode_length_le_130 (k := 3) (by norm_num); omega

private theorem sessOpTagBits_hmac1_le :
    (sessOpTagBits (.sym (.hmacSha256Op 1))).length ≤ 400 := by
  change (BitCodec.encode (0 : Nat) ++ (BitCodec.encode (0 : Nat) ++ BitCodec.encode (1 : Nat))).length ≤ 400
  simp only [List.length_append]
  have := nat_encode_length_le_130 (k := 0) (by norm_num)
  have := nat_encode_length_le_130 (k := 1) (by norm_num); omega

private theorem sessOpTagBits_sym_other_le (o : AtomicSymOp) (ho : ∀ w, o ≠ .hmacSha256Op w) :
    (sessOpTagBits (.sym o)).length ≤ 260 := by
  have heq : sessOpTagBits (.sym o) =
      BitCodec.encode (0 : Nat) ++ BitCodec.encode (SessionPrim.symOpList.idxOf o + 1) := by
    cases o with | hmacSha256Op w => exact (ho w rfl).elim | _ => rfl
  rw [heq, List.length_append]
  have hidx : SessionPrim.symOpList.idxOf o ≤ SessionPrim.symOpList.length := List.idxOf_le_length
  have hlen : SessionPrim.symOpList.length = 10 := rfl
  have := nat_encode_length_le_130 (k := 0) (by norm_num)
  have := nat_encode_length_le_130 (k := SessionPrim.symOpList.idxOf o + 1) (by omega); omega

private theorem optBytes_encode_length_le {La : ℕ} (addrs : Option (List (BitVec 8)))
    (hal : ∀ a ∈ addrs, a.length ≤ La) :
    (BitCodec.encode addrs).length ≤ 9 * La + 2 := by
  rcases addrs with _ | a
  · change ([false] : List Bool).length ≤ _; simp
  · have ha := hal a rfl
    change (true :: BitCodec.encode a).length ≤ _
    rw [List.length_cons, bytes_bv8_encode_length a]; omega

theorem fsCovPrimCode_ptEnc_le {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'}
    {pe : TEmbed (sessPrimSpec ℓ Pt) T'} (hw : 0 < w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    {pre : List Bool} (hpre : pre.length ≤ 1) (x : Pt) :
    (fsCovPrimCode (C := C) (encT := encT) (pe := pe) ℓ Pt w hw n pre
      ⟨.inr (.inl .ptEncPk), rfl⟩).2.2.2 x ≤ 2 ^ 19 := by
  obtain ⟨kPt, hkPt, hPtLen⟩ := hPtF
  dsimp only [fsCovPrimCode, fsPrimAnsCap, sessDomSer]
  have ⟨ht, hb⟩ := prefixedFlatSer_time_le_of (ℓ := ℓ) (Pt := Pt) (w := w)
    (pre ++ sessOpTagBits .ptEnc) (sessDomTy ℓ Pt .ptEnc) rfl x (fc := 100) (bl := 800)
    (by dsimp only [sessDomTy, PtT, tyFlatConstBound]; omega)
    (by
      change ((pre ++ sessOpTagBits .ptEnc) ++ BitCodec.encode x).length ≤ 800
      simp only [List.length_append, hPtLen x]; have := sessOpTagBits_ptEnc_le; omega)
  omega

theorem fsCovPrimCode_hmac1_le {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'}
    {pe : TEmbed (sessPrimSpec ℓ Pt) T'} (hw : 0 < w)
    {pre : List Bool} (hpre : pre.length ≤ 1)
    (x : BitVec 256 × List (BitVec 8)) (hx : x.2.length ≤ 1) :
    (fsCovPrimCode (C := C) (encT := encT) (pe := pe) ℓ Pt w hw n pre
      ⟨.inr (.inr (.hmacSha256Op 1)), rfl⟩).2.2.2 x ≤ 2 ^ 19 := by
  dsimp only [fsCovPrimCode, fsPrimAnsCap, sessDomSer]
  have ⟨ht, hb⟩ := prefixedFlatSer_time_le_of (ℓ := ℓ) (Pt := Pt) (w := w)
    (pre ++ sessOpTagBits (.sym (.hmacSha256Op 1)))
    (sessDomTy ℓ Pt (.sym (.hmacSha256Op 1))) rfl x (fc := 200) (bl := 700)
    (by dsimp only [sessDomTy, AtomicSymOp.dom, BV256, B, tyFlatConstBound]; omega)
    (by
      change ((pre ++ sessOpTagBits (.sym (.hmacSha256Op 1))) ++
        (BitCodec.encode x.1 ++ BitCodec.encode x.2)).length ≤ 700
      simp only [List.length_append, bitvec_encode_length x.1, bytes_bv8_encode_length x.2]
      have := sessOpTagBits_hmac1_le; omega)
  omega

theorem fsCovPrimCode_deriveMsgKeys_le {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'}
    {pe : TEmbed (sessPrimSpec ℓ Pt) T'} (hw : 0 < w)
    {pre : List Bool} (hpre : pre.length ≤ 1)
    (x : BitVec 256 × BitVec 32 × Option (BitVec 256)) :
    (fsCovPrimCode (C := C) (encT := encT) (pe := pe) ℓ Pt w hw n pre
      ⟨.inr (.inr .deriveMsgKeys), rfl⟩).2.2.2 x ≤ 2 ^ 19 := by
  dsimp only [fsCovPrimCode, fsPrimAnsCap, sessDomSer]
  have hopt : (BitCodec.encode x.2.2).length ≤ 257 := by
    rcases x.2.2 with _ | sv
    · change ([false] : List Bool).length ≤ 257; simp
    · change (true :: BitCodec.encode sv).length ≤ 257; rw [List.length_cons, bitvec_encode_length]
  have ⟨ht, hb⟩ := prefixedFlatSer_time_le_of (ℓ := ℓ) (Pt := Pt) (w := w)
    (pre ++ sessOpTagBits (.sym .deriveMsgKeys))
    (sessDomTy ℓ Pt (.sym .deriveMsgKeys)) rfl x (fc := 400) (bl := 850)
    (by dsimp only [sessDomTy, AtomicSymOp.dom, BV256, U32, tyFlatConstBound]; omega)
    (by
      change ((pre ++ sessOpTagBits (.sym .deriveMsgKeys)) ++
        (BitCodec.encode x.1 ++ (BitCodec.encode x.2.1 ++ BitCodec.encode x.2.2))).length ≤ 850
      simp only [List.length_append, bitvec_encode_length x.1, bitvec_encode_length x.2.1]
      have := sessOpTagBits_sym_other_le .deriveMsgKeys (fun _ h => nomatch h); omega)
  omega

theorem fsCovPrimCode_aes256CbcEnc_le {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'}
    {pe : TEmbed (sessPrimSpec ℓ Pt) T'} (hw : 0 < w)
    {pre : List Bool} (hpre : pre.length ≤ 1)
    (x : BitVec 256 × BitVec 128 × Plain ℓ) :
    (fsCovPrimCode (C := C) (encT := encT) (pe := pe) ℓ Pt w hw n pre
      ⟨.inr (.inr .aes256CbcEnc), rfl⟩).2.2.2 x ≤ 2400 * ℓ + 2 ^ 23 := by
  dsimp only [fsCovPrimCode, fsPrimAnsCap, sessDomSer]
  have ⟨ht, hb⟩ := prefixedFlatSer_time_le_of (ℓ := ℓ) (Pt := Pt) (w := w)
    (pre ++ sessOpTagBits (.sym .aes256CbcEnc))
    (sessDomTy ℓ Pt (.sym .aes256CbcEnc)) rfl x (fc := 400) (bl := 8 * ℓ + 700)
    (by dsimp only [sessDomTy, AtomicSymOp.dom, BV256, ReductionDsl.BV128, PlainT, tyFlatConstBound]; omega)
    (by
      change ((pre ++ sessOpTagBits (.sym .aes256CbcEnc)) ++
        (BitCodec.encode x.1 ++ (BitCodec.encode x.2.1 ++ BitCodec.encode x.2.2))).length ≤ _
      simp only [List.length_append, bitvec_encode_length x.1, bitvec_encode_length x.2.1,
        plain_encode_length ℓ x.2.2]
      have := sessOpTagBits_sym_other_le .aes256CbcEnc (fun _ h => nomatch h); omega)
  omega

theorem fsCovPrimCode_signalMsgEncode_le {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'}
    {pe : TEmbed (sessPrimSpec ℓ Pt) T'} (hw : 0 < w)
    {pre : List Bool} (hpre : pre.length ≤ 1)
    (x : (AtomicSymOp.dom ℓ Pt .signalMsgEncode).denote)
    (hct : 9 * x.2.1.length + 1 ≤ 24 * ℓ + 2 ^ 16)
    (hpq : x.2.2.1.length ≤ 96)
    (haddr : ∀ a ∈ x.2.2.2.1, a.length ≤ 128) :
    (fsCovPrimCode (C := C) (encT := encT) (pe := pe) ℓ Pt w hw n pre
      ⟨.inr (.inr .signalMsgEncode), rfl⟩).2.2.2 x ≤ 4200 * ℓ + 2 ^ 24 := by
  dsimp only [fsCovPrimCode, fsPrimAnsCap, sessDomSer]
  rcases x with ⟨⟨v, rk, c1, c2⟩, ct, pq, addrs, id1, id2, mk⟩
  dsimp only at hct hpq haddr
  have ⟨ht, hb⟩ := prefixedFlatSer_time_le_of (ℓ := ℓ) (Pt := Pt) (w := w)
    (pre ++ sessOpTagBits (.sym .signalMsgEncode)) (sessDomTy ℓ Pt (.sym .signalMsgEncode)) rfl
    ((v, (rk, (c1, c2))), (ct, (pq, (addrs, (id1, (id2, mk))))))
    (fc := 1000) (bl := 24 * ℓ + 2 ^ 16 + 4500)
    (by dsimp only [sessDomTy, AtomicSymOp.dom, ReductionDsl.U8, PK, U32, B,
        ReductionDsl.IdKey, BV256, ReductionDsl.signalHdrT, tyFlatConstBound]; omega)
    (by
      have := optBytes_encode_length_le addrs haddr
      have := Computational.Proofs.WordRAM.Compile.CompMFTable.encode_publicKey_length rk
      have := Computational.Proofs.WordRAM.Compile.CompMFTable.encode_publicKey_length id1.publicKey
      have := Computational.Proofs.WordRAM.Compile.CompMFTable.encode_publicKey_length id2.publicKey
      have := bitvec_encode_length (v : BitVec 8)
      have := bitvec_encode_length (c1 : BitVec 32); have := bitvec_encode_length (c2 : BitVec 32)
      have := bytes_bv8_encode_length (ct : List (BitVec 8))
      have := bytes_bv8_encode_length (pq : List (BitVec 8))
      have := bitvec_encode_length (mk : BitVec 256)
      have := sessOpTagBits_sym_other_le .signalMsgEncode (fun _ h => nomatch h)
      change ((pre ++ sessOpTagBits (.sym .signalMsgEncode)) ++
        ((BitCodec.encode (v : BitVec 8) ++
            (BitCodec.encode rk ++ (BitCodec.encode (c1 : BitVec 32) ++ BitCodec.encode (c2 : BitVec 32)))) ++
          (BitCodec.encode (ct : List (BitVec 8)) ++
            (BitCodec.encode (pq : List (BitVec 8)) ++ (BitCodec.encode (addrs : Option (List (BitVec 8))) ++
              (BitCodec.encode id1.publicKey ++
                (BitCodec.encode id2.publicKey ++ BitCodec.encode (mk : BitVec 256)))))))).length ≤ _
      simp only [List.length_append]; omega)
  omega

theorem fsCovPrimCode_signalMsgVerifyMac_le_tight {ℓ w n Lw La : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'}
    {pe : TEmbed (sessPrimSpec ℓ Pt) T'} (hw : 0 < w)
    {pre : List Bool} (hpre : pre.length ≤ 1)
    (x : (AtomicSymOp.dom ℓ Pt .signalMsgVerifyMac).denote)
    (hwl : x.1.length ≤ Lw) (hal : ∀ a ∈ x.2.1, a.length ≤ La) :
    (fsCovPrimCode (C := C) (encT := encT) (pe := pe) ℓ Pt w hw n pre
      ⟨.inr (.inr .signalMsgVerifyMac), rfl⟩).2.2.2 x ≤ 880 * (Lw + La) + 2 ^ 20 := by
  dsimp only [fsCovPrimCode, fsPrimAnsCap, sessDomSer]
  rcases x with ⟨fw, addrs, id1, id2, mk⟩; dsimp only at hwl hal
  have ⟨ht, hb⟩ := prefixedFlatSer_time_le_of (ℓ := ℓ) (Pt := Pt) (w := w)
    (pre ++ sessOpTagBits (.sym .signalMsgVerifyMac)) (sessDomTy ℓ Pt (.sym .signalMsgVerifyMac)) rfl
    (fw, (addrs, (id1, (id2, mk)))) (fc := 500) (bl := 9 * (Lw + La) + 1100)
    (by dsimp only [sessDomTy, AtomicSymOp.dom, B, ReductionDsl.IdKey, BV256, tyFlatConstBound]; omega)
    (by
      have := optBytes_encode_length_le addrs hal
      have := Computational.Proofs.WordRAM.Compile.CompMFTable.encode_publicKey_length id1.publicKey
      have := Computational.Proofs.WordRAM.Compile.CompMFTable.encode_publicKey_length id2.publicKey
      have := bytes_bv8_encode_length (fw : List (BitVec 8))
      have := bitvec_encode_length (mk : BitVec 256)
      have := sessOpTagBits_sym_other_le .signalMsgVerifyMac (fun _ h => nomatch h)
      change ((pre ++ sessOpTagBits (.sym .signalMsgVerifyMac)) ++
        (BitCodec.encode (fw : List (BitVec 8)) ++
          (BitCodec.encode (addrs : Option (List (BitVec 8))) ++
            (BitCodec.encode id1.publicKey ++
              (BitCodec.encode id2.publicKey ++ BitCodec.encode (mk : BitVec 256)))))).length ≤ _
      simp only [List.length_append]; omega)
  omega

theorem fsCovPrimCode_signalMsgVerifyMac_le {ℓ w n Lw La : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'}
    {pe : TEmbed (sessPrimSpec ℓ Pt) T'} (hw : 0 < w)
    {pre : List Bool} (hpre : pre.length ≤ 1)
    (x : (AtomicSymOp.dom ℓ Pt .signalMsgVerifyMac).denote)
    (hwl : x.1.length ≤ Lw) (hal : ∀ a ∈ x.2.1, a.length ≤ La) :
    (fsCovPrimCode (C := C) (encT := encT) (pe := pe) ℓ Pt w hw n pre
      ⟨.inr (.inr .signalMsgVerifyMac), rfl⟩).2.2.2 x ≤ 900 * (Lw + La) + 2 ^ 20 :=
  (fsCovPrimCode_signalMsgVerifyMac_le_tight hw hpre x hwl hal).trans (by omega)

theorem fsCovPrimCode_aes256CbcDec_le_tight {ℓ w n Lc : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'}
    {pe : TEmbed (sessPrimSpec ℓ Pt) T'} (hw : 0 < w)
    {pre : List Bool} (hpre : pre.length ≤ 1)
    (x : BitVec 256 × BitVec 128 × List (BitVec 8)) (hct : x.2.2.length ≤ Lc) :
    (fsCovPrimCode (C := C) (encT := encT) (pe := pe) ℓ Pt w hw n pre
      ⟨.inr (.inr .aes256CbcDec), rfl⟩).2.2.2 x ≤ 880 * Lc + 700 * ℓ + 2 ^ 20 := by
  dsimp only [fsCovPrimCode, fsPrimAnsCap, sessDomSer]
  have ⟨ht, hb⟩ := prefixedFlatSer_time_le_of (ℓ := ℓ) (Pt := Pt) (w := w)
    (pre ++ sessOpTagBits (.sym .aes256CbcDec)) (sessDomTy ℓ Pt (.sym .aes256CbcDec)) rfl x
    (fc := 400) (bl := 9 * Lc + 700)
    (by dsimp only [sessDomTy, AtomicSymOp.dom, BV256, ReductionDsl.BV128, B, tyFlatConstBound]; omega)
    (by
      change ((pre ++ sessOpTagBits (.sym .aes256CbcDec)) ++
        (BitCodec.encode x.1 ++ (BitCodec.encode x.2.1 ++ BitCodec.encode x.2.2))).length ≤ _
      simp only [List.length_append, bitvec_encode_length x.1, bitvec_encode_length x.2.1,
        bytes_bv8_encode_length x.2.2]
      have := sessOpTagBits_sym_other_le .aes256CbcDec (fun _ h => nomatch h); omega)
  omega

theorem fsCovPrimCode_aes256CbcDec_le {ℓ w n Lc : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'}
    {pe : TEmbed (sessPrimSpec ℓ Pt) T'} (hw : 0 < w)
    {pre : List Bool} (hpre : pre.length ≤ 1)
    (x : BitVec 256 × BitVec 128 × List (BitVec 8)) (hct : x.2.2.length ≤ Lc) :
    (fsCovPrimCode (C := C) (encT := encT) (pe := pe) ℓ Pt w hw n pre
      ⟨.inr (.inr .aes256CbcDec), rfl⟩).2.2.2 x ≤ 900 * Lc + 700 * ℓ + 2 ^ 20 :=
  (fsCovPrimCode_aes256CbcDec_le_tight hw hpre x hct).trans (by omega)

theorem slotOtccaQC_enc_le {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw : 0 < w)
    (x : ((slotOtccaTargetIface ℓ Pt).dom .enc).denote)
    (hi : x.1.1 < 2 ^ 64)
    (had : (BitCodec.encode (fig8PubAdOfV x.1.2)).length ≤ sessSendMaxPub ℓ) :
    (slotOtccaQC ℓ Pt C encT w hw n).XQ (.inl (.inr (.inr .enc))) x ≤ 8000 * ℓ + 2 ^ 30 := by
  dsimp only [slotOtccaQC, fsSlotAnsCap, slotOtccaChalSer]
  rcases x with ⟨⟨i, ad⟩, m⟩; dsimp only at hi had
  have ⟨ht, hb⟩ := prefixedFlatSer_time_le_of (ℓ := ℓ) (Pt := Pt) (w := w)
    ([true] ++ otccaChalPrefix .enc) (slotAdT.prod PlainT) rfl ((i, ad), m)
    (fc := 1000) (bl := 44 * ℓ + 2 ^ 20 + 2 ^ 18)
    (by dsimp only [slotAdT, fig8PubAdT, ReductionDsl.fig8HdrT, PtT, ReductionDsl.lpubT,
        U32, B, BV256, PlainT, tyFlatConstBound]; omega)
    (by
      change ([true, false] ++ (((slotAdT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode (i, ad) ++
        BitCodec.encode (m : Plain ℓ))).length ≤ _
      rw [bitCodec_slotAd _ (i, ad)]
      change ([true, false] ++ ((BitCodec.encode (i : ℕ) ++ BitCodec.encode (fig8PubAdOfV ad)) ++
        BitCodec.encode (m : Plain ℓ))).length ≤ _
      simp only [List.length_cons, List.length_nil, List.length_append, plain_encode_length ℓ m]
      have := nat_encode_length_le_130 hi; dsimp only [sessSendMaxPub] at had; omega)
  omega

theorem slotOtccaQC_dec_le {ℓ w n Lad Lser : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw : 0 < w)
    (x : ((slotOtccaTargetIface ℓ Pt).dom .dec).denote)
    (hi : x.1.1 < 2 ^ 64)
    (had : (BitCodec.encode (fig8PubAdOfV x.1.2)).length ≤ Lad)
    (hser : x.2.1.1.length ≤ Lser) :
    (slotOtccaQC ℓ Pt C encT w hw n).XQ (.inl (.inr (.inr .dec))) x ≤
      100 * Lad + 900 * Lser + 1000 * ℓ + 2 ^ 22 := by
  dsimp only [slotOtccaQC, fsSlotAnsCap, slotOtccaChalSer]
  rcases x with ⟨⟨i, ad⟩, ⟨⟨ser, tag⟩, salt⟩⟩; dsimp only at hi had hser
  have ⟨ht, hb⟩ := prefixedFlatSer_time_le_of (ℓ := ℓ) (Pt := Pt) (w := w)
    ([true] ++ otccaChalPrefix .dec) (slotAdT.prod wireSaltCtT) rfl
    ((i, ad), ((ser, tag), salt)) (fc := 1200) (bl := Lad + 9 * Lser + 500)
    (by dsimp only [slotAdT, fig8PubAdT, ReductionDsl.fig8HdrT, PtT, ReductionDsl.lpubT,
        U32, B, BV256, wireSaltCtT, U64, tyFlatConstBound]; omega)
    (by
      have := bytes_bv8_encode_length (ser : List (BitVec 8))
      have := bitvec_encode_length (tag : BitVec 64); have := bitvec_encode_length (salt : BitVec 256)
      change ([true, true] ++ (((slotAdT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode (i, ad) ++
        ((BitCodec.encode (ser : List (BitVec 8)) ++ BitCodec.encode (tag : BitVec 64)) ++
          BitCodec.encode (salt : BitVec 256)))).length ≤ _
      rw [bitCodec_slotAd _ (i, ad)]
      change ([true, true] ++ ((BitCodec.encode (i : ℕ) ++ BitCodec.encode (fig8PubAdOfV ad)) ++
        ((BitCodec.encode (ser : List (BitVec 8)) ++ BitCodec.encode (tag : BitVec 64)) ++
          BitCodec.encode (salt : BitVec 256)))).length ≤ _
      simp only [List.length_cons, List.length_nil, List.length_append]
      have := nat_encode_length_le_130 hi; omega)
  omega

end HybridCostedShared


theorem compXBSum_le_dynX_of_fsOpB {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} (hw64 : 64 ≤ w)
    (A : AnsPred J) (hfin : GsuppFiniteAll J A)
    (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) J)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicFsOps ℓ Pt C encT) J Γ t)
    (hOps : CompOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) cm) :
    CompXBSum A (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC cm
      (dynX A (fsSiteD (w := w) EC) cm) := by
  obtain ⟨X, hX, hle⟩ := compXB_le_dynX_of_fsOpB hw64 A hfin EC cm hOps
  exact (CompXBSum.of_compXB hX).mono hle

end Computational.Proofs.WordRAM.Session.FsSim2Base
