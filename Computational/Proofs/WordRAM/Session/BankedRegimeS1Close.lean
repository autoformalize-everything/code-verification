/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.BankedRegimeS1Core -- proof-setup: allow-public-import SessionS1PhaseSpecs, SessAdv1Spec, SessCoin1Spec, dynSessionRAMRedsTight, and sessAllPrimCap appear in public closed S1 specs
public import Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile -- proof-setup: allow-public-import SessHonestAns appears in public epoch0Red and uniformStartRed S1 specs
import Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionEngine
import Computational.Proofs.WordRAM.Session.AutoSessBankedCore
import Computational.Proofs.WordRAM.Session.DynSessionRAMRedsTightStaticAll
import Computational.Proofs.WordRAM.Session.ElimDynTransferBase
import Computational.Proofs.WordRAM.Session.SpkEpoch0Side
import Computational.Proofs.WordRAM.Session.SpkHop2PrgInst
import Computational.Proofs.WordRAM.Session.SpkHop2RecvExprSOK
import Computational.Proofs.WordRAM.Session.SpkHop2StepTrackSOK
import Computational.Proofs.WordRAM.Session.SpkLeakDlInjCrArms
import Computational.Proofs.WordRAM.Session.SpkLeakSendArm
import Computational.Proofs.WordRAM.Session.SpkLeakSendKem
import Mathlib.Tactic.Linarith

/-!
# Unconditionally Closed Slice `s1` (`#25`–`#29` + `spkLeakRedU`) (`Session/BankedRegimeS1Close`)

**Not trusted.** Discharges the `q`-free extra-word (`WCost`) bounds via a unified query-only
`DynF` calculus (reusing existing `fits` and `post` certificates without re-proving invariants)
and closes all 6 Slice `s1` transducers (`spkLeakRed`, `spkLeakRedU`, `hop2PrgRedK`,
`hop2PrfRedK`, `epoch0Red`, `uniformStartRed`) of `dynSessionRAMRedsTight`.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.BankedRegimeS1Close

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoGames.SM (boolEq orE otherE pGet posTy)
open CryptoVerification.E2E (Bytes ratchetCostBudgetN spkHopBudgetN spkSwapHybridCount)
open CryptoVerification.E2E.Abstract (ptPrfAnsBudget sessGameAnsBudget sessionGameAnsBound)
open CryptoVerification.E2E.RAM (PtPrfG SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open _root_.ReductionDsl (AtomicPureOp B BV256 BV512 Comp CostedReduction Env Expr GameCodec GhostStT Iface Ops
  PK PlainT PtT Sig Ty U64 Var atomicSessionOps atomicSig coinOnlyIface e2eSessionCodec
  extractPtPrfBaseIface liftRen recvResultT)
open SessionPrim (AtomicSpqrKemOp sessPrimSpec)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drCrArmC)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eAfterCorrAllowedE e2eChallContainsE
  e2eCompContainsE e2eCorrAllowedE e2eCorrOKE e2eGsB e2eGsChall e2eGsComp e2eGsCorrs e2eGsEpoch
  e2eGsIdx e2eGsLeaks e2eGsMaxAcc e2eGsSetWin e2eGsSt e2eGsTL e2eGsTrans e2eGsTy e2eGsWin
  e2eInWindowE e2eRecComp e2eRecPos e2eRecordE e2eTrivialE
  recvResultAccE recvResultRejE smRCorrE smRRecvE)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (eLet)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (initFixedSpkBobE)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (atomicDraw256 coinE2EIface
  drReceiveAtomicC liftCompCoins liftExpr liftTy renExpr sessCurveOp sessGroupOp sessPtDecOp
  sessPureOp sessSpqrKemOp wk1Comp wk1Expr wk1Ren zeroPqxdhPrims)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg (spkHop2PrfProgHaltedReal
  spkHop2PrfProgHaltedTier1 spkHop2PrgProgHaltedReal spkHop2PrgProgHaltedTier1)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step (chPreE2EC findHonestWireIdxE
  hop2HaltedStTy hop2InitBodyTrackC hop2InitPrfTrackC hop2SendAfterPreTrackC hop2StepTrackC
  hstBase hstMk hstTr hstWires queries_hop2InitPrfTrackC queries_hop2StepTrackC sendPostE2EC
  trPreE2EC)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg (spkLeakRedHaltedTier1
  spkLeakRedRInProgHaltedReal)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgStep (spkStepHaltedC
  spkStepHaltedC_queries)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub (findRevHonestWiresIdxE
  sendOrChallArgT spkDlArmHaltedC spkHaltedStTy spkInitHaltedC spkInitHaltedC_queries
  spkSendOrChallHaltedC)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub (b64Take48ToB32E
  kemOnDeliverPostAtomicE kemTrackDeliverAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (initKemTrackAtomicE
  initV1BraidStAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (kemSentEntryT kemTrackT
  sessionEmbed stepKemFailSendPairC stepPostKemSendE trE_cand trE_st)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (idKeyLitE idKeyPairLitE)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs (Hop2Mode auxBad auxCoins auxIdx
  auxLazy auxMade auxMk auxSetBad compCoinToPrf dhTargetPtAtomicE dlPostE2EE dlPreE2EE
  draw256Coin drawBoolCoin hasSenderChainE2EE hop2AuxTy hop2ChallTy hop2CommitE hop2DHC hop2DlArmC
  hop2EntryTy hop2IjArmC hop2InitAliceE2EE hop2InitGsE2EE hop2LazyC hop2LookupE hop2RecvC
  hop2RecvResTy ijPostHop2E2EE ijPreE2EE pSetLocal prfOracleMode
  prgCoinMode sCurveOp sGroupOp sPtDecOp sPureOp stChall stGs stMk stS)
open Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs (ijPostE2EE receiveSpkAtomicC
  spkDlArmC spkIjArmC spkInitAliceE2EE spkInitGsE2EE)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork loopX)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl TEmbed guardQ liftC liftE qFree
  withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.SessionCostedHalt (qepClamp)
open Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables (e2eOps e2eSig)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW gsupp wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt (WCost)
open Computational.Proofs.WordRAM.Link.BankedChainStages (primCallWords)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.AutoSessBankedCore (dynPatchInitOnlyRed_init_queries_eq
  dynX_wt_le_div exprWork_zero wCost_mono_rem wCost_of_dynX_wt wtSite)
open Computational.Proofs.WordRAM.Session.BankedRegimeS1Core (S1ExtraWordsOK SessionS1PhaseSpecs
  dynSpkLeakRedU_s1RuntimePhases hop2Coin_s1Phases_budget hop2PtPrf_s1Phases_budget
  mul_1024_primExtra_le_coinTight_XQ mul_1024_wtStageExtra_le_baseTight_XQ
  sessBaseTight_s1Phases_budget sessCoinTight_extraWords_of_runtime sessCoinTight_s1Phases_budget
  sessGameAnsBudget_le_sessionGameAnsBound)
open Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ (wtStageExtra)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessAdv1Spec SessCoin1Spec
  sessPhaseTimeStd sessQueryMaxPtPrf sessRefuseCtCap)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT PureOpLift defaultIdKey dynIdKeyE
  dynInTy elimDynComp elimDynExpr instDynComp instDynExpr instDynExpr_liftStaticE liftStaticC
  liftStaticE pureOpLiftSession ren2)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynHop2PrfRedKTier1
  dynHop2PrgRedKTier1 dynPatchInitOnlyRed dynSpkLeakRedTier1 elimDynInitOnlyRed
  mkInitOnlyDynRed patchIdPairBound patchIdPairExpr patchIdPairFst patchIdsInComp patchIdsInExpr)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynEpoch0Red_redOps_spqrSplit
  dynFig8XS dynHop2PrfRedKTier1_redOps_spqrSplit dynHop2PrgRedKTier1_redOps_spqrSplit
  dynSpkLeakRedTier1_redOps_spqrSplit dynUniformStartRed_redOps_spqrSplit)
open Computational.Proofs.WordRAM.Session.DynSessionBounded (dynSpkLeakRedTier1_gameQueries_le
  dynSpkLeakRedTier1_wOpSamp_le)
open Computational.Proofs.WordRAM.Session.DynSessionRAMRedsTightStatic (SessStaticOK)
open Computational.Proofs.WordRAM.Session.DynSessionRAMRedsTightStaticAll
  (dynSessionRAMRedsTight_static)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynEpoch0Red_sessHonestAns
  dynEpoch0Red_size_and_costs dynEpoch0Red_tightRuntime dynEpoch0Red_wOpSamp_le
  dynHop2PrfRedKTier1_runtimeBounds dynHop2PrfRedKTier1_size_and_costs
  dynHop2PrfRedKTier1_totalQueries_le dynHop2PrfRedKTier1_wOpSampNonPtEq_le
  dynHop2PrgRedKTier1_runtimeBounds dynHop2PrgRedKTier1_size_and_costs
  dynHop2PrgRedKTier1_wOpSampNonPtEq_le dynSessionRAMRedsTight dynSessionRAMRedsTight_regs_bounds
  dynSpkLeakRedTier1_size_and_costs dynUniformStartRed_sessHonestAns
  dynUniformStartRed_size_and_costs dynUniformStartRed_tightRuntime dynUniformStartRed_wOpSamp_le)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (env_get_succ env_get_zero)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (wOpSamp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (compFitsW_renameM dynX_renameM envHd envTl
  wireEval_renameM)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (coinEmb dropSamplePtC isSamplePt
  liftSessBaseRed liftSessCoinBaseRed noSamp noSamplePt_sessCoinPt_liftC noSamplePt_sessPt_liftC
  ptStbl ptStblC sessBaseIface sessBaseReSampFn sessBaseReSampWireBij sessCoinBaseIface
  sessCoinBaseReSampFn sessCoinBaseReSampWireBij sessTblC withAtomicSmp)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessOkOpB)
open Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile (SessHonestAns)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.SessionAllPrimCap (sessAllPrimCap
  shortAnsNonemptyAt_sessAllPrimCap)
open Computational.Proofs.WordRAM.Session.SpkCompile (compileSessCoinBase extractPtPrfBaseWireBij)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (GhostSnapTightW exprTrivFits
  ok_iteE ok_monoB ok_noOpE ok_pureE ok_trivE)
open Computational.Proofs.WordRAM.Session.SpkDrSimDrRecv (ok_receiveSpkAtomicC)
open Computational.Proofs.WordRAM.Session.SpkDrSimDrSend (ok_checkRatchetKeyOnCurve)
open Computational.Proofs.WordRAM.Session.SpkEpoch0InjRefuse (e0IjRefuseB e0IjRefuseCondE
  e0IjRefuse_ok exprFitsW_of_shapeOK)
open Computational.Proofs.WordRAM.Session.SpkEpoch0SendArm (e0SendB e0SendB_le_XS)
open Computational.Proofs.WordRAM.Session.SpkEpoch0Side (e0_hnW_of_widthOK)
open Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach (E0GsFit E0TrackFit e0Cap e0KemDlB
  e0_bv256_fit e0_capFit e0_qenc_valFitsW)
open Computational.Proofs.WordRAM.Session.SpkEpoch0Step (e0_qenc_dl e0_qenc_ij)
open Computational.Proofs.WordRAM.Session.SpkHop2InitFinishSOK (Hop2CoreInv Hop2GsCoreInv
  Hop2ModeCerts Hop2Reach embedAtomicSmp embedAtomicSmp_empty_eq embedAtomicSmp_prf_eq
  embedAtomicSmp_wk1Comp fits_of_lt64 hop2PrfModeCerts hop2PrgModeCerts hop2_fits_bundle
  ok_draw256_embed ok_hop2InitBodyTrackC_tight valFitsW_smQT)
open Computational.Proofs.WordRAM.Session.SpkHop2KemTrackSOK (KemTrInv noPtEqC_stepKemFailSendPairC
  noPtEqE_findHonestWireIdxE noPtEqE_kemOnDeliverPostAtomicE)
open Computational.Proofs.WordRAM.Session.SpkHop2LiftKit (noPtEqC_liftCompEmpty noPtEqC_renameM
  noPtEqE_liftExpr noPtEqE_renameM ok_ptDh ok_ptIsZero ok_rootExpandPrg ok_signalMsgParse
  renComp_eq_renameM renExpr_eq_renameM spkPureOnlyE_renameM wk1Expr_eq_renameM)
open Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.SpkLiftCtxExt (ok_notE ok_renExpr
  ok_wk1Expr)
open Computational.Proofs.WordRAM.Session.SpkHop2PrgInst (drSimFullCerts_inst
  hop2RecvExprCerts_inst hop2_wire4096_fit)
open Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit (Hop2BaseRuntimeBounds
  Hop2CoinRuntimeBounds Hop2LiftCtx PtEqTagWit hop2CoinLiftCtx hop2PtPrfLiftCtx mkPtEqRet noPtEqC
  oPtEq ptEqTagBase? ptEqTagCoin? unqueryPtEqC unqueryPtEqC_liftReC_of_noPtEqC
  unqueryPtEqC_renameM_eq unqueryPtEqR)
open Computational.Proofs.WordRAM.Session.SpkHop2PureKit (liftExpr_ite ok_eval20 ok_trivial20)
open Computational.Proofs.WordRAM.Session.SpkHop2RecvExprSOK (Hop2AuxCoreInv)
open Computational.Proofs.WordRAM.Session.SpkHop2StepRecvBkSOK (ok_ijPreE2EE)
open Computational.Proofs.WordRAM.Session.SpkHop2StepRecvTreeSOK (Hop2RecvExprCerts
  hop2AuxMidInv_of_core noPtEqE_wk1_liftExpr ok_finishHop2DHAtomicC ok_hop2FinishNoneC
  ok_hop2LazyC ok_hop2SendHalfSomeC)
open Computational.Proofs.WordRAM.Session.SpkHop2StepSendPreSOK (isOpFreeE_e2eAfterCorrAllowedE
  isOpFreeE_e2eGsMk isOpFreeE_e2eRecordE ok_chPreE2EC ok_trPreE2EC)
open Computational.Proofs.WordRAM.Session.SpkHop2StepSendSubSOK (DrSimFullCerts Hop2GsMidSendInv
  isOpFreeE ok_drSendC_sendPost)
open Computational.Proofs.WordRAM.Session.SpkLeakDlInjCrArms (ok_kemOnDeliverPostPolyE
  spkLeakCrArm_cert spkLeakDlArm_cert spkLeakDlB_le_XS spkLeakIjArm_cert spkLeakIjB_le_XS)
open Computational.Proofs.WordRAM.Session.SpkLeakSendArm (spkLeakSendArm_cert)
open Computational.Proofs.WordRAM.Session.SpkLeakSendKem (ok_nextKemCandC)
open Computational.Proofs.WordRAM.Session.SpkLeakSimReach (SpkLeakReach SpkLeakStFit spkCtx
  spkLeakFinCert spkLeakInitCert spkLeakReach_valFitsW spkLeakStepCert_of_armBudgets)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps (v1SpkHaltedTier1_spkLeakRed_redOps_spqrSplit)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (smRBits)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SessBaseTightRuntimeBounds
  SessCoinTightRuntimeBounds SpkLiftCtx dropSamplePtC_renameM_eq elimDynComp_liftStaticC
  elimDyn_liftC_patchIdsInComp_transfer isPtEqOp liftC_renameM_eq liftE_of_qFree_local
  liftE_renameM_eq mkSpkSessCoinParamsTight noPtEqE noSamp_liftC_local noSamp_liftE_local
  reSampC_renameM_eq sessBasePtPrfAnsPredTight
  sessBasePtPrf_gsuppFiniteAll_tight sessBaseTightRuntimeBounds_dynPatchInitOnlyRed
  sessBaseTightRuntimeBounds_of_sessOK sessCoinBaseAnsPredTight sessCoinBase_gsuppFiniteAll_tight
  spkFlatInputTy2048_dynInTy_bv256 spkFlatInputTy2048_dynInTy_hop2Chall
  spkFlatInputTy2048_dynInTy_prod_bv256 spkOpCapTight spkOpDomSlope spkOpQConst spkPureOnlyE
  spkTight_transfer_init wk1Comp_eq_renameM)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (spkSessRespCap spkSessXF spkSessXI spkSessXS)

/-! ## §1. Unified Query-Only `DynF` Calculus (`wtSite` & `noQueriesC`) -/

section DynFEngine

private theorem env_v3_eq {S : Sig} {O : Ops S} {a b c d : Ty S} {Γ : List (Ty S)}
    (ρ : Env (a :: b :: c :: d :: Γ)) :
    (Expr.v3 (O := O)).eval ρ = envHd (envTl (envTl (envTl ρ))) := by
  rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; rfl

private theorem env_v4_eq {S : Sig} {O : Ops S} {a b c d e : Ty S} {Γ : List (Ty S)}
    (ρ : Env (a :: b :: c :: d :: e :: Γ)) :
    (Expr.v4 (O := O)).eval ρ = envHd (envTl (envTl (envTl (envTl ρ)))) := by
  rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩; rfl

private theorem wtSite_f {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (wt : (wireSpec I).Domain → ℕ) : (wtSite (O := O) wt).f = fun _ _ => 0 := rfl

private theorem dynX_bind_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) (W : SiteD O I) {Γ : List (Ty S)} {a b : Ty S}
    (c : Comp O I Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ) :
    dynX A W (.bind c k) ρ =
      dynX A W c ρ + sSup ((fun x => dynX A W k (.cons x ρ)) '' gsupp I A (wireEval c ρ)) := rfl

private theorem loopX_zero {α : Type} (K : ℕ) (xs : List α) : loopX K xs (fun _ => 0) = 0 := by
  unfold loopX
  induction xs.take K with
  | nil => rfl
  | cons _ _ ih => dsimp only [List.map, List.sum_cons]; rw [ih]

private def noQueriesC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query _ _ => false
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      noQueriesC c && noQueriesC k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => noQueriesC b

private theorem sSup_le_of_forall (S : Set ℕ) (B : ℕ) (h : ∀ v ∈ S, v ≤ B) : sSup S ≤ B := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [csSup_empty]; exact Nat.zero_le B
  · exact csSup_le hne h

private theorem sSup_eq_zero_of_forall_zero (S : Set ℕ) (h : ∀ v ∈ S, v = 0) : sSup S = 0 :=
  le_antisymm (sSup_le_of_forall S 0 fun v hv => (h v hv).le) (Nat.zero_le _)

private theorem dynX_wtSite_eq_zero_of_noQueriesC {S : Sig} {O : Ops S} {ι : Type}
    {T : OracleSpec ι} {I : Iface S T} (A : AnsPred I) (wt : (wireSpec I).Domain → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      noQueriesC cm = true → dynX A (wtSite wt) cm ρ = 0
  | _, _, .ret e, ρ, _ => exprWork_zero e ρ
  | _, _, .sample _ e, ρ, _ => by dsimp only [dynX, wtSite]; rw [exprWork_zero e ρ]
  | _, _, .query _ _, _, h => Bool.noConfusion h
  | _, _, .bind c k, ρ, h => by
      obtain ⟨hc, hk⟩ := Bool.and_eq_true_iff.mp h
      dsimp only [dynX]; rw [dynX_wtSite_eq_zero_of_noQueriesC A wt c ρ hc, Nat.zero_add]
      exact sSup_eq_zero_of_forall_zero _ fun _ ⟨x, _, hx⟩ =>
        hx ▸ dynX_wtSite_eq_zero_of_noQueriesC A wt k (.cons x ρ) hk
  | _, _, .ite b c d, ρ, h => by
      obtain ⟨hc, hd⟩ := Bool.and_eq_true_iff.mp h
      dsimp only [dynX, wtSite_f]; rw [exprWork_zero b ρ, Nat.zero_add]
      split_ifs
      · exact dynX_wtSite_eq_zero_of_noQueriesC A wt c ρ hc
      · exact dynX_wtSite_eq_zero_of_noQueriesC A wt d ρ hd
  | _, _, .caseOpt e n s, ρ, h => by
      obtain ⟨hn, hs⟩ := Bool.and_eq_true_iff.mp h
      dsimp only [dynX, wtSite_f]; rw [exprWork_zero e ρ, Nat.zero_add]
      cases e.eval ρ with
      | none => exact dynX_wtSite_eq_zero_of_noQueriesC A wt n ρ hn
      | some v => exact dynX_wtSite_eq_zero_of_noQueriesC A wt s (.cons v ρ) hs
  | _, _, .caseSum e l r, ρ, h => by
      obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
      dsimp only [dynX, wtSite_f]; rw [exprWork_zero e ρ, Nat.zero_add]
      cases e.eval ρ with
      | inl v => exact dynX_wtSite_eq_zero_of_noQueriesC A wt l (.cons v ρ) hl
      | inr v => exact dynX_wtSite_eq_zero_of_noQueriesC A wt r (.cons v ρ) hr
  | _, _, .iter n e body, ρ, h => by
      dsimp only [dynX, wtSite_f]; rw [exprWork_zero e ρ, Nat.zero_add]
      rw [sSup_eq_zero_of_forall_zero _ (by
        rintro _ ⟨_, _, a, _, rfl⟩; exact dynX_wtSite_eq_zero_of_noQueriesC A wt body (.cons a ρ) h),
        Nat.mul_zero]
  | _, _, .findM K l p, ρ, h | _, _, .anyM K l p, ρ, h | _, _, .mapM K l p, ρ, h => by
      dsimp only [dynX, wtSite_f]; rw [exprWork_zero l ρ, Nat.zero_add]
      rw [show (fun x => dynX A (wtSite wt) p (.cons x ρ)) = fun _ => 0 from
        funext fun x => dynX_wtSite_eq_zero_of_noQueriesC A wt p (.cons x ρ) h]
      exact loopX_zero K (l.eval ρ)
  | _, _, .consumeFirstM K l p mk, ρ, h => by
      dsimp only [dynX, wtSite_f]; rw [exprWork_zero l ρ, Nat.zero_add]
      rw [show (fun x => dynX A (wtSite wt) p (.cons x ρ) + exprWork (fun _ _ => 0) mk (.cons x ρ)) =
          fun _ => 0 from funext fun x => by
        rw [dynX_wtSite_eq_zero_of_noQueriesC A wt p (.cons x ρ) h, exprWork_zero mk (.cons x ρ)]]
      exact loopX_zero K (l.eval ρ)
  | _, _, .foldM K l z f, ρ, h => by
      dsimp only [dynX, wtSite_f]; rw [exprWork_zero l ρ, exprWork_zero z ρ, Nat.zero_add]
      rw [sSup_eq_zero_of_forall_zero _ (by
        rintro _ ⟨_, _, x, _, acc, _, rfl⟩
        exact dynX_wtSite_eq_zero_of_noQueriesC A wt f (.cons x (.cons acc ρ)) h), Nat.mul_zero]

private theorem noQueriesC_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      noQueriesC (cm.renameM ξ) = noQueriesC cm
  | _, _, _, .ret _, _ | _, _, _, .sample _ _, _ | _, _, _, .query _ _, _ => rfl
  | _, _, _, .bind c k, ξ | _, _, _, .ite _ c k, ξ
  | _, _, _, .caseOpt _ c k, ξ | _, _, _, .caseSum _ c k, ξ => by
      dsimp only [Comp.renameM, noQueriesC]; rw [noQueriesC_renameM c, noQueriesC_renameM k]
  | _, _, _, .iter _ _ b, ξ | _, _, _, .findM _ _ b, ξ | _, _, _, .anyM _ _ b, ξ
  | _, _, _, .mapM _ _ b, ξ | _, _, _, .consumeFirstM _ _ b _, ξ
  | _, _, _, .foldM _ _ _ b, ξ => by
      dsimp only [Comp.renameM, noQueriesC]; rw [noQueriesC_renameM b]

private theorem gsupp_pure_eq {S : Sig} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (A : AnsPred I) {α : Type} (v : α) : gsupp I A (pure v) = {v} := by
  ext x; simp [gsupp]

private theorem dynX_bind_ret_wtSite {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (wt : (wireSpec I).Domain → ℕ) {Γ : List (Ty S)} {a b : Ty S}
    (e : Expr O Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ) :
    dynX A (wtSite wt) (.bind (.ret e) k) ρ = dynX A (wtSite wt) k (.cons (e.eval ρ) ρ) := by
  rw [dynX_bind_eq]; dsimp only [dynX, wtSite_f, wireEval]
  rw [exprWork_zero e ρ, Nat.zero_add, gsupp_pure_eq, Set.image_singleton, csSup_singleton]

private theorem dynX_bind_noQ_wtSite {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (wt : (wireSpec I).Domain → ℕ) {Γ : List (Ty S)} {a b : Ty S}
    (c : Comp O I Γ a) (k : Comp O I (a :: Γ) b) (hk : noQueriesC k = true) (ρ : Env Γ) :
    dynX A (wtSite wt) (.bind c k) ρ = dynX A (wtSite wt) c ρ := by
  rw [dynX_bind_eq, sSup_eq_zero_of_forall_zero _ (by
    rintro _ ⟨x, _, rfl⟩; exact dynX_wtSite_eq_zero_of_noQueriesC A wt k (.cons x ρ) hk),
    Nat.add_zero]

private theorem spkHopBudgetN_mul_64_ge (q qep ℓ : ℕ) :
    819200000 * (q + 1) ≤ 64 * spkHopBudgetN q qep ℓ := by
  have hmj : maxForwardJumps = 25000 := rfl
  have hmin : 12800000 * (q + 1) ≤ spkHopBudgetN q qep ℓ := by
    unfold spkHopBudgetN; rw [hmj]; exact le_min (by omega) (by nlinarith)
  omega

end DynFEngine

section S1ClosePriv

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "LE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam)

omit [BitCodec Pt] [SampleableType Pt] in
private theorem unqueryPtEqC_none {ι : Type} {T : OracleSpec ι} {J : Iface ASig T} :
    ∀ {Γ : List (Ty ASig)} {t : Ty ASig} (cm : Comp AOps J Γ t),
      unqueryPtEqC (J := J) (fun _ => none) cm = cm
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [unqueryPtEqC]; rw [unqueryPtEqC_none c, unqueryPtEqC_none k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [unqueryPtEqC]; rw [unqueryPtEqC_none b]

omit [BitCodec Pt] [SampleableType Pt] in
private theorem noQueriesC_mkPtEqRet_s1 {ι : Type} {T : OracleSpec ι} {J : Iface ASig T}
    {Γ : List (Ty ASig)} {td tc : Ty ASig} (hp : PtEqTagWit td tc) (e : Expr AOps Γ td) :
    noQueriesC (mkPtEqRet (J := J) hp e) = true := by rcases hp with ⟨rfl, rfl⟩; rfl

omit [BitCodec Pt] [SampleableType Pt] in
private theorem spkPureOnlyE_liftExpr_of_isOpFreeE :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (e : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ t),
      isOpFreeE e = true →
      spkPureOnlyE (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) e) = true
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .op _ _, h => Bool.noConfusion h
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h | _, _, .some a, h
  | _, _, .len a, h | _, _, .tconst a, h => spkPureOnlyE_liftExpr_of_isOpFreeE a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h
  | _, _, .mapB _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h; dsimp only [liftExpr, spkPureOnlyE]
      rw [spkPureOnlyE_liftExpr_of_isOpFreeE a ha, spkPureOnlyE_liftExpr_of_isOpFreeE b hb]; rfl
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h
  | _, _, .foldrB _ a b c, h | _, _, .tset a b c, h => by
      obtain ⟨⟨ha, hb⟩, hc⟩ := (Bool.and_eq_true_iff.mp h).imp_left Bool.and_eq_true_iff.mp
      dsimp only [liftExpr, spkPureOnlyE]
      rw [spkPureOnlyE_liftExpr_of_isOpFreeE a ha, spkPureOnlyE_liftExpr_of_isOpFreeE b hb,
        spkPureOnlyE_liftExpr_of_isOpFreeE c hc]; rfl

omit [BitCodec Pt] [SampleableType Pt] in
private theorem spkPureOnlyE_wk1_liftExpr_of_isOpFreeE {a b : Ty (e2eSig ℓ)} {Γ : List (Ty ASig)}
    (e : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) [a] b) (hop : isOpFreeE e = true) :
    spkPureOnlyE (wk1Expr (Γ := Γ) (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) e)) = true := by
  rw [wk1Expr_eq_renameM, spkPureOnlyE_renameM]; exact spkPureOnlyE_liftExpr_of_isOpFreeE e hop

private theorem liftUqC_of_noPtEq (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {t : Ty ASig} (c : Comp AOps (withAtomicSmp hctx.base.I₀) Γ t)
    (hno : noPtEqC c = true) :
    unqueryPtEqC hctx.ptEqTag? (hctx.base.liftReC c) = hctx.base.liftReC c :=
  unqueryPtEqC_liftReC_of_noPtEqC hctx.base (fun _ => hctx.hRawPtEq) c hno

section DynFCtx

variable (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)

private theorem liftRe_congr_s1 {Γ : List (Ty ASig)} {t : Ty ASig}
    {c₁ c₂ : Comp AOps (withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) Γ t}
    (heq : c₁ = c₂)
    (h₁ : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt c₁ = true)
    (h₂ : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt c₂ = true) :
    reSampC ctx.f (dropSamplePtC c₁ h₁) = reSampC ctx.f (dropSamplePtC c₂ h₂) := by
  subst heq; rfl

private theorem noSamp_of_eq_s1 {Γ : List (Ty ASig)} {t : Ty ASig}
    {c₁ c₂ : Comp AOps (withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) Γ t}
    (heq : c₁ = c₂)
    (h₁ : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt c₁ = true) :
    noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt c₂ = true := by
  subst heq; exact h₁

private theorem liftReE_of_eq {Γ : List (Ty ASig)} {t : Ty ASig} (e : Expr AOps Γ t)
    (rhs : Comp AOps (withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) Γ t)
    (hl : liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl e = rhs) :
    ∃ hno, ctx.liftReE e = reSampC ctx.f (dropSamplePtC rhs hno) :=
  let hno := noSamp_of_eq_s1 ctx hl
    (noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt e)
  ⟨hno, liftRe_congr_s1 ctx hl _ hno⟩

private theorem liftReC_of_eq {Γ : List (Ty ASig)} {t : Ty ASig}
    (c : Comp AOps (withAtomicSmp ctx.I₀) Γ t)
    (rhs : Comp AOps (withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) Γ t)
    (hl : liftC (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl c = rhs) :
    ∃ hno, ctx.liftReC c = reSampC ctx.f (dropSamplePtC rhs hno) :=
  let hno := noSamp_of_eq_s1 ctx hl
    (noSamp_liftC_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt ctx.hbad c)
  ⟨hno, liftRe_congr_s1 ctx hl _ hno⟩

private theorem noSamp_wk_e_s1 {Γ Δ : List (Ty ASig)} {t : Ty ASig} (e : Expr AOps Γ t)
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    ∃ hno : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt
        ((liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl e).renameM ξ) = true,
      reSampC ctx.f (dropSamplePtC ((liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl e).renameM ξ) hno) =
        (ctx.liftReE e).renameM ξ :=
  ⟨noSamp_of_eq_s1 ctx (liftE_renameM_eq _ _ _ _ e ξ)
     (noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt (e.renameM ξ)),
   (liftRe_congr_s1 ctx (liftE_renameM_eq _ _ _ _ e ξ) _ _).symm.trans (ctx.liftReE_renameM e ξ)⟩

private theorem noSamp_wk_c_s1 {Γ Δ : List (Ty ASig)} {t : Ty ASig}
    (c : Comp AOps (withAtomicSmp ctx.I₀) Γ t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    ∃ hno : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt
        ((liftC (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl c).renameM ξ) = true,
      reSampC ctx.f (dropSamplePtC ((liftC (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl c).renameM ξ) hno) =
        (ctx.liftReC c).renameM ξ :=
  ⟨noSamp_of_eq_s1 ctx (liftC_renameM_eq _ _ _ _ c ξ)
     (noSamp_liftC_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt ctx.hbad (c.renameM ξ)),
   (liftRe_congr_s1 ctx (liftC_renameM_eq _ _ _ _ c ξ) _ _).symm.trans (ctx.liftReC_renameM c ξ)⟩

private theorem liftReE_caseOpt_eq {Γ : List (Ty ASig)} {a t : Ty ASig}
    (ee : Expr AOps Γ (.opt a)) (en : Expr AOps Γ t) (es : Expr AOps (a :: Γ) t)
    (hq : qFree ctx.tbl (.caseOpt ee en es) = false) :
    ctx.liftReE (.caseOpt ee en es) =
      .bind (ctx.liftReE ee)
        (.caseOpt (.var .zero) ((ctx.liftReE en).renameM (fun ⦃_⦄ v => .succ v))
          ((ctx.liftReE es).renameM (liftRen fun ⦃_⦄ v => .succ v))) := by
  obtain ⟨_, hre⟩ := liftReE_of_eq ctx (.caseOpt ee en es)
    (.bind (liftE _ _ _ _ ee) (.caseOpt (.var .zero) ((liftE _ _ _ _ en).renameM (fun ⦃_⦄ v => .succ v))
      ((liftE _ _ _ _ es).renameM (liftRen fun ⦃_⦄ v => .succ v))))
    (by dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte])
  obtain ⟨_, hwkn⟩ := noSamp_wk_e_s1 ctx en (fun ⦃_⦄ v => .succ v)
  obtain ⟨_, hwks⟩ := noSamp_wk_e_s1 ctx es (liftRen fun ⦃_⦄ v => .succ v)
  rw [hre]; dsimp only [dropSamplePtC, reSampC]; rw [hwkn, hwks]; rfl

private theorem liftReE_ite_eq {Γ : List (Ty ASig)} {t : Ty ASig}
    (eb : Expr AOps Γ .bool) (et ef : Expr AOps Γ t) (hq : qFree ctx.tbl (.ite eb et ef) = false) :
    ctx.liftReE (.ite eb et ef) =
      .bind (ctx.liftReE eb)
        (.ite (.var .zero) ((ctx.liftReE et).renameM (fun ⦃_⦄ v => .succ v))
          ((ctx.liftReE ef).renameM (fun ⦃_⦄ v => .succ v))) := by
  obtain ⟨_, hre⟩ := liftReE_of_eq ctx (.ite eb et ef)
    (.bind (liftE _ _ _ _ eb) (.ite (.var .zero) ((liftE _ _ _ _ et).renameM (fun ⦃_⦄ v => .succ v))
      ((liftE _ _ _ _ ef).renameM (fun ⦃_⦄ v => .succ v))))
    (by dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte])
  obtain ⟨_, hwkt⟩ := noSamp_wk_e_s1 ctx et (fun ⦃_⦄ v => .succ v)
  obtain ⟨_, hwkf⟩ := noSamp_wk_e_s1 ctx ef (fun ⦃_⦄ v => .succ v)
  rw [hre]; dsimp only [dropSamplePtC, reSampC]; rw [hwkt, hwkf]; rfl

private theorem liftReE_pair_eq {Γ : List (Ty ASig)} {a b : Ty ASig}
    (ea : Expr AOps Γ a) (eb : Expr AOps Γ b) (hq : qFree ctx.tbl (.pair ea eb) = false) :
    ctx.liftReE (.pair ea eb) =
      .bind (ctx.liftReE ea)
        (.bind ((ctx.liftReE eb).renameM (fun ⦃_⦄ v => .succ v))
          (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
  obtain ⟨_, hre⟩ := liftReE_of_eq ctx (.pair ea eb)
    (.bind (liftE _ _ _ _ ea) (.bind ((liftE _ _ _ _ eb).renameM (fun ⦃_⦄ v => .succ v))
      (.ret (.pair (.var (.succ .zero)) (.var .zero)))))
    (by dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte])
  obtain ⟨_, hwkb⟩ := noSamp_wk_e_s1 ctx eb (fun ⦃_⦄ v => .succ v)
  rw [hre]; dsimp only [dropSamplePtC, reSampC]; rw [hwkb]; rfl

variable (wt : (wireSpec ctx.J_rs).Domain → ℕ)

private theorem dynX_liftReE_of_qFree {Γ : List (Ty ASig)} {t : Ty ASig}
    (e : Expr AOps Γ t) (hq : qFree ctx.tbl e = true) (ρ : Env Γ) :
    dynX ctx.A (wtSite wt) (ctx.liftReE e) ρ = 0 := by
  rw [ctx.liftReE_of_qFree e hq]; exact exprWork_zero e ρ

private theorem dynX_liftReE_letE_of_qFree_fst {Γ : List (Ty ASig)} {a b : Ty ASig}
    (ea : Expr AOps Γ a) (eb : Expr AOps (a :: Γ) b) (hqa : qFree ctx.tbl ea = true) (ρ : Env Γ) :
    dynX ctx.A (wtSite wt) (ctx.liftReE (.letE ea eb)) ρ =
      dynX ctx.A (wtSite wt) (ctx.liftReE eb) (.cons (ea.eval ρ) ρ) := by
  by_cases hqb : qFree ctx.tbl eb = true
  · rw [dynX_liftReE_of_qFree ctx wt (.letE ea eb) (by dsimp only [qFree]; rw [hqa, hqb]; rfl) ρ,
      dynX_liftReE_of_qFree ctx wt eb hqb]
  · simp only [Bool.not_eq_true] at hqb
    obtain ⟨_, hre⟩ := liftReE_of_eq ctx (.letE ea eb) (.bind (liftE _ _ _ _ ea) (liftE _ _ _ _ eb))
      (by dsimp only [liftE, guardQ, qFree]; simp only [hqa, hqb, Bool.and_false, Bool.false_eq_true, ↓reduceIte])
    rw [hre]; change dynX ctx.A (wtSite wt) (.bind (ctx.liftReE ea) (ctx.liftReE eb)) ρ = _
    rw [ctx.liftReE_of_qFree ea hqa, dynX_bind_ret_wtSite]

private theorem dynX_liftReE_letE_of_qFree_snd {Γ : List (Ty ASig)} {a b : Ty ASig}
    (ea : Expr AOps Γ a) (eb : Expr AOps (a :: Γ) b) (hqb : qFree ctx.tbl eb = true) (ρ : Env Γ) :
    dynX ctx.A (wtSite wt) (ctx.liftReE (.letE ea eb)) ρ ≤
      dynX ctx.A (wtSite wt) (ctx.liftReE ea) ρ := by
  by_cases hqa : qFree ctx.tbl ea = true
  · rw [dynX_liftReE_of_qFree ctx wt (.letE ea eb) (by dsimp only [qFree]; rw [hqa, hqb]; rfl) ρ]
    exact Nat.zero_le _
  · simp only [Bool.not_eq_true] at hqa
    obtain ⟨_, hre⟩ := liftReE_of_eq ctx (.letE ea eb) (.bind (liftE _ _ _ _ ea) (liftE _ _ _ _ eb))
      (by dsimp only [liftE, guardQ, qFree]; simp only [hqa, Bool.false_and, Bool.false_eq_true, ↓reduceIte])
    rw [hre]; change dynX ctx.A (wtSite wt) (.bind (ctx.liftReE ea) (ctx.liftReE eb)) ρ ≤ _
    rw [dynX_bind_noQ_wtSite ctx.A wt _ _ (by rw [ctx.liftReE_of_qFree eb hqb]; rfl)]

private theorem dynX_liftReE_pair_le {Γ : List (Ty ASig)} {a b : Ty ASig}
    (ea : Expr AOps Γ a) (eb : Expr AOps Γ b) (ρ : Env Γ) :
    dynX ctx.A (wtSite wt) (ctx.liftReE (.pair ea eb)) ρ ≤
      dynX ctx.A (wtSite wt) (ctx.liftReE ea) ρ + dynX ctx.A (wtSite wt) (ctx.liftReE eb) ρ := by
  by_cases hq : qFree ctx.tbl (.pair ea eb) = true
  · rw [dynX_liftReE_of_qFree ctx wt (.pair ea eb) hq ρ]; exact Nat.zero_le _
  · simp only [Bool.not_eq_true] at hq
    rw [liftReE_pair_eq ctx ea eb hq, dynX_bind_eq]
    refine Nat.add_le_add_left (sSup_le_of_forall _ _ ?_) _
    rintro _ ⟨va, _, rfl⟩
    dsimp only
    rw [dynX_bind_noQ_wtSite ctx.A wt _ _ rfl]
    exact (dynX_renameM ctx.A (wtSite wt) (ctx.liftReE eb) (fun ⦃_⦄ v => .succ v) ρ
      (.cons va ρ) (fun _ _ => Env.get_cons_succ _ _ _)).le

private theorem dynX_liftReE_pair_of_qFree_left {Γ : List (Ty ASig)} {a b : Ty ASig}
    (ea : Expr AOps Γ a) (eb : Expr AOps Γ b) (hqa : qFree ctx.tbl ea = true) (ρ : Env Γ) :
    dynX ctx.A (wtSite wt) (ctx.liftReE (.pair ea eb)) ρ ≤
      dynX ctx.A (wtSite wt) (ctx.liftReE eb) ρ := by
  have h := dynX_liftReE_pair_le ctx wt ea eb ρ
  rw [dynX_liftReE_of_qFree ctx wt ea hqa ρ, Nat.zero_add] at h; exact h

private theorem dynX_liftReE_pair_of_qFree_right {Γ : List (Ty ASig)} {a b : Ty ASig}
    (ea : Expr AOps Γ a) (eb : Expr AOps Γ b) (hqb : qFree ctx.tbl eb = true) (ρ : Env Γ) :
    dynX ctx.A (wtSite wt) (ctx.liftReE (.pair ea eb)) ρ ≤
      dynX ctx.A (wtSite wt) (ctx.liftReE ea) ρ := by
  have h := dynX_liftReE_pair_le ctx wt ea eb ρ
  rw [dynX_liftReE_of_qFree ctx wt eb hqb ρ, Nat.add_zero] at h; exact h

private theorem dynX_liftReE_caseOpt_of_qFree_branches {Γ : List (Ty ASig)} {a t : Ty ASig}
    (ee : Expr AOps Γ (.opt a)) (en : Expr AOps Γ t) (es : Expr AOps (a :: Γ) t)
    (hqn : qFree ctx.tbl en = true) (hqs : qFree ctx.tbl es = true) (ρ : Env Γ) :
    dynX ctx.A (wtSite wt) (ctx.liftReE (.caseOpt ee en es)) ρ ≤
      dynX ctx.A (wtSite wt) (ctx.liftReE ee) ρ := by
  by_cases hqe : qFree ctx.tbl ee = true
  · rw [dynX_liftReE_of_qFree ctx wt (.caseOpt ee en es)
      (by dsimp only [qFree]; rw [hqe, hqn, hqs]; rfl) ρ]
    exact Nat.zero_le _
  · simp only [Bool.not_eq_true] at hqe
    rw [liftReE_caseOpt_eq ctx ee en es (by dsimp only [qFree]; rw [hqe]; rfl),
      dynX_bind_noQ_wtSite ctx.A wt _ _ (by
        dsimp only [noQueriesC]
        rw [noQueriesC_renameM, noQueriesC_renameM, ctx.liftReE_of_qFree en hqn,
          ctx.liftReE_of_qFree es hqs]; rfl)]

private theorem dynX_liftReE_ite_of_qFree_branches {Γ : List (Ty ASig)} {t : Ty ASig}
    (eb : Expr AOps Γ .bool) (et ef : Expr AOps Γ t)
    (hqt : qFree ctx.tbl et = true) (hqf : qFree ctx.tbl ef = true) (ρ : Env Γ) :
    dynX ctx.A (wtSite wt) (ctx.liftReE (.ite eb et ef)) ρ ≤
      dynX ctx.A (wtSite wt) (ctx.liftReE eb) ρ := by
  by_cases hqb : qFree ctx.tbl eb = true
  · rw [dynX_liftReE_of_qFree ctx wt (.ite eb et ef)
      (by dsimp only [qFree]; rw [hqb, hqt, hqf]; rfl) ρ]
    exact Nat.zero_le _
  · simp only [Bool.not_eq_true] at hqb
    rw [liftReE_ite_eq ctx eb et ef (by dsimp only [qFree]; rw [hqb]; rfl),
      dynX_bind_noQ_wtSite ctx.A wt _ _ (by
        dsimp only [noQueriesC]
        rw [noQueriesC_renameM, noQueriesC_renameM, ctx.liftReE_of_qFree et hqt,
          ctx.liftReE_of_qFree ef hqf]; rfl)]

private theorem dynX_liftReE_ite_of_qFree_cond {Γ : List (Ty ASig)} {t : Ty ASig}
    (eb : Expr AOps Γ .bool) (et ef : Expr AOps Γ t) (hqb : qFree ctx.tbl eb = true) (ρ : Env Γ) :
    dynX ctx.A (wtSite wt) (ctx.liftReE (.ite eb et ef)) ρ ≤
      max (dynX ctx.A (wtSite wt) (ctx.liftReE et) ρ) (dynX ctx.A (wtSite wt) (ctx.liftReE ef) ρ) := by
  by_cases hq : qFree ctx.tbl (.ite eb et ef) = true
  · rw [dynX_liftReE_of_qFree ctx wt (.ite eb et ef) hq ρ]; exact Nat.zero_le _
  · simp only [Bool.not_eq_true] at hq
    rw [liftReE_ite_eq ctx eb et ef hq, ctx.liftReE_of_qFree eb hqb, dynX_bind_ret_wtSite]
    dsimp only [dynX, wtSite_f, Expr.eval, env_get_zero]; rw [exprWork_zero _ _, Nat.zero_add]
    cases eb.eval ρ
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (dynX_renameM ctx.A (wtSite wt) (ctx.liftReE ef) (fun ⦃_⦄ v => .succ v) ρ
        (.cons (t := .bool) false ρ) (fun _ _ => Env.get_cons_succ _ _ _)).le.trans (le_max_right _ _)
    · simp only [↓reduceIte]
      exact (dynX_renameM ctx.A (wtSite wt) (ctx.liftReE et) (fun ⦃_⦄ v => .succ v) ρ
        (.cons (t := .bool) true ρ) (fun _ _ => Env.get_cons_succ _ _ _)).le.trans (le_max_left _ _)

private theorem dynX_liftReE_ite_of_qFree_cond_then {Γ : List (Ty ASig)} {t : Ty ASig}
    (eb : Expr AOps Γ .bool) (et ef : Expr AOps Γ t)
    (hqb : qFree ctx.tbl eb = true) (hqt : qFree ctx.tbl et = true) (ρ : Env Γ) :
    dynX ctx.A (wtSite wt) (ctx.liftReE (.ite eb et ef)) ρ ≤
      dynX ctx.A (wtSite wt) (ctx.liftReE ef) ρ := by
  have h := dynX_liftReE_ite_of_qFree_cond ctx wt eb et ef hqb ρ
  rw [dynX_liftReE_of_qFree ctx wt et hqt ρ, Nat.zero_max] at h; exact h

private theorem dynX_liftReE_caseOpt_of_qFree_scrut_none {Γ : List (Ty ASig)} {a t : Ty ASig}
    (ee : Expr AOps Γ (.opt a)) (en : Expr AOps Γ t) (es : Expr AOps (a :: Γ) t)
    (hqe : qFree ctx.tbl ee = true) (hqn : qFree ctx.tbl en = true) (ρ : Env Γ) :
    dynX ctx.A (wtSite wt) (ctx.liftReE (.caseOpt ee en es)) ρ =
      Option.elim (ee.eval ρ) 0 (fun x => dynX ctx.A (wtSite wt) (ctx.liftReE es) (.cons x ρ)) := by
  by_cases hqs : qFree ctx.tbl es = true
  · rw [dynX_liftReE_of_qFree ctx wt (.caseOpt ee en es)
      (by dsimp only [qFree]; rw [hqe, hqn, hqs]; rfl) ρ]
    cases ee.eval ρ with
    | none => rfl
    | some x => exact (dynX_liftReE_of_qFree ctx wt es hqs (.cons x ρ)).symm
  · simp only [Bool.not_eq_true] at hqs
    rw [liftReE_caseOpt_eq ctx ee en es (by dsimp only [qFree]; rw [hqe, hqn, hqs]; rfl),
      ctx.liftReE_of_qFree ee hqe, ctx.liftReE_of_qFree en hqn, dynX_bind_ret_wtSite]
    dsimp only [dynX, wtSite_f, Expr.eval, env_get_zero]; rw [exprWork_zero _ _, Nat.zero_add]
    cases ee.eval ρ with
    | none => exact exprWork_zero _ _
    | some x =>
      exact dynX_renameM ctx.A (wtSite wt) (ctx.liftReE es) (liftRen fun ⦃_⦄ v => .succ v)
        (.cons x ρ) (.cons x (.cons (t := .opt a) (some x) ρ))
        (fun _ u => by cases u with | zero => rfl | succ v => exact Env.get_cons_succ _ _ _)

private theorem dynX_liftReE_caseSum_of_qFree_scrut_inl {Γ : List (Ty ASig)} {a b t : Ty ASig}
    (ee : Expr AOps Γ (.sum a b)) (el : Expr AOps (a :: Γ) t) (er : Expr AOps (b :: Γ) t)
    (hqe : qFree ctx.tbl ee = true) (hql : qFree ctx.tbl el = true) (ρ : Env Γ) :
    dynX ctx.A (wtSite wt) (ctx.liftReE (.caseSum ee el er)) ρ =
      Sum.elim (fun _ => 0) (fun y => dynX ctx.A (wtSite wt) (ctx.liftReE er) (.cons y ρ))
        (ee.eval ρ) := by
  by_cases hqr : qFree ctx.tbl er = true
  · rw [dynX_liftReE_of_qFree ctx wt (.caseSum ee el er)
      (by dsimp only [qFree]; rw [hqe, hql, hqr]; rfl) ρ]
    cases ee.eval ρ with
    | inl _ => rfl
    | inr y => exact (dynX_liftReE_of_qFree ctx wt er hqr (.cons y ρ)).symm
  · simp only [Bool.not_eq_true] at hqr
    let ξ_wk : ∀ ⦃u⦄, Var Γ u → Var (.sum a b :: Γ) u := fun ⦃_⦄ v => .succ v
    obtain ⟨_, hre0⟩ := liftReE_of_eq ctx (.caseSum ee el er)
      (.bind (liftE _ _ _ _ ee) (.caseSum (.var .zero) ((liftE _ _ _ _ el).renameM (liftRen ξ_wk))
        ((liftE _ _ _ _ er).renameM (liftRen ξ_wk))))
      (by dsimp only [liftE, guardQ, qFree]; simp only [hqe, hql, hqr, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; rfl)
    obtain ⟨_, hwkl⟩ := noSamp_wk_e_s1 ctx el (liftRen ξ_wk)
    obtain ⟨_, hwkr⟩ := noSamp_wk_e_s1 ctx er (liftRen ξ_wk)
    have hre : ctx.liftReE (.caseSum ee el er) =
        .bind (ctx.liftReE ee) (.caseSum (.var .zero) ((ctx.liftReE el).renameM (liftRen ξ_wk))
          ((ctx.liftReE er).renameM (liftRen ξ_wk))) := by
      rw [hre0]; dsimp only [dropSamplePtC, reSampC]; rw [hwkl, hwkr]; rfl
    rw [hre, ctx.liftReE_of_qFree ee hqe, ctx.liftReE_of_qFree el hql, dynX_bind_ret_wtSite]
    dsimp only [dynX, wtSite_f, Expr.eval, env_get_zero]; rw [exprWork_zero _ _, Nat.zero_add]
    cases ee.eval ρ with
    | inl _ => exact exprWork_zero _ _
    | inr y =>
      exact dynX_renameM ctx.A (wtSite wt) (ctx.liftReE er) (liftRen ξ_wk) (.cons y ρ)
        (.cons y (.cons (t := .sum a b) (Sum.inr y) ρ))
        (fun _ u => by cases u with | zero => rfl | succ v => exact Env.get_cons_succ _ _ _)

private theorem dynX_liftReE_snd_le {Γ : List (Ty ASig)} {a b : Ty ASig}
    (e : Expr AOps Γ (.prod a b)) (ρ : Env Γ) :
    dynX ctx.A (wtSite wt) (ctx.liftReE (.snd e)) ρ ≤
      dynX ctx.A (wtSite wt) (ctx.liftReE e) ρ := by
  by_cases hqe : qFree ctx.tbl e = true
  · rw [dynX_liftReE_of_qFree ctx wt (.snd e) hqe ρ]; exact Nat.zero_le _
  · simp only [Bool.not_eq_true] at hqe
    obtain ⟨_, hre⟩ := liftReE_of_eq ctx (.snd e) (.bind (liftE _ _ _ _ e) (.ret (.snd (.var .zero))))
      (by dsimp only [liftE, guardQ, qFree]; simp only [hqe, Bool.false_eq_true, ↓reduceIte])
    rw [hre]; change dynX ctx.A (wtSite wt) (.bind (ctx.liftReE e) (.ret (.snd (.var .zero)))) ρ ≤ _
    rw [dynX_bind_noQ_wtSite ctx.A wt _ _ rfl]

private theorem dynX_wtSite_liftReE_op_of_qFree (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ ctx.W.q g x)
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op)
    (hSom : (ctx.tbl o).isSome = true) {Γ : List (Ty ASig)}
    (argE : Expr AOps Γ ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o))
    (hqa : qFree ctx.tbl argE = true) (ρ : Env Γ) :
    1024 * dynX ctx.A (wtSite wt) (ctx.liftReE (.op o argE)) ρ ≤
      ctx.W.q (.inl ⟨o, hSom⟩) (argE.eval ρ) := by
  let J₀ := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl
  have hdite : ∀ {α : Type} {b : Bool} (hb : b = true) (t : b = true → α) (f : ¬b = true → α),
      (if h : b = true then t h else f h) = t hb := fun hb _ _ => by subst hb; rfl
  obtain ⟨_, hre⟩ := liftReE_of_eq ctx (.op o argE)
    (.bind (.ret argE) (.bind (.query (I := J₀) (.inl ⟨o, hSom⟩) (.var .zero))
      (.ret (((ctx.tbl o).get hSom).postE Γ)))) (by
    dsimp only [liftE]; rw [hdite hSom, liftE_of_qFree_local _ _ _ _ _ hqa])
  rw [hre]; change 1024 * dynX ctx.A (wtSite wt)
    (.bind (.ret argE) (.bind (.query (I := ctx.J_rs) (.inl ⟨o, hSom⟩) (.var .zero))
      (.ret (((ctx.tbl o).get hSom).postE Γ)))) ρ ≤ _
  rw [dynX_bind_ret_wtSite, dynX_bind_noQ_wtSite ctx.A wt _ _ rfl]
  dsimp only [dynX, wtSite_f, Expr.eval, env_get_zero]; rw [exprWork_zero _ _, Nat.zero_add]
  exact hwt (.inl ⟨o, hSom⟩) (argE.eval ρ)

end DynFCtx

/-- Query-only dynamic work bound parameterized by `ptEqTag?` (serving both `SpkLiftCtx` with
`fun _ => none` and `Hop2LiftCtx` with `hctx.ptEqTag?`), assuming `compFitsW` from existing `OK`
certificates so zero `fits` or terminal `post` proofs are repeated. -/
private def DynF (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (ptEqTag? : (g : ctx.J_rs.Tag) → Option (PtEqTagWit (ctx.J_rs.dom g) (ctx.J_rs.cod g)))
    (wt : (wireSpec ctx.J_rs).Domain → ℕ) {Γ : List (Ty ASig)} {t : Ty ASig}
    (P : Env Γ → Prop) (c : Comp AOps (withAtomicSmp ctx.I₀) Γ t) (B : ℕ) : Prop :=
  ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
    compFitsW w (aEnc ℓ Pt) ctx.A (unqueryPtEqC ptEqTag? (ctx.liftReC c)) ρ →
    dynX ctx.A (wtSite wt) (unqueryPtEqC ptEqTag? (ctx.liftReC c)) ρ ≤ B

section DynFRules

variable {ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam}
  {ptEqTag? : (g : ctx.J_rs.Tag) → Option (PtEqTagWit (ctx.J_rs.dom g) (ctx.J_rs.cod g))}
  {wt : (wireSpec ctx.J_rs).Domain → ℕ}

private theorem dynF_mono {Γ : List (Ty ASig)} {t : Ty ASig} {P P' : Env Γ → Prop}
    {c : Comp AOps (withAtomicSmp ctx.I₀) Γ t} {B B' : ℕ}
    (h : DynF ctx ptEqTag? wt P c B) (hP : ∀ ρ, P' ρ → P ρ) (hB : B ≤ B') :
    DynF ctx ptEqTag? wt P' c B' :=
  fun ρ hp hρ hf => (h ρ (hP ρ hp) hρ hf).trans hB

private theorem dynF_of_ok_div (hfin : GsuppFiniteAll ctx.J_rs ctx.A)
    {D : ℕ} (hD : 0 < D) (hwt : ∀ g x, D * wt ⟨g, x⟩ ≤ ctx.W.q g x)
    {Γ : List (Ty ASig)} {t : Ty ASig} {P : Env Γ → Prop}
    {c : Comp AOps (withAtomicSmp ctx.I₀) Γ t} {Q : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : Computational.Proofs.WordRAM.Session.Fig8LiftSOK.SessOK w (aEnc ℓ Pt) ctx.A ctx.W P
      (unqueryPtEqC ptEqTag? (ctx.liftReC c)) Q B)
    (hle : B / D ≤ B') :
    DynF ctx ptEqTag? wt P c B' := fun ρ hp hρ _ =>
  ((dynX_wt_le_div hfin hD hwt _ ρ).trans (Nat.div_le_div_right (h.dyn ρ hp hρ))).trans hle

private theorem dynF_of_ctx_ok_div (hfin : GsuppFiniteAll ctx.J_rs ctx.A)
    {D : ℕ} (hD : 0 < D) (hwt : ∀ g x, D * wt ⟨g, x⟩ ≤ ctx.W.q g x)
    {Γ : List (Ty ASig)} {t : Ty ASig} {P : Env Γ → Prop}
    {c : Comp AOps (withAtomicSmp ctx.I₀) Γ t} {Q : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : ctx.OK P c Q B) (hle : B / D ≤ B') :
    DynF ctx (fun _ => none) wt P c B' := fun ρ hp hρ _ => by
  rw [unqueryPtEqC_none]
  exact ((dynX_wt_le_div hfin hD hwt _ ρ).trans (Nat.div_le_div_right (h.dyn ρ hp hρ))).trans hle

private theorem dynF_of_noPtEq {hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam}
    {wt : (wireSpec hctx.base.J_rs).Domain → ℕ} {Γ : List (Ty ASig)} {t : Ty ASig}
    {P : Env Γ → Prop} {c : Comp AOps (withAtomicSmp hctx.base.I₀) Γ t} {B : ℕ}
    (hno : noPtEqC c = true) (h : DynF hctx.base (fun _ => none) wt P c B) :
    DynF hctx.base hctx.ptEqTag? wt P c B := fun ρ hp hρ hf => by
  have heq := liftUqC_of_noPtEq hctx c hno
  rw [heq] at hf ⊢
  have h1 := h ρ hp hρ (by rwa [unqueryPtEqC_none])
  rwa [unqueryPtEqC_none] at h1

private theorem dynF_of_noQueries {Γ : List (Ty ASig)} {t : Ty ASig} {P : Env Γ → Prop}
    (c : Comp AOps (withAtomicSmp ctx.I₀) Γ t)
    (hno : noQueriesC (unqueryPtEqC ptEqTag? (ctx.liftReC c)) = true) :
    DynF ctx ptEqTag? wt P c 0 := fun ρ _ _ _ =>
  (dynX_wtSite_eq_zero_of_noQueriesC ctx.A wt _ ρ hno).le

private theorem dynF_of_qFree {Γ : List (Ty ASig)} {t : Ty ASig} {P : Env Γ → Prop}
    (e : Expr AOps Γ t) (hq : qFree ctx.tbl e = true) :
    DynF ctx ptEqTag? wt P (.ret e) 0 :=
  dynF_of_noQueries (.ret e) (by rw [SpkLiftCtx.liftReC_ret, ctx.liftReE_of_qFree e hq]; rfl)

private theorem dynF_bind {Γ : List (Ty ASig)} {a b : Ty ASig}
    {P : Env Γ → Prop} {Q : Env Γ → a.denote → Prop}
    {c : Comp AOps (withAtomicSmp ctx.I₀) Γ a} {k : Comp AOps (withAtomicSmp ctx.I₀) (a :: Γ) b}
    {Bc Bk : ℕ} (hc : DynF ctx ptEqTag? wt P c Bc)
    (hQ : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      ∀ x ∈ gsupp ctx.J_rs ctx.A (wireEval (unqueryPtEqC ptEqTag? (ctx.liftReC c)) ρ), Q ρ x)
    (hk : DynF ctx ptEqTag? wt (fun ρ' => P (envTl ρ') ∧ Q (envTl ρ') (envHd ρ')) k Bk) :
    DynF ctx ptEqTag? wt P (.bind c k) (Bc + Bk) := fun ρ hp hρ hf => by
  rw [ctx.liftReC_bind] at hf ⊢; dsimp only [unqueryPtEqC] at hf ⊢
  obtain ⟨hfc, hfk⟩ := hf
  rw [dynX_bind_eq]
  refine Nat.add_le_add (hc ρ hp hρ hfc) (sSup_le_of_forall _ Bk ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact hk (.cons x ρ) ⟨hp, hQ ρ hp hρ x hx⟩ ⟨(hfk x hx).1, hρ⟩ (hfk x hx).2

private theorem dynF_bind_of_ok {Γ : List (Ty ASig)} {a b : Ty ASig}
    {P : Env Γ → Prop} {Q : Env Γ → a.denote → Prop}
    {c : Comp AOps (withAtomicSmp ctx.I₀) Γ a} {k : Comp AOps (withAtomicSmp ctx.I₀) (a :: Γ) b}
    {Bc Bk Bok : ℕ} (hc : DynF ctx ptEqTag? wt P c Bc)
    (hok : Computational.Proofs.WordRAM.Session.Fig8LiftSOK.SessOK w (aEnc ℓ Pt) ctx.A ctx.W P
      (unqueryPtEqC ptEqTag? (ctx.liftReC c)) Q Bok)
    (hk : DynF ctx ptEqTag? wt (fun ρ' => P (envTl ρ') ∧ Q (envTl ρ') (envHd ρ')) k Bk) :
    DynF ctx ptEqTag? wt P (.bind c k) (Bc + Bk) :=
  dynF_bind hc (fun ρ hp hρ x hx => hok.post ρ hp hρ x hx) hk

private theorem dynF_bind_triv {Γ : List (Ty ASig)} {a b : Ty ASig}
    {P : Env Γ → Prop} {c : Comp AOps (withAtomicSmp ctx.I₀) Γ a}
    {k : Comp AOps (withAtomicSmp ctx.I₀) (a :: Γ) b} {Bc Bk : ℕ}
    (hc : DynF ctx ptEqTag? wt P c Bc)
    (hk : DynF ctx ptEqTag? wt (fun ρ' => P (envTl ρ')) k Bk) :
    DynF ctx ptEqTag? wt P (.bind c k) (Bc + Bk) :=
  dynF_bind hc (fun _ _ _ _ _ => trivial) (dynF_mono hk (fun _ h => h.1) le_rfl)

private theorem dynF_bind_qFree {Γ : List (Ty ASig)} {a b : Ty ASig}
    {P : Env Γ → Prop} (e : Expr AOps Γ a) (k : Comp AOps (withAtomicSmp ctx.I₀) (a :: Γ) b)
    {Bk : ℕ} (hq : qFree ctx.tbl e = true)
    (hk : DynF ctx ptEqTag? wt (fun ρ' => P (envTl ρ') ∧ envHd ρ' = e.eval (envTl ρ')) k Bk) :
    DynF ctx ptEqTag? wt P (.bind (.ret e) k) Bk :=
  dynF_mono (dynF_bind (Q := fun ρ x => x = e.eval ρ) (dynF_of_qFree e hq)
    (fun ρ _ _ x hx => by
      rw [SpkLiftCtx.liftReC_ret, ctx.liftReE_of_qFree e hq] at hx
      simpa [unqueryPtEqC, wireEval, gsupp] using hx) hk) (fun _ h => h) (by omega)

private theorem dynF_branch_rename {Γ Δ : List (Ty ASig)} {t : Ty ASig} {P : Env Γ → Prop}
    {c : Comp AOps (withAtomicSmp ctx.I₀) Γ t} {B : ℕ}
    (hc : DynF ctx ptEqTag? wt P c B) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (ρ₁ : Env Γ) (ρ₂ : Env Δ) (hξ : ∀ ⦃u⦄ (v : Var Γ u), Env.get ρ₂ (ξ v) = Env.get ρ₁ v)
    (hp : P ρ₁) (hρ₁ : EnvFitsW w (aEnc ℓ Pt) ρ₁)
    (hf₂ : compFitsW w (aEnc ℓ Pt) ctx.A ((unqueryPtEqC ptEqTag? (ctx.liftReC c)).renameM ξ) ρ₂) :
    dynX ctx.A (wtSite wt) ((unqueryPtEqC ptEqTag? (ctx.liftReC c)).renameM ξ) ρ₂ ≤ B := by
  rw [dynX_renameM ctx.A (wtSite wt) _ ξ ρ₁ ρ₂ hξ]
  exact hc ρ₁ hp hρ₁ ((compFitsW_renameM w (aEnc ℓ Pt) ctx.A _ ξ ρ₁ ρ₂ hξ).mp hf₂)

private theorem dynF_ite_any {Γ : List (Ty ASig)} {t : Ty ASig}
    {P : Env Γ → Prop} (eb : Expr AOps Γ .bool) (c d : Comp AOps (withAtomicSmp ctx.I₀) Γ t)
    {Bb Bbody : ℕ} (hb : DynF ctx ptEqTag? wt P (.ret eb) Bb)
    (hc : DynF ctx ptEqTag? wt P c Bbody) (hd : DynF ctx ptEqTag? wt P d Bbody) :
    DynF ctx ptEqTag? wt P (.ite eb c d) (Bb + Bbody) := fun ρ hp hρ hf => by
  by_cases hq : qFree ctx.tbl eb = true
  · rw [ctx.liftReC_ite_of_qFree eb c d hq] at hf ⊢
    dsimp only [unqueryPtEqC, dynX, wtSite_f, compFitsW] at hf ⊢
    rw [exprWork_zero eb ρ, Nat.zero_add]
    cases hx : eb.eval ρ
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hf ⊢
      exact (hd ρ hp hρ hf.2).trans (Nat.le_add_left _ _)
    · simp only [hx, ↓reduceIte] at hf ⊢
      exact (hc ρ hp hρ hf.2).trans (Nat.le_add_left _ _)
  · simp only [Bool.not_eq_true] at hq
    let ξ_wk : ∀ ⦃u⦄, Var Γ u → Var (.bool :: Γ) u := fun ⦃_⦄ v => .succ v
    obtain ⟨_, hre⟩ := liftReC_of_eq ctx (.ite eb c d)
      (.bind (liftE _ _ _ _ eb) (.ite (.var .zero) ((liftC _ _ _ _ c).renameM ξ_wk) ((liftC _ _ _ _ d).renameM ξ_wk)))
      (by dsimp only [liftC]; simp only [hq, Bool.false_eq_true, ↓reduceIte]; rfl)
    obtain ⟨_, hwkc⟩ := noSamp_wk_c_s1 ctx c ξ_wk
    obtain ⟨_, hwkd⟩ := noSamp_wk_c_s1 ctx d ξ_wk
    have h1 : unqueryPtEqC ptEqTag? (ctx.liftReC (.ite eb c d)) =
        .bind (unqueryPtEqC ptEqTag? (ctx.liftReE eb))
          (.ite (.var .zero) ((unqueryPtEqC ptEqTag? (ctx.liftReC c)).renameM ξ_wk)
            ((unqueryPtEqC ptEqTag? (ctx.liftReC d)).renameM ξ_wk)) := by
      rw [hre]; dsimp only [dropSamplePtC, reSampC, unqueryPtEqC]
      rw [hwkc, hwkd, unqueryPtEqC_renameM_eq ptEqTag? _ ξ_wk,
        unqueryPtEqC_renameM_eq ptEqTag? _ ξ_wk]; rfl
    rw [h1] at hf ⊢; rw [dynX_bind_eq]
    refine Nat.add_le_add (hb ρ hp hρ hf.1) (sSup_le_of_forall _ Bbody ?_)
    rintro _ ⟨bv, hbv, rfl⟩
    have hf2 := (hf.2 bv hbv).2
    dsimp only [dynX, wtSite_f, compFitsW, Expr.eval, env_get_zero] at hf2 ⊢
    rw [exprWork_zero _ _, Nat.zero_add]
    cases bv
    · simp only [Bool.false_eq_true, ↓reduceIte] at hf2 ⊢
      exact dynF_branch_rename hd ξ_wk ρ (.cons false ρ) (fun _ _ => rfl) hp hρ hf2.2
    · simp only [↓reduceIte] at hf2 ⊢
      exact dynF_branch_rename hc ξ_wk ρ (.cons true ρ) (fun _ _ => rfl) hp hρ hf2.2

private theorem dynF_caseOpt_any {Γ : List (Ty ASig)} {a t : Ty ASig}
    {P : Env Γ → Prop} {Qe : Env Γ → Option a.denote → Prop}
    (ee : Expr AOps Γ (.opt a)) (cn : Comp AOps (withAtomicSmp ctx.I₀) Γ t)
    (cs : Comp AOps (withAtomicSmp ctx.I₀) (a :: Γ) t) {Be Bbody : ℕ}
    (he : DynF ctx ptEqTag? wt P (.ret ee) Be)
    (hQ : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      ∀ o ∈ gsupp ctx.J_rs ctx.A (wireEval (unqueryPtEqC ptEqTag? (ctx.liftReE ee)) ρ), Qe ρ o)
    (hn : DynF ctx ptEqTag? wt (fun ρ => P ρ ∧ Qe ρ none) cn Bbody)
    (hs : DynF ctx ptEqTag? wt (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (some (envHd ρ'))) cs Bbody) :
    DynF ctx ptEqTag? wt P (.caseOpt ee cn cs) (Be + Bbody) := fun ρ hp hρ hf => by
  by_cases hq : qFree ctx.tbl ee = true
  · rw [ctx.liftReC_caseOpt_of_qFree ee cn cs hq] at hf ⊢
    have hqe := hQ ρ hp hρ (ee.eval ρ) (by
      rw [ctx.liftReE_of_qFree ee hq]; simp [unqueryPtEqC, wireEval, gsupp])
    have hve := exprFitsW_val w (aEnc ℓ Pt) ee ρ hρ hf.1
    dsimp only [unqueryPtEqC, dynX, wtSite_f, compFitsW] at hf ⊢
    rw [exprWork_zero ee ρ, Nat.zero_add]
    cases hx : ee.eval ρ with
    | none => rw [hx] at hf hqe; exact (hn ρ ⟨hp, hqe⟩ hρ hf.2).trans (Nat.le_add_left _ _)
    | some x =>
      rw [hx] at hf hqe hve; exact (hs (.cons x ρ) ⟨hp, hqe⟩ ⟨hve, hρ⟩ hf.2).trans (Nat.le_add_left _ _)
  · simp only [Bool.not_eq_true] at hq
    let ξ_wk : ∀ ⦃u⦄, Var Γ u → Var (.opt a :: Γ) u := fun ⦃_⦄ v => .succ v
    obtain ⟨_, hre⟩ := liftReC_of_eq ctx (.caseOpt ee cn cs)
      (.bind (liftE _ _ _ _ ee) (.caseOpt (.var .zero) ((liftC _ _ _ _ cn).renameM ξ_wk)
        ((liftC _ _ _ _ cs).renameM (liftRen ξ_wk))))
      (by dsimp only [liftC]; simp only [hq, Bool.false_eq_true, ↓reduceIte]; rfl)
    obtain ⟨_, hwkn⟩ := noSamp_wk_c_s1 ctx cn ξ_wk
    obtain ⟨_, hwks⟩ := noSamp_wk_c_s1 ctx cs (liftRen ξ_wk)
    have h1 : unqueryPtEqC ptEqTag? (ctx.liftReC (.caseOpt ee cn cs)) =
        .bind (unqueryPtEqC ptEqTag? (ctx.liftReE ee))
          (.caseOpt (.var .zero) ((unqueryPtEqC ptEqTag? (ctx.liftReC cn)).renameM ξ_wk)
            ((unqueryPtEqC ptEqTag? (ctx.liftReC cs)).renameM (liftRen ξ_wk))) := by
      rw [hre]; dsimp only [dropSamplePtC, reSampC, unqueryPtEqC]
      rw [hwkn, hwks, unqueryPtEqC_renameM_eq ptEqTag? _ ξ_wk,
        unqueryPtEqC_renameM_eq ptEqTag? _ (liftRen ξ_wk)]; rfl
    rw [h1] at hf ⊢; rw [dynX_bind_eq]
    refine Nat.add_le_add (he ρ hp hρ hf.1) (sSup_le_of_forall _ Bbody ?_)
    rintro _ ⟨o, ho, rfl⟩
    have hqe := hQ ρ hp hρ o ho; have hvo := (hf.2 o ho).1; have hf2 := (hf.2 o ho).2
    dsimp only [dynX, wtSite_f, compFitsW, Expr.eval, env_get_zero] at hf2 ⊢
    rw [exprWork_zero _ _, Nat.zero_add]
    cases o with
    | none =>
      dsimp only [Option.elim] at hf2 ⊢
      exact dynF_branch_rename hn ξ_wk ρ (.cons none ρ) (fun _ _ => rfl) ⟨hp, hqe⟩ hρ hf2.2
    | some x =>
      dsimp only [Option.elim] at hf2 ⊢
      exact dynF_branch_rename hs (liftRen ξ_wk) (.cons x ρ) (.cons x (.cons (some x) ρ))
        (fun _ v => by cases v <;> rfl) ⟨hp, hqe⟩ ⟨hvo, hρ⟩ hf2.2

private theorem dynF_caseSum_any {Γ : List (Ty ASig)} {a b t : Ty ASig}
    {P : Env Γ → Prop} {Qe : Env Γ → Sum a.denote b.denote → Prop}
    (ee : Expr AOps Γ (.sum a b))
    (cl : Comp AOps (withAtomicSmp ctx.I₀) (a :: Γ) t)
    (cr : Comp AOps (withAtomicSmp ctx.I₀) (b :: Γ) t) {Be Bbody : ℕ}
    (he : DynF ctx ptEqTag? wt P (.ret ee) Be)
    (hQ : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      ∀ s ∈ gsupp ctx.J_rs ctx.A (wireEval (unqueryPtEqC ptEqTag? (ctx.liftReE ee)) ρ), Qe ρ s)
    (hl_d : DynF ctx ptEqTag? wt (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (.inl (envHd ρ'))) cl Bbody)
    (hr_d : DynF ctx ptEqTag? wt (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (.inr (envHd ρ'))) cr Bbody) :
    DynF ctx ptEqTag? wt P (.caseSum ee cl cr) (Be + Bbody) := fun ρ hp hρ hf => by
  by_cases hq : qFree ctx.tbl ee = true
  · rw [ctx.liftReC_caseSum_of_qFree ee cl cr hq] at hf ⊢
    have hqe := hQ ρ hp hρ (ee.eval ρ) (by
      rw [ctx.liftReE_of_qFree ee hq]; simp [unqueryPtEqC, wireEval, gsupp])
    have hve := exprFitsW_val w (aEnc ℓ Pt) ee ρ hρ hf.1
    dsimp only [unqueryPtEqC, dynX, wtSite_f, compFitsW] at hf ⊢
    rw [exprWork_zero ee ρ, Nat.zero_add]
    cases hx : ee.eval ρ with
    | inl x =>
      rw [hx] at hf hqe hve; exact (hl_d (.cons x ρ) ⟨hp, hqe⟩ ⟨hve, hρ⟩ hf.2).trans (Nat.le_add_left _ _)
    | inr y =>
      rw [hx] at hf hqe hve; exact (hr_d (.cons y ρ) ⟨hp, hqe⟩ ⟨hve, hρ⟩ hf.2).trans (Nat.le_add_left _ _)
  · simp only [Bool.not_eq_true] at hq
    let ξ_wk : ∀ ⦃u⦄, Var Γ u → Var (.sum a b :: Γ) u := fun ⦃_⦄ v => .succ v
    obtain ⟨_, hre⟩ := liftReC_of_eq ctx (.caseSum ee cl cr)
      (.bind (liftE _ _ _ _ ee) (.caseSum (.var .zero) ((liftC _ _ _ _ cl).renameM (liftRen ξ_wk))
        ((liftC _ _ _ _ cr).renameM (liftRen ξ_wk))))
      (by dsimp only [liftC]; simp only [hq, Bool.false_eq_true, ↓reduceIte]; rfl)
    obtain ⟨_, hwkl⟩ := noSamp_wk_c_s1 ctx cl (liftRen ξ_wk)
    obtain ⟨_, hwkr⟩ := noSamp_wk_c_s1 ctx cr (liftRen ξ_wk)
    have h1 : unqueryPtEqC ptEqTag? (ctx.liftReC (.caseSum ee cl cr)) =
        .bind (unqueryPtEqC ptEqTag? (ctx.liftReE ee))
          (.caseSum (.var .zero) ((unqueryPtEqC ptEqTag? (ctx.liftReC cl)).renameM (liftRen ξ_wk))
            ((unqueryPtEqC ptEqTag? (ctx.liftReC cr)).renameM (liftRen ξ_wk))) := by
      rw [hre]; dsimp only [dropSamplePtC, reSampC, unqueryPtEqC]
      rw [hwkl, hwkr, unqueryPtEqC_renameM_eq ptEqTag? _ (liftRen ξ_wk),
        unqueryPtEqC_renameM_eq ptEqTag? _ (liftRen ξ_wk)]; rfl
    rw [h1] at hf ⊢; rw [dynX_bind_eq]
    refine Nat.add_le_add (he ρ hp hρ hf.1) (sSup_le_of_forall _ Bbody ?_)
    rintro _ ⟨sv, hsv, rfl⟩
    have hqe := hQ ρ hp hρ sv hsv; have hvs := (hf.2 sv hsv).1; have hf2 := (hf.2 sv hsv).2
    dsimp only [dynX, wtSite_f, compFitsW, Expr.eval, env_get_zero] at hf2 ⊢
    rw [exprWork_zero _ _, Nat.zero_add]
    cases sv with
    | inl x =>
      dsimp only [Sum.elim] at hf2 ⊢
      exact dynF_branch_rename hl_d (liftRen ξ_wk) (.cons x ρ)
        (.cons x (.cons (Sum.inl x : (Ty.sum a b).denote) ρ))
        (fun _ v => by cases v <;> rfl) ⟨hp, hqe⟩ ⟨hvs, hρ⟩ hf2.2
    | inr y =>
      dsimp only [Sum.elim] at hf2 ⊢
      exact dynF_branch_rename hr_d (liftRen ξ_wk) (.cons y ρ)
        (.cons y (.cons (Sum.inr y : (Ty.sum a b).denote) ρ))
        (fun _ v => by cases v <;> rfl) ⟨hp, hqe⟩ ⟨hvs, hρ⟩ hf2.2

private theorem dynF_caseOpt_qFree {Γ : List (Ty ASig)} {a t : Ty ASig}
    {P : Env Γ → Prop} (ee : Expr AOps Γ (.opt a))
    (cn : Comp AOps (withAtomicSmp ctx.I₀) Γ t)
    (cs : Comp AOps (withAtomicSmp ctx.I₀) (a :: Γ) t) {Bbody : ℕ}
    (hq : qFree ctx.tbl ee = true)
    (hn : DynF ctx ptEqTag? wt (fun ρ => P ρ ∧ ee.eval ρ = none) cn Bbody)
    (hs : DynF ctx ptEqTag? wt (fun ρ' => P (envTl ρ') ∧ ee.eval (envTl ρ') = some (envHd ρ')) cs Bbody) :
    DynF ctx ptEqTag? wt P (.caseOpt ee cn cs) Bbody :=
  dynF_mono (dynF_caseOpt_any (Qe := fun ρ o => ee.eval ρ = o) ee cn cs (dynF_of_qFree ee hq)
    (fun ρ _ _ o ho => by
      rw [ctx.liftReE_of_qFree ee hq] at ho; simpa [unqueryPtEqC, wireEval, gsupp, eq_comm] using ho)
    hn hs) (fun _ h => h) (by omega)

private theorem dynF_caseSum_qFree_Q {Γ : List (Ty ASig)} {a b t : Ty ASig}
    {P : Env Γ → Prop} {Qe : Env Γ → Sum a.denote b.denote → Prop} (ee : Expr AOps Γ (.sum a b))
    (cl : Comp AOps (withAtomicSmp ctx.I₀) (a :: Γ) t)
    (cr : Comp AOps (withAtomicSmp ctx.I₀) (b :: Γ) t) {Bbody : ℕ}
    (hq : qFree ctx.tbl ee = true) (hQe : ∀ ρ, P ρ → Qe ρ (ee.eval ρ))
    (hl : DynF ctx ptEqTag? wt (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (.inl (envHd ρ'))) cl Bbody)
    (hr : DynF ctx ptEqTag? wt (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (.inr (envHd ρ'))) cr Bbody) :
    DynF ctx ptEqTag? wt P (.caseSum ee cl cr) Bbody :=
  dynF_mono (dynF_caseSum_any (Qe := Qe) ee cl cr (dynF_of_qFree ee hq)
    (fun ρ hp _ s hs => by
      rw [ctx.liftReE_of_qFree ee hq] at hs; simp only [unqueryPtEqC, wireEval, gsupp_pure_eq] at hs
      rw [hs]; exact hQe ρ hp)
    hl hr) (fun _ h => h) (by omega)

private theorem dynF_caseSum_qFree {Γ : List (Ty ASig)} {a b t : Ty ASig}
    {P : Env Γ → Prop} (ee : Expr AOps Γ (.sum a b))
    (cl : Comp AOps (withAtomicSmp ctx.I₀) (a :: Γ) t)
    (cr : Comp AOps (withAtomicSmp ctx.I₀) (b :: Γ) t) {Bbody : ℕ}
    (hq : qFree ctx.tbl ee = true)
    (hl : DynF ctx ptEqTag? wt (fun ρ' => P (envTl ρ') ∧ ee.eval (envTl ρ') = .inl (envHd ρ')) cl Bbody)
    (hr : DynF ctx ptEqTag? wt (fun ρ' => P (envTl ρ') ∧ ee.eval (envTl ρ') = .inr (envHd ρ')) cr Bbody) :
    DynF ctx ptEqTag? wt P (.caseSum ee cl cr) Bbody :=
  dynF_caseSum_qFree_Q (Qe := fun ρ s => ee.eval ρ = s) ee cl cr hq (fun _ _ => rfl) hl hr

private theorem dynF_wk1Comp {a b : Ty ASig} {Γ : List (Ty ASig)}
    {P₀ : a.denote → Prop} {P' : Env (a :: Γ) → Prop}
    (cm : Comp AOps (withAtomicSmp ctx.I₀) [a] b) {B : ℕ}
    (h : DynF ctx ptEqTag? wt (fun ρ₀ => P₀ (envHd ρ₀)) cm B)
    (hP : ∀ ρ', P' ρ' → P₀ (envHd ρ')) :
    DynF ctx ptEqTag? wt P' (wk1Comp (Γ := Γ) cm) B := fun ρ' hp' hρ' hf' => by
  let ξ : ∀ ⦃u⦄, Var [a] u → Var (a :: Γ) u := fun ⦃_⦄ v => wk1Ren v
  have hreq : unqueryPtEqC ptEqTag? (ctx.liftReC (wk1Comp (Γ := Γ) cm)) =
      (unqueryPtEqC ptEqTag? (ctx.liftReC cm)).renameM ξ := by
    rw [wk1Comp_eq_renameM cm, ctx.liftReC_renameM, unqueryPtEqC_renameM_eq]
  rcases ρ' with _ | ⟨x, ρ⟩
  have hξ : ∀ ⦃u⦄ (v : Var [a] u), Env.get (.cons x ρ) (ξ v) = Env.get (.cons x .nil) v :=
    fun _ v => by cases v with | zero => rfl | succ u => exact nomatch u
  rw [hreq] at hf' ⊢
  rw [dynX_renameM ctx.A (wtSite wt) _ ξ (.cons x .nil) (.cons x ρ) hξ]
  exact h (.cons x .nil) (hP (.cons x ρ) hp') ⟨hρ'.1, trivial⟩
    ((compFitsW_renameM w (aEnc ℓ Pt) ctx.A _ ξ (.cons x .nil) (.cons x ρ) hξ).mp hf')

end DynFRules

private theorem ok_ev20_s1 (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {t : Ty ASig} {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop}
    (e : Expr AOps Γ t)
    (hfix : Computational.Proofs.WordRAM.Session.SpkHop2PureKit.isNoGrowFixedPureE e = true := by rfl)
    (hBp : Computational.Proofs.WordRAM.Session.SpkHop2PureKit.fpcPowLe 20 e = true := by rfl)
    (hQ : ∀ ρ x, P ρ → x = e.eval ρ → Q ρ x) :
    ctx.OK P (.ret e) Q (2 ^ 20) :=
  (ok_eval20 ctx e hfix hBp).conseq (fun _ h => h) hQ le_rfl

private theorem ok_triv0_s1 (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {t : Ty ASig} {P : Env Γ → Prop} (e : Expr AOps Γ t)
    (he : exprTrivFits e = true := by rfl) :
    ctx.OK P (.ret e) (fun _ _ => True) 0 :=
  ok_trivE ctx (B := 0) e he fun _ _ _ => trivial

private theorem ok_letE_wk1_s1 (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {a b : Ty ASig} {Γ : List (Ty ASig)} {P : Env Γ → Prop} {Pa : a.denote → Prop}
    {Q : b.denote → Prop} {Ba Bb : ℕ}
    (ea : Expr AOps Γ a) (eb : Expr AOps [a] b)
    (hb : ctx.OK (fun ρ₀ => Pa (ρ₀.get .zero)) (.ret eb) (fun _ => Q) Bb)
    (ha : ctx.OK P (.ret ea) (fun _ => Pa) Ba) :
    ctx.OK P (.ret (.letE ea (wk1Expr eb))) (fun _ => Q) (Ba + Bb) :=
  ctx.ok_letE ea (wk1Expr eb) ha (ok_wk1Expr ctx (P := Pa) (Q := fun _ => Q) eb hb (fun _ h => h.2) (fun _ _ _ h => h))

/-! ## §2. `q`-Free `DynF` Step Bound for `#27` (`spkLeakRed`) -/

omit [BitCodec Pt] [SampleableType Pt] in
private theorem dlPreE2EE_letE_inr_st (q : ℕ) {Γ : List (Ty ASig)}
    (argE : Expr AOps Γ (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32))))
    (ρ : Env Γ) {y : (liftTy (Pt := Pt) (.prod (.base .ghostSt) posTy)).denote}
    (h : (Expr.letE argE (wk1Expr (LE (dlPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q)))).eval ρ = .inr y) :
    y.1 = if (argE.eval ρ).2.1 then (argE.eval ρ).1.1.2 else (argE.eval ρ).1.1.1 := by
  dsimp only [Expr.eval] at h
  rw [wk1Expr_eq_renameM, Expr.renameM_eval _ (ξ := fun ⦃_⦄ v => wk1Ren v)
    (ρ₁ := .cons (argE.eval ρ) .nil) (fun _ v => by cases v with | zero => rfl | succ u => exact nomatch u)] at h
  dsimp only [dlPreE2EE, liftExpr, Expr.eval] at h
  split at h
  · exact nomatch h
  · split at h
    · exact nomatch h
    · injection h with hy; rw [← hy]; rfl

private theorem dynF_caseSum_of_ok {ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam}
    {ptEqTag? : (g : ctx.J_rs.Tag) → Option (PtEqTagWit (ctx.J_rs.dom g) (ctx.J_rs.cod g))}
    {wt : (wireSpec ctx.J_rs).Domain → ℕ} {Γ : List (Ty ASig)} {a b t : Ty ASig}
    {P : Env Γ → Prop} {Qe : Env Γ → Sum a.denote b.denote → Prop}
    (ee : Expr AOps Γ (.sum a b))
    (cl : Comp AOps (withAtomicSmp ctx.I₀) (a :: Γ) t)
    (cr : Comp AOps (withAtomicSmp ctx.I₀) (b :: Γ) t) {Be Bbody B_ok : ℕ}
    (hEq : unqueryPtEqC ptEqTag? (ctx.liftReC (.ret ee)) = ctx.liftReC (.ret ee))
    (he : DynF ctx ptEqTag? wt P (.ret ee) Be)
    (hOK : ctx.OK P (.ret ee) Qe B_ok)
    (hl_d : DynF ctx ptEqTag? wt (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (.inl (envHd ρ'))) cl Bbody)
    (hr_d : DynF ctx ptEqTag? wt (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (.inr (envHd ρ'))) cr Bbody) :
    DynF ctx ptEqTag? wt P (.caseSum ee cl cr) (Be + Bbody) :=
  dynF_caseSum_any ee cl cr he
    (fun ρ hp hρ s hs => by
      rw [SpkLiftCtx.liftReC_ret] at hEq
      have h1 := hOK.post ρ hp hρ s
      rw [SpkLiftCtx.liftReC_ret] at h1
      exact h1 (hEq ▸ hs)) hl_d hr_d

private theorem ok_ijPreE2EE_e0_inr_s1 (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {n q e N : ℕ} (hN : N < 2 ^ 40) (hq : q < 2 ^ 40) (hℓ : ℓ < 10 ^ 6)
    (hnW : Fits w (16 * w * (n + 2 ^ 20))) :
    ctx.OK (fun (ρ : Env [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32))]) =>
        E0GsFit ℓ Pt e N (ρ.get .zero).1 ∧ (aEnc ℓ Pt (.bytes 32) (ρ.get .zero).2.2).length ≤ n)
      (.ret (LE (ijPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q (2 + 1))))
      (fun _ v => ∀ stP, v = .inr stP → GhostSnapTightW ℓ Pt e stP)
      (e0IjRefuseB ℓ n q) := by
  have hEq : LE (ijPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q (2 + 1)) =
      .ite (LE (e0IjRefuseCondE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (encT := encT) (decT := decT) q (2 + 1) []))
        (LE (.inl (.pair (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT) .none) (.fst .v0))
          : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) [.prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))] _))
        (LE (.inr (pGet (e2eGsSt (.fst .v0)) (.fst (.snd .v0)))
          : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) [.prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))] _)) := rfl
  rw [hEq]
  refine ok_monoB ctx (B := e0IjRefuseB ℓ n q + 0)
    (ok_iteE ctx _ _ _ (Bb := e0IjRefuseB ℓ n q) (Bbody := 0)
      (e0IjRefuse_ok ctx (n := n) (q := q) (Δ := 2 + 1) (e := e) (N := N) (Γ := [])
        hq hℓ hnW hN (by decide) fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h)
      (ok_noOpE ctx _ rfl fun _ _ _ => ⟨exprFitsW_of_shapeOK _ _ rfl
        (fits_of_lt64 ctx.hw64 _ (by
          simp only [SpkEpoch0InjRefuse.exprConstMax, liftExpr, smRRecvE, Expr.v0]; decide)) _,
        fun _ h => nomatch h⟩)
      (ok_noOpE ctx _ rfl fun ρ hP _ => by
        rcases ρ with _ | ⟨⟨g, p, c⟩, _⟩
        refine ⟨exprFitsW_of_shapeOK _ _ rfl
          (fits_of_lt64 ctx.hw64 _ (by
            simp only [SpkEpoch0InjRefuse.exprConstMax, liftExpr, pGet, e2eGsSt, Expr.v0]; decide)) _,
          fun stP h => ?_⟩
        cases h; cases p; exact hP.1.1; exact hP.1.2.1)) (by omega)

private theorem qFree_letE_wk1_liftExpr_s1 (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {a b : Ty (e2eSig ℓ)} (argE : Expr AOps Γ (liftTy (Pt := Pt) a))
    (eb : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) [a] b)
    (hnoA : noPtEqE argE = true) (hpA : spkPureOnlyE argE = true) (hfree : isOpFreeE eb = true) :
    qFree ctx.tbl (.letE argE (wk1Expr (LE eb))) = true :=
  ctx.qFree_of_pure _ (by dsimp only [noPtEqE]; rw [hnoA, noPtEqE_wk1_liftExpr]; rfl)
    (by dsimp only [spkPureOnlyE]; rw [hpA, spkPureOnlyE_wk1_liftExpr_of_isOpFreeE _ hfree]; rfl)

private theorem dynX_ijPreE2EE_le (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hfin : GsuppFiniteAll ctx.J_rs ctx.A) (wt : (wireSpec ctx.J_rs).Domain → ℕ)
    {D : ℕ} (hD : 0 < D) (hwt : ∀ g x, D * wt ⟨g, x⟩ ≤ ctx.W.q g x)
    (B_wire q Δ : ℕ)
    (g : (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote) (p : Bool) (c : Bytes)
    (hc : (aEnc ℓ Pt (.bytes 32) c).length ≤ B_wire)
    (hρ : EnvFitsW w (aEnc ℓ Pt) (.cons (g, p, c) .nil :
      Env [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32))])) :
    dynX ctx.A (wtSite wt)
      (ctx.liftReE (LE (ijPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q Δ)))
      (.cons (g, p, c) .nil) ≤ (97 * B_wire + 2 ^ 23) / D := by
  let eC : Expr AOps [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32))] (B 32) :=
    LE (.snd (.snd .v0) : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT)
      [.prod (e2eGsTy ℓ) (.prod .bool (.base (.bytes 32)))] (.base (.bytes 32)))
  have hadm := (ok_notE ctx _ (ok_checkRatchetKeyOnCurve ctx (W_c := B_wire)
      (P := fun ρ : Env [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32))] =>
        (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2).length ≤ B_wire) eC
      ((ok_eval20 ctx eC rfl rfl).conseq (fun _ h => h)
        (fun ρ x hx heq => by rcases ρ with _ | ⟨⟨_, _, c0⟩, _⟩; rw [heq]; exact hx) le_rfl))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega : _ ≤ 97 * B_wire + 2 ^ 23)
  dsimp only [ijPreE2EE, orE]
  rw [liftExpr_ite]
  refine (dynX_liftReE_ite_of_qFree_branches ctx wt _ _ _
    (ctx.qFree_of_pure _ (noPtEqE_liftExpr _) rfl)
    (ctx.qFree_of_pure _ (noPtEqE_liftExpr _) rfl) _).trans ?_
  rw [liftExpr_ite]
  refine (dynX_liftReE_ite_of_qFree_cond_then ctx wt _ _ _
    (ctx.qFree_of_pure _ (noPtEqE_liftExpr _) rfl) rfl _).trans ?_
  rw [liftExpr_ite]
  refine (dynX_liftReE_ite_of_qFree_cond_then ctx wt _ _ _
    (ctx.qFree_of_pure _ (noPtEqE_liftExpr _) rfl) rfl _).trans ?_
  rw [liftExpr_ite]
  refine (dynX_liftReE_ite_of_qFree_cond_then ctx wt _ _ _
    (ctx.qFree_of_pure _ (noPtEqE_liftExpr _) rfl) rfl _).trans ?_
  exact (dynX_wt_le_div hfin hD hwt _ _).trans (Nat.div_le_div_right (hadm.dyn _ hc hρ))

private theorem dynX_ijPreE2EE_letE_le (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hfin : GsuppFiniteAll ctx.J_rs ctx.A) (wt : (wireSpec ctx.J_rs).Domain → ℕ)
    {D : ℕ} (hD : 0 < D) (hwt : ∀ g x, D * wt ⟨g, x⟩ ≤ ctx.W.q g x)
    (B_wire q Δ : ℕ) {Γ : List (Ty ASig)}
    (argE : Expr AOps Γ (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32))))
    (hqArg : qFree ctx.tbl argE = true) (ρ : Env Γ)
    (hc : (aEnc ℓ Pt (.bytes 32) (argE.eval ρ).2.2).length ≤ B_wire)
    (hargFit : ValFitsW w (aEnc ℓ Pt) _ (argE.eval ρ)) :
    dynX ctx.A (wtSite wt) (ctx.liftReE (.letE argE (wk1Expr (LE (ijPreE2EE (ℓ := ℓ) (C := C)
      (K := K) (decT := decT) (encT := encT) q Δ))))) ρ ≤ (97 * B_wire + 2 ^ 23) / D := by
  let tArg : Ty ASig := .prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32))
  let ξ : ∀ ⦃u⦄, Var [tArg] u → Var (tArg :: Γ) u := fun ⦃_⦄ v => wk1Ren v
  rw [dynX_liftReE_letE_of_qFree_fst ctx wt argE _ hqArg ρ, wk1Expr_eq_renameM, ctx.liftReE_renameM,
    dynX_renameM ctx.A (wtSite wt) _ ξ (.cons (argE.eval ρ) .nil) _
      (fun _ v => by cases v with | zero => rfl | succ u => exact nomatch u)]
  exact dynX_ijPreE2EE_le ctx hfin wt hD hwt B_wire q Δ
    (argE.eval ρ).1 (argE.eval ρ).2.1 (argE.eval ρ).2.2 hc ⟨hargFit, trivial⟩

private def spkLeakStepZeroFB (ℓ n : ℕ) : ℕ := 512 * n + 16384 * ℓ + 11 * 2 ^ 36

private abbrev SpkArmIn (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod BV256 (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32)))

section SpkLeakCtx

variable (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
  (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hCapFit : Fits w (64 * ℓ + 2 ^ 26))

private theorem spkCtx_fin {α : Type} :
    let ctx := spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
    ∀ (oa : OracleComp (unifSpec + wireSpec ctx.J_rs) α), (gsupp ctx.J_rs ctx.A oa).Finite :=
  sessBasePtPrf_gsuppFiniteAll_tight (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (α := α) hLaw w
    (pos_of_ramWordWindow hWin)

private theorem spkRecvPost_zeroF_dyn_le
    {n e0 : ℕ} (he1 : 1 ≤ e0) (he0 : e0 < 2 ^ 40) (hepFit1 : Fits w (e0 + 1)) (_hℓ : ℓ < 10 ^ 6)
    (hWFit : Fits w (16 * w * (n + 64))) {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (sE : Expr AOps (BV256 :: Γ) BV256) (gE : Expr AOps (BV256 :: Γ) GhostStT)
    (cE : Expr AOps (BV256 :: Γ) (B 32)) (rcE : Expr AOps (BV256 :: Γ) BV256)
    (hP : ∀ ρ', P (envTl ρ') → GhostSnapTightW ℓ Pt e0 (gE.eval ρ') ∧
      (aEnc ℓ Pt (.bytes 32) (cE.eval ρ')).length ≤ n)
    (hs : exprTrivFits sE = true) (hg : exprTrivFits gE = true)
    (hc : exprTrivFits cE = true) (hrc : exprTrivFits rcE = true)
    {t : Ty ASig} (postE : Expr AOps (.opt (.prod GhostStT (.prod .nat (.prod .nat PlainT))) :: BV256 :: Γ) t)
    (hnoPost : noPtEqE postE = true) (hpPost : spkPureOnlyE postE = true) :
    let ctx := spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
    let wt : (wireSpec ctx.J_rs).Domain → ℕ := fun q' => ctx.W.q q'.1 q'.2
    DynF ctx (fun _ => none) wt P
      (.bind (atomicDraw256 (O := AOps) (I := withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) rfl)
        (.bind (receiveSpkAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) sE gE cE rcE) (.ret postE)))
      (360 * n + 16384 * ℓ + 9 * 2 ^ 36) := by
  intro ctx wt
  refine dynF_mono (dynF_bind_triv (Bk := 360 * n + 16384 * ℓ + 9 * 2 ^ 36)
    (dynF_of_noQueries (atomicDraw256 rfl) rfl)
    (dynF_mono (dynF_bind_triv (Bk := 0)
      (dynF_of_ctx_ok_div (fun {α} => spkCtx_fin hLaw hWin hPt768 hCapFit (α := α)) Nat.one_pos
        (fun g z => by change 1 * ctx.W.q g z ≤ ctx.W.q g z; rw [Nat.one_mul])
        (ok_receiveSpkAtomicC hLaw hWin hPt768 hCapFit he1 hepFit1 (by omega) hWFit sE gE cE rcE
          (Bs := 0) (Bg := 0) (Bc := 0) (Brc := 0)
          (ok_trivE ctx sE hs fun _ _ _ => trivial)
          (ok_trivE ctx gE hg fun ρ hp _ => (hP ρ hp).1)
          (ok_trivE ctx cE hc fun ρ hp _ => (hP ρ hp).2)
          (ok_trivE ctx rcE hrc fun _ _ _ => trivial)) (B' := 360 * n + 16384 * ℓ + 9 * 2 ^ 36) (by omega))
      (dynF_of_qFree postE (ctx.qFree_of_pure postE hnoPost hpPost))) (fun _ h => h) (by omega)))
    (fun _ h => h) (by omega)

private theorem spkDlArmHalted_zeroF_dyn_le
    {n q e0 N0 : ℕ} (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (he1 : 1 ≤ e0) (he0 : e0 < 2 ^ 40)
    (_hN : N0 < 2 ^ 40) (hepFit1 : Fits w (e0 + 1)) (hℓ : ℓ < 10 ^ 6)
    (hWFit : Fits w (16 * w * (n + 64))) :
    let ctx := spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
    let wt : (wireSpec ctx.J_rs).Domain → ℕ := fun q' => ctx.W.q q'.1 q'.2
    DynF ctx (fun _ => none) wt
      (fun ρ : Env [.prod (spkHaltedStTy ℓ Pt) (.prod .bool (B 32))] =>
        SpkLeakStFit ℓ Pt w e0 N0 (envHd ρ).1 ∧ (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2).length ≤ n)
      (spkDlArmHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q)
      (spkLeakStepZeroFB ℓ n) := by
  intro ctx wt
  have hfin : GsuppFiniteAll ctx.J_rs ctx.A := fun {α} => spkCtx_fin hLaw hWin hPt768 hCapFit (α := α)
  have hDlArm : DynF ctx (fun _ => none) wt
      (fun ρ : Env [SpkArmIn ℓ Pt] =>
        E0GsFit ℓ Pt e0 N0 (envHd ρ).2.1 ∧ (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2.2).length ≤ n)
      (spkDlArmC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q)
      (360 * n + 16384 * ℓ + 9 * 2 ^ 36) := by
    unfold spkDlArmC
    have hqPre : qFree ctx.tbl (.letE (.snd .v0) (wk1Expr (Γ := [SpkArmIn ℓ Pt]) (LE (dlPreE2EE q)))) = true :=
      ctx.qFree_of_pure _
        (by change (noPtEqE _ && noPtEqE (wk1Expr (LE (dlPreE2EE q)))) = true; rw [noPtEqE_wk1_liftExpr]; rfl)
        (by change (spkPureOnlyE _ && spkPureOnlyE (wk1Expr (LE (dlPreE2EE q)))) = true; rw [wk1Expr_eq_renameM, spkPureOnlyE_renameM]; rfl)
    refine dynF_caseSum_qFree_Q
      (Qe := fun (ρ : Env [SpkArmIn ℓ Pt]) sv => ∀ y : (liftTy (Pt := Pt) (.prod (.base .ghostSt) posTy)).denote,
        sv = .inr y → y.1 = if (envHd ρ).2.2.1 then (envHd ρ).2.1.1.2 else (envHd ρ).2.1.1.1)
      _ _ _ hqPre
      (fun ρ _ y hy => by
        have hst := dlPreE2EE_letE_inr_st q (.snd .v0) ρ hy
        rcases ρ with _ | ⟨⟨s0, g, p, c⟩, _⟩; exact hst)
      (dynF_mono (dynF_of_qFree _ rfl) (fun _ h => h) (Nat.zero_le _)) ?_
    exact spkRecvPost_zeroF_dyn_le hLaw hWin hPt768 hCapFit he1 he0 hepFit1 hℓ hWFit _ _ _ _
      (fun ρ' ⟨⟨hGs, hc⟩, hst⟩ => by
        rcases ρ' with _ | ⟨_, _ | ⟨y, _ | ⟨⟨s0, g, p, c⟩, _⟩⟩⟩
        simp only [envHd, envTl] at hGs hc hst
        exact ⟨by simp only [Expr.eval, Expr.v1, env_get_succ, env_get_zero]; rw [hst y rfl]; cases p; exact hGs.1; exact hGs.2.1, hc⟩)
      rfl rfl rfl rfl _ (by dsimp only [noPtEqE]; rw [noPtEqE_wk1_liftExpr]; rfl)
      (by dsimp only [spkPureOnlyE]
          rw [spkPureOnlyE_wk1_liftExpr_of_isOpFreeE _ (by
            simp only [Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs.dlPostE2EE,
              e2eChallContainsE, e2eGsChall, CryptoGames.SM.posEq, CryptoGames.SM.posSender,
              CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx, boolEq, smRRecvE, recvResultRejE,
              recvResultAccE, isOpFreeE, Expr.v0, Expr.v1]; rfl)]; rfl)
  unfold spkDlArmHaltedC
  refine dynF_bind_qFree _ _ (ctx.qFree_of_pure _
    (by dsimp only [findRevHonestWiresIdxE, noPtEqE]; rfl)
    (by dsimp only [findRevHonestWiresIdxE, spkPureOnlyE]; rfl)) (dynF_bind_qFree _ _ rfl ?_)
  refine dynF_mono (dynF_bind_triv (Bk := e0KemDlB)
    (dynF_wk1Comp (P₀ := fun x : (SpkArmIn ℓ Pt).denote =>
        E0GsFit ℓ Pt e0 N0 x.2.1 ∧ (aEnc ℓ Pt (.bytes 32) x.2.2.2).length ≤ n) _
      hDlArm fun ρ' ⟨⟨⟨hSt, hc⟩, _⟩, hpair⟩ => by
        rcases ρ' with _ | ⟨v, _ | ⟨_, _ | ⟨⟨stH, p, c⟩, _⟩⟩⟩
        simp only [Expr.eval, Expr.v1, Env.get, envHd, envTl] at hSt hc hpair ⊢; rw [hpair]; exact ⟨hSt.1, hc⟩)
    (fun ρ' ⟨⟨⟨hSt, _⟩, _⟩, _⟩ hρ' _ => by
      rw [unqueryPtEqC_none]
      change dynX ctx.A (wtSite wt) (ctx.liftReE _) ρ' ≤ e0KemDlB
      refine (dynX_liftReE_pair_of_qFree_left ctx wt _ _ rfl ρ').trans
        ((dynX_liftReE_pair_of_qFree_left ctx wt _ _ rfl ρ').trans
          ((dynX_liftReE_pair_of_qFree_right ctx wt _ _ rfl ρ').trans ?_))
      have hkem := ok_kemOnDeliverPostPolyE ctx q N0 (by omega)
        (P := fun ρ0 : Env [(ReductionDsl.smRT GhostStT).prod
            (BV256.prod (liftTy (Pt := Pt) (e2eGsTy ℓ))), SpkArmIn ℓ Pt, .opt .nat,
            .prod (spkHaltedStTy ℓ Pt) (.prod .bool (B 32))] =>
          E0TrackFit ℓ Pt w N0 (envHd (envTl (envTl (envTl ρ0)))).1.2)
        (.fst (.snd .v3)) .v2 (.fst (.snd (.fst .v0))) (.fst (.snd (.fst .v3)))
        (Bq := 0) (Bj := 0) (Br := 0) (Bt := 0)
        (ok_triv0_s1 ctx _) (ok_triv0_s1 ctx _) (ok_triv0_s1 ctx _)
        (ok_trivE ctx (B := 0) _ rfl fun ρ0 hp0 _ => by
          rcases ρ0 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨stH, _, _⟩, _⟩⟩⟩⟩
          exact Computational.Proofs.WordRAM.Session.SpkEpoch0DlArm.e0KemTrFit_of_trackFit hp0)
      exact (dynX_wt_le_div hfin (W := ctx.W) Nat.one_pos (fun g z => by simp [wt]) _ ρ').trans
        (by simpa [SpkLiftCtx.liftReC_ret] using hkem.dyn ρ' hSt.2 hρ')))
    (fun _ h => h) (by dsimp only [spkLeakStepZeroFB, e0KemDlB]; omega)

private theorem spkIjArm_zeroF_dyn_le
    {n q qep' e0 N0 : ℕ} (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (he1 : 1 ≤ e0) (he0 : e0 < 2 ^ 40)
    (hN : N0 < 2 ^ 40) (hepFit1 : Fits w (e0 + 1)) (hℓ : ℓ < 10 ^ 6)
    (hnW : Fits w (16 * w * (n + 2 ^ 20))) :
    let ctx := spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
    let wt : (wireSpec ctx.J_rs).Domain → ℕ := fun q' => ctx.W.q q'.1 q'.2
    DynF ctx (fun _ => none) wt
      (fun ρ : Env [SpkArmIn ℓ Pt] =>
        E0GsFit ℓ Pt e0 N0 (envHd ρ).2.1 ∧ (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2.2).length ≤ n)
      (spkIjArmC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep')
      (spkLeakStepZeroFB ℓ n) := by
  intro ctx wt
  have hfin : GsuppFiniteAll ctx.J_rs ctx.A := fun {α} => spkCtx_fin hLaw hWin hPt768 hCapFit (α := α)
  have hWFit : Fits w (16 * w * (n + 64)) := lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hnW
  have hpureIjPost : isOpFreeE (ijPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q (2 + 1) qep') = true := by
    simp only [ijPostE2EE, e2eGsSetWin, isOpFreeE_e2eGsMk, e2eTrivialE, e2eCompContainsE,
      e2eGsComp, e2eGsTrans, e2eGsTL, e2eGsSt, e2eGsB, e2eGsEpoch, e2eGsIdx, e2eGsChall,
      e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, e2eRecPos, CryptoGames.SM.healedByE,
      CryptoGames.SM.leN, otherE, CryptoGames.SM.posEq, CryptoGames.SM.posSender,
      CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx, boolEq, orE, smRRecvE,
      recvResultRejE, recvResultAccE, isOpFreeE, Expr.v0, Expr.v1]; rfl
  unfold spkIjArmC
  have hPreOK := ok_letE_wk1_s1 ctx
    (b := .sum (.prod (ReductionDsl.smRT GhostStT) (liftTy (Pt := Pt) (e2eGsTy ℓ))) GhostStT)
    (P := fun ρ : Env [SpkArmIn ℓ Pt] =>
      E0GsFit ℓ Pt e0 N0 (envHd ρ).2.1 ∧ (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2.2).length ≤ n)
    (Pa := fun x : ((liftTy (Pt := Pt) (e2eGsTy ℓ)).prod (Ty.bool.prod (B 32))).denote =>
      E0GsFit ℓ Pt e0 N0 x.1 ∧ (aEnc ℓ Pt (.bytes 32) x.2.2).length ≤ n)
    (Q := fun v => ∀ stP, v = .inr stP → GhostSnapTightW ℓ Pt e0 stP)
    (.snd .v0) (LE (ijPreE2EE q (2 + 1)))
    (ok_ijPreE2EE_e0_inr_s1 ctx (n := n) (q := q) (e := e0) (N := N0) hN (by omega) hℓ hnW)
    (ok_ev20_s1 ctx (.snd .v0) rfl rfl fun ρ x hP hx => by rcases ρ with _ | ⟨_, _⟩; rw [hx]; exact hP)
  refine dynF_mono (dynF_caseSum_of_ok (Be := 97 * n + 2 ^ 23) (Bbody := 360 * n + 16384 * ℓ + 9 * 2 ^ 36)
    (.letE (.snd .v0) (wk1Expr (LE (ijPreE2EE q (2 + 1))))) _ _ (unqueryPtEqC_none _)
    (fun ρ ⟨_, hc⟩ hρ _ => by
      rw [unqueryPtEqC_none, SpkLiftCtx.liftReC_ret]
      exact (dynX_ijPreE2EE_letE_le ctx hfin wt Nat.one_pos (fun g' z => by simp [wt]) n q (2 + 1)
        (.snd .v0) rfl ρ (by rcases ρ with _ | ⟨⟨s0, g, p, c⟩, _⟩; exact hc)
        (by rcases ρ with _ | ⟨⟨s0, g, p, c⟩, _⟩; exact hρ.1.2)).trans (by omega))
    hPreOK
    (dynF_mono (dynF_of_qFree _ rfl) (fun _ h => h) (Nat.zero_le _))
    (spkRecvPost_zeroF_dyn_le hLaw hWin hPt768 hCapFit he1 he0 hepFit1 hℓ hWFit _ _ _ _
      (fun ρ' ⟨⟨_, hc⟩, hst⟩ => by
        rcases ρ' with _ | ⟨_, _ | ⟨stP, _ | ⟨⟨s0, g, p, c⟩, _⟩⟩⟩
        exact ⟨hst stP rfl, hc⟩)
      rfl rfl rfl rfl _ (by dsimp only [noPtEqE]; rw [noPtEqE_wk1_liftExpr]; rfl)
      (by dsimp only [spkPureOnlyE]; rw [spkPureOnlyE_wk1_liftExpr_of_isOpFreeE _ hpureIjPost]; rfl)))
    (fun _ h => h) (by dsimp only [spkLeakStepZeroFB]; omega)

private theorem spkStep_zeroF_dyn_le
    {n q qep : ℕ} (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hℓ : ℓ < 10 ^ 6)
    (hnW : Fits w (16 * w * (n + 2 ^ 20))) (x : BitVec 256) (k : ℕ) (t : (SessG ℓ).Domain)
    (hk : k < q) (ht : (BitCodec.encode t).length ≤ n)
    (s : (spkHaltedStTy ℓ Pt).denote) (hR : SpkLeakReach ℓ Pt w q x (k + 1) s)
    (hFit : EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))) :
    let ctx := spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
    let wt : (wireSpec ctx.J_rs).Domain → ℕ := fun q' => ctx.W.q q'.1 q'.2
    dynX ctx.A (wtSite wt)
      (ctx.liftReC (spkStepHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q
        (min qep (q + 4))))
      (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ≤ spkLeakStepZeroFB ℓ n := by
  intro ctx wt
  have hfin : GsuppFiniteAll ctx.J_rs ctx.A := fun {α} => spkCtx_fin hLaw hWin hPt768 hCapFit (α := α)
  have hwt1 : ∀ g z, 1 * wt ⟨g, z⟩ ≤ ctx.W.q g z := fun g z => by simp [wt]
  let qep' := min qep (q + 4); let Barm := spkLeakStepZeroFB ℓ n
  have hq39 : q < 2 ^ 39 := by omega
  have hqep39 : qep' < 2 ^ 39 := by dsimp only [qep']; omega
  let e0 := (q - (k + 1)) + 1; let N0 := e0Cap (q - (k + 1))
  have he1 : 1 ≤ e0 := Nat.succ_pos _
  have hN : N0 < 2 ^ 40 := by show 8 + 4 * (q - (k + 1)) < 2 ^ 40; omega
  have he : e0 ≤ N0 := by show (q - (k + 1)) + 1 ≤ 8 + 4 * (q - (k + 1)); omega
  have hepFit1 : Fits w (e0 + 1) := fits_of_lt64 hWin.1 (e0 + 1) (by omega)
  have hWFit : Fits w (16 * w * (n + 64)) := lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hnW
  have hFull := spkLeakStepCert_of_armBudgets ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT
    decT lam (by omega)
    (spkLeakSendArm_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam q qep' hq39
      hqep39)
    (spkLeakDlArm_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam (by omega) hℓ hnW)
    (spkLeakIjArm_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam hq39 hqep39 hℓ hnW)
    (spkLeakCrArm_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam (by omega))
    (fun hq1 => ⟨e0SendB_le_XS ℓ hq1 hℓ, spkLeakDlB_le_XS ℓ hq1 hℓ, spkLeakIjB_le_XS ℓ hq1 hℓ,
      Nat.zero_le _⟩) x k t hk ht
  have hF0 : compFitsW w (aEnc ℓ Pt) ctx.A
      (unqueryPtEqC (fun _ => none) (ctx.liftReC (spkStepHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt
        encT decT lam q qep')))
      (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) := by
    rw [unqueryPtEqC_none]; exact hFull.fits _ ⟨hR, rfl⟩ hFit
  have hDlHalt := spkDlArmHalted_zeroF_dyn_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (n := n) (q := q) hLaw hWin hPt768 hCapFit hq32 he1
    (by omega) hN hepFit1 hℓ hWFit
  have hIjArm := spkIjArm_zeroF_dyn_le (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (n := n) (q := q) (qep' := qep') hLaw hWin hPt768 hCapFit hq32 he1
    (by omega) hN hepFit1 hℓ hnW
  have hSendOK : ctx.OK
      (fun ρ : Env [.prod (spkHaltedStTy ℓ Pt) (sendOrChallArgT ℓ Pt)] =>
        SpkLeakStFit ℓ Pt w e0 N0 (envHd ρ).1 ∧ SpkLeakSimReach.SpkSendReqOK ℓ Pt n (envHd ρ).2)
      (spkSendOrChallHaltedC C K Dh encPt encT decT lam q qep')
      (fun _ y => SpkEpoch0SimReach.E0RespFit ℓ Pt y.1 ∧
        SpkLeakStFit ℓ Pt w (e0 + 1) (N0 + SpkEpoch0SimReach.e0Grow) y.2) (e0SendB ℓ) :=
    spkLeakSendArm_cert (n := n) ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam q qep'
      hq39 hqep39 e0 N0 he1 hN he
  have hCrOK : ctx.OK
      (fun ρ : Env [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) .bool] => E0GsFit ℓ Pt e0 N0 (envHd ρ).1)
      (SpkLeakSimReach.spkCrA ℓ Pt C K Dh encPt encT decT lam q)
      (fun _ y => SpkEpoch0SimReach.E0RespFit ℓ Pt y.1 ∧
        E0GsFit ℓ Pt (e0 + 1) (N0 + SpkEpoch0SimReach.e0Grow) y.2) 0 :=
    spkLeakCrArm_cert (q := q) ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      (by omega) e0 N0 he1 hN he
  have hStepD : DynF ctx (fun _ => none) wt
      (fun ρ => SpkLeakReach ℓ Pt w q x (k + 1) (ρ.get .zero) ∧
        ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t)
      (spkStepHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep') Barm := by
    unfold spkStepHaltedC
    refine dynF_caseSum_qFree_Q
      (Qe := fun _ s => match s with
        | .inl a => SpkLeakSimReach.SpkSendReqOK ℓ Pt n a
        | .inr b => (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr b))
      _ _ _ rfl (fun ρ hp => by
        rcases ρ with _ | ⟨_, _ | ⟨qq, _⟩⟩; have hqenc : qq = (e2eSessionCodec ℓ Pt).qenc t := hp.2
        rcases hqq : qq with trA | (chA | restB)
        · rw [hqq] at hqenc
          have htr := (Computational.Proofs.WordRAM.Session.SpkEpoch0Step.e0_qenc_tr t hqenc.symm).trans ht
          exact ⟨htr, htr⟩
        · rw [hqq] at hqenc
          have hch := Computational.Proofs.WordRAM.Session.SpkEpoch0Step.e0_qenc_ch t hqenc.symm
          exact ⟨hch.1.trans ht, hch.2.trans ht⟩
        · rw [hqq] at hqenc; exact hqenc.symm) ?_ ?_
    · refine dynF_bind_qFree _ _ rfl (dynF_wk1Comp
        (P₀ := fun u : (Ty.prod (spkHaltedStTy ℓ Pt) (sendOrChallArgT ℓ Pt)).denote =>
          SpkLeakStFit ℓ Pt w e0 N0 u.1 ∧ SpkLeakSimReach.SpkSendReqOK ℓ Pt n u.2) _
        (dynF_of_ctx_ok_div (B' := Barm) hfin Nat.one_pos hwt1 hSendOK
          (by dsimp only [Barm, spkLeakStepZeroFB, e0SendB]; omega))
        fun ρ' ⟨⟨⟨hR', _⟩, h1⟩, h2⟩ => by
          rcases ρ' with _ | ⟨v, _ | ⟨a, _ | ⟨st0, _ | ⟨qq, _⟩⟩⟩⟩
          simp only [Expr.eval, Expr.v0, Expr.v1, Env.get, envHd, envTl] at h1 h2 ⊢
          rw [h2]; exact ⟨hR'.2, h1⟩)
    · refine dynF_caseSum_qFree _ _ _ rfl ?_ ?_
      · refine dynF_bind_qFree _ _ rfl (dynF_wk1Comp
          (P₀ := fun u : (Ty.prod (spkHaltedStTy ℓ Pt) (.prod .bool (B 32))).denote =>
            SpkLeakStFit ℓ Pt w e0 N0 u.1 ∧ (aEnc ℓ Pt (.bytes 32) u.2.2).length ≤ n) _
          hDlHalt fun ρ' ⟨⟨⟨⟨hR', _⟩, h1⟩, h2⟩, h3⟩ => by
            rcases ρ' with _ | ⟨v, _ | ⟨dlA, _ | ⟨r1, _ | ⟨st0, _ | ⟨qq, _⟩⟩⟩⟩⟩
            simp only [Expr.eval, Expr.v0, Env.get, envHd, envTl] at h1 h2 h3 ⊢
            rw [h3]; rw [h2] at h1; exact ⟨hR'.2, (e0_qenc_dl t h1).trans ht⟩)
      · refine dynF_caseSum_qFree _ _ _ rfl ?_ ?_
        · refine dynF_bind_qFree _ _ rfl (dynF_mono (dynF_bind_triv (Bk := 0)
            (dynF_wk1Comp
              (P₀ := fun u : (SpkArmIn ℓ Pt).denote =>
                E0GsFit ℓ Pt e0 N0 u.2.1 ∧ (aEnc ℓ Pt (.bytes 32) u.2.2.2).length ≤ n) _
              hIjArm fun ρ' ⟨⟨⟨⟨⟨hR', _⟩, h1⟩, h2⟩, h3⟩, h4⟩ => by
                rcases ρ' with _ | ⟨v, _ | ⟨ijA, _ | ⟨r2, _ | ⟨r1, _ | ⟨st0, _ | ⟨qq, _⟩⟩⟩⟩⟩⟩
                simp only [Expr.eval, Expr.v0, Env.get, envHd, envTl] at h1 h2 h3 h4 ⊢
                rw [h4]; rw [h3] at h2; rw [h2] at h1
                exact ⟨hR'.2.1, (e0_qenc_ij t h1).trans ht⟩)
            (dynF_of_qFree _ rfl)) (fun _ h => h) (by omega))
        · refine dynF_bind_qFree _ _ rfl (dynF_mono (dynF_bind_triv (Bk := 0)
            (dynF_wk1Comp (P₀ := fun u : (Ty.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) .bool).denote =>
                E0GsFit ℓ Pt e0 N0 u.1)
              (SpkLeakSimReach.spkCrA ℓ Pt C K Dh encPt encT decT lam q)
              (dynF_of_ctx_ok_div (B' := Barm) hfin Nat.one_pos hwt1 hCrOK (Nat.zero_le _))
              fun ρ' ⟨⟨⟨⟨⟨hR', _⟩, _⟩, _⟩, _⟩, h4⟩ => by
                rcases ρ' with _ | ⟨v, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨st0, _ | ⟨_, _⟩⟩⟩⟩⟩⟩
                simp only [Expr.eval, Expr.v0, Env.get, envHd, envTl] at h4 ⊢
                rw [h4]; exact hR'.2.1)
            (dynF_of_qFree _ rfl)) (fun _ h => h) (by omega))
  have hRes := hStepD (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ⟨hR, rfl⟩ hFit hF0
  rwa [unqueryPtEqC_none] at hRes

end SpkLeakCtx

/-! ## §3. Mode-Generic `q`-Free `DynF` Step Bound for `#28`/`#29` (`hop2StepTrackC`) -/

private theorem mem_gsupp_liftReE_pair_snd
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {a b : Ty ASig} (ea : Expr AOps Γ a) (eb : Expr AOps Γ b)
    (ρ : Env Γ) {x : a.denote × b.denote}
    (hx : x ∈ gsupp ctx.J_rs ctx.A (wireEval (ctx.liftReE (.pair ea eb)) ρ)) :
    x.2 ∈ gsupp ctx.J_rs ctx.A (wireEval (ctx.liftReE eb) ρ) := by
  by_cases hq : qFree ctx.tbl (.pair ea eb) = true
  · have hqb := (Bool.and_eq_true_iff.mp hq).2
    rw [ctx.liftReE_of_qFree (.pair ea eb) hq] at hx
    rw [ctx.liftReE_of_qFree eb hqb]
    dsimp only [wireEval] at hx ⊢; rw [gsupp_pure_eq] at hx ⊢
    cases hx; rfl
  · simp only [Bool.not_eq_true] at hq
    rw [liftReE_pair_eq ctx ea eb hq] at hx
    dsimp only [wireEval] at hx
    obtain ⟨va, _, hx1⟩ := mem_gsupp_bind hx
    obtain ⟨vb, hvb, hx2⟩ := mem_gsupp_bind hx1
    rw [gsupp_pure_eq] at hx2
    rw [wireEval_renameM _ _ ρ (.cons va ρ) (fun _ _ => rfl)] at hvb
    cases hx2; exact hvb

private theorem mem_gsupp_liftReE_pair_of_qFree_right
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {a b : Ty ASig} (ea : Expr AOps Γ a) (eb : Expr AOps Γ b)
    (hqb : qFree ctx.tbl eb = true) (ρ : Env Γ) {x : a.denote × b.denote}
    (hx : x ∈ gsupp ctx.J_rs ctx.A (wireEval (ctx.liftReE (.pair ea eb)) ρ)) :
    x.2 = eb.eval ρ := by
  have h := mem_gsupp_liftReE_pair_snd ctx ea eb ρ hx
  rw [ctx.liftReE_of_qFree eb hqb] at h; simpa [wireEval, gsupp_pure_eq] using h

private theorem compFitsW_pair_qFree_left (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {a b : Ty ASig} (ea : Expr AOps Γ a) (eb : Expr AOps Γ b)
    (hqa : qFree ctx.tbl ea = true) (ρ : Env Γ)
    (hf : compFitsW w (aEnc ℓ Pt) ctx.A (ctx.liftReE (.pair ea eb)) ρ) :
    compFitsW w (aEnc ℓ Pt) ctx.A (ctx.liftReE eb) ρ := by
  by_cases hqb : qFree ctx.tbl eb = true
  · rw [ctx.liftReE_of_qFree eb hqb]
    rw [ctx.liftReE_of_qFree (.pair ea eb) (by dsimp only [qFree]; rw [hqa, hqb]; rfl)] at hf
    exact hf.2
  · simp only [Bool.not_eq_true] at hqb
    rw [liftReE_pair_eq ctx ea eb (by dsimp only [qFree]; rw [hqa, hqb]; rfl),
      ctx.liftReE_of_qFree ea hqa] at hf
    exact (compFitsW_renameM w (aEnc ℓ Pt) ctx.A _ (fun ⦃_⦄ v => .succ v) ρ
      (.cons (ea.eval ρ) ρ) (fun _ _ => rfl)).mp
      (hf.2 (ea.eval ρ) (by dsimp only [wireEval]; rw [gsupp_pure_eq]; rfl)).2.1

private theorem dynF_hop2LookupE (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (wt : (wireSpec hctx.base.J_rs).Domain → ℕ) (L : ℕ) {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (lE : Expr AOps Γ (.list (hop2EntryTy ℓ Pt))) (tE : Expr AOps Γ .nat) (qE : Expr AOps Γ PtT)
    (hql : qFree hctx.base.tbl lE = true) (hqt : qFree hctx.base.tbl tE = true)
    (hnoL : noPtEqE lE = true) (hnoT : noPtEqE tE = true) (hnoQ : noPtEqE qE = true) {Bq' : ℕ}
    (hq : DynF hctx.base (fun _ => none) wt P (.ret qE) Bq') :
    DynF hctx.base hctx.ptEqTag? wt P
      (.ret (hop2LookupE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) L lE tE qE)) Bq' := by
  dsimp only [hop2LookupE]
  let Γ1 : List (Ty ASig) := .prod (.list (hop2EntryTy ℓ Pt)) (.prod .nat PtT) :: Γ
  let Γ3 : List (Ty ASig) := hop2EntryTy ℓ Pt :: .opt BV256 :: Γ1
  let eqNE : Expr AOps Γ3 .bool := .eqN (.fst (.snd .v2)) (.fst (.fst .v0))
  let ptArgE : Expr AOps Γ3 (.prod PtT PtT) := .pair (.snd (.snd .v2)) (.snd (.fst .v0))
  let ptEqE : Expr AOps Γ3 .bool := sGroupOp .ptEq ptArgE
  let condE : Expr AOps Γ3 .bool := .and eqNE ptEqE
  let fBody : Expr AOps Γ3 (.opt BV256) := .ite condE (.some (.snd .v0)) .v1
  let foldE : Expr AOps Γ1 (.opt BV256) := .foldrB L (.fst .v0) .none fBody
  have hqPtEq : qFree hctx.base.tbl ptEqE = false := by
    dsimp only [ptEqE, sGroupOp, sessGroupOp, qFree]
    change (!(hctx.base.tbl oPtEq).isSome && _) = false; rw [hctx.hSomPtEq]; rfl
  have hqCond : qFree hctx.base.tbl condE = false := by
    change (qFree hctx.base.tbl eqNE && qFree hctx.base.tbl ptEqE) = false
    rw [hqPtEq, Bool.and_false]
  have hqBody : qFree hctx.base.tbl fBody = false := by
    change (qFree hctx.base.tbl condE && qFree hctx.base.tbl (.some (.snd .v0)) &&
      qFree hctx.base.tbl .v1) = false
    rw [hqCond, Bool.false_and, Bool.false_and]
  have hqFold : qFree hctx.base.tbl foldE = false := by
    change (qFree hctx.base.tbl (.fst .v0) && qFree hctx.base.tbl .none &&
      qFree hctx.base.tbl fBody) = false
    rw [hqBody, Bool.and_false]
  have hnoQ_fold : noQueriesC (unqueryPtEqC hctx.ptEqTag? (hctx.base.liftReE foldE)) = true := by
    have hnoPt : noQueriesC (unqueryPtEqC hctx.ptEqTag? (hctx.base.liftReE ptEqE)) = true := by
      let hSom := hctx.hSomPtEq
      let J₀ := withOpQ (withAtomicSmp hctx.base.I₀) hctx.base.Emb hctx.base.tbl hctx.base.stbl
      have hdite : ∀ {α : Type} {b : Bool} (hb : b = true) (t : b = true → α) (f : ¬b = true → α),
          (if h : b = true then t h else f h) = t hb := fun hb _ _ => by subst hb; rfl
      have hlPt : liftE (withAtomicSmp hctx.base.I₀) hctx.base.Emb hctx.base.tbl hctx.base.stbl ptEqE =
          .bind (.ret ptArgE) (.bind (.query (I := J₀) (.inl ⟨oPtEq, hSom⟩) (.var .zero))
            (.ret (((hctx.base.tbl oPtEq).get hSom).postE Γ3))) := by
        change liftE _ _ _ _ (.op oPtEq ptArgE) = _; dsimp only [liftE]; rw [hdite hSom]
        exact congrArg (Comp.bind · _) (liftE_of_qFree_local _ _ _ _ ptArgE rfl)
      have hrePt : hctx.base.liftReE ptEqE =
          .bind (.ret ptArgE) (.bind (.query (I := hctx.base.J_rs) (.inl ⟨oPtEq, hSom⟩) (.var .zero))
            (.ret (((hctx.base.tbl oPtEq).get hSom).postE Γ3))) :=
        liftRe_congr_s1 hctx.base hlPt _ (noSamp_of_eq_s1 hctx.base hlPt
          (noSamp_liftE_local (withAtomicSmp hctx.base.I₀) hctx.base.Emb hctx.base.tbl hctx.base.stbl
            isSamplePt ptEqE))
      rw [hrePt]
      dsimp only [unqueryPtEqC, Hop2LiftCtx.ptEqTag?,
        Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit.ctxPtEqTag?, oPtEq, noQueriesC]
      rw [noQueriesC_mkPtEqRet_s1]; rfl
    let ξ_b : ∀ ⦃u⦄, Var Γ3 u → Var (.bool :: Γ3) u := fun ⦃_⦄ v => .succ v
    obtain ⟨_, hreC0⟩ := liftReE_of_eq hctx.base condE
      (.bind (.ret eqNE) (.bind ((liftE _ _ _ _ ptEqE).renameM ξ_b)
        (.ret (.and (.var (.succ .zero)) (.var .zero))))) (by
      change guardQ hctx.base.tbl condE _ = _; dsimp only [guardQ]; rw [hqCond]; rfl)
    obtain ⟨_, hwkPt⟩ := noSamp_wk_e_s1 hctx.base ptEqE ξ_b
    have hnoCond : noQueriesC (unqueryPtEqC hctx.ptEqTag? (hctx.base.liftReE condE)) = true := by
      rw [hreC0]; dsimp only [dropSamplePtC, reSampC]; rw [hwkPt]
      simp only [unqueryPtEqC, noQueriesC, Bool.true_and, Bool.and_true,
        unqueryPtEqC_renameM_eq, noQueriesC_renameM]; exact hnoPt
    obtain ⟨_, hreB⟩ := liftReE_of_eq hctx.base fBody
      (.bind (liftE _ _ _ _ condE) (.ite (.var .zero) (.ret (.some (.snd (.var (.succ .zero)))))
        (.ret (.var (.succ (.succ .zero)))))) (by
      change guardQ hctx.base.tbl fBody _ = _; dsimp only [guardQ]; rw [hqBody]; rfl)
    have hnoBody : noQueriesC (unqueryPtEqC hctx.ptEqTag? (hctx.base.liftReE fBody)) = true := by
      rw [hreB]; simp only [dropSamplePtC, reSampC, unqueryPtEqC, noQueriesC, Bool.and_true]; exact hnoCond
    let ξ_f : ∀ ⦃u⦄, Var Γ3 u →
        Var (hop2EntryTy ℓ Pt :: .opt BV256 :: .opt BV256 :: .list (hop2EntryTy ℓ Pt) ::
          .list (hop2EntryTy ℓ Pt) :: Γ1) u :=
      liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ (.succ v))))
    obtain ⟨_, hreF0⟩ := liftReE_of_eq hctx.base foldE
      (.bind (.ret (.fst .v0)) (.bind (.foldM L (.var .zero) .nil (.ret (.cons (.var .zero) (.var (.succ .zero)))))
        (.bind (.ret .none) (.foldM L (.var (.succ .zero)) (.var .zero) ((liftE _ _ _ _ fBody).renameM ξ_f))))) (by
      change guardQ hctx.base.tbl foldE _ = _; dsimp only [guardQ]; rw [hqFold]; rfl)
    obtain ⟨_, hwkB⟩ := noSamp_wk_e_s1 hctx.base fBody ξ_f
    rw [hreF0]; dsimp only [dropSamplePtC, reSampC]; rw [hwkB]
    simp only [unqueryPtEqC, noQueriesC, Bool.true_and, unqueryPtEqC_renameM_eq,
      noQueriesC_renameM]; exact hnoBody
  intro ρ hp hρ hf
  have hqAll : qFree hctx.base.tbl (.letE (.pair lE (.pair tE qE)) foldE) = false := by
    change (qFree hctx.base.tbl (.pair lE (.pair tE qE)) && qFree hctx.base.tbl foldE) = false
    rw [hqFold, Bool.and_false]
  obtain ⟨_, hreE⟩ := liftReE_of_eq hctx.base (.letE (.pair lE (.pair tE qE)) foldE)
    (.bind (liftE _ _ _ _ (.pair lE (.pair tE qE))) (liftE _ _ _ _ foldE)) (by
    dsimp only [liftE, guardQ]; simp only [hqAll, Bool.false_eq_true, ↓reduceIte])
  have hnoArg : noPtEqC (Comp.ret (I := withAtomicSmp hctx.base.I₀) (.pair lE (.pair tE qE))) = true := by
    dsimp only [noPtEqC, noPtEqE]; rw [hnoL, hnoT, hnoQ]; rfl
  have huqArg := liftUqC_of_noPtEq hctx _ hnoArg
  have hreBnd : hctx.base.liftReE (.letE (.pair lE (.pair tE qE)) foldE) =
      .bind (hctx.base.liftReE (.pair lE (.pair tE qE))) (hctx.base.liftReE foldE) := by
    rw [hreE]; rfl
  rw [SpkLiftCtx.liftReC_ret, hreBnd] at hf ⊢
  dsimp only [unqueryPtEqC] at hf ⊢
  rw [SpkLiftCtx.liftReC_ret] at huqArg; rw [huqArg] at hf ⊢
  rw [dynX_bind_noQ_wtSite hctx.base.A wt _ _ hnoQ_fold]
  refine (dynX_liftReE_pair_of_qFree_left hctx.base wt lE (.pair tE qE) hql ρ).trans
    ((dynX_liftReE_pair_of_qFree_left hctx.base wt tE qE hqt ρ).trans ?_)
  have hfq := compFitsW_pair_qFree_left hctx.base tE qE hqt ρ (compFitsW_pair_qFree_left hctx.base lE (.pair tE qE) hql ρ hf.1)
  have h1 := hq ρ hp hρ (by rw [unqueryPtEqC_none, SpkLiftCtx.liftReC_ret]; exact hfq)
  rwa [unqueryPtEqC_none, SpkLiftCtx.liftReC_ret] at h1

private theorem dynF_hop2LazyC (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hfin : GsuppFiniteAll hctx.base.J_rs hctx.base.A)
    {M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (withAtomicSmp hctx.base.I₀)}
    (hM : Hop2ModeCerts hctx M) (wt : (wireSpec hctx.base.J_rs).Domain → ℕ)
    (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ hctx.base.W.q g x) (q : ℕ) {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt)) (tE : Expr AOps Γ .nat) (qE : Expr AOps Γ PtT)
    (hqa : qFree hctx.base.tbl auxE = true) (hqt : qFree hctx.base.tbl tE = true)
    (hnoA : noPtEqE auxE = true) (hnoT : noPtEqE tE = true) (hnoQ : noPtEqE qE = true) {Bq' : ℕ}
    (hq : DynF hctx.base (fun _ => none) wt P (.ret qE) Bq') :
    DynF hctx.base hctx.ptEqTag? wt P (hop2LazyC M q auxE tE qE) Bq' := by
  unfold hop2LazyC
  have houter : DynF hctx.base hctx.ptEqTag? wt P (.ret (.pair auxE (.pair tE qE))) Bq' :=
    dynF_of_noPtEq (by dsimp only [noPtEqC, noPtEqE]; rw [hnoA, hnoT, hnoQ]; rfl) fun ρ hp hρ hf => by
      rw [unqueryPtEqC_none, SpkLiftCtx.liftReC_ret] at hf ⊢
      refine (dynX_liftReE_pair_of_qFree_left hctx.base wt auxE (.pair tE qE) hqa ρ).trans
        ((dynX_liftReE_pair_of_qFree_left hctx.base wt tE qE hqt ρ).trans ?_)
      have hfq := compFitsW_pair_qFree_left hctx.base tE qE hqt ρ (compFitsW_pair_qFree_left hctx.base auxE (.pair tE qE) hqa ρ hf)
      have h1 := hq ρ hp hρ (by rw [unqueryPtEqC_none, SpkLiftCtx.liftReC_ret]; exact hfq)
      rwa [unqueryPtEqC_none, SpkLiftCtx.liftReC_ret] at h1
  refine dynF_mono (dynF_bind_triv (Bk := 0) houter ?_) (fun _ h => h) (by omega)
  rw [hM.embedCoin_eq]
  refine dynF_mono (dynF_caseOpt_any (Qe := fun _ _ => True) _ _ _
    (dynF_hop2LookupE hctx wt q _ _ _ rfl rfl rfl rfl rfl (dynF_of_qFree _ rfl))
    (fun _ _ _ _ _ => trivial)
    (dynF_mono (dynF_bind_triv
      (dynF_of_ok_div hfin (by decide) hwt (ok_draw256_embed hctx) (by decide : 16 / 1024 ≤ 0))
      (dynF_of_qFree _ rfl)) (fun _ h => h) (by omega))
    (dynF_of_qFree _ rfl)) (fun _ h => h) (by omega)

private abbrev Hop2DHCOutTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (.opt PtT) (.prod .bool (.prod (hop2ChallTy ℓ Pt)
    (.prod (hop2AuxTy ℓ Pt) (.prod .nat (.prod BV256 (.prod GhostStT (.prod PK (.prod (B 32) BV256))))))))

section Hop2StepEnv

variable (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
  (hfin : GsuppFiniteAll hctx.base.J_rs hctx.base.A)
  {M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (withAtomicSmp hctx.base.I₀)}
  (hM : Hop2ModeCerts hctx M) (hdr : DrSimFullCerts hctx.base) (hrecv : Hop2RecvExprCerts hctx)
  (wt : (wireSpec hctx.base.J_rs).Domain → ℕ)
  (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ hctx.base.W.q g x)

section Hop2RecvEnv

variable (B_wire : ℕ) {q done : ℕ} (hd : done < q)
  (h2qFit : Fits w (2 * q + 32)) (h2q144 : 2 * q + 32 ≤ 2 ^ 144)
  (hWireFit : Fits w (4096 * B_wire + 512 * ℓ + 2 ^ 24))

private def Hop2DHCInv (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (done B_wire : ℕ)
    (v : (Hop2DHCOutTy ℓ Pt).denote) : Prop :=
  Hop2AuxCoreInv done v.2.2.2.1 ∧ v.2.2.2.2.1 ≤ 2 * done + 1 ∧
  GhostSnapTightW ℓ Pt (2 * done + 2) v.2.2.2.2.2.2.1 ∧
  (aEnc ℓ Pt (.bytes 32) v.2.2.2.2.2.2.2.2.1).length ≤ B_wire

private theorem ok_hop2PtDh_s1 {Γ : List (Ty ASig)} {P' : Env Γ → Prop}
    (e : Expr AOps Γ (.prod BV256 PtT))
    (h1 : Computational.Proofs.WordRAM.Session.SpkHop2PureKit.isNoGrowFixedPureE e = true)
    (h2 : Computational.Proofs.WordRAM.Session.SpkHop2PureKit.fpcPowLe 20 e = true) :
    hctx.base.OK P' (.ret (sGroupOp .ptDh e)) (fun _ _ => True) (2 ^ 22) :=
  (ok_ptDh hctx.base e (ok_trivial20 hctx.base e h1 h2)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by decide)

include hfin hwt in
private theorem dynF_hop2RootExpand_s1 {Γ : List (Ty ASig)} {P' : Env Γ → Prop}
    (e : Expr AOps Γ BV256)
    (h1 : Computational.Proofs.WordRAM.Session.SpkHop2PureKit.isNoGrowFixedPureE e = true)
    (h2 : Computational.Proofs.WordRAM.Session.SpkHop2PureKit.fpcPowLe 20 e = true)
    (hno : noPtEqC (Comp.ret (I := withAtomicSmp hctx.base.I₀) (sGroupOp .rootExpandPrg e)) = true) :
    DynF hctx.base hctx.ptEqTag? wt P' (.ret (sGroupOp .rootExpandPrg e)) (2 ^ 12) :=
  dynF_of_ok_div hfin (by decide) hwt
    (hctx.of_noPtEqC hno ((ok_rootExpandPrg hctx.base e (ok_trivial20 hctx.base e h1 h2)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by decide : _ ≤ 2 ^ 22)))
    (by decide : 2 ^ 22 / 1024 ≤ 2 ^ 12)

include hfin hM hdr hrecv hwt hd h2qFit h2q144 hWireFit in
private theorem dynF_hop2DHC_elseKp1 {Γ : List (Ty ASig)} :
    DynF hctx.base hctx.ptEqTag? wt
      (fun ρ2 : Env (PtT :: Hop2DHCOutTy ℓ Pt :: Γ) => Hop2DHCInv ℓ Pt done B_wire (envHd (envTl ρ2)))
      (.bind (M.stepC (.fst (.fst (.snd (.snd .v1))))
          (sGroupOp .ptDh (.pair (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))) .v0)))
        (.bind (.ret (sGroupOp .rootExpandPrg .v0))
          (Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs.hop2FinishNoneC M
            (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v3)))))))
            (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v3))))))))
            (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v3)))))))))
            (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v3)))))))))
            (.fst .v0) (.snd .v0) (.fst (.snd (.snd (.snd .v3)))))))
      (B_wire + 8 * ℓ + 690800000) := by
  let t0 := Hop2DHCOutTy ℓ Pt
  let qPtE : Expr AOps (PtT :: t0 :: Γ) PtT :=
    sGroupOp .ptDh (.pair (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))) .v0)
  have hStep : DynF hctx.base hctx.ptEqTag? wt (fun _ : Env (PtT :: t0 :: Γ) => True)
      (M.stepC (.fst (.fst (.snd (.snd .v1)))) qPtE) (2 ^ 18) :=
    dynF_of_ok_div hfin (by decide) hwt
      (hM.ok_stepC (P := fun _ : Env (PtT :: t0 :: Γ) => True) (.fst (.fst (.snd (.snd .v1)))) qPtE
        rfl rfl (ok_trivial20 (P := fun _ : Env (PtT :: t0 :: Γ) => True) hctx.base _ rfl rfl)
        (ok_hop2PtDh_s1 hctx _ rfl rfl)) (B' := 2 ^ 18) (by decide)
  refine dynF_mono (dynF_bind_triv (Bk := 2 ^ 12 + (B_wire + 8 * ℓ + 689500000))
    (dynF_mono hStep (fun _ _ => trivial) le_rfl)
    (dynF_bind_triv (Bk := B_wire + 8 * ℓ + 689500000)
      (dynF_hop2RootExpand_s1 hctx hfin wt hwt .v0 rfl rfl rfl) ?finElse)) (fun _ h => h) (by omega)
  case finElse =>
    let Γ4 : List (Ty ASig) := .prod BV256 BV256 :: BV256 :: PtT :: t0 :: Γ
    let p3 : Expr AOps Γ4 _ := .snd (.snd .v3)
    let g3 : Expr AOps Γ4 GhostStT := .fst (.snd (.snd (.snd (.snd p3))))
    let srk3 : Expr AOps Γ4 PK := .fst (.snd (.snd (.snd (.snd (.snd p3)))))
    let c3 : Expr AOps Γ4 (B 32) := .fst (.snd (.snd (.snd (.snd (.snd (.snd p3))))))
    let rc3 : Expr AOps Γ4 BV256 := .snd (.snd (.snd (.snd (.snd (.snd (.snd p3))))))
    let aux3 : Expr AOps Γ4 (hop2AuxTy ℓ Pt) := .fst (.snd p3)
    exact dynF_of_ok_div hfin (by decide) hwt
      (ok_hop2FinishNoneC hctx hM hdr hrecv B_wire hd h2qFit h2q144 hWireFit
        g3 srk3 c3 rc3 (.fst .v0) (.snd .v0) aux3 rfl rfl rfl rfl rfl rfl rfl
        (ok_trivE hctx.base (B := 0) g3 rfl fun ρ4 ⟨_, _, hg0, _⟩ _ => by
          dsimp only [g3, p3, Expr.eval]; rw [env_v3_eq]; exact hg0)
        (ok_triv0_s1 hctx.base srk3)
        (ok_trivE hctx.base (B := 0) c3 rfl fun ρ4 ⟨_, _, _, hc0⟩ _ => by
          dsimp only [c3, p3, Expr.eval]; rw [env_v3_eq]; exact hc0)
        (ok_triv0_s1 hctx.base rc3) (ok_triv0_s1 hctx.base (.fst .v0)) (ok_triv0_s1 hctx.base (.snd .v0))
        (ok_trivE hctx.base (B := 0) aux3 rfl fun ρ4 ⟨ha0, _⟩ _ => by
          dsimp only [aux3, p3, Expr.eval]; rw [env_v3_eq]; exact hop2AuxMidInv_of_core ha0))
      (B' := B_wire + 8 * ℓ + 689500000) (by omega)

section Hop2DHCWireIrred
attribute [local irreducible] wireEval

include hfin hM hdr hrecv hwt hd h2qFit h2q144 hWireFit in
private theorem dynF_hop2DHC {k : ℕ} (hk : k < 16)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (challE : Expr AOps Γ (hop2ChallTy ℓ Pt)) (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt))
    (tE : Expr AOps Γ .nat) (coinsE : Expr AOps Γ BV256) (gE : Expr AOps Γ GhostStT)
    (srkE : Expr AOps Γ PK) (cE : Expr AOps Γ (B 32)) (rcE : Expr AOps Γ BV256)
    (hqTail : qFree hctx.base.tbl (.pair challE (.pair auxE (.pair tE (.pair coinsE (.pair gE (.pair srkE (.pair cE rcE))))))) = true)
    (hnoTail : noPtEqE (.pair challE (.pair auxE (.pair tE (.pair coinsE (.pair gE (.pair srkE (.pair cE rcE))))))) = true)
    (hnoG : noPtEqE gE = true) (hnoSrk : noPtEqE srkE = true)
    (hg : hctx.base.OK P (.ret gE) (fun _ g => GhostSnapTightW ℓ Pt (2 * done + 2) g) (2 ^ 20))
    (hsrk : hctx.base.OK P (.ret srkE) (fun _ _ => True) (2 ^ 20))
    (hP : ∀ ρ, P ρ → Hop2AuxCoreInv done (auxE.eval ρ) ∧ tE.eval ρ ≤ 2 * done + 1 ∧
      GhostSnapTightW ℓ Pt (2 * done + 2) (gE.eval ρ) ∧
      (aEnc ℓ Pt (.bytes 32) (cE.eval ρ)).length ≤ B_wire) :
    DynF hctx.base hctx.ptEqTag? wt P
      (hop2DHC M q k challE auxE tE coinsE gE srkE cE rcE)
      (B_wire + 8 * ℓ + 692000000) := by
  have hepFit0 : Fits w (2 * done + 2) := lt_of_le_of_lt (by omega) h2qFit
  have hf1 : Fits w 1 := fits_of_lt64 hctx.base.hw64 1 (by decide)
  let tailE := Expr.pair challE (.pair auxE (.pair tE (.pair coinsE (.pair gE (.pair srkE (.pair cE rcE))))))
  let hasScE : Expr AOps Γ .bool :=
    .letE gE (wk1Expr (LE (hasSenderChainE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))
  have hnoDhT : noPtEqE (dhTargetPtAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) srkE) = true := by
    dsimp only [dhTargetPtAtomicE, orE, sPtDecOp, sGroupOp, sCurveOp, sessPtDecOp, sessGroupOp,
      sessCurveOp, noPtEqE]; rw [hnoSrk]; rfl
  have hnoHasSc : noPtEqE hasScE = true := by dsimp only [hasScE, noPtEqE]; rw [hnoG, noPtEqE_wk1_liftExpr]; rfl
  have hnoOuter : noPtEqC (Comp.ret (I := withAtomicSmp hctx.base.I₀)
      (.pair (dhTargetPtAtomicE srkE) (.pair hasScE tailE))) = true := by
    dsimp only [noPtEqC, noPtEqE]; rw [hnoDhT, hnoHasSc, hnoTail]; rfl
  have hdhT_ok := hrecv.ok_dhTargetPtAtomicE srkE hnoSrk hsrk
  have hhasSc_ok : hctx.base.OK P (.ret hasScE) (fun _ _ => True) (2 ^ 20 + 2 ^ 29) :=
    hctx.base.ok_letE gE _ hg (ok_wk1Expr hctx.base
      (P := fun g => GhostSnapTightW ℓ Pt (2 * done + 2) g) (Q := fun _ _ => True) _
      (hrecv.ok_hasSenderChainE2EE hepFit0 (by omega) fun ρ0 h0 => by cases ρ0 with | cons _ _ => exact h0.1)
      (fun _ h => h.2) (fun _ _ _ _ => trivial))
  let t0 := Hop2DHCOutTy ℓ Pt
  unfold hop2DHC
  refine dynF_mono (dynF_bind (Bc := 2 ^ 20) (Bk := B_wire + 8 * ℓ + 690900000)
    (Q := fun _ (v : t0.denote) => Hop2DHCInv ℓ Pt done B_wire v)
    (dynF_of_noPtEq hnoOuter fun ρ hp hρ _ => by
      rw [unqueryPtEqC_none, SpkLiftCtx.liftReC_ret]
      refine (dynX_liftReE_pair_le hctx.base wt _ _ ρ).trans
        ((Nat.add_le_add_left (dynX_liftReE_pair_of_qFree_right hctx.base wt _ _ hqTail ρ) _).trans ?_)
      have h1 := (dynX_wt_le_div hfin (by decide) hwt _ ρ).trans (Nat.div_le_div_right (hdhT_ok.dyn ρ hp hρ))
      have h2 := (dynX_wt_le_div hfin (by decide) hwt _ ρ).trans (Nat.div_le_div_right (hhasSc_ok.dyn ρ hp hρ))
      rw [SpkLiftCtx.liftReC_ret] at h1 h2; dsimp only [hasScE] at h2; omega)
    (fun ρ hp _ v hv => by
      rw [liftUqC_of_noPtEq hctx _ hnoOuter, SpkLiftCtx.liftReC_ret] at hv
      have h1 := mem_gsupp_liftReE_pair_snd hctx.base _ _ ρ hv
      have h2 := mem_gsupp_liftReE_pair_of_qFree_right hctx.base hasScE tailE hqTail ρ h1
      obtain ⟨ha0, ht0, hg0, hc0⟩ := hP ρ hp; dsimp only [tailE, Expr.eval] at h2
      have h21 : v.2.2.2.1 = auxE.eval ρ := congrArg (fun z => z.2.1) h2
      have h22 : v.2.2.2.2.1 = tE.eval ρ := congrArg (fun z => z.2.2.1) h2
      have h23 : v.2.2.2.2.2.2.1 = gE.eval ρ := congrArg (fun z => z.2.2.2.2.1) h2
      have h24 : v.2.2.2.2.2.2.2.2.1 = cE.eval ρ := congrArg (fun z => z.2.2.2.2.2.2.1) h2
      exact ⟨h21 ▸ ha0, h22 ▸ ht0, h23 ▸ hg0, h24 ▸ hc0⟩) ?_) (fun _ h => h) (by omega)
  refine dynF_caseOpt_qFree (.fst .v0) _ _ rfl
    (dynF_mono (dynF_of_qFree _ rfl) (fun _ h => h) (Nat.zero_le _)) ?_
  let P2 : Env (PtT :: t0 :: Γ) → Prop := fun ρ2 => Hop2DHCInv ℓ Pt done B_wire (envHd (envTl ρ2))
  refine dynF_mono (P := P2) (B := B_wire + 8 * ℓ + 690900000) ?_ (fun _ h => h.1.2) le_rfl
  refine dynF_mono (dynF_ite_any (Bbody := B_wire + 8 * ℓ + 690900000) (.fst (.snd .v1)) _ _
    (dynF_of_qFree _ rfl) ?_
    (dynF_mono (dynF_of_qFree _ rfl) (fun _ h => h) (Nat.zero_le _))) (fun _ h => h) (by omega)
  let qPtE : Expr AOps (PtT :: t0 :: Γ) PtT := sGroupOp .ptDh (.pair (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))) .v0)
  have hqPtZ : ∀ {P' : Env (PtT :: t0 :: Γ) → Prop},
      DynF hctx.base hctx.ptEqTag? wt P' (.ret (sGroupOp .ptIsZero qPtE)) (2 ^ 14) := fun {_} =>
    dynF_of_ok_div hfin (by decide) hwt (hctx.of_noPtEqC rfl
      ((ok_ptIsZero hctx.base qPtE (ok_hop2PtDh_s1 hctx _ rfl rfl)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by decide : _ ≤ 2 ^ 24))) (by decide)
  refine dynF_mono (dynF_ite_any (Bbody := B_wire + 8 * ℓ + 690800000) _ _ _ hqPtZ
    (dynF_mono (dynF_of_qFree _ rfl) (fun _ h => h) (Nat.zero_le _)) ?_) (fun _ h => h) (by omega)
  refine dynF_mono (dynF_ite_any (Bbody := B_wire + 8 * ℓ + 690800000)
    (.lt (.fst (.snd (.snd (.snd (.snd .v1))))) (.nat (k + 1))) _ _
    (dynF_of_qFree _ rfl) ?thenKp1 ?elseKp1) (fun _ h => h) (by omega)
  case thenKp1 =>
    refine dynF_mono (dynF_caseOpt_any (Qe := fun _ _ => True) (Bbody := B_wire + 8 * ℓ + 690700000) _ _ _
      (dynF_hop2LookupE hctx wt (q + 1) _ _ qPtE rfl rfl rfl rfl rfl
        (dynF_of_ctx_ok_div hfin (by decide) hwt (ok_hop2PtDh_s1 hctx _ rfl rfl) (by decide : 2 ^ 22 / 1024 ≤ 2 ^ 12)))
      (fun _ _ _ _ _ => trivial) ?lkNone ?lkSome) (fun _ h => h) (by omega)
    case lkNone =>
      refine dynF_mono (P := P2) ?_ (fun _ h => h.1) le_rfl
      have hlzOK := ok_hop2LazyC hctx hM hrecv hd h2qFit (P := P2)
        (.fst (.snd (.snd (.snd .v1)))) (.fst (.snd (.snd (.snd (.snd .v1))))) qPtE rfl rfl rfl
        (ok_ev20_s1 hctx.base _ rfl rfl fun ρ2 a ⟨ha0, _⟩ ha => by
          rcases ρ2 with _ | ⟨_, _ | ⟨v0, _⟩⟩; rw [ha]; exact ha0)
        (ok_trivial20 hctx.base _ rfl rfl) (ok_hop2PtDh_s1 hctx _ rfl rfl)
      refine dynF_mono (dynF_bind_of_ok
        (dynF_hop2LazyC hctx hfin hM wt hwt q _ _ qPtE rfl rfl rfl rfl rfl
          (dynF_of_ctx_ok_div hfin (by decide) hwt (ok_hop2PtDh_s1 hctx _ rfl rfl) (by decide : 2 ^ 22 / 1024 ≤ 2 ^ 12)))
        hlzOK
        (dynF_bind_triv
          (dynF_hop2RootExpand_s1 hctx hfin wt hwt (.fst .v0) rfl rfl rfl)
          (dynF_of_ok_div hfin (by decide) hwt
            (ok_hop2FinishNoneC hctx hM hdr hrecv B_wire hd h2qFit h2q144 hWireFit
              _ _ _ _ (.fst .v0) (.snd .v0) (.snd .v1) rfl rfl rfl rfl rfl rfl rfl
              (ok_trivE hctx.base (B := 0) _ rfl fun ρ4 ⟨⟨_, _, hg0, _⟩, _⟩ _ => by
                rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩⟩; exact hg0)
              (ok_triv0_s1 hctx.base _)
              (ok_trivE hctx.base (B := 0) _ rfl fun ρ4 ⟨⟨_, _, _, hc0⟩, _⟩ _ => by
                rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩⟩; exact hc0)
              (ok_triv0_s1 hctx.base _) (ok_triv0_s1 hctx.base _) (ok_triv0_s1 hctx.base _)
              (ok_trivE hctx.base (B := 0) _ rfl fun ρ4 ⟨_, hmid⟩ _ => by
                rcases ρ4 with _ | ⟨_, _ | ⟨lz0, _⟩⟩; exact hmid))
            (by omega : _ ≤ B_wire + 8 * ℓ + 689500000)))) (fun _ h => h) (by omega)
    case lkSome =>
      let P3 : Env (BV256 :: PtT :: t0 :: Γ) → Prop := fun ρ3 => P2 (envTl ρ3)
      refine dynF_mono (P := P3) ?_ (fun _ h => h.1) le_rfl
      have hjAdd : hctx.base.OK P3 (.ret (.add (.fst (.snd (.snd (.snd (.snd .v2))))) (.nat 1)))
          (fun _ j => j ≤ 2 * done + 2) 0 :=
        ok_pureE hctx.base _ rfl rfl fun ρ3 ⟨_, ht0, _⟩ _ => by
          rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩
          have hle1 : v0.2.2.2.2.1 + 1 ≤ 2 * done + 2 := Nat.add_le_add_right ht0 1
          exact ⟨⟨trivial, hf1, lt_of_le_of_lt hle1 (lt_of_le_of_lt (by omega) h2qFit)⟩, le_rfl, hle1⟩
      have hshOK := ok_hop2SendHalfSomeC (P := P3) hctx hM hd hk h2qFit
        (.fst (.snd (.snd .v2))) (.add (.fst (.snd (.snd (.snd (.snd .v2))))) (.nat 1))
        (sGroupOp .ptDh (.pair (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v2))))))))) .v1))
        rfl rfl rfl (ok_trivial20 hctx.base _ rfl rfl) hjAdd
        ((ok_ptDh hctx.base _ (ok_trivial20 hctx.base _ rfl rfl)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      refine dynF_mono (dynF_bind_of_ok
        (Q := fun _ opt => ∀ sh, opt = some sh → ∀ j, sh.1 = some j → j ≤ 2 * (done + 1) + 1)
        (Bk := B_wire + 8 * ℓ + 689500000)
        (dynF_of_ok_div hfin (by decide) hwt hshOK (B' := 2 ^ 19) (by decide))
        hshOK
        (dynF_caseOpt_qFree (Bbody := B_wire + 8 * ℓ + 689500000) .v0 _ _ rfl
          (dynF_mono (dynF_of_qFree _ rfl) (fun _ h => h) (Nat.zero_le _)) ?_)) (fun _ h => h) (by omega)
      refine dynF_mono (dynF_bind_triv (Bc := B_wire + 8 * ℓ + 689500000) (Bk := 0) ?finDH (dynF_of_qFree _ rfl)) (fun _ h => h) (by omega)
      case finDH =>
        let tSh : Ty ASig := .prod (.opt .nat) (.prod BV256 (.prod BV256
          (.opt (Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs.hop2EntryTy ℓ Pt))))
        let Γ5 : List (Ty ASig) := tSh :: .opt tSh :: BV256 :: PtT :: t0 :: Γ
        let p4 : Expr AOps Γ5 _ := .snd (.snd .v4)
        let g4 : Expr AOps Γ5 GhostStT := .fst (.snd (.snd (.snd (.snd p4))))
        let srk4 : Expr AOps Γ5 PK := .fst (.snd (.snd (.snd (.snd (.snd p4)))))
        let c4 : Expr AOps Γ5 (B 32) := .fst (.snd (.snd (.snd (.snd (.snd (.snd p4))))))
        let rc4 : Expr AOps Γ5 BV256 := .snd (.snd (.snd (.snd (.snd (.snd (.snd p4))))))
        exact dynF_of_ok_div hfin (by decide) hwt
          (ok_finishHop2DHAtomicC hctx hM hdr hrecv B_wire hd h2qFit h2q144 hWireFit
            g4 srk4 c4 rc4 (.fst (.snd .v0)) .v2 (.fst (.snd (.snd .v0)))
            (.pair (.fst .v0) (.pair rc4 (.snd (.snd (.snd .v0)))))
            rfl rfl rfl rfl rfl rfl rfl rfl
            (ok_trivE hctx.base (B := 0) g4 rfl fun ρ5 ⟨⟨⟨_, _, hg0, _⟩, _⟩, _⟩ _ => by
              dsimp only [g4, p4, Expr.eval]; rw [env_v4_eq]; exact hg0)
            (ok_triv0_s1 hctx.base srk4)
            (ok_trivE hctx.base (B := 0) c4 rfl fun ρ5 ⟨⟨⟨_, _, _, hc0⟩, _⟩, _⟩ _ => by
              dsimp only [c4, p4, Expr.eval]; rw [env_v4_eq]; exact hc0)
            (ok_triv0_s1 hctx.base rc4) (ok_triv0_s1 hctx.base (.fst (.snd .v0)))
            (ok_triv0_s1 hctx.base .v2) (ok_triv0_s1 hctx.base (.fst (.snd (.snd .v0))))
            (ok_trivE hctx.base (B := 0) (.pair (.fst .v0) (.pair rc4 (.snd (.snd (.snd .v0))))) rfl
              fun ρ5 ⟨⟨_, hsh0'⟩, heq⟩ _ j hj => by
                rcases ρ5 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hsh0' _ heq j hj))
          (B' := B_wire + 8 * ℓ + 689500000) (by omega)
  case elseKp1 =>
    exact dynF_hop2DHC_elseKp1 hctx hfin hM hdr hrecv wt hwt B_wire hd h2qFit h2q144 hWireFit

end Hop2DHCWireIrred

include hfin hM hdr hrecv hwt hd h2qFit h2q144 hWireFit in
private theorem dynF_hop2RecvC {k : ℕ} (hk : k < 16)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (challE : Expr AOps Γ (hop2ChallTy ℓ Pt)) (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt))
    (gE : Expr AOps Γ GhostStT) (cE : Expr AOps Γ (B 32)) (rcE : Expr AOps Γ BV256)
    (hqOuter : qFree hctx.base.tbl (.pair challE (.pair auxE (.pair gE (.pair cE rcE)))) = true)
    (hP : ∀ ρ, P ρ → Hop2AuxCoreInv done (auxE.eval ρ) ∧
      GhostSnapTightW ℓ Pt (2 * done + 2) (gE.eval ρ) ∧
      (aEnc ℓ Pt (.bytes 32) (cE.eval ρ)).length ≤ B_wire) :
    DynF hctx.base hctx.ptEqTag? wt P
      (hop2RecvC M q k challE auxE gE cE rcE) (2 * B_wire + 9 * ℓ + 720000000) := by
  have hepFit0 : Fits w (2 * done + 2) := lt_of_le_of_lt (by omega) h2qFit
  have hepFit1 : Fits w ((2 * done + 2) + 1) := lt_of_le_of_lt (by omega) h2qFit
  have hrealRecv : ∀ {Δ : List (Ty ASig)} {P0 : Env Δ → Prop}
      (g1 : Expr AOps Δ GhostStT) (c1 : Expr AOps Δ (B 32)) (rc1 : Expr AOps Δ BV256)
      (aux1 : Expr AOps Δ (hop2AuxTy ℓ Pt)),
      qFree hctx.base.tbl aux1 = true → noPtEqE g1 = true → noPtEqE c1 = true → noPtEqE rc1 = true →
      hctx.base.OK P0 (.ret g1) (fun _ g => GhostSnapTightW ℓ Pt (2 * done + 2) g) (2 ^ 20) →
      hctx.base.OK P0 (.ret c1) (fun _ c => (aEnc ℓ Pt (.bytes 32) c).length ≤ B_wire) (2 ^ 20) →
      hctx.base.OK P0 (.ret rc1) (fun _ _ => True) (2 ^ 20) →
      DynF hctx.base hctx.ptEqTag? wt (t := hop2RecvResTy ℓ Pt) P0
        (.bind (.ret (.pair aux1 .unit))
          (.bind (M.embedCoin (drReceiveAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
              (encT := encT) (decT := decT) (lam := lam) (coinOnlyIface ℓ Pt)
              (.pair (renExpr Var.succ g1) (.pair (renExpr Var.succ c1) (renExpr Var.succ rc1)))))
            (.caseOpt .v0 (.ret (.pair .none (.fst .v1))) (.ret (.pair (.some (.pair .v0 .none)) (.fst .v2))))))
        (B_wire + 8 * ℓ + 690000000) := by
    intro Δ P0 g1 c1 rc1 aux1 hqa hng hnc hnrc hg1 hc1 hrc1
    rw [hM.embedCoin_drReceiveAtomicC]
    refine dynF_bind_qFree _ _ (by dsimp only [qFree]; rw [hqa]; rfl) ?_
    let drInp : Expr AOps (.prod (hop2AuxTy ℓ Pt) .unit :: Δ) _ :=
      .pair (renExpr Var.succ g1) (.pair (renExpr Var.succ c1) (renExpr Var.succ rc1))
    have hnoInp : noPtEqC (drReceiveAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (withAtomicSmp hctx.base.I₀) drInp) = true := by
      dsimp only [drReceiveAtomicC, wk1Comp, noPtEqC, drInp, noPtEqE]
      rw [renExpr_eq_renameM, noPtEqE_renameM, hng, renExpr_eq_renameM, noPtEqE_renameM, hnc,
        renExpr_eq_renameM, noPtEqE_renameM, hnrc, renComp_eq_renameM, noPtEqC_renameM,
        noPtEqC_liftCompEmpty]; rfl
    have hren : ∀ {u Qu B0} {e0 : Expr AOps Δ u}, hctx.base.OK P0 (.ret e0) (fun _ => Qu) B0 →
        hctx.base.OK (fun ρ' : Env (.prod (hop2AuxTy ℓ Pt) .unit :: Δ) => P0 (envTl ρ') ∧ envHd ρ' = (aux1.eval (envTl ρ'), ()))
          (.ret (renExpr Var.succ e0)) (fun _ => Qu) B0 := fun h0 =>
      ok_renExpr hctx.base Var.succ h0 fun ρ' ⟨hp0, _⟩ hρ' => by
        rcases ρ' with _ | ⟨_, ρ0⟩; exact ⟨ρ0, hp0, hρ'.2, (fun _ _ => rfl), fun _ h => h⟩
    have hdrInp := (hctx.base.ok_pairE _ _ (hren hg1) (hctx.base.ok_pairE _ _ (hren hc1) (hren hrc1))).conseq
      (Q' := fun _ (v : GhostStT.denote × (Bytes × BitVec 256)) =>
        GhostSnapTightW ℓ Pt (2 * done + 2) v.1 ∧ (aEnc ℓ Pt (.bytes 32) v.2.1).length ≤ B_wire)
      (fun _ h => h) (fun _ _ _ ⟨h1, h2, _⟩ => ⟨h1, h2⟩) (by omega : _ ≤ 3 * 2 ^ 20)
    refine dynF_mono (dynF_bind_triv (Bk := 0)
      (dynF_of_ok_div hfin (by decide) hwt (hctx.of_noPtEqC hnoInp
        (hdr.ok_drReceive B_wire hepFit1 (by omega) hWireFit drInp hdrInp))
        (by omega : _ ≤ B_wire + 8 * ℓ + 690000000))
      (dynF_caseOpt_qFree .v0 _ _ rfl (dynF_of_qFree _ rfl) (dynF_of_qFree _ rfl)))
      (fun _ h => h) (by omega)
  unfold hop2RecvC
  refine dynF_bind_qFree _ _ hqOuter ?_
  let tOut : Ty ASig := .prod (hop2ChallTy ℓ Pt) (.prod (hop2AuxTy ℓ Pt) (.prod GhostStT (.prod (B 32) BV256)))
  have hparse : DynF hctx.base hctx.ptEqTag? wt
      (fun ρ1 : Env (tOut :: Γ) => P (envTl ρ1) ∧ envHd ρ1 = (Expr.pair (O := AOps) challE (.pair auxE (.pair gE (.pair cE rcE)))).eval (envTl ρ1))
      (.ret (sessPureOp .signalMsgParse (.fst (.snd (.snd (.snd .v0)))))) (B_wire + ℓ + 8192) :=
    dynF_of_ok_div hfin (by decide) hwt (hctx.of_noPtEqC rfl
      ((ok_signalMsgParse (Qc := fun _ _ => True) hctx.base B_wire (lt_of_le_of_lt (by omega) hWireFit)
        (.fst (.snd (.snd (.snd .v0))))
        (ok_trivE hctx.base (B := 0) (.fst (.snd (.snd (.snd .v0)))) rfl fun ρ1 ⟨hp, hv⟩ _ => by
          rcases ρ1 with _ | ⟨v0, ρ0⟩; simp only [Expr.eval, Expr.v0, env_get_zero, envHd, envTl] at hp hv ⊢
          rw [hv]; exact ⟨(hP ρ0 hp).2.2, trivial⟩)).conseq (fun _ h => h) (fun _ _ _ _ => trivial)
        (by omega : _ ≤ 24 * B_wire + 256 * ℓ + 2 ^ 22))) (B' := B_wire + ℓ + 8192) (by omega)
  refine dynF_mono (dynF_caseOpt_any (Qe := fun _ _ => True) (Bbody := B_wire + 8 * ℓ + 694000000) _ _ _ hparse (fun _ _ _ _ _ => trivial)
    (dynF_mono (dynF_of_qFree _ rfl) (fun _ h => h) (Nat.zero_le _)) ?_) (fun _ h => h) (by omega)
  refine dynF_caseOpt_qFree _ _ _
    (hctx.base.qFree_of_pure _ rfl (by simp only [pGet, auxIdx, sPureOp, sessPureOp, spkPureOnlyE,
      Computational.Proofs.WordRAM.Session.SpkSessOKLib.spkSessOpOf]; rfl)) ?idxNone ?idxSome
  case idxNone =>
    exact dynF_mono (hrealRecv _ _ _ _ rfl rfl rfl rfl
      (ok_ev20_s1 hctx.base _ rfl rfl fun ρ2 g ⟨⟨⟨hp, hv⟩, _⟩, _⟩ hg' => by
        rcases ρ2 with _ | ⟨_, _ | ⟨v0, ρ0⟩⟩; rw [hg']; simp only [Expr.eval, Expr.v1, Env.get, envHd, envTl] at hp hv ⊢
        rw [hv]; exact (hP ρ0 hp).2.1)
      (ok_ev20_s1 hctx.base _ rfl rfl fun ρ2 c ⟨⟨⟨hp, hv⟩, _⟩, _⟩ hc' => by
        rcases ρ2 with _ | ⟨_, _ | ⟨v0, ρ0⟩⟩; rw [hc']; simp only [Expr.eval, Expr.v1, Env.get, envHd, envTl] at hp hv ⊢
        rw [hv]; exact (hP ρ0 hp).2.2)
      (ok_trivial20 hctx.base _ rfl rfl)) (fun _ h => h) (by omega)
  case idxSome =>
    have hEv3G : ∀ {tH : Ty ASig} {P3 : Env (.nat :: tH :: tOut :: Γ) → Prop},
        (∀ ρ3, P3 ρ3 → P (envTl (envTl (envTl ρ3))) ∧
          envHd (envTl (envTl ρ3)) = (Expr.pair (O := AOps) challE (.pair auxE (.pair gE (.pair cE rcE)))).eval (envTl (envTl (envTl ρ3)))) →
        hctx.base.OK P3 (.ret (.fst (.snd (.snd .v2)))) (fun _ g => GhostSnapTightW ℓ Pt (2 * done + 2) g) (2 ^ 20) :=
      fun hP3 => ok_ev20_s1 hctx.base _ rfl rfl fun ρ3 g hp3 hg' => by
        obtain ⟨hp, hv⟩ := hP3 ρ3 hp3; rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨v0, ρ0⟩⟩⟩
        rw [hg']; simp only [Expr.eval, Expr.v2, Env.get, envHd, envTl] at hp hv ⊢; rw [hv]; exact (hP ρ0 hp).2.1
    refine dynF_mono (dynF_ite_any (Bb := 2 ^ 20) (Bbody := B_wire + 8 * ℓ + 692000000) _ _ _ ?hneeds ?dhThen ?dhElse) (fun _ h => h) (by omega)
    case hneeds =>
      exact dynF_of_ok_div hfin (by decide) hwt
        (hctx.of_noPtEqC (by dsimp only [noPtEqC, noPtEqE]; rw [noPtEqE_wk1_liftExpr]; rfl)
          ((ok_letE_wk1_s1 hctx.base
            (Pa := fun x : GhostStT.denote × PK.denote => GhostSnapTightW ℓ Pt (2 * done + 2) x.1)
            (Q := fun _ => True) _ _
            (hrecv.ok_needsDHE2EE hepFit0 (by omega)
              (P := fun ρ0 => GhostSnapTightW ℓ Pt (2 * done + 2) (ρ0.get .zero).1)
              fun ρ0 h0 => by cases ρ0 with | cons _ _ => exact h0.1)
            ((hctx.base.ok_pairE _ _ (hEv3G fun _ h => h.1.1) (ok_trivial20 hctx.base _ rfl rfl)).conseq
              (fun _ h => h) (fun _ _ _ h => h.1) le_rfl)).conseq
            (fun _ h => h) (fun _ _ _ _ => trivial) (by omega : _ ≤ 2 ^ 29 + 2 ^ 21)))
        (B' := 2 ^ 20) (by decide)
    case dhThen =>
      refine dynF_hop2DHC hctx hfin hM hdr hrecv wt hwt B_wire hd h2qFit h2q144 hWireFit hk
        (.fst .v2) (.fst (.snd .v2)) .v0
        (pGet (auxCoins (.fst (.snd .v2))) (.fst (sPureOp .ghostStateSplit (.fst (.snd (.snd .v2))))))
        (.fst (.snd (.snd .v2))) (.fst (.snd (.fst .v1))) (.fst (.snd (.snd (.snd .v2)))) (.snd (.snd (.snd (.snd .v2))))
        (hctx.base.qFree_of_pure _ rfl (by simp only [pGet, auxCoins, sPureOp, sessPureOp, spkPureOnlyE,
          Computational.Proofs.WordRAM.Session.SpkSessOKLib.spkSessOpOf]; rfl))
        rfl rfl rfl (hEv3G fun _ h => h.1.1) (ok_trivial20 hctx.base _ rfl rfl)
        fun ρ3 ⟨⟨⟨hp, hv⟩, _⟩, hidx⟩ => by
          rcases ρ3 with _ | ⟨t0, _ | ⟨sp, _ | ⟨v0, ρ0⟩⟩⟩
          simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, pGet, auxIdx, Env.get, envHd, envTl] at hp hv hidx ⊢
          obtain ⟨ha0, hg0, hc0⟩ := hP ρ0 hp; rw [hv] at hidx ⊢
          refine ⟨ha0, ?_, hg0, hc0⟩
          split at hidx
          · exact ha0.2.2.2 t0 hidx
          · exact ha0.2.2.1 t0 hidx
    case dhElse =>
      exact dynF_mono (hrealRecv _ _ _ _ rfl rfl rfl rfl (hEv3G fun _ h => h.1.1)
        (ok_ev20_s1 hctx.base _ rfl rfl fun ρ3 c ⟨⟨⟨hp, hv⟩, _⟩, _⟩ hc' => by
          rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨v0, ρ0⟩⟩⟩; rw [hc']
          simp only [Expr.eval, Expr.v2, Env.get, envHd, envTl] at hp hv ⊢; rw [hv]; exact (hP ρ0 hp).2.2)
        (ok_trivial20 hctx.base _ rfl rfl)) (fun _ h => h) (by omega)

include hfin hrecv hwt hd h2qFit h2q144 hWireFit in
private theorem dynX_auxSetBad_hop2BadAt_le
    {Γ : List (Ty ASig)} (auxE₁ auxE₂ : Expr AOps Γ (hop2AuxTy ℓ Pt))
    (argE : Expr AOps Γ (.prod BV256 (.prod GhostStT (B 32))))
    (hqAux₁ : qFree hctx.base.tbl auxE₁ = true) (hqAux₂ : qFree hctx.base.tbl auxE₂ = true)
    (hfix : Computational.Proofs.WordRAM.Session.SpkHop2PureKit.isNoGrowFixedPureE argE = true)
    (hBp : Computational.Proofs.WordRAM.Session.SpkHop2PureKit.fpcPowLe 20 argE = true)
    (ρ : Env Γ) (hρ : EnvFitsW w (aEnc ℓ Pt) ρ)
    (hArg : GhostSnapTightW ℓ Pt (2 * done + 2) (argE.eval ρ).2.1 ∧
      (aEnc ℓ Pt (.bytes 32) (argE.eval ρ).2.2).length ≤ B_wire) :
    dynX hctx.base.A (wtSite wt) (hctx.base.liftReE
      (auxSetBad auxE₁ (orE (auxBad auxE₂) (.letE argE (wk1Expr (LE (Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs.hop2BadAtE2EE
        (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)))))))) ρ ≤ B_wire + ℓ + 2000000 := by
  have hepFit0 : Fits w (2 * done + 2) := lt_of_le_of_lt (by omega) h2qFit
  dsimp only [auxSetBad, orE]
  refine (dynX_liftReE_letE_of_qFree_snd hctx.base wt _ _ rfl ρ).trans
    ((dynX_liftReE_pair_of_qFree_left hctx.base wt _ _ hqAux₁ ρ).trans
      ((dynX_liftReE_ite_of_qFree_cond_then hctx.base wt _ _ _ hqAux₂ rfl ρ).trans ?_))
  have hbad := ok_letE_wk1_s1 hctx.base
    (Pa := fun x : BitVec 256 × (GhostStT.denote × Bytes) =>
      Computational.Proofs.WordRAM.Session.SpkSessOKLib.GhostSnapWFW (2 * done + 2) x.2.1 ∧
      (aEnc ℓ Pt (.bytes 32) x.2.2).length ≤ B_wire)
    (Q := fun _ => True) argE _
    (hrecv.ok_hop2BadAtE2EE hepFit0 (by omega) B_wire (lt_of_le_of_lt (by omega) hWireFit)
      (P := fun ρ0 => Computational.Proofs.WordRAM.Session.SpkSessOKLib.GhostSnapWFW (2 * done + 2) (ρ0.get .zero).2.1 ∧
        (aEnc ℓ Pt (.bytes 32) (ρ0.get .zero).2.2).length ≤ B_wire)
      fun ρ0 h0 => by cases ρ0 with | cons _ _ => exact h0)
    (ok_ev20_s1 hctx.base argE hfix hBp
      (P := fun ρ' => GhostSnapTightW ℓ Pt (2 * done + 2) (argE.eval ρ').2.1 ∧
        (aEnc ℓ Pt (.bytes 32) (argE.eval ρ').2.2).length ≤ B_wire)
      fun ρ' x h' hx => by rw [hx]; exact ⟨h'.1.1, h'.2⟩)
  exact ((dynX_wt_le_div hfin (by decide) hwt _ ρ).trans
    (Nat.div_le_div_right (hbad.dyn ρ hArg hρ))).trans (by omega)

include hfin hM hdr hrecv hwt hd h2qFit h2q144 hWireFit in
private theorem dynF_hop2RecvArmTailC {k : ℕ} (hk : k < 16)
    {Γ : List (Ty ASig)} {t : Ty ASig} {P : Env Γ → Prop}
    (challE : Expr AOps (BV256 :: Γ) (hop2ChallTy ℓ Pt))
    (auxE : Expr AOps (BV256 :: Γ) (hop2AuxTy ℓ Pt))
    (gE : Expr AOps (BV256 :: Γ) GhostStT) (cE : Expr AOps (BV256 :: Γ) (B 32))
    (rcE : Expr AOps (BV256 :: Γ) BV256)
    (hqOuter : qFree hctx.base.tbl (.pair challE (.pair auxE (.pair gE (.pair cE rcE)))) = true)
    (hP : ∀ ρ2 : Env (BV256 :: Γ), P (envTl ρ2) → Hop2AuxCoreInv done (auxE.eval ρ2) ∧
      GhostSnapTightW ℓ Pt (2 * done + 2) (gE.eval ρ2) ∧
      (aEnc ℓ Pt (.bytes 32) (cE.eval ρ2)).length ≤ B_wire)
    (cNone : Comp AOps (withAtomicSmp hctx.base.I₀) (hop2RecvResTy ℓ Pt :: BV256 :: Γ) t)
    (cSome : Comp AOps (withAtomicSmp hctx.base.I₀)
      (.prod (.prod GhostStT (.prod .nat (.prod .nat PlainT)))
        (.opt (Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs.hop2UpdTy ℓ Pt)) ::
        hop2RecvResTy ℓ Pt :: BV256 :: Γ) t)
    (hNone : DynF hctx.base hctx.ptEqTag? wt
      (fun ρ3 => P (envTl (envTl ρ3)) ∧ (Expr.fst (O := AOps) .v0).eval ρ3 = none) cNone 0)
    (hSome : DynF hctx.base hctx.ptEqTag? wt
      (fun ρ4 => P (envTl (envTl (envTl ρ4))) ∧ (Expr.fst (O := AOps) .v0).eval (envTl ρ4) = some (envHd ρ4))
      cSome (B_wire + ℓ + 2000000)) :
    DynF hctx.base hctx.ptEqTag? wt P
      (.bind (M.embedCoin (draw256Coin (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)))
        (.bind (hop2RecvC M q k challE auxE gE cE rcE) (.caseOpt (.fst .v0) cNone cSome)))
      (3 * B_wire + 10 * ℓ + 722000000) := by
  rw [hM.embedCoin_eq]
  refine dynF_mono (dynF_bind_triv (Bk := 2 * B_wire + 9 * ℓ + 720000000 + (B_wire + ℓ + 2000000))
    (dynF_of_ok_div hfin (by decide) hwt (ok_draw256_embed hctx) (by decide : 16 / 1024 ≤ 0))
    (dynF_bind_triv (Bk := B_wire + ℓ + 2000000)
      (dynF_hop2RecvC hctx hfin hM hdr hrecv wt hwt B_wire hd h2qFit h2q144 hWireFit hk
        challE auxE gE cE rcE hqOuter hP)
      (dynF_caseOpt_qFree (.fst .v0) _ _ rfl
        (dynF_mono hNone (fun _ h => h) (Nat.zero_le _)) hSome)))
    (fun _ h => h) (by omega)

private theorem dynX_stMk_ret_le {Γ : List (Ty ASig)}
    (eR : Expr AOps Γ (ReductionDsl.smRT GhostStT))
    (eS : Expr AOps Γ BV256) (eG : Expr AOps Γ (liftTy (Pt := Pt) (e2eGsTy ℓ)))
    (eA : Expr AOps Γ (hop2AuxTy ℓ Pt)) (eCh : Expr AOps Γ (hop2ChallTy ℓ Pt))
    (hqR : qFree hctx.base.tbl eR = true) (hqS : qFree hctx.base.tbl eS = true)
    (hqG : qFree hctx.base.tbl eG = true) (hqCh : qFree hctx.base.tbl eCh = true) (ρ : Env Γ) :
    dynX hctx.base.A (wtSite wt)
      (hctx.base.liftReE (.pair eR (stMk C K Dh encPt encT decT lam eS eG eA eCh))) ρ ≤
      dynX hctx.base.A (wtSite wt) (hctx.base.liftReE eA) ρ :=
  (dynX_liftReE_pair_of_qFree_left hctx.base wt _ _ hqR ρ).trans
    ((dynX_liftReE_pair_of_qFree_left hctx.base wt _ _ hqS ρ).trans
      ((dynX_liftReE_pair_of_qFree_left hctx.base wt _ _ hqG ρ).trans
        (dynX_liftReE_pair_of_qFree_right hctx.base wt _ _ hqCh ρ)))

private theorem dynX_hop2DlSome_ret_le {Γ : List (Ty ASig)}
    (ePost : Expr AOps Γ (.prod (ReductionDsl.smRT GhostStT) (liftTy (Pt := Pt) (e2eGsTy ℓ))))
    (eS : Expr AOps Γ BV256) (eAux : Expr AOps Γ (hop2AuxTy ℓ Pt)) (eCh : Expr AOps Γ (hop2ChallTy ℓ Pt))
    (hqPost : qFree hctx.base.tbl ePost = true) (hqS : qFree hctx.base.tbl eS = true)
    (hqCh : qFree hctx.base.tbl eCh = true) (ρ : Env Γ) :
    dynX hctx.base.A (wtSite wt)
      (hctx.base.liftReE (.pair (.fst ePost) (stMk C K Dh encPt encT decT lam eS (.snd ePost) eAux eCh))) ρ ≤
      dynX hctx.base.A (wtSite wt) (hctx.base.liftReE eAux) ρ :=
  dynX_stMk_ret_le hctx wt (.fst ePost) eS (.snd ePost) eAux eCh hqPost hqS hqPost hqCh ρ

include hfin hM hdr hrecv hwt hd h2qFit h2q144 hWireFit in
private theorem dynF_hop2DlArmC {k : ℕ} (hk : k < 16) :
    DynF hctx.base hctx.ptEqTag? wt
      (fun ρ : Env [.prod (Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs.hop2FullStTy ℓ Pt)
          (.prod .bool (B 32))] =>
        Hop2GsCoreInv ℓ Pt done (envHd ρ).1.2.1 ∧ Hop2AuxCoreInv done (envHd ρ).1.2.2.1 ∧
        (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2).length ≤ B_wire)
      (hop2DlArmC C K Dh encPt encT decT lam M q k) (3 * B_wire + 10 * ℓ + 735000000) := by
  have hpureDlPost : isOpFreeE (dlPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q) = true := by
    simp only [dlPostE2EE, e2eChallContainsE, e2eGsChall, CryptoGames.SM.posEq, CryptoGames.SM.posSender,
      CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx, boolEq, smRRecvE, recvResultRejE, recvResultAccE,
      isOpFreeE, Expr.v0, Expr.v1]; rfl
  unfold hop2DlArmC
  have hqPre : qFree hctx.base.tbl (.letE (.pair (stGs C K Dh encPt encT decT lam (.fst .v0)) (.snd .v0))
      (wk1Expr (Γ := [.prod (Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs.hop2FullStTy ℓ Pt) (.prod .bool (B 32))])
        (LE (dlPreE2EE q)))) = true :=
    hctx.base.qFree_of_pure _ (by
      change (noPtEqE (Expr.pair (stGs C K Dh encPt encT decT lam (.fst .v0)) (.snd .v0)) &&
        noPtEqE (wk1Expr (LE (dlPreE2EE q)))) = true
      rw [noPtEqE_wk1_liftExpr]; rfl)
      (by change (spkPureOnlyE _ && spkPureOnlyE (wk1Expr (LE (dlPreE2EE q)))) = true
          rw [wk1Expr_eq_renameM, spkPureOnlyE_renameM]; rfl)
  refine dynF_caseSum_qFree_Q
    (Qe := fun (ρ : Env [.prod (Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs.hop2FullStTy ℓ Pt) (.prod .bool (B 32))]) sv =>
      ∀ y : (liftTy (Pt := Pt) (.prod (.base .ghostSt) posTy)).denote,
        sv = .inr y → y.1 = if (envHd ρ).2.1 then (envHd ρ).1.2.1.1.2 else (envHd ρ).1.2.1.1.1)
    _ _ _ hqPre
    (fun ρ _ y hy => by
      have hst := dlPreE2EE_letE_inr_st q (.pair (stGs C K Dh encPt encT decT lam (.fst .v0)) (.snd .v0)) ρ hy
      rcases ρ with _ | ⟨⟨⟨s0, gs0, aux0, ch0⟩, p0, c0⟩, _⟩; exact hst)
    (dynF_mono (dynF_of_qFree _ rfl) (fun _ h => h) (Nat.zero_le _)) ?_
  refine dynF_mono (dynF_hop2RecvArmTailC hctx hfin hM hdr hrecv wt hwt B_wire hd h2qFit h2q144
    hWireFit hk _ _ _ _ _ rfl
    (fun ρ2 ⟨⟨hgs, ha0, hc0⟩, hst⟩ => by
      rcases ρ2 with _ | ⟨_, _ | ⟨y, _ | ⟨⟨⟨s0, gs0, aux0, ch0⟩, p0, c0⟩, _⟩⟩⟩
      simp only [envHd, envTl] at hgs ha0 hc0 hst
      exact ⟨ha0, by simp only [Expr.eval, Expr.v1, env_get_succ, env_get_zero]; rw [hst y rfl]; cases p0; exact hgs.1; exact hgs.2.1, hc0⟩)
    _ _
    (dynF_of_qFree _ (hctx.base.qFree_of_pure _
      (by dsimp only [stMk, stS, stGs, stChall, noPtEqE]; simp only [noPtEqE_wk1_liftExpr, Bool.and_self]; rfl)
      (by dsimp only [stMk, stS, stGs, stChall, spkPureOnlyE]
          simp only [spkPureOnlyE_wk1_liftExpr_of_isOpFreeE _ hpureDlPost, Bool.and_self]; rfl)))
    (dynF_of_noPtEq (by
      show noPtEqC (Comp.ret (I := withAtomicSmp hctx.base.I₀) _) = true
      dsimp only [auxSetBad, hop2CommitE, auxMk, auxLazy, auxMade, auxIdx, auxCoins, auxBad,
        pSetLocal, orE, stMk, stS, stGs, stChall, noPtEqC, noPtEqE]
      simp only [noPtEqE_wk1_liftExpr, Bool.and_self]; rfl)
      fun ρ4 h4 hρ4 _ => by
        obtain ⟨⟨⟨hgs, _, hc0⟩, hst⟩, _⟩ := h4
        rw [unqueryPtEqC_none, SpkLiftCtx.liftReC_ret]
        refine (dynX_hop2DlSome_ret_le hctx wt _ _ _ _
          (qFree_letE_wk1_liftExpr_s1 hctx.base _ _
            (by dsimp only [stGs, Expr.v4, Expr.v3, Expr.v0, noPtEqE]; rfl)
            (by dsimp only [stGs, Expr.v4, Expr.v3, Expr.v0, spkPureOnlyE]; rfl) hpureDlPost)
          rfl rfl ρ4).trans ?_
        exact dynX_auxSetBad_hop2BadAt_le hctx hfin hrecv wt hwt B_wire hd h2qFit h2q144 hWireFit
          _ _ _ rfl rfl rfl rfl ρ4 hρ4 (by
            rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨y, _ | ⟨⟨⟨s0, gs0, aux0, ch0⟩, p0, c0⟩, _⟩⟩⟩⟩⟩
            simp only [envHd, envTl] at hgs hc0 hst
            exact ⟨by simp only [Expr.eval, Expr.v3, Expr.v4, stS, env_get_succ, env_get_zero]; rw [hst y rfl]; cases p0; exact hgs.1; exact hgs.2.1, hc0⟩)))
    (fun _ h => h) (by omega)

private theorem dynX_hop2IjSome_ret_le {Γ : List (Ty ASig)}
    (ePost : Expr AOps Γ (.prod (ReductionDsl.smRT GhostStT) (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) .bool)))
    (eS : Expr AOps Γ BV256) (eAux : Expr AOps Γ (hop2AuxTy ℓ Pt)) (eP : Expr AOps Γ .bool)
    (eUpd : Expr AOps Γ (.opt (Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs.hop2UpdTy ℓ Pt)))
    (eCh : Expr AOps Γ (hop2ChallTy ℓ Pt))
    (hqPost : qFree hctx.base.tbl ePost = true) (hqS : qFree hctx.base.tbl eS = true)
    (hqP : qFree hctx.base.tbl eP = true) (hqUpd : qFree hctx.base.tbl eUpd = true)
    (hqCh : qFree hctx.base.tbl eCh = true) (ρ : Env Γ) :
    dynX hctx.base.A (wtSite wt)
      (hctx.base.liftReE (.pair (.fst ePost) (stMk C K Dh encPt encT decT lam eS
        (.fst (.snd ePost)) (.ite (.snd (.snd ePost)) (hop2CommitE eAux eP eUpd) eAux) eCh))) ρ ≤
      dynX hctx.base.A (wtSite wt) (hctx.base.liftReE eAux) ρ := by
  refine (dynX_stMk_ret_le hctx wt _ _ _ _ _ hqPost hqS hqPost hqCh ρ).trans ?_
  refine (dynX_liftReE_ite_of_qFree_cond hctx.base wt _ _ _ hqPost ρ).trans (max_le ?_ le_rfl)
  dsimp only [hop2CommitE]
  exact (dynX_liftReE_letE_of_qFree_snd hctx.base wt _ _ rfl ρ).trans
    (dynX_liftReE_pair_of_qFree_right hctx.base wt _ _ (by dsimp only [qFree]; rw [hqP, hqUpd]; rfl) ρ)

include hfin hM hdr hrecv hwt hd h2qFit h2q144 hWireFit in
private theorem dynF_hop2IjArmC {qep k : ℕ} (hk : k < 16) :
    DynF hctx.base hctx.ptEqTag? wt
      (fun ρ : Env [.prod (Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs.hop2FullStTy ℓ Pt)
          (.prod .bool (B 32))] =>
        Hop2GsCoreInv ℓ Pt done (envHd ρ).1.2.1 ∧ Hop2AuxCoreInv done (envHd ρ).1.2.2.1 ∧
        (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2).length ≤ B_wire)
      (hop2IjArmC C K Dh encPt encT decT lam M q qep k) (4 * B_wire + 10 * ℓ + 736000000) := by
  have hpureIjPost : isOpFreeE (ijPostHop2E2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q (2 + 1) qep) = true := by
    simp only [ijPostHop2E2EE, e2eGsSetWin, isOpFreeE_e2eGsMk, e2eTrivialE, e2eCompContainsE, e2eGsComp,
      e2eGsTrans, e2eGsTL, e2eGsSt, e2eGsB, e2eGsEpoch, e2eGsIdx, e2eGsChall, e2eGsMaxAcc, e2eGsLeaks,
      e2eGsCorrs, e2eRecPos, CryptoGames.SM.healedByE, CryptoGames.SM.leN, otherE, CryptoGames.SM.posEq,
      CryptoGames.SM.posSender, CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx, boolEq, orE, smRRecvE,
      recvResultRejE, recvResultAccE, isOpFreeE, Expr.v0, Expr.v1]; rfl
  let Γij : List (Ty ASig) := [.prod (Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs.hop2FullStTy ℓ Pt) (.prod .bool (B 32))]
  have hnoPre : noPtEqC (Comp.ret (I := withAtomicSmp hctx.base.I₀) (Γ := Γij)
      (.letE (.pair (stGs C K Dh encPt encT decT lam (.fst .v0)) (.snd .v0)) (wk1Expr (LE (ijPreE2EE q (2 + 1)))))) = true := by
    dsimp only [noPtEqC, noPtEqE]; rw [noPtEqE_wk1_liftExpr]; rfl
  have hPreOK := ok_letE_wk1_s1 hctx.base
    (b := .sum (.prod (ReductionDsl.smRT GhostStT) (liftTy (Pt := Pt) (e2eGsTy ℓ))) GhostStT)
    (P := fun ρ : Env Γij => Hop2GsCoreInv ℓ Pt done (envHd ρ).1.2.1 ∧ Hop2AuxCoreInv done (envHd ρ).1.2.2.1 ∧
      (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2).length ≤ B_wire)
    (Pa := fun x : ((liftTy (Pt := Pt) (e2eGsTy ℓ)).prod (Ty.bool.prod (B 32))).denote =>
      Hop2GsCoreInv ℓ Pt done x.1 ∧ (aEnc ℓ Pt (.bytes 32) x.2.2).length ≤ B_wire)
    (Q := fun out => (∀ x, out = .inl x → x.1.1 = none ∧ x.1.2.2 = none ∧ Hop2GsCoreInv ℓ Pt (done + 1) x.2) ∧
      (∀ g, out = .inr g → GhostSnapTightW ℓ Pt (2 * done + 2) g))
    (.pair (stGs C K Dh encPt encT decT lam (.fst .v0)) (.snd .v0))
    (LE (ijPreE2EE q (2 + 1)))
    (ok_ijPreE2EE hctx.base B_wire hd h2qFit (lt_of_le_of_lt (by omega) hWireFit)
      (fun ρ0 h0 => by cases ρ0 with | cons x _ => exact h0))
    (ok_ev20_s1 hctx.base (.pair (stGs C K Dh encPt encT decT lam (.fst .v0)) (.snd .v0)) rfl rfl
      fun ρ x ⟨hgs, _, hc⟩ hx => by rcases ρ with _ | ⟨_, _⟩; rw [hx]; exact ⟨hgs, hc⟩)
  unfold hop2IjArmC
  refine dynF_mono (dynF_caseSum_of_ok (Be := B_wire + 8192) (Bbody := 3 * B_wire + 10 * ℓ + 722000000)
    _ _ _ (liftUqC_of_noPtEq hctx _ hnoPre)
    (dynF_of_noPtEq hnoPre fun ρ ⟨_, _, hc0⟩ hρ _ => by
      rw [unqueryPtEqC_none, SpkLiftCtx.liftReC_ret]
      exact (dynX_ijPreE2EE_letE_le hctx.base hfin wt (by decide) hwt B_wire q (2 + 1)
        (.pair (stGs C K Dh encPt encT decT lam (.fst .v0)) (.snd .v0)) rfl ρ
        (by rcases ρ with _ | ⟨⟨⟨_, gs0, _, _⟩, p0, c0⟩, _⟩; exact hc0)
        (by rcases ρ with _ | ⟨⟨⟨_, gs0, _, _⟩, p0, c0⟩, _⟩; exact ⟨hρ.1.1.2.1, hρ.1.2⟩)).trans (by omega : _ ≤ B_wire + 8192))
    hPreOK
    (dynF_mono (dynF_of_qFree _ rfl) (fun _ h => h) (Nat.zero_le _)) ?_) (fun _ h => h) (by omega)
  exact dynF_hop2RecvArmTailC hctx hfin hM hdr hrecv wt hwt B_wire hd h2qFit h2q144 hWireFit hk
    _ _ _ _ _ rfl
    (fun ρ2 ⟨⟨_, ha0, hc0⟩, hst⟩ => by
      rcases ρ2 with _ | ⟨_, _ | ⟨stP, _ | ⟨⟨⟨_, gs0, _, _⟩, p0, c0⟩, _⟩⟩⟩
      exact ⟨ha0, hst.2 stP rfl, hc0⟩)
    _ _
    (dynF_of_qFree _ (hctx.base.qFree_of_pure _
      (by dsimp only [stMk, stS, stGs, stChall, noPtEqE]; simp only [noPtEqE_wk1_liftExpr, Bool.and_self]; rfl)
      (by dsimp only [stMk, stS, stGs, stChall, spkPureOnlyE]
          simp only [spkPureOnlyE_wk1_liftExpr_of_isOpFreeE _ hpureIjPost, Bool.and_self]; rfl)))
    (dynF_of_noPtEq (by
      show noPtEqC (Comp.ret (I := withAtomicSmp hctx.base.I₀) _) = true
      dsimp only [auxSetBad, hop2CommitE, auxMk, auxLazy, auxMade, auxIdx, auxCoins, auxBad,
        pSetLocal, orE, stMk, stS, stGs, stChall, noPtEqC, noPtEqE]
      simp only [noPtEqE_wk1_liftExpr, Bool.and_self]; rfl)
      fun ρ4 h4 hρ4 _ => by
        obtain ⟨⟨⟨_, _, hc0⟩, hst⟩, _⟩ := h4
        rw [unqueryPtEqC_none, SpkLiftCtx.liftReC_ret]
        refine (dynX_hop2IjSome_ret_le hctx wt _ _ _ _ _ _
          (qFree_letE_wk1_liftExpr_s1 hctx.base _ _ rfl rfl hpureIjPost) rfl rfl rfl rfl ρ4).trans ?_
        exact dynX_auxSetBad_hop2BadAt_le hctx hfin hrecv wt hwt B_wire hd h2qFit h2q144 hWireFit
          _ _ _ rfl rfl rfl rfl ρ4 hρ4 (by
            rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨stP, _ | ⟨⟨⟨_, gs0, _, _⟩, p0, c0⟩, _⟩⟩⟩⟩⟩
            exact ⟨hst.2 stP rfl, hc0⟩))

end Hop2RecvEnv

private theorem dynX_spqrOp_of_len_le (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (wt : (wireSpec ctx.J_rs).Domain → ℕ) (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ ctx.W.q g x)
    (o : AtomicSpqrKemOp) {Γ : List (Ty ASig)}
    (eIn : Expr AOps Γ ((AOps).dom (.inr o))) (hqIn : qFree ctx.tbl eIn = true) (ρ : Env Γ)
    {L B : ℕ} (hnt : ((AOps).dom (.inr o)).NoTbl)
    (hlen : ((((AOps).dom (.inr o)).bitCodec hnt).encode (eIn.eval ρ)).length ≤ L)
    (hSlope : spkOpDomSlope (.spqr o) = 97) (hConst : spkOpQConst ℓ (.spqr o) = 2 ^ 33)
    (hB : 97 * (21 + L) + 2 ^ 33 ≤ 1024 * B) :
    dynX ctx.A (wtSite wt) (ctx.liftReE (Expr.op (O := AOps) (.inr o) eIn)) ρ ≤ B := by
  have hSom : (ctx.tbl (.inr o)).isSome = true :=
    (ctx.tbl_isSome_nonPtEq (.inr o) (fun h => nomatch h)).trans rfl
  have hop := dynX_wtSite_liftReE_op_of_qFree ctx wt hwt (.inr o) hSom eIn hqIn ρ
  have hqB := (ctx.op_query_ok (.inr o) (.spqr o) (fun h => nomatch h) rfl hSom).2.2.1 (eIn.eval ρ)
  rw [hSlope, hConst] at hqB
  have htag : 1 + (Computational.Proofs.WordRAM.Native.SessQuerySer.sessOpTagBits (.spqr o)).length ≤ 21 :=
    Nat.add_le_add_left (Computational.Proofs.WordRAM.Session.SpkDrSimCombinators.sessOpTagBits_length_le_20
      (.spqr o) (fun _ h => nomatch h)) 1
  have hmul := hop.trans (hqB.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 97 (Nat.add_le_add htag hlen)) (2 ^ 33)))
  omega

private theorem dynF_stepKemFailSendPairC (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hfin : GsuppFiniteAll ctx.J_rs ctx.A) (wt : (wireSpec ctx.J_rs).Domain → ℕ)
    (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ ctx.W.q g x) {q done : ℕ}
    {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) (qBE : Expr AOps Γ .bool) (rqE : Expr AOps Γ BV512)
    (hqTr : qFree ctx.tbl trE = true) (hqQB : qFree ctx.tbl qBE = true) (hqRq : qFree ctx.tbl rqE = true)
    (hP : ∀ ρ, P ρ → KemTrInv ℓ Pt done (trE.eval ρ)) :
    DynF ctx (fun _ => none) wt P
      (stepKemFailSendPairC (sessionEmbed ℓ Pt C K Dh encPt encT decT lam) (I := withAtomicSmp ctx.I₀) q trE qBE rqE)
      63000000 := by
  unfold stepKemFailSendPairC
  refine dynF_bind_qFree _ _ (by dsimp only [qFree]; rw [hqTr, hqQB, hqRq]; rfl) ?_
  refine dynF_mono (dynF_bind_triv (Bk := 9000000)
    (dynF_of_ctx_ok_div hfin (by decide) hwt
      (ok_nextKemCandC ℓ w Pt C K Dh encPt encT decT lam ctx ctx.hPt768
        (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))
        (ok_ev20_s1 ctx _ rfl rfl fun ρ1 t ⟨hp, hv⟩ ht => by
          rcases ρ1 with _ | ⟨x0, ρ0⟩; rw [ht]; simp only [Expr.eval, Expr.v0, env_get_zero, envHd, envTl] at hp hv ⊢
          rw [hv]; exact ⟨(hP ρ0 hp).1, (hP ρ0 hp).2.1⟩)
        (ok_trivial20 ctx _ rfl rfl) (ok_trivial20 ctx _ rfl rfl)) (by decide : _ ≤ 54000000))
    (fun ρ2 ⟨hp, hv⟩ _ _ => by
      rw [unqueryPtEqC_none, SpkLiftCtx.liftReC_ret]
      dsimp only [stepPostKemSendE]; rw [dynX_liftReE_letE_of_qFree_fst ctx wt _ _ rfl]
      refine (dynX_liftReE_caseOpt_of_qFree_branches ctx wt _ _ _
        (ctx.qFree_of_pure _ rfl rfl) (ctx.qFree_of_pure _ rfl rfl) _).trans
        ((dynX_liftReE_snd_le ctx wt _ _).trans ?_)
      let ΓB : List (Ty ASig) := .prod (kemTrackT ℓ Pt) (.prod .bool (.prod BV512 (.opt (.prod BV512 BV256)))) ::
        .opt (.prod BV512 BV256) :: .prod (kemTrackT ℓ Pt) (.prod .bool BV512) :: Γ
      let ρB : Env ΓB := Env.cons (Expr.eval (O := AOps) (.pair (.fst .v1) (.pair (.fst (.snd .v1)) (.pair (.snd (.snd .v1)) .v0))) ρ2) ρ2
      let eBraidIn : Expr AOps ΓB (.prod (B 32) BV512) :=
        .pair (Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.pGet (trE_st (.fst .v0)) (.fst (.snd .v0)))
          (.fst (.snd (.snd .v0)))
      exact dynX_spqrOp_of_len_le ctx wt hwt .spqrBraidSend eBraidIn rfl ρB ⟨trivial, trivial⟩
        (L := 2 ^ 20 + 512) (B := 9000000) (by
          change (aEnc ℓ Pt (.bytes 32) (eBraidIn.eval ρB).1 ++ BitCodec.encode (eBraidIn.eval ρB).2).length ≤ _
          rw [List.length_append, encode_bitVec_length]
          rcases ρ2 with _ | ⟨_, _ | ⟨x0, ρ0⟩⟩; have htr := hP ρ0 hp
          simp only [eBraidIn, ρB, Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.pGet,
            trE_st, Expr.eval, Expr.v0, Expr.v1, Env.get, envHd, envTl] at hp hv ⊢
          rw [hv]; cases qBE.eval ρ0 <;> [exact Nat.add_le_add_right htr.1 512; exact Nat.add_le_add_right htr.2.1 512])
        rfl rfl (by decide))) (fun _ h => h) (by omega)

omit [BitCodec Pt] in
private theorem noPtEqC_embed_liftCompCoins_s1 {ι₀ : Type} {T₀ : OracleSpec ι₀} (I₀ : Iface ASig T₀) :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (c : Comp (e2eOps ℓ zeroPqxdhPrims C K decT encT) (coinE2EIface (coinOnlyIface ℓ Pt)) Γ t),
      noPtEqC (embedAtomicSmp I₀ (liftCompCoins (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl c)) = true
  | _, _, .ret e => noPtEqE_liftExpr e
  | _, _, .sample s a => by
      cases s with
      | bool => dsimp only [liftCompCoins, embedAtomicSmp, noPtEqC]; exact noPtEqE_liftExpr a
      | index _ => dsimp only [liftCompCoins, embedAtomicSmp, noPtEqC]; exact noPtEqE_liftExpr a
      | base b => cases b <;> (dsimp only [liftCompCoins, embedAtomicSmp, noPtEqC]; exact noPtEqE_liftExpr a)
  | _, _, .query g _ => nomatch g
  | _, _, .bind c k => by
      dsimp only [liftCompCoins, embedAtomicSmp, noPtEqC]
      rw [noPtEqC_embed_liftCompCoins_s1 I₀ c, noPtEqC_embed_liftCompCoins_s1 I₀ k]; rfl
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [liftCompCoins, embedAtomicSmp, noPtEqC]
      rw [noPtEqE_liftExpr b, noPtEqC_embed_liftCompCoins_s1 I₀ c, noPtEqC_embed_liftCompCoins_s1 I₀ d]; rfl
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [liftCompCoins, embedAtomicSmp, noPtEqC]
      rw [noPtEqE_liftExpr e, noPtEqC_embed_liftCompCoins_s1 I₀ b]; rfl
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [liftCompCoins, embedAtomicSmp, noPtEqC]
      rw [noPtEqE_liftExpr l, noPtEqC_embed_liftCompCoins_s1 I₀ p, noPtEqE_liftExpr mk]; rfl
  | _, _, .foldM _ l z f => by
      dsimp only [liftCompCoins, embedAtomicSmp, noPtEqC]
      rw [noPtEqE_liftExpr l, noPtEqE_liftExpr z, noPtEqC_embed_liftCompCoins_s1 I₀ f]; rfl

include hfin hM hdr hwt in
private theorem dynF_hop2SendAfterPreTrackC
    {q done : ℕ} (isChall : Bool) (hd : done < q) (h2qFit : Fits w (2 * q + 32)) (h2q144 : 2 * q + 32 ≤ 2 ^ 144) :
    DynF hctx.base hctx.ptEqTag? wt
      (fun ρ : Env [.prod (hop2HaltedStTy ℓ Pt) (.prod .bool (.opt (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod PlainT BV512))))] =>
        Hop2CoreInv ℓ Pt done (envHd ρ).1 ∧
        (∀ v, (envHd ρ).2.2 = some v → Hop2GsMidSendInv ℓ Pt done v.1))
      (hop2SendAfterPreTrackC C K Dh encPt encT decT lam M q isChall) (16 * ℓ + 401000000) := by
  unfold hop2SendAfterPreTrackC
  refine dynF_caseOpt_qFree (.snd (.snd .v0)) _ _ rfl
    (dynF_mono (dynF_of_qFree _ rfl) (fun _ h => h) (Nat.zero_le _)) ?_
  rw [hM.embedCoin_eq]
  refine dynF_mono (dynF_bind_triv (Bk := 16 * ℓ + 337500000)
    (dynF_of_noPtEq (noPtEqC_stepKemFailSendPairC q _ _ _ rfl rfl rfl)
      (dynF_stepKemFailSendPairC hctx.base hfin wt hwt _ _ _ rfl rfl rfl fun ρ1 ⟨⟨hcore, _⟩, _⟩ => by
        rcases ρ1 with _ | ⟨_, _ | ⟨v0, _⟩⟩; exact hcore.2.2.1))
    (dynF_caseOpt_qFree (trE_cand (.fst .v0)) _ _ rfl ?candNone
      (dynF_mono (dynF_of_qFree _ rfl) (fun _ h => h) (Nat.zero_le _)))) (fun _ h => h) (by omega)
  case candNone =>
    refine dynF_bind_qFree _ _ rfl ?_
    rw [hM.embedCoin_eq, embedAtomicSmp_wk1Comp]
    have hnoSend : noPtEqC (embedAtomicSmp hctx.base.I₀ (liftCompCoins (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
        (sendPostE2EC C K encT decT q isChall))) = true :=
      noPtEqC_embed_liftCompCoins_s1 hctx.base.I₀ _
    let Γr : List (Ty (e2eSig ℓ)) :=
      [.prod (.base .ghostSt) (.base (.bytes 32)), .prod (e2eGsTy ℓ) (.prod .bool (.prod (.base .plain) (.base .bv512)))]
    have hopRet : isOpFreeE (Expr.pair (O := e2eOps ℓ zeroPqxdhPrims C K decT encT) (Γ := Γr) (.snd .v0)
        (e2eRecordE q 3 (.fst .v1) (.fst (.snd .v1)) (.fst .v0)
          (.pair (.fst (.snd .v1)) (.pair (pGet (e2eGsEpoch (.fst .v1)) (.fst (.snd .v1)))
            (.add (pGet (e2eGsIdx (.fst .v1)) (.fst (.snd .v1))) (.nat 1))))
          (.fst (.snd (.snd .v1))) (.snd .v0) (.bool isChall))) = true := by
      dsimp only [isOpFreeE]; rw [isOpFreeE_e2eRecordE] <;>
        simp only [pGet, e2eGsEpoch, e2eGsIdx, isOpFreeE, Expr.v0, Expr.v1] <;> rfl
    have hsendPost : DynF hctx.base hctx.ptEqTag? wt
        (fun ρ0 : Env [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (.prod PlainT BV512))] =>
          Hop2GsMidSendInv ℓ Pt done (envHd ρ0).1)
        (embedAtomicSmp hctx.base.I₀ (liftCompCoins (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
          (sendPostE2EC C K encT decT q isChall))) (16 * ℓ + 337000000) := by
      refine dynF_of_noPtEq hnoSend ?_
      dsimp only [sendPostE2EC, liftCompCoins, embedAtomicSmp]
      refine dynF_mono (dynF_bind_triv (Bk := 0)
        (dynF_of_ctx_ok_div hfin (by decide) hwt
          (ok_drSendC_sendPost (epMax := 2 * done + 2) hctx.base hdr (lt_of_le_of_lt (by omega) h2qFit) (by omega)
            fun ρ0 h0 => ⟨h0.1, h0.2.1⟩) (by omega : _ ≤ 16 * ℓ + 337000000))
        (dynF_of_qFree _ (hctx.base.qFree_of_pure _ (noPtEqE_liftExpr _) (spkPureOnlyE_liftExpr_of_isOpFreeE _ hopRet))))
        (fun _ h => h) (by omega)
    refine dynF_mono (dynF_bind_triv (Bk := 0)
      (dynF_wk1Comp (P₀ := fun x : (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote × (Bool × (PlainT.denote × BitVec 512)) =>
        Hop2GsMidSendInv ℓ Pt done x.1) _ hsendPost
        fun ρ3 ⟨⟨⟨⟨_, hmid⟩, hpre⟩, _⟩, harg⟩ => by
          rcases ρ3 with _ | ⟨x, _ | ⟨_, _ | ⟨pre0, _ | ⟨v0, _⟩⟩⟩⟩
          simp only [Expr.eval, Expr.v1, Expr.v2, Env.get, envHd, envTl] at hmid hpre harg ⊢
          rw [harg]; exact hmid pre0 hpre) (dynF_of_qFree _ rfl)) (fun _ h => h) (by omega)

private theorem dynX_kemOnDeliverPostAtomicE_le (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (wt : (wireSpec ctx.J_rs).Domain → ℕ) (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ ctx.W.q g x)
    {q done : ℕ} {Γ : List (Ty ASig)}
    (qBE : Expr AOps Γ .bool) (jOptE : Expr AOps Γ (.opt .nat))
    (rrOptE : Expr AOps Γ (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))) (trE : Expr AOps Γ (kemTrackT ℓ Pt))
    (hqQB : qFree ctx.tbl qBE = true) (hqJ : qFree ctx.tbl jOptE = true)
    (hqRr : qFree ctx.tbl rrOptE = true) (hqTr : qFree ctx.tbl trE = true)
    (ρ : Env Γ) (htrInv : KemTrInv ℓ Pt done (trE.eval ρ)) :
    dynX ctx.A (wtSite wt) (ctx.liftReE (kemOnDeliverPostAtomicE (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q qBE jOptE rrOptE trE)) ρ ≤ 2 ^ 25 := by
  unfold kemOnDeliverPostAtomicE Computational.Proofs.Game.PromotedCostedReds.SimFig8State.eLet
  rw [dynX_liftReE_letE_of_qFree_fst ctx wt _ _ (by dsimp only [qFree]; rw [hqQB, hqJ, hqRr, hqTr]; rfl) ρ,
    dynX_liftReE_caseOpt_of_qFree_scrut_none ctx wt _ _ _ rfl rfl]
  dsimp only [Expr.eval, Expr.v0, env_get_zero]
  cases rrOptE.eval ρ with
  | none => exact Nat.zero_le _
  | some rrVal =>
    dsimp only [Option.elim]; rw [dynX_liftReE_caseSum_of_qFree_scrut_inl ctx wt _ _ _ rfl rfl]
    dsimp only [Expr.eval, Expr.v0, env_get_zero]
    cases rrVal with
    | inl _ => exact Nat.zero_le _
    | inr accVal =>
      dsimp only [Sum.elim]; rw [dynX_liftReE_caseOpt_of_qFree_scrut_none ctx wt _ _ _ rfl rfl]
      dsimp only [Expr.eval, Expr.v2, env_get_zero, env_get_succ]
      cases jOptE.eval ρ with
      | none => exact Nat.zero_le _
      | some jVal =>
        dsimp only [Option.elim, kemTrackDeliverAtomicE,
          Computational.Proofs.Game.PromotedCostedReds.SimFig8State.eLet]
        rw [dynX_liftReE_letE_of_qFree_fst ctx wt _ _ rfl,
          dynX_liftReE_caseOpt_of_qFree_scrut_none ctx wt _ _ _ rfl rfl]
        dsimp only [Expr.eval, Expr.v0, Expr.v3, env_get_zero, env_get_succ]
        set trVal := trE.eval ρ; set qbVal := qBE.eval ρ
        have hopt : ∀ {α : Type} (o : Option α) (f : α → ℕ) (B : ℕ),
            (∀ a, o = some a → f a ≤ B) → Option.elim o 0 f ≤ B :=
          fun o _ B h => by cases o with | none => exact Nat.zero_le B | some a => exact h a rfl
        refine hopt _ _ _ fun ent _ => ?_
        let tRr : Ty ASig := recvResultT (ℓ := ℓ) (Pt := Pt)
        let tAcc : Ty ASig := .prod .nat (.prod .nat (.opt PlainT))
        let tTop1 : Ty ASig := .prod (kemTrackT ℓ Pt) (.prod .bool .nat)
        let tTop0 : Ty ASig := .prod .bool (.prod (.opt .nat) (.prod (.opt tRr) (kemTrackT ℓ Pt)))
        let Γ2 : List (Ty ASig) := kemSentEntryT ℓ Pt :: tTop1 :: .nat :: tAcc :: tRr :: tTop0 :: Γ
        let ρ2 : Env Γ2 := Env.cons (t := kemSentEntryT ℓ Pt) ent (Env.cons (t := tTop1) (trVal, (qbVal, jVal))
          (Env.cons (t := .nat) jVal (Env.cons (t := tAcc) accVal (Env.cons (t := tRr) (.inr accVal : tRr.denote)
            (Env.cons (t := tTop0) (qbVal, (some jVal, (some (.inr accVal : tRr.denote), trVal))) ρ)))))
        refine (dynX_liftReE_caseOpt_of_qFree_branches ctx wt _ _ _
          (ctx.qFree_of_pure _ rfl rfl) (ctx.qFree_of_pure _ rfl rfl) ρ2).trans
          ((dynX_liftReE_snd_le ctx wt _ ρ2).trans ((dynX_liftReE_snd_le ctx wt _ ρ2).trans ?_))
        let eRecvIn : Expr AOps Γ2 (.prod (B 32) (.prod U64 (B 32))) :=
          .pair (.ite (.fst (.snd .v1)) (.snd (.fst (.snd (.snd (.fst .v1))))) (.fst (.fst (.snd (.snd (.fst .v1))))))
            (.pair (.fst (.fst .v0)) (b64Take48ToB32E (.snd (.fst .v0))))
        exact dynX_spqrOp_of_len_le ctx wt hwt .spqrBraidRecv eRecvIn (ctx.qFree_of_pure _ rfl rfl) ρ2
          ⟨trivial, trivial, trivial⟩ (L := 2 ^ 20 + 64 + 865) (B := 2 ^ 25) (by
            change (aEnc ℓ Pt (.bytes 32) (eRecvIn.eval ρ2).1 ++ (BitCodec.encode (eRecvIn.eval ρ2).2.1 ++ aEnc ℓ Pt (.bytes 32) (eRecvIn.eval ρ2).2.2)).length ≤ _
            rw [List.length_append, List.length_append, encode_bv_length]
            have hstLen : (aEnc ℓ Pt (.bytes 32) (eRecvIn.eval ρ2).1).length ≤ 2 ^ 20 := by
              dsimp only [eRecvIn, ρ2, Expr.eval, Expr.v1, env_get_zero, env_get_succ]
              cases qbVal <;> [exact htrInv.1; exact htrInv.2.1]
            have hsufLen : (aEnc ℓ Pt (.bytes 32) (eRecvIn.eval ρ2).2.2).length ≤ 865 := by
              have h9 := aEnc_bytes_length ℓ Pt 32 (eRecvIn.eval ρ2).2.2
              have htk : (AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, (0#32, ent.1.2))).length ≤ 96 := List.length_take_le 96 _
              have hdrop : ((eRecvIn.eval ρ2).2.2).length ≤ 96 := by
                change ((AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, (0#32, ent.1.2))).drop 3).length ≤ 96
                rw [List.length_drop]; omega
              omega
            omega) rfl rfl (by decide)

private def isPureComp {S : Sig} {O : Ops S} {ι₀ ι' : Type} {T₀ : OracleSpec ι₀}
    {T' : OracleSpec ι'} {I : Iface S T₀} (tbl : OpQTbl O T') :
    ∀ {Γ : List (Ty S)} {t : Ty S}, Comp O I Γ t → Bool
  | _, _, .ret e => qFree tbl e
  | _, _, .bind c k => isPureComp tbl c && isPureComp tbl k
  | _, _, .ite b c d => qFree tbl b && isPureComp tbl c && isPureComp tbl d
  | _, _, _ => false

private theorem noQueriesC_liftReC_of_isPureComp (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam) :
    ∀ {Γ : List (Ty ASig)} {t : Ty ASig} (c : Comp AOps (withAtomicSmp ctx.I₀) Γ t),
      isPureComp ctx.tbl c = true → noQueriesC (ctx.liftReC c) = true
  | _, _, .ret e, h => by rw [SpkLiftCtx.liftReC_ret, ctx.liftReE_of_qFree e h]; rfl
  | _, _, .bind c k, h => by
      obtain ⟨hc, hk⟩ := Bool.and_eq_true_iff.mp h
      change noQueriesC (.bind (ctx.liftReC c) (ctx.liftReC k)) = true
      dsimp only [noQueriesC]; rw [noQueriesC_liftReC_of_isPureComp ctx c hc, noQueriesC_liftReC_of_isPureComp ctx k hk]; rfl
  | _, _, .ite b c d, h => by
      obtain ⟨⟨hb, hc⟩, hd⟩ := (Bool.and_eq_true_iff.mp h).imp_left Bool.and_eq_true_iff.mp
      have hre : ctx.liftReC (.ite b c d) = .ite b (ctx.liftReC c) (ctx.liftReC d) := by
        obtain ⟨_, hr⟩ := liftReC_of_eq ctx (.ite b c d) (.ite b (liftC _ _ _ _ c) (liftC _ _ _ _ d))
          (by dsimp only [liftC, guardQ]; simp only [hb, ↓reduceIte])
        exact hr
      rw [hre]; dsimp only [noQueriesC]
      rw [noQueriesC_liftReC_of_isPureComp ctx c hc, noQueriesC_liftReC_of_isPureComp ctx d hd]; rfl
  | _, _, .sample _ _, h | _, _, .query _ _, h | _, _, .caseOpt _ _ _, h | _, _, .caseSum _ _ _, h
  | _, _, .iter _ _ _, h | _, _, .findM _ _ _, h | _, _, .anyM _ _ _, h | _, _, .mapM _ _ _, h
  | _, _, .consumeFirstM _ _ _ _, h | _, _, .foldM _ _ _ _, h => Bool.noConfusion h

private theorem noQueriesC_drCrArmC (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam) (q : ℕ) :
    noQueriesC (ctx.liftReC (embedAtomicSmp ctx.I₀ (liftCompCoins (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
      (drCrArmC (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT) (encT := encT)
        (I := coinE2EIface (coinOnlyIface ℓ Pt)) q (.fst (.v0 : Expr _ [.prod (e2eGsTy ℓ) .bool] _)) (.snd .v0))))) = true := by
  let tCrE : Ty (e2eSig ℓ) := .prod (e2eGsTy ℓ) .bool; let Γ1 : List (Ty (e2eSig ℓ)) := [tCrE, tCrE]
  have hopRef : isOpFreeE (orE (e2eGsWin (.fst (.v0 : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ1 _)))
      (orE (.not (e2eCorrAllowedE q (.fst .v0) (.snd .v0)))
        (orE (e2eInWindowE (.fst .v0) (.snd .v0)) (.not (e2eCorrOKE (.fst .v0) (.snd .v0)))))) = true := by
    simp only [e2eCorrAllowedE, e2eInWindowE, e2eCorrOKE, e2eGsWin, e2eGsChall, e2eGsTrans, e2eGsEpoch,
      e2eRecPos, e2eRecComp, CryptoGames.SM.sendsInE, CryptoGames.SM.posSender, otherE, boolEq, orE,
      pGet, isOpFreeE, Expr.v0, Expr.v1]; rfl
  have hopElse : isOpFreeE (Expr.pair (O := e2eOps ℓ zeroPqxdhPrims C K decT encT) (Γ := Γ1)
      (smRCorrE (stT := .base .ghostSt) (.some (pGet (e2eGsSt (.fst .v0)) (.snd .v0))))
      (e2eAfterCorrAllowedE (.fst .v0) (.snd .v0))) = true := by
    dsimp only [isOpFreeE]; rw [isOpFreeE_e2eAfterCorrAllowedE _ _ rfl rfl]
    simp only [smRCorrE, pGet, e2eGsSt, isOpFreeE, Expr.v0]; rfl
  have hqRef := ctx.qFree_of_pure _ (noPtEqE_liftExpr _) (spkPureOnlyE_liftExpr_of_isOpFreeE _ hopRef)
  have hqElse := ctx.qFree_of_pure _ (noPtEqE_liftExpr _) (spkPureOnlyE_liftExpr_of_isOpFreeE _ hopElse)
  apply noQueriesC_liftReC_of_isPureComp ctx; dsimp only [drCrArmC, liftCompCoins, embedAtomicSmp, isPureComp]
  rw [hqRef, hqElse]; rfl

include hfin hM hdr hwt in
private theorem dynF_hop2SendPreArm
    {q done : ℕ} (isChall : Bool) (hd : done < q) (h2qFit : Fits w (2 * q + 32))
    (h2q144 : 2 * q + 32 ≤ 2 ^ 144) {Γ : List (Ty ASig)} {a : Ty ASig}
    {P : Env Γ → Prop} (argE : Expr AOps Γ a)
    (preC : Comp AOps (coinOnlyIface ℓ Pt) [a] (.opt (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod PlainT BV512))))
    (packE : Expr AOps (.opt (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod PlainT BV512)) :: a :: Γ)
      (.prod (hop2HaltedStTy ℓ Pt) (.prod .bool (.opt (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod PlainT BV512))))))
    (hqArg : qFree hctx.base.tbl argE = true) (hqPack : qFree hctx.base.tbl packE = true)
    (hnoPre : noPtEqC (embedAtomicSmp hctx.base.I₀ preC) = true)
    {P0 : a.denote → Prop} {Bpre : ℕ}
    (hPreOK : hctx.base.OK (fun ρ0 => P0 (ρ0.get .zero)) (embedAtomicSmp hctx.base.I₀ preC)
      (fun _ opt => ∀ v, opt = some v → Hop2GsMidSendInv ℓ Pt done v.1) Bpre)
    (hBpre : Bpre / 1024 ≤ 2 ^ 24)
    (hArg : ∀ ρ, P ρ → P0 (argE.eval ρ))
    (hPack : ∀ ρ opt, P ρ → (∀ v, opt = some v → Hop2GsMidSendInv ℓ Pt done v.1) →
      Hop2CoreInv ℓ Pt done (packE.eval (.cons opt (.cons (argE.eval ρ) ρ))).1 ∧
      (packE.eval (.cons opt (.cons (argE.eval ρ) ρ))).2.2 = opt) :
    DynF hctx.base hctx.ptEqTag? wt P
      (.bind (.ret argE)
        (.bind (M.embedCoin (wk1Comp preC))
          (.bind (.ret packE) (wk1Comp (hop2SendAfterPreTrackC C K Dh encPt encT decT lam M q isChall)))))
      (16 * ℓ + 418000000) := by
  refine dynF_bind_qFree argE _ hqArg ?_
  rw [hM.embedCoin_eq, embedAtomicSmp_wk1Comp]
  refine dynF_mono (dynF_bind
    (Q := fun _ opt => ∀ v, opt = some v → Hop2GsMidSendInv ℓ Pt done v.1)
    (Bk := 16 * ℓ + 401000000)
    (dynF_wk1Comp (P₀ := P0) _ (dynF_of_noPtEq hnoPre (dynF_mono (dynF_of_ctx_ok_div hfin (by decide) hwt hPreOK hBpre)
      (fun ρ0 h => by cases ρ0 with | cons _ _ => exact h) le_rfl))
      fun ρ1 ⟨hp, harg⟩ => by
        rcases ρ1 with _ | ⟨x, ρ0⟩; simp only [envHd, envTl] at hp harg ⊢
        rw [harg]; exact hArg ρ0 hp)
    (fun ρ1 ⟨hp, harg⟩ hρ1 opt hopt => by
      rcases ρ1 with _ | ⟨x, ρ0⟩
      let ξ : ∀ ⦃u⦄, Var [a] u → Var (a :: Γ) u := fun ⦃_⦄ v => wk1Ren v
      have h1 : unqueryPtEqC hctx.ptEqTag? (hctx.base.liftReC (wk1Comp (Γ := Γ) (embedAtomicSmp hctx.base.I₀ preC))) =
          (hctx.base.liftReC (embedAtomicSmp hctx.base.I₀ preC)).renameM ξ := by
        rw [wk1Comp_eq_renameM, hctx.base.liftReC_renameM, unqueryPtEqC_renameM_eq,
          liftUqC_of_noPtEq hctx _ hnoPre]
      rw [h1, wireEval_renameM _ ξ (.cons x .nil) _ (fun _ v => by
        cases v with | zero => rfl | succ u => exact nomatch u)] at hopt
      exact hPreOK.post (.cons x .nil) (by
        simp only [env_get_zero, envHd, envTl] at hp harg ⊢; rw [harg]; exact hArg ρ0 hp)
        ⟨hρ1.1, trivial⟩ opt hopt)
    (dynF_bind_qFree packE _ hqPack (dynF_wk1Comp
      (P₀ := fun x : (hop2HaltedStTy ℓ Pt).denote × (Bool × Option ((liftTy (Pt := Pt) (e2eGsTy ℓ)).denote × (PlainT.denote × BitVec 512))) =>
        Hop2CoreInv ℓ Pt done x.1 ∧ ∀ v, x.2.2 = some v → Hop2GsMidSendInv ℓ Pt done v.1) _
      (dynF_hop2SendAfterPreTrackC hctx hfin hM hdr wt hwt isChall hd h2qFit h2q144)
      fun ρ3 ⟨⟨⟨hp, harg⟩, hmid⟩, hpack⟩ => by
        rcases ρ3 with _ | ⟨_, _ | ⟨opt0, _ | ⟨x, ρ0⟩⟩⟩
        simp only [envHd, envTl] at hp harg hmid hpack ⊢
        rw [hpack, harg]; obtain ⟨hc, ho⟩ := hPack ρ0 opt0 hp hmid
        exact ⟨hc, fun v hv => hmid v (ho ▸ hv)⟩))) (fun _ h => h) (by omega)

include hfin hM hdr hrecv hwt in
private theorem hop2StepTrackC_wt_dyn_le
    {q qep k rem n : ℕ} (hℓ : ℓ < 10 ^ 6) (hk : k < 16) (hrem : rem < q)
    (h2qFit : Fits w (2 * q + 32)) (h2q144 : 2 * q + 32 ≤ 2 ^ 144)
    (hWireFit : Fits w (4096 * n + 512 * ℓ + 2 ^ 24))
    (hqepFit : Fits w (qep + 2)) (hnFit : Fits w n)
    (t : (SessG ℓ).Domain) (ht : (BitCodec.encode t).length ≤ n)
    (s : (hop2HaltedStTy ℓ Pt).denote) (hR : Hop2Reach ℓ w Pt q (rem + 1) s) :
    dynX hctx.base.A (wtSite wt)
      (hctx.liftUqC (hop2StepTrackC C K Dh encPt encT decT lam M q qep k))
      (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ≤
      4 * n + 16 * ℓ + 775000000 := by
  let done := q - (rem + 1)
  have hd : done < q := by dsimp only [done]; omega
  have hqenc := valFitsW_smQT Pt hctx.base.hw64 hℓ hnFit t ht
  let Bstep : ℕ := 4 * n + 16 * ℓ + 775000000
  have hFull := Computational.Proofs.WordRAM.Session.SpkHop2StepTrackSOK.ok_hop2StepTrackC hctx hM
    hdr hrecv hℓ hk hrem h2qFit h2q144 hWireFit hqepFit hnFit t ht
    (P := fun ρ => Hop2Reach ℓ w Pt q (rem + 1) (ρ.get .zero) ∧ ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t)
    (fun _ h => h)
  have hStepD : DynF hctx.base hctx.ptEqTag? wt
      (fun ρ => Hop2Reach ℓ w Pt q (rem + 1) (ρ.get .zero) ∧ ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t)
      (hop2StepTrackC C K Dh encPt encT decT lam M q qep k) Bstep := by
    unfold hop2StepTrackC
    refine dynF_caseSum_qFree .v1 _ _ rfl ?armTr ?rest1
    case armTr =>
      refine dynF_mono (dynF_hop2SendPreArm (P0 := fun x => Hop2GsCoreInv ℓ Pt done x.1)
        hctx hfin hM hdr wt hwt false hd h2qFit h2q144 _ _ _ rfl rfl
        (by dsimp only [trPreE2EC, liftCompCoins, embedAtomicSmp, noPtEqC]; rw [noPtEqE_liftExpr]; rfl)
        (ok_trPreE2EC (P := fun ρ0 => Hop2GsCoreInv ℓ Pt done (ρ0.get .zero).1) hctx.base hd h2qFit hqepFit
          fun ρ0 h0 => by cases ρ0 with | cons _ _ => exact h0) (by decide)
        (fun ρ ⟨⟨hR', _⟩, _⟩ => by rcases ρ with _ | ⟨_, _ | ⟨st0, _⟩⟩; exact hR'.2.1)
        (fun ρ _ ⟨⟨hR', _⟩, _⟩ _ => by rcases ρ with _ | ⟨_, _ | ⟨st0, _⟩⟩; exact ⟨hR'.2, rfl⟩))
        (fun _ h => h) (by dsimp only [Bstep]; omega)
    case rest1 =>
      refine dynF_caseSum_qFree .v0 _ _ rfl ?armCh ?rest2
      case armCh =>
        refine dynF_mono (dynF_hop2SendPreArm (P0 := fun x => Hop2GsCoreInv ℓ Pt done x.1)
          hctx hfin hM hdr wt hwt true hd h2qFit h2q144 _ _ _ rfl rfl
          (by dsimp only [chPreE2EC, liftCompCoins, embedAtomicSmp, noPtEqC]; rw [noPtEqE_liftExpr]; rfl)
          (ok_chPreE2EC (P := fun ρ0 => Hop2GsCoreInv ℓ Pt done (ρ0.get .zero).1) hctx.base hd h2qFit hqepFit
            fun ρ0 h0 => by cases ρ0 with | cons _ _ => exact h0) (by decide)
          (fun ρ ⟨⟨⟨hR', _⟩, _⟩, _⟩ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨st0, _⟩⟩⟩; exact hR'.2.1)
          (fun ρ _ ⟨⟨⟨hR', _⟩, _⟩, _⟩ _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨st0, _⟩⟩⟩; exact ⟨hR'.2, rfl⟩))
          (fun _ h => h) (by dsimp only [Bstep]; omega)
      case rest2 =>
        refine dynF_caseSum_qFree .v0 _ _ rfl ?armDl ?rest3
        case armDl =>
          refine dynF_bind_qFree _ _
            (hctx.base.qFree_of_pure _ (noPtEqE_findHonestWireIdxE q _ _ _ rfl rfl rfl)
              (by simp only [findHonestWireIdxE, hstWires,
                    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.eLet,
                    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.sOpPure,
                    boolEq, otherE, sessPureOp, spkPureOnlyE,
                    Computational.Proofs.WordRAM.Session.SpkSessOKLib.spkSessOpOf]; rfl))
            (dynF_bind_qFree _ _ rfl ?_)
          refine dynF_mono (dynF_bind_triv (Bk := 2 ^ 25)
            (dynF_wk1Comp (P₀ := fun x : (Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs.hop2FullStTy ℓ Pt).denote × (Bool × Bytes) =>
                Hop2GsCoreInv ℓ Pt done x.1.2.1 ∧ Hop2AuxCoreInv done x.1.2.2.1 ∧
                (aEnc ℓ Pt (.bytes 32) x.2.2).length ≤ n) _
              (dynF_hop2DlArmC hctx hfin hM hdr hrecv wt hwt n hd h2qFit h2q144 hWireFit hk)
              fun ρ5 ⟨⟨⟨⟨⟨⟨hR', hqt⟩, h1⟩, h2⟩, h3⟩, _⟩, hpack⟩ => by
                rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨p0, c0⟩, _ | ⟨r2, _ | ⟨r1, _ | ⟨st0, _ | ⟨qq, _⟩⟩⟩⟩⟩⟩⟩
                simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v4, hstBase, Env.get, envHd, envTl] at hR' hqt h1 h2 h3 hpack ⊢
                rw [hpack]; rw [h3] at h2; rw [h2] at h1
                exact ⟨hR'.2.1, hR'.2.2.1, hqenc.2.1 p0 c0 (hqt.symm.trans h1)⟩)
            (dynF_of_noPtEq (by
              show noPtEqC (Comp.ret (I := withAtomicSmp hctx.base.I₀) _) = true
              dsimp only [hstMk, hstTr, hstWires, noPtEqC, noPtEqE]
              rw [noPtEqE_kemOnDeliverPostAtomicE _ _ _ _ _ rfl rfl rfl rfl]; rfl)
              fun ρ6 ⟨⟨⟨⟨⟨⟨hR', _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ _ _ => by
                rw [unqueryPtEqC_none, SpkLiftCtx.liftReC_ret]
                refine (dynX_liftReE_pair_of_qFree_left hctx.base wt _ _ rfl ρ6).trans
                  ((dynX_liftReE_pair_of_qFree_left hctx.base wt _ _ rfl ρ6).trans
                    ((dynX_liftReE_pair_of_qFree_right hctx.base wt _ _ rfl ρ6).trans ?_))
                exact dynX_kemOnDeliverPostAtomicE_le hctx.base wt hwt (done := done) _ _ _ _ rfl rfl rfl rfl ρ6 (by
                  rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨st0, _⟩⟩⟩⟩⟩⟩⟩; exact hR'.2.2.2.1)))
            (fun _ h => h) (by dsimp only [Bstep]; omega)
        case rest3 =>
          refine dynF_caseSum_qFree .v0 _ _ rfl ?armIj ?armCr
          case armIj =>
            refine dynF_bind_qFree _ _ rfl (dynF_mono (dynF_bind_triv (Bk := 0)
              (dynF_wk1Comp (P₀ := fun x : (Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs.hop2FullStTy ℓ Pt).denote × (Bool × Bytes) =>
                  Hop2GsCoreInv ℓ Pt done x.1.2.1 ∧ Hop2AuxCoreInv done x.1.2.2.1 ∧
                  (aEnc ℓ Pt (.bytes 32) x.2.2).length ≤ n) _
                (dynF_hop2IjArmC hctx hfin hM hdr hrecv wt hwt n hd h2qFit h2q144 hWireFit hk)
                fun ρ5 ⟨⟨⟨⟨⟨⟨hR', hqt⟩, h1⟩, h2⟩, h3⟩, h4⟩, hpack⟩ => by
                  rcases ρ5 with _ | ⟨_, _ | ⟨⟨p0, c0⟩, _ | ⟨r3, _ | ⟨r2, _ | ⟨r1, _ | ⟨st0, _ | ⟨qq, _⟩⟩⟩⟩⟩⟩⟩
                  simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v4, hstBase, Env.get, envHd, envTl] at hR' hqt h1 h2 h3 h4 hpack ⊢
                  rw [hpack]; rw [h4] at h3; rw [h3] at h2; rw [h2] at h1
                  exact ⟨hR'.2.1, hR'.2.2.1, hqenc.2.2 p0 c0 (hqt.symm.trans h1)⟩)
              (dynF_of_qFree _ rfl)) (fun _ h => h) (by dsimp only [Bstep]; omega))
          case armCr =>
            refine dynF_bind_qFree _ _ rfl ?_
            rw [hM.embedCoin_eq, embedAtomicSmp_wk1Comp]
            have hnoCr : noPtEqC (embedAtomicSmp hctx.base.I₀ (liftCompCoins (C := C) (K := K) (Dh := Dh)
                (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
                (drCrArmC (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT) (encT := encT)
                  (I := coinE2EIface (coinOnlyIface ℓ Pt)) (Γ := [.prod (e2eGsTy ℓ) .bool])
                  q (.fst .v0) (.snd .v0)))) = true := by
              dsimp only [drCrArmC, liftCompCoins, embedAtomicSmp, noPtEqC]
              rw [noPtEqE_liftExpr, noPtEqE_liftExpr, noPtEqE_liftExpr, noPtEqE_liftExpr]; rfl
            refine dynF_mono (dynF_bind_triv
              (dynF_wk1Comp (P₀ := fun _ => True) _ (dynF_of_noPtEq hnoCr (dynF_of_noQueries _ (by
                rw [unqueryPtEqC_none]; exact noQueriesC_drCrArmC hctx.base q))) fun _ _ => trivial)
              (dynF_of_qFree _ rfl)) (fun _ h => h) (by dsimp only [Bstep]; omega)
  exact hStepD (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ⟨hR, rfl⟩
    ⟨hR.1, hqenc.1, trivial⟩ (hFull.fits _ ⟨hR, rfl⟩ ⟨hR.1, hqenc.1, trivial⟩)

end Hop2StepEnv

/-! ## §4. `dynPatch` Transport & Unconditionally Closed Slice `s1` Specs (`#25`–`#29` + `spkLeakRedU`) -/

section ClosedS1Priv

variable {n_red qep q : ℕ}

local notation "S1L" => pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
local notation "BaseF" hWin:arg =>
  sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w (pos_of_ramWordWindow hWin)
local notation "BaseA" => sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam
local notation "BaseLift" R:arg => liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) R
local notation "BaseWt" hWin:arg bPrim:arg => fun q' =>
  wtStageExtra (G := PtPrfG Pt) w bPrim 512 (Computational.Proofs.ReductionDsl.OpQuery.WireBij.toQ
    (sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w (pos_of_ramWordWindow hWin) (extractPtPrfBaseWireBij ℓ Pt)) (Sigma.fst q') (Sigma.snd q'))
local notation "CoinF" hWin:arg => sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
local notation "CoinA" => sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam
local notation "CoinLift" R:arg => liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R
local notation "CoinWt" hWin:arg bPrim:arg => fun q' =>
  primCallWords w bPrim (Computational.Proofs.ReductionDsl.OpQuery.WireBij.toQ
    (sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)) (Sigma.fst q') (Sigma.snd q')) - 512

private def noIdPairLetE_s1 {O : Ops (atomicSig ℓ Pt)} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} → Expr O Γ t → Bool
  | _, _, .pair a b => noIdPairLetE_s1 a && noIdPairLetE_s1 b
  | _, _, .fst a => noIdPairLetE_s1 a
  | _, _, .letE a b => (patchIdPairExpr a).isNone && noIdPairLetE_s1 a && noIdPairLetE_s1 b
  | _, _, _ => true

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem instDynExpr_patchIdsInExpr_of_noIdPairLet_s1 {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) (idA idB : IdentityKey) {Γ t} (e : Expr O Γ t)
    (h : noIdPairLetE_s1 e = true) : instDynExpr L idA idB (patchIdsInExpr e) = e := by
  induction e with
  | pair a b iha ihb =>
    simp only [noIdPairLetE_s1, Bool.and_eq_true] at h
    simp only [patchIdsInExpr, instDynExpr, iha h.1, ihb h.2]
  | fst a iha =>
    simp only [noIdPairLetE_s1] at h; simp only [patchIdsInExpr, instDynExpr, iha h]
  | letE a b iha ihb =>
    simp only [noIdPairLetE_s1, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    simp only [patchIdsInExpr, h.1.1, instDynExpr, iha h.1.2, ihb h.2]
  | _ => exact instDynExpr_liftStaticE L idA idB _

omit [BitCodec Pt] in
private theorem instDynComp_patch_spkInitHaltedC_s1 (idA idB : IdentityKey) :
    instDynComp S1L idA idB
      (patchIdsInComp (spkInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT
        defaultIdKey defaultIdKey lam)) =
      spkInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam := by
  dsimp only [spkInitHaltedC, atomicDraw256, liftTy, wk1Expr, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
    Expr.v4, Expr.v5, patchIdsInComp, patchIdsInExpr, patchIdPairExpr, patchIdPairFst,
    patchIdPairBound, liftStaticC, liftStaticE, instDynComp, instDynExpr]
  rw [instDynExpr_patchIdsInExpr_of_noIdPairLet_s1 _ idA idB _ rfl]
  dsimp only [spkInitGsE2EE, spkInitAliceE2EE, initFixedSpkBobE, eLet, idKeyPairLitE, idKeyLitE,
    liftExpr, renExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, patchIdsInExpr,
    patchIdPairExpr, patchIdPairFst, patchIdPairBound, instDynExpr, dynIdKeyE]
  rw [instDynExpr_patchIdsInExpr_of_noIdPairLet_s1 _ idA idB _ rfl]
  repeat rw [instDynExpr_liftStaticE]
  rfl

omit [BitCodec Pt] in
private theorem instDynComp_patch_hop2InitBodyTrackC_s1 (idA idB : IdentityKey) (k : ℕ) :
    instDynComp S1L idA idB
      (patchIdsInComp (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT
        defaultIdKey defaultIdKey lam k)) =
      hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k := by
  cases k <;> {
    dsimp only [hop2InitBodyTrackC, drawBoolCoin, draw256Coin, atomicDraw256, liftTy, stMk, hstMk,
      hop2InitGsE2EE, hop2InitAliceE2EE, initFixedSpkBobE, eLet, idKeyPairLitE, idKeyLitE, liftExpr,
      renExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, wk1Expr,
      patchIdsInComp, patchIdsInExpr, patchIdPairExpr, patchIdPairFst, patchIdPairBound,
      liftStaticC, liftStaticE, instDynComp, instDynExpr, dynIdKeyE]
    repeat rw [instDynExpr_patchIdsInExpr_of_noIdPairLet_s1 _ idA idB _ rfl]
    repeat rw [instDynExpr_liftStaticE]
    rfl
  }

omit [BitCodec Pt] in
private theorem instDynComp_patch_hop2InitPrfTrackC_s1 (idA idB : IdentityKey) (k : ℕ) :
    instDynComp S1L idA idB
      (patchIdsInComp (hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT
        defaultIdKey defaultIdKey lam k)) =
      hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k := by
  cases k <;> {
    dsimp only [hop2InitPrfTrackC, compCoinToPrf, wk1Comp,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp,
      drawBoolCoin, draw256Coin, atomicDraw256, liftTy, hop2InitBodyTrackC, stMk, hstMk,
      hop2InitGsE2EE, hop2InitAliceE2EE, initFixedSpkBobE, eLet, idKeyPairLitE, idKeyLitE, liftExpr,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, wk1Expr, Comp.renameM, renExpr,
      patchIdsInComp, patchIdsInExpr, patchIdPairExpr, patchIdPairFst, patchIdPairBound,
      liftStaticC, liftStaticE, instDynComp, instDynExpr, dynIdKeyE]
    repeat rw [instDynExpr_patchIdsInExpr_of_noIdPairLet_s1 _ idA idB _ rfl]
    repeat rw [instDynExpr_liftStaticE]
    rfl
  }

private theorem wireEval_dynPatchInit_eq_s1 (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hPure : ∀ p : AtomicPureOp,
      qFree ctx.tbl ((S1L).mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    (hFinAll : GsuppFiniteAll ctx.J_rs ctx.A) {rIn : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction AOps (withAtomicSmp ctx.I₀) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool)
    (init₁ : Comp AOps (withAtomicSmp ctx.I₀) [rIn] (.prod .unit R₀.σ))
    (idA' idB' : IdentityKey) (x₀ : rIn.denote)
    (hInst : instDynComp S1L idA' idB' (patchIdsInComp R₀.init) = init₁) :
    wireEval (ctx.liftReC (dynPatchInitOnlyRed S1L R₀).init) (.cons ((idA', idB'), x₀) .nil) =
      wireEval (ctx.liftReC init₁) (.cons x₀ .nil) := by
  have htr := (elimDyn_liftC_patchIdsInComp_transfer (w := w) ctx.I₀ ctx.Emb ctx.tbl hPure
    ctx.stbl ctx.hbad ctx.f ctx.A hFinAll (wtSite fun _ => 0) idA' idB' R₀.init (.cons x₀ .nil)).1
  rw [hInst] at htr
  let hno0 := noSamp_liftC_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt
    ctx.hbad (elimDynComp S1L (patchIdsInComp R₀.init))
  let ce := reSampC ctx.f (dropSamplePtC (liftC (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl
    (elimDynComp S1L (patchIdsInComp R₀.init))) hno0)
  let ren2₀ : ∀ ⦃u⦄, Var [rIn, IdsT ℓ Pt] u → Var [rIn, IdsT ℓ Pt, .prod (IdsT ℓ Pt) rIn] u :=
    ren2 (Γ := [.prod (IdsT ℓ Pt) rIn])
  have hren2 : ∀ {p}, reSampC ctx.f (dropSamplePtC (liftC (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl
      ctx.stbl ((elimDynComp S1L (patchIdsInComp R₀.init)).renameM ren2₀)) p) = ce.renameM ren2₀ :=
    fun {p} => by
      have h1 := liftC_renameM_eq (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl
        (elimDynComp S1L (patchIdsInComp R₀.init)) ren2₀
      revert p; rw [h1]; intro p
      exact (congrArg (reSampC ctx.f)
        (dropSamplePtC_renameM_eq (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl)
          _ hno0 ren2₀ p)).trans (reSampC_renameM_eq ctx.f _ ren2₀)
  have hDynInitEq : ctx.liftReC (dynPatchInitOnlyRed S1L R₀).init =
      .bind (.ret (.fst .v0)) (.bind (.ret (.snd .v1)) (ce.renameM ren2₀)) := by
    dsimp only [SpkLiftCtx.liftReC, dynPatchInitOnlyRed, elimDynInitOnlyRed, mkInitOnlyDynRed,
      liftC, dropSamplePtC, reSampC]
    have hf0 : ∀ {p}, reSampC ctx.f (dropSamplePtC (liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl
        ctx.stbl (Γ := [dynInTy rIn]) (.fst .v0)) p) = .ret (.fst .v0) := fun {_} => rfl
    have hs1 : ∀ {p}, reSampC ctx.f (dropSamplePtC (liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl
        ctx.stbl (Γ := [IdsT ℓ Pt, dynInTy rIn]) (.snd .v1)) p) = .ret (.snd .v1) := fun {_} => rfl
    rw [hf0, hs1, hren2]
  rw [hDynInitEq]; dsimp only [wireEval, Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ]
  simp only [pure_bind]
  exact (wireEval_renameM ce ren2₀ _ _ fun _ v => by
    rcases v with _ | ⟨_ | w'⟩ <;> first | rfl | exact nomatch w').trans htr

omit [BitCodec Pt] in
private theorem noPtEqE_elimDynExpr_liftStaticE_s1 {Γ t} (e : Expr AOps Γ t) :
    noPtEqE (elimDynExpr S1L (liftStaticE e)) = noPtEqE e := by
  have hc := elimDynComp_liftStaticC S1L (Comp.ret (I := coinOnlyIface ℓ Pt) e)
  have he : elimDynExpr S1L (liftStaticE e) =
      e.renameM (Computational.Proofs.WordRAM.Session.DynIdBase.wkBotVar (u := IdsT ℓ Pt) Γ) := by
    injection hc
  rw [he, noPtEqE_renameM]

omit [BitCodec Pt] in
private theorem noPtEqE_elimDyn_patchIdsInExpr_s1 :
    ∀ {Γ t} (e : Expr AOps Γ t),
      noPtEqE e = true → noPtEqE (elimDynExpr S1L (patchIdsInExpr e)) = true
  | _, _, .pair a b, h => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h; dsimp only [patchIdsInExpr, elimDynExpr, noPtEqE]
      rw [noPtEqE_elimDyn_patchIdsInExpr_s1 a ha, noPtEqE_elimDyn_patchIdsInExpr_s1 b hb]; rfl
  | _, _, .fst a, h => noPtEqE_elimDyn_patchIdsInExpr_s1 a h
  | _, _, .letE a b, h => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h; dsimp only [patchIdsInExpr]
      cases hp : patchIdPairExpr a with
      | none =>
        dsimp only [elimDynExpr, noPtEqE]
        rw [noPtEqE_elimDyn_patchIdsInExpr_s1 a ha, noPtEqE_elimDyn_patchIdsInExpr_s1 b hb]; rfl
      | some _ => cases a with
        | pair p restE => cases p with
          | pair _ _ =>
            dsimp only [patchIdPairExpr, patchIdPairFst] at hp; unfold patchIdPairBound at hp
            split at hp
            · cases hp; obtain ⟨_, hrest⟩ := Bool.and_eq_true_iff.mp ha
              dsimp only [elimDynExpr, dynIdKeyE, noPtEqE, isPtEqOp]
              rw [noPtEqE_elimDynExpr_liftStaticE_s1 restE, hrest,
                noPtEqE_elimDynExpr_liftStaticE_s1 b, hb]; rfl
            · cases hp
          | _ => cases hp
        | _ => cases hp
  | _, _, .var _, h | _, _, .unit, h | _, _, .bool _, h | _, _, .nat _, h | _, _, .none, h
  | _, _, .nil, h | _, _, .op _ _, h | _, _, .mulK _ _, h | _, _, .divK _ _, h | _, _, .modK _ _, h
  | _, _, .not _, h | _, _, .snd _, h | _, _, .inl _, h | _, _, .inr _, h | _, _, .some _, h
  | _, _, .len _, h | _, _, .tconst _, h | _, _, .add _ _, h | _, _, .sub _ _, h | _, _, .lt _ _, h
  | _, _, .eqN _ _, h | _, _, .and _ _, h | _, _, .cons _ _, h | _, _, .take _ _, h
  | _, _, .appendL _ _ _, h | _, _, .findB _ _ _, h | _, _, .anyB _ _ _, h | _, _, .mapB _ _ _, h
  | _, _, .tget _ _, h | _, _, .ite _ _ _, h | _, _, .caseOpt _ _ _, h | _, _, .caseSum _ _ _, h
  | _, _, .foldrB _ _ _ _, h | _, _, .tset _ _ _, h => by
      dsimp only [patchIdsInExpr]; rw [noPtEqE_elimDynExpr_liftStaticE_s1]; exact h

omit [BitCodec Pt] in
private theorem noPtEqC_elimDyn_patchIdsInComp_s1 {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ t} (c : Comp AOps I Γ t),
      noPtEqC c = true → noPtEqC (elimDynComp S1L (patchIdsInComp c)) = true
  | _, _, .ret e, h => noPtEqE_elimDyn_patchIdsInExpr_s1 e h
  | _, _, .bind c k, h => by
      obtain ⟨hc, hk⟩ := Bool.and_eq_true_iff.mp h; dsimp only [patchIdsInComp, elimDynComp, noPtEqC]
      rw [noPtEqC_elimDyn_patchIdsInComp_s1 c hc, noPtEqC_elimDyn_patchIdsInComp_s1 k hk]; rfl
  | _, _, .sample _ _, h | _, _, .query _ _, h | _, _, .ite _ _ _, h | _, _, .caseOpt _ _ _, h
  | _, _, .caseSum _ _ _, h | _, _, .iter _ _ _, h | _, _, .findM _ _ _, h | _, _, .anyM _ _ _, h
  | _, _, .mapM _ _ _, h | _, _, .consumeFirstM _ _ _ _, h | _, _, .foldM _ _ _ _, h => by
      dsimp only [patchIdsInComp]; rw [elimDynComp_liftStaticC, noPtEqC_renameM]; exact h

omit [BitCodec Pt] in
private theorem noPtEqC_hop2InitBodyTrackC_s1 (idA' idB' : IdentityKey) (j : ℕ) :
    noPtEqC (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA' idB' lam j) = true := by
  let Γ6 : List (Ty (atomicSig ℓ Pt)) :=
    [BV256, BV256, BV256, BV256, BV256, .bool, .prod BV256 (hop2ChallTy ℓ Pt)]
  have hno_gs : noPtEqE (wk1Expr (Γ := Γ6) (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA' idB'))) = true := by
    rw [wk1Expr_eq_renameM, noPtEqE_renameM]; exact noPtEqE_liftExpr _
  by_cases hj0 : j = 0 <;> {
    simp only [hop2InitBodyTrackC, hj0, ↓reduceIte]
    dsimp only [drawBoolCoin, draw256Coin, hstMk, stMk, auxMk, initKemTrackAtomicE,
      initV1BraidStAtomicE, eLet, sPureOp, sessPureOp, sessSpqrKemOp, sGroupOp, sessGroupOp,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, noPtEqC, noPtEqE, isPtEqOp]
    rw [hno_gs]; rfl
  }

omit [BitCodec Pt] in
private theorem noPtEqC_compCoinToPrf_s1 :
    ∀ {Γ t} (c : Comp AOps (coinOnlyIface ℓ Pt) Γ t), noPtEqC (compCoinToPrf c) = noPtEqC c
  | _, _, .ret _ | _, _, .sample _ _ => rfl
  | _, _, .query q _ => Empty.elim q
  | _, _, .bind c k => by simp only [compCoinToPrf, noPtEqC, noPtEqC_compCoinToPrf_s1 c, noPtEqC_compCoinToPrf_s1 k]
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
      simp only [compCoinToPrf, noPtEqC, noPtEqC_compCoinToPrf_s1 c, noPtEqC_compCoinToPrf_s1 d]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      simp only [compCoinToPrf, noPtEqC, noPtEqC_compCoinToPrf_s1 b]

private theorem ok_hop2InitPrfTrackC_tight_s1 (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    (idA idB : IdentityKey) (j : ℕ) :
    let hctx := hop2PtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
    hctx.OK (fun _ => True)
      (hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam j)
      (fun _ v => Hop2Reach ℓ w Pt q q v.2) (2 ^ 38) := by
  intro hctx; dsimp only [hop2InitPrfTrackC]; rw [← embedAtomicSmp_prf_eq]; dsimp only [embedAtomicSmp]
  rw [embedAtomicSmp_wk1Comp]
  have harg : ∀ {P0 : Env [BV256, BV256, BV256] → Prop},
      hctx.OK P0 (.ret (.pair .v2 (.pair .v1 .v0))) (fun _ _ => True) (2 ^ 20) :=
    fun {_} => hctx.of_noPtEqC rfl (ok_trivial20 hctx.base _ rfl rfl)
  exact (hctx.ok_bind (ok_draw256_embed hctx) (hctx.ok_bind (ok_draw256_embed hctx)
    (hctx.ok_bind harg (hctx.ok_wk1Comp (a := .prod BV256 (hop2ChallTy ℓ Pt))
      (b := .prod .unit (hop2HaltedStTy ℓ Pt)) (P := fun _ => True)
      (Q := fun _ (v : Unit × (hop2HaltedStTy ℓ Pt).denote) => Hop2Reach ℓ w Pt q q v.2) _
      (ok_hop2InitBodyTrackC_tight hctx idA idB q j) (fun _ _ => trivial) (fun _ _ _ h => h))))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by decide)

private theorem wcost_of_dyn_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} (hFin : GsuppFiniteAll I A) {W : SiteD O I} {wt : (wireSpec I).Domain → ℕ}
    (hWq : ∀ g z, 1024 * wt ⟨g, z⟩ ≤ W.q g z) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t)
    (ρ : Env Γ) {B : ℕ} (hdyn : dynX A W c ρ ≤ B) :
    WCost (fun q' y => A q'.1 q'.2 y) wt (wireEval c ρ) (B / 1024) :=
  wCost_mono_rem (wCost_of_dynX_wt hFin wt c ρ)
    ((dynX_wt_le_div hFin (by decide : 0 < 1024) hWq c ρ).trans (Nat.div_le_div_right hdyn))

private theorem s1_wEx_tot_le_hopBudget {wI wS : ℕ}
    (hI : wI ≤ n_red + 400000000) (hS : wS ≤ 4 * n_red + 791000000) :
    wI + q * wS ≤ 64 * spkHopBudgetN q qep ℓ + 4 * (q + 1) * (n_red + 1) := by
  have hbud := spkHopBudgetN_mul_64_ge q qep ℓ; nlinarith

private theorem hop2_reach_step_s1 {j k : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (withAtomicSmp hctx.base.I₀)}
    (hM : Hop2ModeCerts hctx M) (hj16 : j < 16) (hk : k < q)
    {s : (hop2HaltedStTy ℓ Pt).denote} (hR : Hop2Reach ℓ w Pt q (k + 1) s)
    {t : (SessG ℓ).Domain} (ht : (BitCodec.encode t).length ≤ n_red)
    {v : (e2eSessionCodec ℓ Pt).R.denote × (hop2HaltedStTy ℓ Pt).denote}
    (hv : v ∈ gsupp hctx.base.J_rs hctx.base.A (wireEval
      (hctx.liftUqC (hop2StepTrackC C K Dh encPt encT decT lam M q (qepClamp qep q) j))
      (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)))) :
    Hop2Reach ℓ w Pt q k v.2 := by
  obtain ⟨h2qFit, h2q144, _, _, hqepFit, hnFit⟩ := hop2_fits_bundle hWin hWRAM hℓ
  exact ((Computational.Proofs.WordRAM.Session.SpkHop2StepTrackSOK.ok_hop2StepTrackC hctx hM
    (drSimFullCerts_inst hctx.base) (hop2RecvExprCerts_inst hctx) hℓ hj16 hk h2qFit h2q144
    (hop2_wire4096_fit hWin hℓ hWRAM) hqepFit hnFit t ht
    (P := fun ρ => Hop2Reach ℓ w Pt q (k + 1) (ρ.get .zero) ∧ ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t)
    (fun _ h => h)).post (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ⟨hR, rfl⟩
    ⟨hR.1, (valFitsW_smQT Pt hWin.1 hℓ hnFit t ht).1, trivial⟩ v hv).2

private theorem hop2_step_wcost_s1 {j k : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hfin : GsuppFiniteAll hctx.base.J_rs hctx.base.A)
    {M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (withAtomicSmp hctx.base.I₀)}
    (hM : Hop2ModeCerts hctx M) (wt : (wireSpec hctx.base.J_rs).Domain → ℕ)
    (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ hctx.base.W.q g x)
    (hj16 : j < 16) (hk : k < q) (gq : (SessG ℓ).Domain) (hgq : (BitCodec.encode gq).length ≤ n_red)
    (s : (hop2HaltedStTy ℓ Pt).denote) (hR : Hop2Reach ℓ w Pt q (k + 1) s) :
    WCost (fun q' y => hctx.base.A q'.1 q'.2 y) wt
      (wireEval (hctx.liftUqC (hop2StepTrackC C K Dh encPt encT decT lam M q (qepClamp qep q) j))
        (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil)))
      (4 * n_red + 16 * ℓ + 775000000) := by
  obtain ⟨h2qFit, h2q144, _, _, hqepFit, hnFit⟩ := hop2_fits_bundle hWin hWRAM hℓ
  exact wCost_mono_rem (wCost_of_dynX_wt hfin wt _ _)
    (hop2StepTrackC_wt_dyn_le hctx hfin hM (drSimFullCerts_inst hctx.base) (hop2RecvExprCerts_inst hctx)
      wt hwt hℓ hj16 hk h2qFit h2q144 (hop2_wire4096_fit hWin hℓ hWRAM) hqepFit hnFit gq hgq s hR)

private theorem dynCoinTight_s1Spec_closed_budget [Inhabited Pt] {ansSess : (SessG ℓ).Domain → ℕ}
    (hLaw : LawfulBitCodec Pt) (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hAnsSess : ∀ gq, sessGameAnsBudget ℓ qep gq ≤ ansSess gq)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbPrimLo : ∀ pq, sessAllPrimCap ℓ pq.1 ≤ bPrim pq) (hbPrimHi : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1)
    (R : CostedReduction AOps (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) (dynInTy (.prod BV256 BV256)) .unit .bool .bool)
    (hOps : RedOps (fun o => sessOkOpB o = true) R) (hSz : R.size ≤ 2 ^ 25)
    (hcI : R.init.cost ≤ 2 ^ 29 * (q + 1)) (hcS : R.handle.cost ≤ 2 ^ 29 * (q + 1)) (hcF : R.finish.cost ≤ 2 ^ 22 * (q + 1))
    (hRun : SessCoinTightRuntimeBounds n_red q hLaw hWin R)
    (hHon : ∀ x fuel gq s, fuel < q → (BitCodec.encode gq).length ≤ n_red →
      hRun.Reach x (fuel + 1) s → ValFitsW w (aEnc ℓ Pt) R.σ s →
      ∀ v ∈ gsupp (reSampI _ (CoinF hWin)) CoinA
        (wireEval (reSampR (CoinF hWin) (CoinLift R)).handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))),
        SessHonestAns (sessRefuseCtCap ℓ) w gq ((e2eSessionCodec ℓ Pt).rdec gq v.1))
    (hOpSmp : (CoinLift R).totalQueries (wOpSamp (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt)) (fun _ => 0) q ≤ ratchetCostBudgetN q (qep + 1))
    (T : MainSecurity.OracleRAMTransducer)
    (hT : T = compileSessCoinBase w (mkSpkSessCoinParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red q R) R)
    (hReg : 6 ≤ T.r ∧ T.r ≤ 256) (hStat : SessStaticOK T) :
    SessCoin1Spec ℓ Pt (SessG ℓ) ansSess n_red ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256)) w n_red q
      (ratchetCostBudgetN q (qep + 1)) (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red) T
      (fun _ => True) (SessHonestAns (sessRefuseCtCap ℓ) w) bPrim := by
  have hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by
    obtain ⟨k, hk, hEqP⟩ := hPtFixed; exact fun p => (hEqP p).trans_le hk
  obtain ⟨wExI, wExS, wExF, hwTot, hwEx, hwF⟩ := sessCoinTight_extraWords_of_runtime (qep := qep) hLaw hWin hℓ R hRun bPrim hbPrimHi
  have hPh := sessCoinTight_s1Phases_budget (qep := qep) (c_map := ratchetCostBudgetN q (qep + 1))
    hLaw hPtFixed hWin hℓ hAnsSess hWRAM (spkFlatInputTy2048_dynInTy_prod_bv256 ℓ w n_red Pt hWin.2)
    R hOps hSz hcI hcS hcF (SessHonestAns (sessRefuseCtCap ℓ) w) hRun hHon hOpSmp bPrim
    (shortAnsNonemptyAt_sessAllPrimCap hPt512 bPrim hbPrimLo) hbPrimHi (wExI := wExI) (wExS := wExS) (wExF := wExF) hwTot hwEx hwF
  dsimp only at hPh; rw [← hT] at hPh; exact ⟨hReg.1, hReg.2, hStat.1, hStat.2, hPh⟩

section S1ExtraHelpers

variable (hLaw : LawfulBitCodec Pt) (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
  (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
  (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
  (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) (hbPrimHi : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1)

section S1SpkLeakWireIrred
attribute [local irreducible] wireEval

private theorem s1_spkLeak_transfer_init (q' : ℕ)
    (init_id : IdentityKey → IdentityKey → Comp AOps (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) [BV256] (.prod .unit (spkHaltedStTy ℓ Pt)))
    (hdl₀ : Comp AOps (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) [spkHaltedStTy ℓ Pt, (e2eSessionCodec ℓ Pt).Q] (.prod (e2eSessionCodec ℓ Pt).R (spkHaltedStTy ℓ Pt)))
    (fin₀ : Comp AOps (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) [spkHaltedStTy ℓ Pt, .bool] .bool)
    (a b : IdentityKey) (x : BitVec 256)
    (hInst : instDynComp S1L a b (patchIdsInComp (init_id defaultIdKey defaultIdKey)) = init_id a b)
    (hInitC : (spkCtx ℓ w Pt hLaw hWin hPt768 (e0_capFit ℓ w hWin.1 hℓ) C K Dh encPt encT decT lam).OK
      (fun ρ => ρ.get .zero = x) (init_id a b) (fun _ v => SpkLeakReach ℓ Pt w q' x q' v.2) (spkSessXI ℓ q' n_red)) :
    dynX (spkCtx ℓ w Pt hLaw hWin hPt768 (e0_capFit ℓ w hWin.1 hℓ) C K Dh encPt encT decT lam).A
      (spkCtx ℓ w Pt hLaw hWin hPt768 (e0_capFit ℓ w hWin.1 hℓ) C K Dh encPt encT decT lam).W
      (reSampR (BaseF hWin) (BaseLift (dynPatchInitOnlyRed S1L
        { σ := spkHaltedStTy ℓ Pt, init := init_id defaultIdKey defaultIdKey, handle := hdl₀, finish := fin₀ }))).init
      (.cons ((a, b), x) .nil) ≤ spkSessXI ℓ q' n_red ∧
    ∀ v ∈ gsupp (spkCtx ℓ w Pt hLaw hWin hPt768 (e0_capFit ℓ w hWin.1 hℓ) C K Dh encPt encT decT lam).J_rs
        (spkCtx ℓ w Pt hLaw hWin hPt768 (e0_capFit ℓ w hWin.1 hℓ) C K Dh encPt encT decT lam).A
        (wireEval (reSampR (BaseF hWin) (BaseLift (dynPatchInitOnlyRed S1L
          { σ := spkHaltedStTy ℓ Pt, init := init_id defaultIdKey defaultIdKey, handle := hdl₀, finish := fin₀ }))).init
          (.cons ((a, b), x) .nil)),
      SpkLeakReach ℓ Pt w q' x q' v.2 := by
  let ctx := spkCtx ℓ w Pt hLaw hWin hPt768 (e0_capFit ℓ w hWin.1 hℓ) C K Dh encPt encT decT lam
  have hFinAll : GsuppFiniteAll ctx.J_rs ctx.A :=
    fun {α} => sessBasePtPrf_gsuppFiniteAll_tight (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (α := α) hLaw w (pos_of_ramWordWindow hWin)
  have hX0 : ValFitsW w (aEnc ℓ Pt) BV256 x := e0_bv256_fit ℓ w Pt hWin.1 x
  have h := spkTight_transfer_init n_red q' hWin ctx.I₀ ctx.Emb ctx.tbl ctx.stbl (fun _ => rfl) ctx.hbad
    ctx.f ctx.A hFinAll ctx.W (fun z => e0_bv256_fit ℓ w Pt hWin.1 z)
    { σ := spkHaltedStTy ℓ Pt, init := init_id defaultIdKey defaultIdKey, handle := hdl₀, finish := fin₀ }
    (init_id a b) a b x hInst
    (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) _)
    (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) _)
    (SpkLeakReach ℓ Pt w q' x) (hInitC.fits (.cons x .nil) rfl ⟨hX0, trivial⟩)
    (hInitC.dyn (.cons x .nil) rfl ⟨hX0, trivial⟩) (fun v hv => hInitC.post (.cons x .nil) rfl ⟨hX0, trivial⟩ v hv)
  exact ⟨h.2.1, h.2.2⟩

include hLaw hPt768 hWin hℓ hWRAM in
private noncomputable def s1_spkLeak_run (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (init_id : IdentityKey → IdentityKey → Comp AOps (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) [BV256] (.prod .unit (spkHaltedStTy ℓ Pt)))
    (hdl₀ : Comp AOps (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) [spkHaltedStTy ℓ Pt, (e2eSessionCodec ℓ Pt).Q] (.prod (e2eSessionCodec ℓ Pt).R (spkHaltedStTy ℓ Pt)))
    (fin₀ : Comp AOps (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) [spkHaltedStTy ℓ Pt, .bool] .bool)
    (hOps : ∀ a b, RedOps (fun o => sessOkOpB o = true) { σ := spkHaltedStTy ℓ Pt, init := init_id a b, handle := hdl₀, finish := fin₀ })
    (hInst : ∀ a b, instDynComp S1L a b (patchIdsInComp (init_id defaultIdKey defaultIdKey)) = init_id a b)
    (hInitC : ∀ a b x, (spkCtx ℓ w Pt hLaw hWin hPt768 (e0_capFit ℓ w hWin.1 hℓ) C K Dh encPt encT decT lam).OK
      (fun ρ => ρ.get .zero = x) (init_id a b) (fun _ v => SpkLeakReach ℓ Pt w q x q v.2) (spkSessXI ℓ q n_red))
    (hStepC : ∀ x k t, k < q → (BitCodec.encode t).length ≤ n_red →
      (spkCtx ℓ w Pt hLaw hWin hPt768 (e0_capFit ℓ w hWin.1 hℓ) C K Dh encPt encT decT lam).OK
        (fun ρ => SpkLeakReach ℓ Pt w q x (k + 1) (ρ.get .zero) ∧ ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t)
        hdl₀ (fun _ v => (smRBits t v.1).length ≤ spkSessRespCap ℓ ∧ SpkLeakReach ℓ Pt w q x k v.2) (spkSessXS ℓ q n_red))
    (hFinC : ∀ x k bl, k ≤ q →
      (spkCtx ℓ w Pt hLaw hWin hPt768 (e0_capFit ℓ w hWin.1 hℓ) C K Dh encPt encT decT lam).OK
        (fun ρ => SpkLeakReach ℓ Pt w q x k (ρ.get .zero) ∧ ρ.get (.succ .zero) = bl) fin₀ (fun _ _ => True) (spkSessXF ℓ q n_red)) :
    SessBaseTightRuntimeBounds n_red q hLaw hWin (dynPatchInitOnlyRed S1L
      { σ := spkHaltedStTy ℓ Pt, init := init_id defaultIdKey defaultIdKey, handle := hdl₀, finish := fin₀ }) :=
  let R_id : IdentityKey → IdentityKey → CostedReduction AOps (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
      (SessG ℓ) (e2eSessionCodec ℓ Pt) BV256 .unit .bool .bool :=
    fun a b => { σ := spkHaltedStTy ℓ Pt, init := init_id a b, handle := hdl₀, finish := fin₀ }
  let hCapFit := e0_capFit ℓ w hWin.1 hℓ
  let raw := sessBaseTightRuntimeBounds_dynPatchInitOnlyRed n_red q hLaw hWin
    (fun x => e0_bv256_fit ℓ w Pt hWin.1 x) (R_id defaultIdKey defaultIdKey)
    (hOps defaultIdKey defaultIdKey) R_id (fun _ _ => rfl) hInst (fun _ _ => rfl) (fun _ _ => rfl)
    (fun a b => sessBaseTightRuntimeBounds_of_sessOK hLaw hWin (fun x => e0_bv256_fit ℓ w Pt hWin.1 x)
      (fun t ht => e0_qenc_valFitsW ℓ w Pt hWin.1 hWRAM t ht) (R_id a b) (hOps a b) (SpkLeakReach ℓ Pt w q)
      (fun x k _ _ hR => spkLeakReach_valFitsW hCapFit hWin.1 (by omega) x k hR) (hInitC a b) hStepC hFinC)
  { Reach := fun ux k s => raw.Reach ux k s ∧ SpkLeakReach ℓ Pt w q ux.2 k s
    hio := fun ux =>
      { sitesInit := (raw.hio ux).sitesInit, dynInit := (raw.hio ux).dynInit
        sitesStep := fun k t s hk ht hR => (raw.hio ux).sitesStep k t s hk ht hR.1
        dynStep := fun k t s hk ht hR => (raw.hio ux).dynStep k t s hk ht hR.1
        sitesFin := fun k s b hk hR => (raw.hio ux).sitesFin k s b hk hR.1
        dynFin := fun k s b hk hR => (raw.hio ux).dynFin k s b hk hR.1 }
    smR := fun ux k t s hk ht hR => raw.smR ux k t s hk ht hR.1
    fitsInit := raw.fitsInit, fitsStep := fun ux k t s hk ht hR => raw.fitsStep ux k t s hk ht hR.1
    fitsFin := fun ux k s b hk hR => raw.fitsFin ux k s b hk hR.1
    reachInit := fun ⟨⟨a, b⟩, x⟩ v hv => ⟨raw.reachInit _ v hv,
      (s1_spkLeak_transfer_init hLaw hPt768 hWin hℓ q init_id hdl₀ fin₀ a b x (hInst a b) (hInitC a b x)).2 v hv⟩
    reachStep := fun ⟨⟨_, _⟩, x⟩ k s hk hR t ht v hv => ⟨raw.reachStep _ k s hk hR.1 t ht v hv,
      ((hStepC x k t hk ht).post (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ⟨hR.2, rfl⟩
        ⟨spkLeakReach_valFitsW hCapFit hWin.1 (by omega) x (k + 1) hR.2,
         e0_qenc_valFitsW ℓ w Pt hWin.1 hWRAM t ht, trivial⟩ v hv).2⟩ }

end S1SpkLeakWireIrred

include hLaw hPt768 hWin hℓ hWRAM bPrim hbPrimHi in
private theorem s1_spkLeak_extra (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (init_id : IdentityKey → IdentityKey → Comp AOps (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) [BV256] (.prod .unit (spkHaltedStTy ℓ Pt)))
    (hdl₀ : Comp AOps (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) [spkHaltedStTy ℓ Pt, (e2eSessionCodec ℓ Pt).Q] (.prod (e2eSessionCodec ℓ Pt).R (spkHaltedStTy ℓ Pt)))
    (fin₀ : Comp AOps (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) [spkHaltedStTy ℓ Pt, .bool] .bool)
    (Reach : ((IdentityKey × IdentityKey) × BitVec 256) → ℕ → (spkHaltedStTy ℓ Pt).denote → Prop)
    (hRunR : ∀ ux k s, Reach ux k s → SpkLeakReach ℓ Pt w q ux.2 k s)
    (hInst : ∀ a b, instDynComp S1L a b (patchIdsInComp (init_id defaultIdKey defaultIdKey)) = init_id a b)
    (hInitC0 : ∀ a b x, (spkCtx ℓ w Pt hLaw hWin hPt768 (e0_capFit ℓ w hWin.1 hℓ) C K Dh encPt encT decT lam).OK
      (fun ρ => ρ.get .zero = x) (init_id a b) (fun _ v => SpkLeakReach ℓ Pt w 0 x 0 v.2) (spkSessXI ℓ 0 n_red))
    (hStepDyn : ∀ x k gq, k < q → (BitCodec.encode gq).length ≤ n_red → ∀ s, SpkLeakReach ℓ Pt w q x (k + 1) s →
      EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil)) →
      let ctx := spkCtx ℓ w Pt hLaw hWin hPt768 (e0_capFit ℓ w hWin.1 hℓ) C K Dh encPt encT decT lam
      dynX ctx.A (wtSite (O := AOps) (fun q' => ctx.W.q q'.1 q'.2))
        (ctx.liftReC hdl₀) (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil)) ≤ spkLeakStepZeroFB ℓ n_red) :
    let R_real := dynPatchInitOnlyRed S1L { σ := spkHaltedStTy ℓ Pt, init := init_id defaultIdKey defaultIdKey, handle := hdl₀, finish := fin₀ }
    ∃ wExI wExS : ℕ, wExI + q * wExS ≤ 64 * spkHopBudgetN q qep ℓ + 4 * (q + 1) * (n_red + 1) ∧
      S1ExtraWordsOK (reSampR (BaseF hWin) (BaseLift R_real)) BaseA (BaseWt hWin bPrim) Reach n_red q wExI wExS := by
  let hw0 := pos_of_ramWordWindow hWin; let hCapFit := e0_capFit ℓ w hWin.1 hℓ
  let ctx := spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hFinAll : GsuppFiniteAll ctx.J_rs ctx.A :=
    fun {α} => sessBasePtPrf_gsuppFiniteAll_tight (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (α := α) hLaw w hw0
  have hWq : ∀ (g : ctx.J_rs.Tag) (z : (ctx.J_rs.dom g).denote),
      1024 * (BaseWt hWin bPrim : (wireSpec ctx.J_rs).Domain → ℕ) ⟨g, z⟩ ≤ ctx.W.q g z := fun g z =>
    (mul_1024_wtStageExtra_le_baseTight_XQ (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hWin.1 hw0 hbPrimHi g z).trans (Nat.le_add_right _ 6)
  have hHUq : (reSampR (BaseF hWin) (BaseLift (dynPatchInitOnlyRed S1L
      { σ := spkHaltedStTy ℓ Pt, init := init_id defaultIdKey defaultIdKey, handle := hdl₀, finish := fin₀ }))).handle =
      ctx.liftReC hdl₀ := rfl
  refine ⟨spkSessXI ℓ 0 n_red / 1024, spkLeakStepZeroFB ℓ n_red / 1024,
    s1_wEx_tot_le_hopBudget (by unfold spkSessXI; omega) (by unfold spkLeakStepZeroFB; omega),
    fun ⟨⟨a, b⟩, x⟩ => wcost_of_dyn_le (I := ctx.J_rs) (A := ctx.A) (W := ctx.W) hFinAll hWq _ _
      (s1_spkLeak_transfer_init hLaw hPt768 hWin hℓ 0 init_id hdl₀ fin₀ a b x (hInst a b) (hInitC0 a b x)).1,
    fun ux k gq s hk hgq hR => by
      rw [hHUq]; have hR2 := hRunR ux (k + 1) s hR
      exact wcost_of_dyn_le (I := ctx.J_rs) (A := ctx.A) (W := wtSite (O := AOps) (fun q' => ctx.W.q q'.1 q'.2)) hFinAll hWq _ _
        (hStepDyn ux.2 k gq hk hgq s hR2
          ⟨spkLeakReach_valFitsW hCapFit hWin.1 (by omega) ux.2 (k + 1) hR2,
           e0_qenc_valFitsW ℓ w Pt hWin.1 hWRAM gq hgq, trivial⟩)⟩

private theorem hop2Coin_liftUq_eq_s1 (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    {Γ t} (cm : Comp AOps (coinOnlyIface ℓ Pt) Γ t) :
    unqueryPtEqC (J := reSampI _ (CoinF hWin)) ptEqTagCoin?
      (reSampC (CoinF hWin) (dropSamplePtC (liftC (coinOnlyIface ℓ Pt)
        (coinEmb (sessPrimSpec ℓ Pt)) (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) cm)
        (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam cm))) =
    (hop2CoinLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).liftUqC cm :=
  congrArg (fun tg => unqueryPtEqC (J := reSampI _ (CoinF hWin)) tg _)
    (by funext g; rcases g with (⟨(((_ | _) | (_ | _ | _ | _ | _ | _ | _ | _)) | _) | _, _⟩ | _) <;> rfl)

private theorem hop2Base_liftUq_eq_s1 (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    {Γ t} (cm : Comp AOps (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) Γ t) :
    unqueryPtEqC (J := reSampI _ (BaseF hWin)) ptEqTagBase?
      (reSampC (BaseF hWin) (dropSamplePtC (liftC (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)) (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) cm)
        (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) cm))) =
    (hop2PtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).liftUqC cm :=
  congrArg (fun tg => unqueryPtEqC (J := reSampI _ (BaseF hWin)) tg _)
    (by funext g; rcases g with (⟨(((_ | _) | (_ | _ | _ | _ | _ | _ | _ | _)) | _) | _, _⟩ | _) <;> rfl)

private theorem s1_hop2_init_wireEval_eq (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hPure : ∀ p : AtomicPureOp, qFree hctx.base.tbl ((S1L).mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    (hFinAll : GsuppFiniteAll hctx.base.J_rs hctx.base.A) {rIn : Ty (atomicSig ℓ Pt)}
    (init_id : IdentityKey → IdentityKey → Comp AOps (withAtomicSmp hctx.base.I₀) [rIn] (.prod .unit (hop2HaltedStTy ℓ Pt)))
    (hdl₀ : Comp AOps (withAtomicSmp hctx.base.I₀) [hop2HaltedStTy ℓ Pt, (e2eSessionCodec ℓ Pt).Q] (.prod (e2eSessionCodec ℓ Pt).R (hop2HaltedStTy ℓ Pt)))
    (fin₀ : Comp AOps (withAtomicSmp hctx.base.I₀) [hop2HaltedStTy ℓ Pt, .bool] .bool)
    (hNoPt : ∀ a b, noPtEqC (init_id a b) = true)
    (hInst : ∀ a b, instDynComp S1L a b (patchIdsInComp (init_id defaultIdKey defaultIdKey)) = init_id a b)
    (a b : IdentityKey) (x₀ : rIn.denote) :
    let R₀ : CostedReduction AOps (withAtomicSmp hctx.base.I₀) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool :=
      { σ := hop2HaltedStTy ℓ Pt, init := init_id defaultIdKey defaultIdKey, handle := hdl₀, finish := fin₀ }
    wireEval (hctx.liftUqC (dynPatchInitOnlyRed S1L R₀).init) (.cons ((a, b), x₀) .nil) =
      wireEval (hctx.liftUqC (init_id a b)) (.cons x₀ .nil) := by
  intro R₀
  have hNoDyn : noPtEqC (dynPatchInitOnlyRed S1L R₀).init = true := by
    dsimp only [R₀, dynPatchInitOnlyRed, elimDynInitOnlyRed, mkInitOnlyDynRed, noPtEqC, noPtEqE]
    rw [noPtEqC_renameM, noPtEqC_elimDyn_patchIdsInComp_s1 _ (hNoPt defaultIdKey defaultIdKey)]; rfl
  dsimp only [Hop2LiftCtx.liftUqC]; rw [liftUqC_of_noPtEq hctx _ hNoDyn, liftUqC_of_noPtEq hctx _ (hNoPt a b)]
  exact wireEval_dynPatchInit_eq_s1 hctx.base hPure hFinAll R₀ (init_id a b) a b x₀ (hInst a b)

include hℓ in
private theorem s1_hop2Prg_qF0 (j : ℕ) (hj16 : j < 16) :
    let R₀ := spkHop2PrgProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) j
    R₀ = spkHop2PrgProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) j ∧
    (unqueryPtEqR (J := reSampI _ (CoinF hWin)) ptEqTagCoin? (reSampR (CoinF hWin) (CoinLift
      (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j)))).finish.queries (fun _ => 1) (fun _ => 0) = 0 := by
  intro R₀
  have hR₀ : R₀ = spkHop2PrgProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) j := by
    dsimp only [R₀]; unfold spkHop2PrgProgHaltedTier1; simp only [hℓ, hj16, and_self, ↓reduceIte]
  exact ⟨hR₀, congrArg (fun R₁ => (unqueryPtEqR (J := reSampI _ (CoinF hWin)) ptEqTagCoin?
    (reSampR (CoinF hWin) (CoinLift R₁))).finish.queries (fun _ => 1) (fun _ => 0)) hR₀⟩

include hℓ in
private theorem s1_hop2Prf_q_noPt (j : ℕ) (hj16 : j < 16) :
    let R₀ := spkHop2PrfProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) j
    R₀ = spkHop2PrfProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) j ∧
    (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j).init.queries (fun _ => 1) (fun _ => 0) ≤ 4 ∧
    (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j).handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧
    (unqueryPtEqR (J := reSampI _ (BaseF hWin)) ptEqTagBase? (reSampR (BaseF hWin) (BaseLift
      (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j)))).finish.queries (fun _ => 1) (fun _ => 0) = 0 ∧
    (∀ a b, noPtEqC (hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT a b lam j) = true) := by
  intro R₀
  have hR₀ : R₀ = spkHop2PrfProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) j := by
    dsimp only [R₀]; unfold spkHop2PrfProgHaltedTier1; simp only [hℓ, hj16, and_self, ↓reduceIte]
  refine ⟨hR₀, ?_, ?_, congrArg (fun R₁ => (unqueryPtEqR (J := reSampI _ (BaseF hWin)) ptEqTagBase?
      (reSampR (BaseF hWin) (BaseLift R₁))).finish.queries (fun _ => 1) (fun _ => 0)) hR₀, fun a b => ?_⟩
  · dsimp only [dynHop2PrfRedKTier1]; rw [dynPatchInitOnlyRed_init_queries_eq]
    change R₀.init.queries (fun _ => 1) (fun _ => 0) ≤ 4; rw [hR₀]; dsimp only [spkHop2PrfProgHaltedReal]
    rw [queries_hop2InitPrfTrackC]; decide
  · change R₀.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2; rw [hR₀]
    have hstep := queries_hop2StepTrackC (ℓ := ℓ) C K Dh encPt encT decT lam
      (prfOracleMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) q (qepClamp qep q) j
    dsimp only [prfOracleMode] at hstep; exact hstep.trans (by decide)
  · dsimp only [hop2InitPrfTrackC]; rw [noPtEqC_compCoinToPrf_s1]
    dsimp only [draw256Coin, noPtEqC, noPtEqE]; rw [wk1Comp_eq_renameM, noPtEqC_renameM, noPtEqC_hop2InitBodyTrackC_s1]; rfl

section Hop2Irr
attribute [local irreducible] unqueryPtEqC reSampC dropSamplePtC liftC

private theorem s1_hop2Coin_gsupp_wireEval_mp (hCapFit : Fits w (64 * ℓ + 2 ^ 26)) {Γ t}
    {c₁ c₂ : Comp AOps (reSampI _ (CoinF hWin)) Γ t} (hc : c₁ = c₂) (ρ : Env Γ) {v : t.denote}
    (hv : v ∈ gsupp (reSampI _ (CoinF hWin)) CoinA (wireEval c₁ ρ)) :
    let hctx := hop2CoinLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
    v ∈ gsupp hctx.base.J_rs hctx.base.A (wireEval (I := hctx.base.J_rs) c₂ ρ) := hc ▸ hv

private theorem s1_hop2Base_gsupp_wireEval_mp (hCapFit : Fits w (64 * ℓ + 2 ^ 26)) {Γ t}
    {c₁ c₂ : Comp AOps (reSampI _ (BaseF hWin)) Γ t} (hc : c₁ = c₂) (ρ : Env Γ) {v : t.denote}
    (hv : v ∈ gsupp (reSampI _ (BaseF hWin)) BaseA (wireEval c₁ ρ)) :
    let hctx := hop2PtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
    v ∈ gsupp hctx.base.J_rs hctx.base.A (wireEval (I := hctx.base.J_rs) c₂ ρ) := hc ▸ hv

private noncomputable def s1_hop2Coin_run_of
    {R_dyn : CostedReduction AOps (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) (dynInTy (.prod BV256 (hop2ChallTy ℓ Pt))) .unit .bool .bool}
    (hBase : Hop2CoinRuntimeBounds n_red q hLaw hPt768 hWin R_dyn) (P : ℕ → R_dyn.σ.denote → Prop)
    (hI : ∀ x v, v ∈ gsupp (reSampI _ (CoinF hWin)) CoinA
      (wireEval (unqueryPtEqR (J := reSampI _ (CoinF hWin)) ptEqTagCoin? (reSampR (CoinF hWin) (CoinLift R_dyn))).init (.cons x .nil)) → P q v.2)
    (hS : ∀ k s t, k < q → P (k + 1) s → (BitCodec.encode t).length ≤ n_red →
      ∀ v ∈ gsupp (reSampI _ (CoinF hWin)) CoinA
        (wireEval (unqueryPtEqR (J := reSampI _ (CoinF hWin)) ptEqTagCoin? (reSampR (CoinF hWin) (CoinLift R_dyn))).handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))), P k v.2) :
    Hop2CoinRuntimeBounds n_red q hLaw hPt768 hWin R_dyn :=
  { Reach := fun x k s => hBase.Reach x k s ∧ P k s
    hio := fun x =>
      { sitesInit := (hBase.hio x).sitesInit, dynInit := (hBase.hio x).dynInit
        sitesStep := fun k t s hk ht hR => (hBase.hio x).sitesStep k t s hk ht hR.1
        dynStep := fun k t s hk ht hR => (hBase.hio x).dynStep k t s hk ht hR.1
        sitesFin := fun k s b hk hR => (hBase.hio x).sitesFin k s b hk hR.1
        dynFin := fun k s b hk hR => (hBase.hio x).dynFin k s b hk hR.1 }
    smR := fun x k t s hk ht hR => hBase.smR x k t s hk ht hR.1
    fitsInit := hBase.fitsInit, fitsStep := fun x k t s hk ht hR => hBase.fitsStep x k t s hk ht hR.1
    fitsFin := fun x k s b hk hR => hBase.fitsFin x k s b hk hR.1
    reachInit := fun x v hv => ⟨hBase.reachInit x v hv, hI x v hv⟩
    reachStep := fun x k s hk hR t ht v hv => ⟨hBase.reachStep x k s hk hR.1 t ht v hv, hS k s t hk hR.2 ht v hv⟩ }

private theorem s1_hop2Coin_reachInit (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    (init_id : IdentityKey → IdentityKey → Comp AOps (coinOnlyIface ℓ Pt) [.prod BV256 (hop2ChallTy ℓ Pt)] (.prod .unit (hop2HaltedStTy ℓ Pt)))
    (hdl₀ : Comp AOps (coinOnlyIface ℓ Pt) [hop2HaltedStTy ℓ Pt, (e2eSessionCodec ℓ Pt).Q] (.prod (e2eSessionCodec ℓ Pt).R (hop2HaltedStTy ℓ Pt)))
    (fin₀ : Comp AOps (coinOnlyIface ℓ Pt) [hop2HaltedStTy ℓ Pt, .bool] .bool)
    (hNoPt : ∀ a b, noPtEqC (init_id a b) = true)
    (hInst : ∀ a b, instDynComp S1L a b (patchIdsInComp (init_id defaultIdKey defaultIdKey)) = init_id a b)
    (hInitOK : ∀ a b, (hop2CoinLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).OK
      (fun _ => True) (embedAtomicSmp (coinOnlyIface ℓ Pt) (init_id a b)) (fun _ v => Hop2Reach ℓ w Pt q q v.2) (2 ^ 37))
    (x : ((IdentityKey × IdentityKey) × (BitVec 256 × (BitVec 256 × BitVec 256))))
    (v : Unit × (hop2HaltedStTy ℓ Pt).denote)
    (hv : v ∈ gsupp (reSampI _ (CoinF hWin)) CoinA (wireEval (unqueryPtEqR (J := reSampI _ (CoinF hWin)) ptEqTagCoin?
      (reSampR (CoinF hWin) (CoinLift (dynPatchInitOnlyRed S1L { σ := hop2HaltedStTy ℓ Pt, init := init_id defaultIdKey defaultIdKey, handle := hdl₀, finish := fin₀ })))).init (.cons x .nil))) :
    Hop2Reach ℓ w Pt q q v.2 := by
  rcases x with ⟨⟨a, b⟩, x₀⟩
  let hctx := hop2CoinLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hFinAll : GsuppFiniteAll hctx.base.J_rs hctx.base.A :=
    fun {α} => sessCoinBase_gsuppFiniteAll_tight (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (α := α) hLaw w (pos_of_ramWordWindow hWin)
  have hv' := s1_hop2Coin_gsupp_wireEval_mp hLaw hPt768 hWin hCapFit
    (hop2Coin_liftUq_eq_s1 hLaw hPt768 hWin hCapFit (dynPatchInitOnlyRed S1L { σ := hop2HaltedStTy ℓ Pt, init := init_id defaultIdKey defaultIdKey, handle := hdl₀, finish := fin₀ }).init)
    (.cons ((a, b), x₀) .nil) hv
  have h := hInitOK a b; rw [embedAtomicSmp_empty_eq (init_id a b)] at h
  exact h.post (.cons x₀ .nil) trivial ⟨⟨e0_bv256_fit ℓ w Pt hWin.1 x₀.1, e0_bv256_fit ℓ w Pt hWin.1 x₀.2.1, e0_bv256_fit ℓ w Pt hWin.1 x₀.2.2⟩, trivial⟩ v
    ((congrArg (fun c => v ∈ gsupp hctx.base.J_rs hctx.base.A c) (s1_hop2_init_wireEval_eq hctx (fun _ => rfl) hFinAll init_id hdl₀ fin₀ hNoPt hInst a b x₀)).mp hv')

private noncomputable def s1_hop2Base_run_of
    {R_dyn : CostedReduction AOps (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt) (dynInTy BV256) .unit .bool .bool}
    (hBase : Hop2BaseRuntimeBounds n_red q hLaw hPt768 hWin R_dyn) (P : ℕ → R_dyn.σ.denote → Prop)
    (hI : ∀ x v, v ∈ gsupp (reSampI _ (BaseF hWin)) BaseA
      (wireEval (unqueryPtEqR (J := reSampI _ (BaseF hWin)) ptEqTagBase? (reSampR (BaseF hWin) (BaseLift R_dyn))).init (.cons x .nil)) → P q v.2)
    (hS : ∀ k s t, k < q → P (k + 1) s → (BitCodec.encode t).length ≤ n_red →
      ∀ v ∈ gsupp (reSampI _ (BaseF hWin)) BaseA
        (wireEval (unqueryPtEqR (J := reSampI _ (BaseF hWin)) ptEqTagBase? (reSampR (BaseF hWin) (BaseLift R_dyn))).handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))), P k v.2) :
    Hop2BaseRuntimeBounds n_red q hLaw hPt768 hWin R_dyn :=
  { Reach := fun x k s => hBase.Reach x k s ∧ P k s
    hio := fun x =>
      { sitesInit := (hBase.hio x).sitesInit, dynInit := (hBase.hio x).dynInit
        sitesStep := fun k t s hk ht hR => (hBase.hio x).sitesStep k t s hk ht hR.1
        dynStep := fun k t s hk ht hR => (hBase.hio x).dynStep k t s hk ht hR.1
        sitesFin := fun k s b hk hR => (hBase.hio x).sitesFin k s b hk hR.1
        dynFin := fun k s b hk hR => (hBase.hio x).dynFin k s b hk hR.1 }
    smR := fun x k t s hk ht hR => hBase.smR x k t s hk ht hR.1
    fitsInit := hBase.fitsInit, fitsStep := fun x k t s hk ht hR => hBase.fitsStep x k t s hk ht hR.1
    fitsFin := fun x k s b hk hR => hBase.fitsFin x k s b hk hR.1
    reachInit := fun x v hv => ⟨hBase.reachInit x v hv, hI x v hv⟩
    reachStep := fun x k s hk hR t ht v hv => ⟨hBase.reachStep x k s hk hR.1 t ht v hv, hS k s t hk hR.2 ht v hv⟩ }

private theorem s1_hop2Base_reachInit (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    (init_id : IdentityKey → IdentityKey → Comp AOps (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) [BV256] (.prod .unit (hop2HaltedStTy ℓ Pt)))
    (hdl₀ : Comp AOps (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) [hop2HaltedStTy ℓ Pt, (e2eSessionCodec ℓ Pt).Q] (.prod (e2eSessionCodec ℓ Pt).R (hop2HaltedStTy ℓ Pt)))
    (fin₀ : Comp AOps (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) [hop2HaltedStTy ℓ Pt, .bool] .bool)
    (hNoPt : ∀ a b, noPtEqC (init_id a b) = true)
    (hInst : ∀ a b, instDynComp S1L a b (patchIdsInComp (init_id defaultIdKey defaultIdKey)) = init_id a b)
    (hInitOK : ∀ a b, (hop2PtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).OK
      (fun _ => True) (init_id a b) (fun _ v => Hop2Reach ℓ w Pt q q v.2) (2 ^ 38))
    (x : ((IdentityKey × IdentityKey) × BitVec 256)) (v : Unit × (hop2HaltedStTy ℓ Pt).denote)
    (hv : v ∈ gsupp (reSampI _ (BaseF hWin)) BaseA (wireEval (unqueryPtEqR (J := reSampI _ (BaseF hWin)) ptEqTagBase?
      (reSampR (BaseF hWin) (BaseLift (dynPatchInitOnlyRed S1L { σ := hop2HaltedStTy ℓ Pt, init := init_id defaultIdKey defaultIdKey, handle := hdl₀, finish := fin₀ })))).init (.cons x .nil))) :
    Hop2Reach ℓ w Pt q q v.2 := by
  rcases x with ⟨⟨a, b⟩, x₀⟩
  let hctx := hop2PtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hFinAll : GsuppFiniteAll hctx.base.J_rs hctx.base.A :=
    fun {α} => sessBasePtPrf_gsuppFiniteAll_tight (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (α := α) hLaw w (pos_of_ramWordWindow hWin)
  have hv' := s1_hop2Base_gsupp_wireEval_mp hLaw hPt768 hWin hCapFit
    (hop2Base_liftUq_eq_s1 hLaw hPt768 hWin hCapFit (dynPatchInitOnlyRed S1L { σ := hop2HaltedStTy ℓ Pt, init := init_id defaultIdKey defaultIdKey, handle := hdl₀, finish := fin₀ }).init)
    (.cons ((a, b), x₀) .nil) hv
  exact (hInitOK a b).post (.cons x₀ .nil) trivial ⟨e0_bv256_fit ℓ w Pt hWin.1 x₀, trivial⟩ v
    ((congrArg (fun c => v ∈ gsupp hctx.base.J_rs hctx.base.A c) (s1_hop2_init_wireEval_eq hctx (fun _ => rfl) hFinAll init_id hdl₀ fin₀ hNoPt hInst a b x₀)).mp hv')

include hℓ in
private theorem s1_hop2_extra_core (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hPure : ∀ p : AtomicPureOp, qFree hctx.base.tbl ((S1L).mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    (hFinAll : GsuppFiniteAll hctx.base.J_rs hctx.base.A) (wt : (wireSpec hctx.base.J_rs).Domain → ℕ)
    (hwt : ∀ g x, 1024 * wt ⟨g, x⟩ ≤ hctx.base.W.q g x) {rIn : Ty (atomicSig ℓ Pt)}
    (init_dyn : Comp AOps hctx.base.J_rs [dynInTy rIn] (.prod .unit (hop2HaltedStTy ℓ Pt)))
    (hdl_dyn : Comp AOps hctx.base.J_rs [hop2HaltedStTy ℓ Pt, (e2eSessionCodec ℓ Pt).Q] (.prod (e2eSessionCodec ℓ Pt).R (hop2HaltedStTy ℓ Pt)))
    (fin_dyn : Comp AOps hctx.base.J_rs [hop2HaltedStTy ℓ Pt, .bool] .bool)
    (init_id : IdentityKey → IdentityKey → Comp AOps (withAtomicSmp hctx.base.I₀) [rIn] (.prod .unit (hop2HaltedStTy ℓ Pt)))
    (hdl₀ : Comp AOps (withAtomicSmp hctx.base.I₀) [hop2HaltedStTy ℓ Pt, (e2eSessionCodec ℓ Pt).Q] (.prod (e2eSessionCodec ℓ Pt).R (hop2HaltedStTy ℓ Pt)))
    (fin₀ : Comp AOps (withAtomicSmp hctx.base.I₀) [hop2HaltedStTy ℓ Pt, .bool] .bool)
    (hNoPt : ∀ a b, noPtEqC (init_id a b) = true)
    (hInst : ∀ a b, instDynComp S1L a b (patchIdsInComp (init_id defaultIdKey defaultIdKey)) = init_id a b)
    (hInFit : ∀ x₀ : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x₀)
    (hIUq : init_dyn = hctx.liftUqC (dynPatchInitOnlyRed S1L
      ({ σ := hop2HaltedStTy ℓ Pt, init := init_id defaultIdKey defaultIdKey, handle := hdl₀, finish := fin₀ } :
        CostedReduction AOps (withAtomicSmp hctx.base.I₀) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)).init)
    (hHEq : hdl_dyn = hctx.liftUqC hdl₀)
    (hInitOK : ∀ a b, hctx.OK (fun _ => True) (init_id a b) (fun _ v => Hop2Reach ℓ w Pt q q v.2) (2 ^ 38))
    (hStepW : ∀ k gq s, k < q → (BitCodec.encode gq).length ≤ n_red → Hop2Reach ℓ w Pt q (k + 1) s →
      WCost (fun q' y => hctx.base.A q'.1 q'.2 y) wt
        (wireEval (hctx.liftUqC hdl₀) (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))) (4 * n_red + 16 * ℓ + 775000000))
    (Reach : (dynInTy rIn).denote → ℕ → (hop2HaltedStTy ℓ Pt).denote → Prop)
    (hReach : ∀ x k s, Reach x k s → Hop2Reach ℓ w Pt q k s) :
    ∃ wExI wExS : ℕ, wExI + q * wExS ≤ 64 * spkHopBudgetN q qep ℓ + 4 * (q + 1) * (n_red + 1) ∧
      S1ExtraWordsOK ({ σ := hop2HaltedStTy ℓ Pt, init := init_dyn, handle := hdl_dyn, finish := fin_dyn } :
        CostedReduction AOps hctx.base.J_rs (SessG ℓ) (e2eSessionCodec ℓ Pt) (dynInTy rIn) .unit .bool .bool)
        hctx.base.A wt Reach n_red q wExI wExS := by
  refine ⟨2 ^ 28, 4 * n_red + 16 * ℓ + 775000000, s1_wEx_tot_le_hopBudget (by omega) (by omega), fun ⟨⟨a, b⟩, x₀⟩ => ?_, fun x k gq s hk hgq hR => ?_⟩
  · change WCost (fun q' y => hctx.base.A q'.1 q'.2 y) wt (wireEval init_dyn (.cons ((a, b), x₀) .nil)) (2 ^ 28)
    rw [hIUq, s1_hop2_init_wireEval_eq hctx hPure hFinAll init_id hdl₀ fin₀ hNoPt hInst a b x₀]
    exact wCost_mono_rem (wcost_of_dyn_le hFinAll hwt _ (.cons x₀ .nil)
      ((hInitOK a b).dyn (.cons x₀ .nil) trivial ⟨hInFit x₀, trivial⟩)) (by decide)
  · change WCost (fun q' y => hctx.base.A q'.1 q'.2 y) wt
      (wireEval hdl_dyn (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))) (4 * n_red + 16 * ℓ + 775000000)
    rw [hHEq]; exact hStepW k gq s hk hgq (hReach x (k + 1) s hR)

end Hop2Irr
end S1ExtraHelpers

end ClosedS1Priv

end S1ClosePriv

private theorem pt_bounds_of_fixed {Pt : Type} [BitCodec Pt]
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) :
    (∀ p : Pt, (BitCodec.encode p).length ≤ 512) ∧ (∀ p : Pt, (BitCodec.encode p).length ≤ 768) := by
  obtain ⟨k, hk, hEq⟩ := hPtFixed; exact ⟨fun p => (hEq p).trans_le hk, fun p => (hEq p).trans_le (by omega)⟩

public section

section PublicS1Budget

variable {ℓ w n_red qep q : ℕ} {ansSess : (SessG ℓ).Domain → ℕ}
  {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hLaw : LawfulBitCodec Pt) (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
  (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
  (hAnsSess : ∀ gq, sessGameAnsBudget ℓ qep gq ≤ ansSess gq)

include hLaw hPtFixed hℓ hAnsSess in
/-- **Closed `#27` (`spkLeakRed`) `SessAdv1Spec` at per-query `ansSess`**
dominating `sessGameAnsBudget ℓ qep`. -/
theorem dynSpkLeakRed_s1Spec_closed_budget
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1)
    (hbPrimLo : ∀ pq, sessAllPrimCap ℓ pq.1 ≤ bPrim pq)
    (hbPrimHi : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1) :
    SessAdv1Spec ℓ Pt (SessG ℓ) (PtPrfG Pt)
      ansSess n_red ptPrfAnsBudget sessQueryMaxPtPrf
      ((IdentityKey × IdentityKey) × BitVec 256) Unit () .unitAIn
      w n_red q (q + 1) (spkHopBudgetN q qep ℓ)
      (sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red) primImpl
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red qep q).spk.spkLeakRed
      (fun _ => True) (fun _ => True) (fun _ _ => True) bPrim := by
  let hw0 := pos_of_ramWordWindow hWin; obtain ⟨hPt512, hPt768⟩ := pt_bounds_of_fixed hPtFixed
  have hStat := (dynSessionRAMRedsTight_static hWin hℓ hWRAM (ptBitsOf_spec hPtFixed).1 C K Dh encPt encT decT lam hw0 (dynFig8XS ℓ n_red q)).spk.spkLeakRed
  have hReg := (dynSessionRAMRedsTight_regs_bounds (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n_red qep q).1
  obtain ⟨hSz, hcI, hcS, hcF⟩ := dynSpkLeakRedTier1_size_and_costs hWin hWRAM hℓ C K Dh encPt encT decT lam (qep := qep) (q := q)
  let R₀ := spkLeakRedHaltedTier1 (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q)
  have hR₀ : R₀ = spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) := by
    dsimp only [R₀]; unfold spkLeakRedHaltedTier1; simp only [hℓ, ↓reduceIte]
  have hQI : (dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q).init.queries (fun _ => 1) (fun _ => 0) ≤ 4 := by
    dsimp only [dynSpkLeakRedTier1]; rw [dynPatchInitOnlyRed_init_queries_eq]
    change R₀.init.queries (fun _ => 1) (fun _ => 0) ≤ 4; rw [hR₀]; dsimp only [spkLeakRedRInProgHaltedReal]
    rw [spkInitHaltedC_queries (lam := lam)]; decide
  have hQS : (dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q).handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 := by
    change R₀.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2; rw [hR₀]; dsimp only [spkLeakRedRInProgHaltedReal]
    rw [spkStepHaltedC_queries (lam := lam)]; decide
  have hQF0 : (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)
      (dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)).finish.queries (fun _ => 1) (fun _ => 0) = 0 :=
    congrArg (fun R₁ => (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) R₁).finish.queries (fun _ => 1) (fun _ => 0)) hR₀
  let hCapFit := e0_capFit ℓ w hWin.1 hℓ; let hnW := e0_hnW_of_widthOK hℓ hq32 hWRAM
  let init_id := fun a b => spkInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT a b lam
  let hdl₀ := spkStepHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q (qepClamp qep q)
  let fin₀ := (spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q)).finish
  let R_real : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
      (SessG ℓ) (e2eSessionCodec ℓ Pt) (dynInTy BV256) .unit .bool .bool :=
    dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
      { σ := spkHaltedStTy ℓ Pt, init := init_id defaultIdKey defaultIdKey, handle := hdl₀, finish := fin₀ }
  have hTier : dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q = R_real :=
    congrArg (dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)) hR₀
  have hOps : ∀ a b, RedOps (fun o => sessOkOpB o = true)
      (spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT a b lam ℓ q (qepClamp qep q)) := fun a b => by
    have h := v1SpkHaltedTier1_spkLeakRed_redOps_spqrSplit (ℓ := ℓ) (Pt := Pt) C K a b Dh encPt encT decT lam qep q
    dsimp only [ChainLink.v1SpkHaltedTier1] at h; rw [SessionCostedHalt.mkSpkCostedRedsHalted_spkLeakRed] at h
    unfold spkLeakRedHaltedTier1 at h; simpa only [hℓ, ↓reduceIte] using h
  have hInst := fun a b => instDynComp_patch_spkInitHaltedC_s1 (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) a b
  let hInitC := fun a b => spkLeakInitCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam a b (n := n_red) (q := q)
  let hStepC := spkLeakStepCert_of_armBudgets ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
    (n := n_red) (q := q) (qep := qepClamp qep q) (by omega)
    (spkLeakSendArm_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam q (min qep (q + 4)) (by omega) (by omega))
    (spkLeakDlArm_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam (by omega) hℓ hnW)
    (spkLeakIjArm_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam (by omega) (by unfold qepClamp; omega) hℓ hnW)
    (spkLeakCrArm_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam (by omega))
    (fun hq1 => ⟨e0SendB_le_XS ℓ hq1 hℓ, spkLeakDlB_le_XS ℓ hq1 hℓ, spkLeakIjB_le_XS ℓ hq1 hℓ, Nat.zero_le _⟩)
  let hFinC := spkLeakFinCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam defaultIdKey defaultIdKey (n := n_red) (q := q) (qep := qep)
  let hRun₁ := s1_spkLeak_run hLaw hPt768 hWin hℓ hWRAM hq32 init_id hdl₀ _ hOps hInst hInitC hStepC hFinC
  obtain ⟨wExI, wExS, hwTot, hwEx⟩ := s1_spkLeak_extra hLaw hPt768 hWin hℓ hWRAM bPrim hbPrimHi hq32 init_id hdl₀ _ hRun₁.Reach
    (fun _ _ _ h => h.2) hInst
    (fun a b => spkLeakInitCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam a b (n := n_red) (q := 0))
    (fun x k gq hk hgq s hR hF => spkStep_zeroF_dyn_le hLaw hWin hPt768 hCapFit hq32 hℓ hnW x k gq hk hgq s hR hF)
  have hQPh := sessBaseTight_s1Phases_budget hLaw hPtFixed hWin hℓ hAnsSess hWRAM primImpl
    (spkFlatInputTy2048_dynInTy_bv256 ℓ w n_red Pt hWin.2) R_real
    (hTier ▸ dynSpkLeakRedTier1_redOps_spqrSplit C K Dh encPt encT decT lam qep q)
    (hTier ▸ hSz) (hTier ▸ hcI) (hTier ▸ hcS) (hTier ▸ hcF) hRun₁
    (hTier ▸ dynSpkLeakRedTier1_wOpSamp_le C K Dh encPt encT decT lam qep q)
    (hTier ▸ hQI) (hTier ▸ hQS) (hTier ▸ hQF0)
    (hTier ▸ dynSpkLeakRedTier1_gameQueries_le C K Dh encPt encT decT lam qep q) bPrim
    (shortAnsNonemptyAt_sessAllPrimCap hPt512 bPrim hbPrimLo) hbPrimHi hwTot hwEx
  obtain ⟨hQOut, hPh⟩ := hTier.symm ▸ hQPh
  exact ⟨hReg.1, hReg.2, hStat.1, hStat.2, hQOut, hPh⟩

section Hop2PubIrr
attribute [local irreducible] unqueryPtEqC reSampC dropSamplePtC liftC

include hLaw hPtFixed hℓ hAnsSess in
/-- **Closed `#28` (`hop2PrgRedK`) `SessCoin1Spec` at per-query `ansSess`**
dominating `sessGameAnsBudget ℓ qep`. -/
theorem dynHop2PrgRedK_s1Spec_closed_budget
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1)
    (hbPrimLo : ∀ pq, sessAllPrimCap ℓ pq.1 ≤ bPrim pq)
    (hbPrimHi : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1) :
    ∀ j < spkSwapHybridCount,
      SessCoin1Spec ℓ Pt (SessG ℓ) ansSess n_red
        ((IdentityKey × IdentityKey) × (BitVec 256 × (BitVec 256 × BitVec 256)))
        w n_red q (spkHopBudgetN q qep ℓ)
        (sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red)
        ((dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red qep q).spk.hop2PrgRedK j)
        (fun _ => True) (fun _ _ => True) bPrim := by
  let hw0 := pos_of_ramWordWindow hWin; obtain ⟨hPt512, hPt768⟩ := pt_bounds_of_fixed hPtFixed
  have hReg := (dynSessionRAMRedsTight_regs_bounds (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n_red qep q).2.2.1
  have hStat := (dynSessionRAMRedsTight_static hWin hℓ hWRAM (ptBitsOf_spec hPtFixed).1 C K Dh encPt encT decT lam hw0 (dynFig8XS ℓ n_red q)).spk
  intro j hj
  have hj16 : j < 16 := by unfold spkSwapHybridCount at hj; omega
  obtain ⟨hSz, hcI, hcS, hcF⟩ := dynHop2PrgRedKTier1_size_and_costs hWin hWRAM hℓ C K Dh encPt encT decT lam hj
  obtain ⟨hR₀, hQF0⟩ := s1_hop2Prg_qF0 (Pt := Pt) (qep := qep) (q := q)
    (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hWin hℓ j hj16
  let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
  let hCapFit := (hop2_fits_bundle hWin hWRAM hℓ).2.2.1
  let hctx := hop2CoinLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  let hM := hop2PrgModeCerts hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  let wtC : (wireSpec hctx.base.J_rs).Domain → ℕ :=
    fun q' => primCallWords w bPrim ((sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0).toQ q'.1 q'.2) - 512
  let init_id := fun a b => hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT a b lam j
  let hdl₀ := hop2StepTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam (prgCoinMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) q (qepClamp qep q) j
  let fin₀ := (spkHop2PrgProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) j).finish
  let R_real : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      (SessG ℓ) (e2eSessionCodec ℓ Pt) (dynInTy (.prod BV256 (hop2ChallTy ℓ Pt))) .unit .bool .bool :=
    dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
      { σ := hop2HaltedStTy ℓ Pt, init := init_id defaultIdKey defaultIdKey, handle := hdl₀, finish := fin₀ }
  have hTier : dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j = R_real :=
    congrArg (dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)) hR₀
  have hFinAll : GsuppFiniteAll hctx.base.J_rs hctx.base.A :=
    fun {α} => sessCoinBase_gsuppFiniteAll_tight (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (α := α) hLaw w hw0
  have hNoPt := fun a b => noPtEqC_hop2InitBodyTrackC_s1 (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) a b j
  have hInst := fun a b => instDynComp_patch_hop2InitBodyTrackC_s1 (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) a b j
  let hInitOK := fun a b => ok_hop2InitBodyTrackC_tight hctx a b q j (P := fun _ => True)
  let hBase_real : Hop2CoinRuntimeBounds n_red q hLaw hPt768 hWin R_real :=
    hTier ▸ dynHop2PrgRedKTier1_runtimeBounds hLaw hPt768 hWin hWRAM hℓ C K Dh encPt encT decT lam hj
  let hRun := s1_hop2Coin_run_of hLaw hPt768 hWin hBase_real (Hop2Reach ℓ w Pt q)
    (s1_hop2Coin_reachInit hLaw hPt768 hWin hCapFit init_id hdl₀ fin₀ hNoPt hInst hInitOK)
    (fun k s t hk hR ht v hv => hop2_reach_step_s1 hWin hℓ hWRAM hctx hM hj16 hk hR ht
      (s1_hop2Coin_gsupp_wireEval_mp hLaw hPt768 hWin hCapFit (hop2Coin_liftUq_eq_s1 hLaw hPt768 hWin hCapFit hdl₀) _ hv))
  let R_uq := unqueryPtEqR (J := reSampI _ f) ptEqTagCoin? (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R_real))
  obtain ⟨wExI, wExS, hwTot, hwEx⟩ := s1_hop2_extra_core (qep := qep) hℓ hctx (fun _ => rfl) hFinAll wtC
    (fun g x => (mul_1024_primExtra_le_coinTight_XQ hWin.1 hw0 hbPrimHi g x).trans (Nat.le_add_right _ 6))
    R_uq.init R_uq.handle R_uq.finish init_id hdl₀ fin₀ hNoPt hInst
    (fun x₀ => ⟨e0_bv256_fit ℓ w Pt hWin.1 x₀.1, e0_bv256_fit ℓ w Pt hWin.1 x₀.2.1, e0_bv256_fit ℓ w Pt hWin.1 x₀.2.2⟩)
    (hop2Coin_liftUq_eq_s1 hLaw hPt768 hWin hCapFit R_real.init)
    (hop2Coin_liftUq_eq_s1 hLaw hPt768 hWin hCapFit hdl₀)
    (fun a b => by
      have h := (hInitOK a b).conseq (fun _ h => h) (fun _ _ _ h => h) (by decide : 2 ^ 37 ≤ 2 ^ 38)
      rw [show embedAtomicSmp hctx.base.I₀ (hop2InitBodyTrackC C K Dh encPt encT decT a b lam j) = init_id a b from embedAtomicSmp_empty_eq _] at h
      exact h)
    (fun k gq s hk hgq hR => hop2_step_wcost_s1 hWin hℓ hWRAM hctx hFinAll hM wtC
      (fun g x => (mul_1024_primExtra_le_coinTight_XQ hWin.1 hw0 hbPrimHi g x).trans (Nat.le_add_right _ 6)) hj16 hk gq hgq s hR)
    hRun.Reach (fun _ _ _ h => h.2)
  have hPh_real := hop2Coin_s1Phases_budget (qep := qep) hLaw hPtFixed hPt768 hWin hℓ hAnsSess hWRAM
    (spkFlatInputTy2048_dynInTy_hop2Chall ℓ w n_red Pt hWin.2) R_real
    (hTier ▸ dynHop2PrgRedKTier1_redOps_spqrSplit C K Dh encPt encT decT lam qep q hj)
    (hTier ▸ hSz) (hTier ▸ hcI) (hTier ▸ hcS) (hTier ▸ hcF) hRun
    (hTier ▸ dynHop2PrgRedKTier1_wOpSampNonPtEq_le C K Dh encPt encT decT lam qep q hj)
    (hTier ▸ hQF0) bPrim (shortAnsNonemptyAt_sessAllPrimCap hPt512 bPrim hbPrimLo) hbPrimHi hwTot hwEx
  have hPh := hTier.symm ▸ hPh_real
  exact ⟨(hReg j).1, (hReg j).2, (hStat.hop2PrgRedK j hj).1, (hStat.hop2PrgRedK j hj).2, hPh⟩

include hLaw hPtFixed hℓ hAnsSess in
/-- **Closed `#29` (`hop2PrfRedK`) `SessAdv1Spec` at per-query `ansSess`**
dominating `sessGameAnsBudget ℓ qep`. -/
theorem dynHop2PrfRedK_s1Spec_closed_budget
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1)
    (hbPrimLo : ∀ pq, sessAllPrimCap ℓ pq.1 ≤ bPrim pq)
    (hbPrimHi : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1) :
    ∀ j < spkSwapHybridCount,
      SessAdv1Spec ℓ Pt (SessG ℓ) (PtPrfG Pt) ansSess n_red ptPrfAnsBudget sessQueryMaxPtPrf
        ((IdentityKey × IdentityKey) × BitVec 256) Unit () .unitAIn
        w n_red q q (spkHopBudgetN q qep ℓ)
        (sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red) primImpl
        ((dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red qep q).spk.hop2PrfRedK j)
        (fun _ => True) (fun _ => True) (fun _ _ => True) bPrim := by
  let hw0 := pos_of_ramWordWindow hWin; obtain ⟨hPt512, hPt768⟩ := pt_bounds_of_fixed hPtFixed
  have hReg := (dynSessionRAMRedsTight_regs_bounds (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n_red qep q).2.2.2.1
  have hStat := (dynSessionRAMRedsTight_static hWin hℓ hWRAM (ptBitsOf_spec hPtFixed).1 C K Dh encPt encT decT lam hw0 (dynFig8XS ℓ n_red q)).spk
  intro j hj
  have hj16 : j < 16 := by unfold spkSwapHybridCount at hj; omega
  obtain ⟨hSz, hcI, hcS, hcF⟩ := dynHop2PrfRedKTier1_size_and_costs hWin hWRAM hℓ C K Dh encPt encT decT lam hj
  obtain ⟨hR₀, hQI, hQS, hQF0, hNoPt⟩ := s1_hop2Prf_q_noPt (Pt := Pt) (qep := qep) (q := q)
    (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hWin hℓ j hj16
  let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w hw0
  let hCapFit := (hop2_fits_bundle hWin hWRAM hℓ).2.2.1
  let hctx := hop2PtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  let hM := hop2PrfModeCerts hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  let wtB : (wireSpec hctx.base.J_rs).Domain → ℕ := fun q' =>
    wtStageExtra (G := PtPrfG Pt) w bPrim 512 ((sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)).toQ q'.1 q'.2)
  let init_id := fun a b => hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT a b lam j
  let hdl₀ := hop2StepTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam (prfOracleMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) q (qepClamp qep q) j
  let fin₀ := (spkHop2PrfProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) j).finish
  let R_real : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
      (SessG ℓ) (e2eSessionCodec ℓ Pt) (dynInTy BV256) .unit .bool .bool :=
    dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
      { σ := hop2HaltedStTy ℓ Pt, init := init_id defaultIdKey defaultIdKey, handle := hdl₀, finish := fin₀ }
  have hTier : dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j = R_real :=
    congrArg (dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)) hR₀
  have hFinAll : GsuppFiniteAll hctx.base.J_rs hctx.base.A :=
    fun {α} => sessBasePtPrf_gsuppFiniteAll_tight (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (α := α) hLaw w hw0
  have hInst := fun a b => instDynComp_patch_hop2InitPrfTrackC_s1 (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) a b j
  let hInitOK := fun a b => ok_hop2InitPrfTrackC_tight_s1 (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (q := q) hLaw hWin hPt768 hCapFit a b j
  let hBase_real : Hop2BaseRuntimeBounds n_red q hLaw hPt768 hWin R_real :=
    hTier ▸ dynHop2PrfRedKTier1_runtimeBounds hLaw hPt768 hWin hWRAM hℓ C K Dh encPt encT decT lam hj
  let hRun := s1_hop2Base_run_of hLaw hPt768 hWin hBase_real (Hop2Reach ℓ w Pt q)
    (s1_hop2Base_reachInit hLaw hPt768 hWin hCapFit init_id hdl₀ fin₀ hNoPt hInst hInitOK)
    (fun k s t hk hR ht v hv => hop2_reach_step_s1 hWin hℓ hWRAM hctx hM hj16 hk hR ht
      (s1_hop2Base_gsupp_wireEval_mp hLaw hPt768 hWin hCapFit (hop2Base_liftUq_eq_s1 hLaw hPt768 hWin hCapFit hdl₀) _ hv))
  let R_uq := unqueryPtEqR (J := reSampI _ f) ptEqTagBase? (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) R_real))
  obtain ⟨wExI, wExS, hwTot, hwEx⟩ := s1_hop2_extra_core (qep := qep) hℓ hctx (fun _ => rfl) hFinAll wtB
    (fun g x => (mul_1024_wtStageExtra_le_baseTight_XQ hWin.1 hw0 hbPrimHi g x).trans (Nat.le_add_right _ 6))
    R_uq.init R_uq.handle R_uq.finish init_id hdl₀ fin₀ hNoPt hInst (e0_bv256_fit ℓ w Pt hWin.1)
    (hop2Base_liftUq_eq_s1 hLaw hPt768 hWin hCapFit R_real.init)
    (hop2Base_liftUq_eq_s1 hLaw hPt768 hWin hCapFit hdl₀) hInitOK
    (fun k gq s hk hgq hR => hop2_step_wcost_s1 hWin hℓ hWRAM hctx hFinAll hM wtB
      (fun g x => (mul_1024_wtStageExtra_le_baseTight_XQ hWin.1 hw0 hbPrimHi g x).trans (Nat.le_add_right _ 6)) hj16 hk gq hgq s hR)
    hRun.Reach (fun _ _ _ h => h.2)
  have hQPh := hop2PtPrf_s1Phases_budget hLaw hPtFixed hPt768 hWin hℓ hAnsSess hWRAM primImpl
    (spkFlatInputTy2048_dynInTy_bv256 ℓ w n_red Pt hWin.2) R_real
    (hTier ▸ dynHop2PrfRedKTier1_redOps_spqrSplit C K Dh encPt encT decT lam qep q hj)
    (hTier ▸ hSz) (hTier ▸ hcI) (hTier ▸ hcS) (hTier ▸ hcF) hRun
    (hTier ▸ dynHop2PrfRedKTier1_wOpSampNonPtEq_le C K Dh encPt encT decT lam qep q hj)
    (hTier ▸ hQI) (hTier ▸ hQS) (hTier ▸ hQF0)
    (hTier ▸ dynHop2PrfRedKTier1_totalQueries_le C K Dh encPt encT decT lam qep q hj)
    bPrim (shortAnsNonemptyAt_sessAllPrimCap hPt512 bPrim hbPrimLo) hbPrimHi hwTot hwEx
  obtain ⟨hQOut, hPh⟩ := hTier.symm ▸ hQPh
  exact ⟨(hReg j).1, (hReg j).2, (hStat.hop2PrfRedK j hj).1, (hStat.hop2PrfRedK j hj).2, hQOut, hPh⟩

end Hop2PubIrr

include hLaw hPtFixed hℓ hAnsSess in
/-- **Closed `#25` (`epoch0Red`) `SessCoin1Spec` at per-query `ansSess`**
dominating `sessGameAnsBudget ℓ qep`. -/
theorem dynEpoch0Red_s1Spec_closed_budget (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1)
    (hbPrimLo : ∀ pq, sessAllPrimCap ℓ pq.1 ≤ bPrim pq)
    (hbPrimHi : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1) :
    SessCoin1Spec ℓ Pt (SessG ℓ) ansSess n_red ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256))
      w n_red q (ratchetCostBudgetN q (qep + 1)) (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red qep q).epoch0Red
      (fun _ => True) (SessHonestAns (sessRefuseCtCap ℓ) w) bPrim := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hRegEpoch0, _, _⟩ :=
    dynSessionRAMRedsTight_regs_bounds (ℓ := ℓ) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red qep q
  have hStat := (dynSessionRAMRedsTight_static hWin hℓ hWRAM (ptBitsOf_spec hPtFixed).1 C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin) (dynFig8XS ℓ n_red q)).epoch0Red
  let hRun := dynEpoch0Red_tightRuntime hWin hLaw hPtFixed C K Dh encPt encT decT lam qep q hℓ hq32 hWRAM
  obtain ⟨hSz, hcI, hcS, hcF, _⟩ := dynEpoch0Red_size_and_costs hWin hWRAM hℓ C K Dh encPt encT decT lam (qep := qep) (q := q)
  exact dynCoinTight_s1Spec_closed_budget hLaw hPtFixed hWin hℓ hAnsSess hWRAM bPrim hbPrimLo hbPrimHi
    _ (dynEpoch0Red_redOps_spqrSplit C K Dh encPt encT decT lam qep q) hSz hcI hcS hcF hRun
    (fun x fuel gq s hk hgq hR hsFit => dynEpoch0Red_sessHonestAns hLaw (pt_bounds_of_fixed hPtFixed).2 hWin hWRAM hℓ hq32 rfl hRun x fuel gq s hk hgq hR hsFit)
    (dynEpoch0Red_wOpSamp_le C K Dh encPt encT decT lam qep q) _ rfl hRegEpoch0 hStat

include hLaw hPtFixed hℓ hAnsSess in
/-- **Closed `#26` (`uniformStartRed`) `SessCoin1Spec` at per-query `ansSess`**
dominating `sessGameAnsBudget ℓ qep`. -/
theorem dynUniformStartRed_s1Spec_closed_budget (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1)
    (hbPrimLo : ∀ pq, sessAllPrimCap ℓ pq.1 ≤ bPrim pq)
    (hbPrimHi : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1) :
    SessCoin1Spec ℓ Pt (SessG ℓ) ansSess n_red ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256))
      w n_red q (ratchetCostBudgetN q (qep + 1)) (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red qep q).uniformStartRed
      (fun _ => True) (SessHonestAns (sessRefuseCtCap ℓ) w) bPrim := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hRegUnif, _⟩ :=
    dynSessionRAMRedsTight_regs_bounds (ℓ := ℓ) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red qep q
  have hStat := (dynSessionRAMRedsTight_static hWin hℓ hWRAM (ptBitsOf_spec hPtFixed).1 C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin) (dynFig8XS ℓ n_red q)).uniformStartRed
  let hRun := dynUniformStartRed_tightRuntime hWin hLaw hPtFixed C K Dh encPt encT decT lam qep q hℓ hq32 hWRAM
  obtain ⟨hSz, hcI, hcS, hcF, _⟩ := dynUniformStartRed_size_and_costs hWin hWRAM hℓ C K Dh encPt encT decT lam (qep := qep) (q := q)
  exact dynCoinTight_s1Spec_closed_budget hLaw hPtFixed hWin hℓ hAnsSess hWRAM bPrim hbPrimLo hbPrimHi
    _ (dynUniformStartRed_redOps_spqrSplit C K Dh encPt encT decT lam qep q) hSz hcI hcS hcF hRun
    (fun x fuel gq s hk hgq hR hsFit => dynUniformStartRed_sessHonestAns hLaw (pt_bounds_of_fixed hPtFixed).2 hWin hWRAM hℓ hq32 rfl hRun x fuel gq s hk hgq hR hsFit)
    (dynUniformStartRed_wOpSamp_le C K Dh encPt encT decT lam qep q) _ rfl hRegUnif hStat

end PublicS1Budget

/-- **Unconditionally closed Slice `s1` `SessionS1PhaseSpecs` assembler at arbitrary
`nAns_sess ≥ sessionGameAnsBound ℓ qep 0`** (`0` open hypothesis bundles). -/
theorem dynSessionRAMRedsTight_s1PhaseSpecs_closed_at {ℓ w n_red qep q nAns_sess : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt) (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hnAns : sessionGameAnsBound ℓ qep 0 ≤ nAns_sess)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1)
    (hbPrimLo : ∀ pq, sessAllPrimCap ℓ pq.1 ≤ bPrim pq)
    (hbPrimHi : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1) :
    SessionS1PhaseSpecs ℓ Pt w n_red qep q primImpl
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red qep q)
      nAns_sess bPrim := by
  let hw0 := pos_of_ramWordWindow hWin
  have hAns : ∀ gq, sessGameAnsBudget ℓ qep gq ≤ nAns_sess :=
    fun gq => (sessGameAnsBudget_le_sessionGameAnsBound hℓ gq).trans hnAns
  have hRegU := (dynSessionRAMRedsTight_regs_bounds (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n_red qep q).2.1
  have hStatU := (dynSessionRAMRedsTight_static hWin hℓ hWRAM (ptBitsOf_spec hPtFixed).1 C K Dh encPt encT decT lam hw0 (dynFig8XS ℓ n_red q)).spkLeakRedU
  obtain ⟨hQOutU, hPhU⟩ := dynSpkLeakRedU_s1RuntimePhases hLaw hPtFixed hWin hℓ hWRAM primImpl C K Dh encPt encT decT lam bPrim hbPrimLo
  exact
    { spkLeakRed := dynSpkLeakRed_s1Spec_closed_budget hLaw hPtFixed hWin hℓ hAns hq32 hWRAM primImpl C K Dh encPt encT decT lam bPrim hbPrimLo hbPrimHi
      spkLeakRedU := ⟨hRegU.1, hRegU.2, hStatU.1, hStatU.2, hQOutU, hPhU⟩
      hop2PrgRedK := dynHop2PrgRedK_s1Spec_closed_budget hLaw hPtFixed hWin hℓ hAns hWRAM C K Dh encPt encT decT lam bPrim hbPrimLo hbPrimHi
      hop2PrfRedK := dynHop2PrfRedK_s1Spec_closed_budget hLaw hPtFixed hWin hℓ hAns hWRAM primImpl C K Dh encPt encT decT lam bPrim hbPrimLo hbPrimHi
      epoch0Red := dynEpoch0Red_s1Spec_closed_budget hLaw hPtFixed hWin hℓ hAns hq32 hWRAM C K Dh encPt encT decT lam bPrim hbPrimLo hbPrimHi
      uniformStartRed := dynUniformStartRed_s1Spec_closed_budget hLaw hPtFixed hWin hℓ hAns hq32 hWRAM C K Dh encPt encT decT lam bPrim hbPrimLo hbPrimHi }

end

end Computational.Proofs.WordRAM.Session.BankedRegimeS1Close
