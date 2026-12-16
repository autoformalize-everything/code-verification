/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import dynOuterDFCompiled, dynFig8CompiledReds, dynFsCompiledReds, wrapSessionRAMReds, and dynFig8XS appear in dynSessionRAMRedsTight and dynSessionRAMFamilyTight
public import Computational.Proofs.WordRAM.Session.DynSessionBounded  -- proof-setup: allow-public-import dynSessionMapsAt appears in dynSessionRAMFamilyTight_toMaps_eq_dynSessionMapsAt and agreement theorems
public import Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile  -- proof-setup: allow-public-import SessHonestAns appears in dynEpoch0Red_sessHonestAns and dynUniformStartRed_sessHonestAns
public import Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit  -- proof-setup: allow-public-import Hop2CoinRuntimeBounds, Hop2BaseRuntimeBounds, mkHop2CoinParamsTight, mkHop2PtPrfParamsTight, and wOpSampNonPtEq appear in public dynamic Hop-2 definitions and theorems
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib  -- proof-setup: allow-public-import SessBaseTightRuntimeBounds, SessCoinTightRuntimeBounds, mkSpkSessBaseParamsTight, and mkSpkSessCoinParamsTight appear in public dynamic SPK and OuterCoin definitions and theorems
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.SpqrSim
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.Epoch0DistinguisherProg
import Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog
import Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub
import Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init
import Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Prog
import Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Step
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit
import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
import Computational.Proofs.Game.PromotedCostedReds.SimFig8State
import Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs
import Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.ChainLink
import Computational.Proofs.WordRAM.Session.DslMaps
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.DynSpkRegimeEpoch0
import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.MapsCongr
import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps
import Computational.Proofs.WordRAM.Session.SpkCompile
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkHop2InitFinishSOK
import Computational.Proofs.WordRAM.Session.SpkHop2LiftKit
import Computational.Proofs.WordRAM.Session.SpkHop2PrfDynInst
import Computational.Proofs.WordRAM.Session.SpkHop2PrgInst
import Computational.Proofs.WordRAM.Session.SpkHop2StepTrackSOK
import Computational.Proofs.WordRAM.Session.SpkLeakSendArm
import Computational.Proofs.WordRAM.Session.SpkLeakUSim
import Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps
import Computational.Proofs.WordRAM.Session.SpkSessCodec
import Computational.Proofs.WordRAM.Session.SpkSessQuery

/-!
# Dynamic Tight + Inline-`.ptEq` `Spk` & `OuterCoin` Bundle (`Session/DynSpkOuterCoinTight`, `#22` Slice `s1`)

**Not trusted.** Self-contained dynamic `(idA, idB)`-independent `Spk` (`#27–#29`) and `OuterCoin`
(`#25–#26`) transducer bundle, zero-drift `size` / `cost` / `totalQueries` bounds, closed dynamic
runtime-bound / `SimHoles` / `AdvEq` / `PrgEq` certificates, and closed
`SessHonestAns (128 * ℓ + 2 ^ 27) w` invariants for `#25` (`dynEpoch0Red`) and `#26`
(`dynUniformStartRed`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes evalSpkLeakRed evalSpkSwapPrfHybrid evalSpkSwapPrgHybrid
  ratchetCostBudgetN spkHopBudgetN spkSwapHybridCount v1SessionRedsHaltedClamped
  v1SessionRedsHaltedClamped_bounded)
open CryptoVerification.E2E.HeadlineSpk (spkLeakRedUAtomicProg)
open CryptoVerification.E2E.RAM (PtPrfG SessG SessPrimArgs SessionRAMFamily SessionRAMReds
  SpkRAMReds fsQ gameOf sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicPureOp B BV256 Comp CostedReduction Env Expr GameCodec Iface Ops Sig Ty Var
  atomicSessionOps atomicSig coinOnlyIface e2eSessionCodec extractPtPrfBaseIface recvResultDec smQT)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drIjArmC)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eGsTy recvResultAccE recvResultRejE
  smRRecvE)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (eLet)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (initFixedSpkBobE initFixedSpkGsE)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (atomicDraw256 coinE2ESamplers
  liftCompCoins liftCtx liftExpr liftTy renComp renExpr sessGroupOp sessPureOp sessSpqrKemOp
  wk1Comp wk1Expr zeroPqxdhPrims)
open Computational.Proofs.Game.PromotedCostedReds.Epoch0DistinguisherProg (epoch0IjArmC)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog (epoch0DistinguisherProgHalted
  epoch0DistinguisherProgHaltedReal initEpoch0GsTrackC initEpoch0GsWithPqrE2EC)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step (call1C epoch0OracleStepTrackC
  liftGsArmTrackC smRATy)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg (spkHop2PrfProgHaltedReal
  spkHop2PrfProgHaltedTier1 spkHop2PrgProgHaltedReal spkHop2PrgProgHaltedTier1)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step (hop2InitBodyTrackC
  hop2InitPrfTrackC hstMk)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg (spkLeakRedHaltedTier1
  spkLeakRedRInProgHaltedReal)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub (spkInitHaltedC)
open Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init (callSub1C
  sessionHaltedStTy)
open Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Prog (uniformStartRedHalted
  uniformStartRedHaltedReal)
open Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Step (classifyQryE
  r1OracleStepTrackC)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (initKemTrackAtomicE
  initV1BraidStAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (idKeyLitE idKeyPairLitE)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs (auxMk compCoinToPrf draw256Coin
  drawBoolCoin hop2ChallTy hop2InitAliceE2EE hop2InitGsE2EE sGroupOp sPureOp stMk)
open Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs (spkInitAliceE2EE spkInitGsE2EE)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed guardQ liftC liftE qFree
  withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.SessionCostedHalt (mkSpkCostedRedsHalted_hop2PrfRedK_of_lt
  mkSpkCostedRedsHalted_hop2PrgRedK_of_lt mkSpkCostedRedsHalted_spkLeakRed qepClamp)
open Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables (e2eOps e2eSig)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn queriesIn_true)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW gsupp numRegs wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono queriesIn_liftC)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queriesIn_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.ChainLink (v1SpkHaltedTier1)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps)
open Computational.Proofs.WordRAM.Session.DynIdBase (PureOpLift defaultIdKey dynExtOps dynIdKeyE
  dynInTy elimDynComp elimDynExpr instDynComp instDynExpr instDynExpr_cost instDynExpr_liftStaticE
  liftStaticC liftStaticE noLIdsC noLIdsE pureOpLiftSession)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynEpoch0Red dynEpoch0Red_eval
  dynHop2PrfRedKTier1 dynHop2PrfRedKTier1_eval dynHop2PrgRedKTier1 dynHop2PrgRedKTier1_eval
  dynPatchInitOnlyRed dynSpkLeakRedTier1 dynSpkLeakRedTier1_eval dynUniformStartRed
  dynUniformStartRed_eval elimDynInitOnlyRed liftRed_dynEpoch0Red_totalQueries_eq
  liftRed_dynUniformStartRed_totalQueries_eq mkInitOnlyDynRed noLIdsC_patchIdsInComp
  patchIdPairBound patchIdPairExpr patchIdPairFst patchIdsInComp patchIdsInExpr)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynEpoch0Red_redOps_spqrSplit
  dynFig8CompiledReds dynFig8XS dynFsCompiledReds dynHop2PrfRedKTier1_redOps_spqrSplit
  dynHop2PrgRedKTier1_redOps_spqrSplit dynOuterDFCompiled dynSpkLeakRedTier1_redOps_spqrSplit
  dynUniformStartRed_redOps_spqrSplit wrapSessionRAMReds wrapSessionRAMReds_toMaps_eq)
open Computational.Proofs.WordRAM.Session.DynSessionBounded (dynSessionMapsAt
  dynSpkLeakRedTier1_gameQueries_le dynSpkLeakRedTier1_wOpSamp_le wrapFig8RAMReds_toMaps_eq_record
  wrapFsRAMReds_toMaps_eq_record wrapSpkRAMReds_toMaps_eq_record)
open Computational.Proofs.WordRAM.Session.DynSpkRegimeEpoch0 (epoch0Red_tightRuntime
  uniformStartRed_tightRuntime)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (atomicSessionOps_cost_pos
  liftRed_totalQueries_wOpSamp_le_totalCost wOpSamp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK wireEval_renameM)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (coinEmb dropSamplePtC isSamplePt
  liftSessBaseRed liftSessCoinBaseRed liftSessCoinBaseRed_totalQueries noSamp
  noSamplePt_sessCoinPt_liftC noSamplePt_sessPt_liftC ptStbl ptStblC sessBaseIface sessBaseReSampFn
  sessCoinBaseIface sessCoinBaseReSampFn sessCoinPtIface sessPtIface sessTblC withAtomicSmp
  withBaseSmp)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessionClassesAbs)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq PrgEq)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessOkOpB)
open Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile (SessHonestAns)
open Computational.Proofs.WordRAM.Session.SpkCompile (OuterCoinCompiled OuterCoinRedParams
  SessBaseAdvSimHoles SessBaseRedParams SessCoinBaseRedParams SessCoinBaseSimHoles
  compilePureRestAdv compileSessBaseAdv compileSessCoinBase compileSessCoinBase_runCoin
  extractPtPrfBaseWireBij extractPtPrfBase_fwdU)
open Computational.Proofs.WordRAM.Session.SpkExtCode (v1SessionRedsHaltedClamped_epoch0Red
  v1SessionRedsHaltedClamped_uniformStartRed)
open Computational.Proofs.WordRAM.Session.SpkHop2InitFinishSOK (Hop2Reach hop2PrfModeCerts
  hop2_fits_bundle ok_hop2Finish ok_hop2InitPrfTrackC valFitsW_smQT)
open Computational.Proofs.WordRAM.Session.SpkHop2LiftKit (noPtEqC_renameM noPtEqE_liftExpr
  noPtEqE_renameM wk1Expr_eq_renameM)
open Computational.Proofs.WordRAM.Session.SpkHop2PrgInst (drSimFullCerts_inst
  hop2PrgRedK_runtimeBounds hop2RecvExprCerts_inst hop2_wire4096_fit)
open Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit (Hop2BaseRuntimeBounds
  Hop2CoinRuntimeBounds Hop2LiftCtx PtEqTagWit compileHop2Prf_runAdv compileHop2Prg_runCoin_at
  hop2BaseRuntimeBounds_dynPatchInitOnlyRed hop2BaseRuntimeBounds_of_sessOK hop2CoinDynKit_W_eq
  hop2CoinRuntimeBounds_dynPatchInitOnlyRed hop2PtPrfDynKit_W_eq hop2PtPrfLiftCtx
  mkHop2CoinParamsTight mkHop2PtPrfParamsTight noPtEqC ptEqTagBase? ptEqTagCoin? unqueryPtEqC
  wOpSampNonPtEq)
open Computational.Proofs.WordRAM.Session.SpkHop2StepTrackSOK (ok_hop2StepTrackC)
open Computational.Proofs.WordRAM.Session.SpkLeakSendArm (v1SpkHaltedTier1_spkLeakRed_tightRuntime_lam)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (spkLeakRedUParams)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps (compileSessBaseAdv_runAdv_of_wOpSamp
  v1SessionRedsHaltedClamped_epoch0Red_redOps_spqrSplit
  v1SessionRedsHaltedClamped_epoch0Red_size_and_costs
  v1SessionRedsHaltedClamped_uniformStartRed_redOps_spqrSplit
  v1SessionRedsHaltedClamped_uniformStartRed_size_and_costs
  v1SpkHaltedTier1_hop2PrfRedK_redOps_spqrSplit v1SpkHaltedTier1_hop2PrgRedK_redOps_spqrSplit
  v1SpkHaltedTier1_spkLeakRed_redOps_spqrSplit v1SpkHaltedTier1_spkLeakRed_size_and_costs)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (smRBits)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SessBaseTightRuntimeBounds
  SessCoinTightRuntimeBounds dropSamplePtC_renameM_eq elimDynComp_liftStaticC
  elimDynExpr_liftStaticE isPtEqOp liftC_renameM_eq liftE_of_qFree_local mkSpkSessBaseParamsTight
  mkSpkSessCoinParamsTight noPtEqE noSamp_liftE_local noSamp_renameM_eq reSampC_renameM_eq
  renComp_eq_renameM sessBaseAdvSimHoles_tight_of_runtime sessBasePtPrfAnsPredTight
  sessBasePtPrfTightDynKit sessBasePtPrf_gsuppFiniteAll_tight
  sessBaseTightRuntimeBounds_dynPatchInitOnlyRed sessCoinBaseAnsPredTight
  sessCoinBaseSimHoles_tight_of_runtime sessCoinBaseTightDynKit sessCoinBase_gsuppFiniteAll_tight
  sessCoinTightRuntimeBounds_dynPatchInitOnlyRed spkFlatInputTy2048_dynInTy_bv256
  spkFlatInputTy2048_dynInTy_hop2Chall spkFlatInputTy2048_dynInTy_prod_bv256 spkTight_transfer_init
  wk1Comp_eq_renameM)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (spkSessRespCap spkSessXI)

namespace Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight

/-! ## §1. Tight + Inline-`.ptEq` Dynamic `Spk`, `OuterCoin`, & `SessionRAMReds` Bundles -/

section Bundles

section BundlesBase

variable (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)

/-- `(idA, idB)`-independent tight `OuterCoinRedParams` at `B = 35` (`mkSpkSessCoinParamsTight`,
capping `.spqr .spqrChainNextKey` at `2048` with zero `SpqrStateSplitInline` residual). -/
@[expose] def dynOuterCoinParamsTight :
    OuterCoinRedParams ℓ Pt C K Dh encPt encT decT lam where
  epoch0Red := mkSpkSessCoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q
    (dynEpoch0Red (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)
  uniformStartRed := mkSpkSessCoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q
    (dynUniformStartRed (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)

/-- `(idA, idB)`-independent tight `OuterCoinCompiled` pair (`r = numRegs = 16`). -/
@[expose] def dynOuterCoinCompiledTight : OuterCoinCompiled :=
  let P := dynOuterCoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
  { epoch0Red := compileSessCoinBase w P.epoch0Red
      (dynEpoch0Red (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)
    uniformStartRed := compileSessCoinBase w P.uniformStartRed
      (dynUniformStartRed (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) }

/-- `(idA, idB)`-independent inline-`.ptEq` `SessCoinBaseRedParams` for `dynHop2PrgRedKTier1` (`#28`). -/
@[expose] def dynHop2CoinParamsTight (j : ℕ) :
    SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
  mkHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q
    (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j)

/-- `(idA, idB)`-independent inline-`.ptEq` `SessBaseRedParams` for `dynHop2PrfRedKTier1` (`#29`). -/
@[expose] def dynHop2PtPrfParamsTight (j : ℕ) :
    SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) :=
  mkHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q
    (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j)

/-- `(idA, idB)`-independent tight compiled `SpkRAMReds` bundle (`r = numRegs = 16`). -/
@[expose] def dynSpkCompiledRedsTight
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
      dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) :=
      dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q) :
    SpkRAMReds where
  spkLeakRed := compileSessBaseAdv (extractPtPrfBaseWireBij ℓ Pt) w
    (mkSpkSessBaseParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q
      (dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q))
    (dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)
  spkLeakRedU := compilePureRestAdv (extractPtPrfBaseWireBij ℓ Pt) w
    (spkLeakRedUParams ℓ n Pt C K Dh encPt encT decT lam w hw0)
    (spkLeakRedUAtomicProg (Pt := Pt) ℓ)
  hop2PrgRedK j := compileSessCoinBase w (hop2PrgParams j)
    (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j)
  hop2PrfRedK j := compileSessBaseAdv (extractPtPrfBaseWireBij ℓ Pt) w (hop2PrfParams j)
    (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j)

end BundlesBase

/-- **Full `34 / 34` `(idA, idB)`-independent tight + inline-`.ptEq` dynamic `SessionRAMReds`
bundle** (`r = numRegs = 16`). -/
@[expose] noncomputable def dynSessionRAMRedsTight (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
      dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) :=
      dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q)
    (xSFig8 : ℕ := dynFig8XS ℓ n q) : SessionRAMReds :=
  let dDF := dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
    (atomicSpqrStateSplitTbl ℓ Pt w)
  let dCoin := dynOuterCoinCompiledTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
  { spk := dynSpkCompiledRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
      hop2PrgParams hop2PrfParams
    fig8 := dynFig8CompiledReds ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q xSFig8
    fs := dynFsCompiledReds ℓ Pt C encT w hw0 n q
    simFig8 := dDF.simFig8
    simDeliverForge := dDF.simDeliverForge
    epoch0Red := dCoin.epoch0Red
    uniformStartRed := dCoin.uniformStartRed
    challSimDF := dDF.challSimDF
    B_cka := dDF.B_cka
    B_prng := dDF.B_prng
    B_fs := dDF.B_fs
    B_cka_u := dDF.B_cka_u
    B_prng_u := dDF.B_prng_u
    B_fs_u := dDF.B_fs_u }

/-- **Complete `34 / 34` tight + inline-`.ptEq` `SessionRAMFamily Pt`** wrapping
`dynSessionRAMRedsTight` with `wrapSessionRAMReds w idA idB`. -/
@[expose] noncomputable def dynSessionRAMFamilyTight (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (w : ℕ) (hw0 : 0 < w) (n : ℕ)
    (hop2PrgParams : (C : Crypto) → (K : MlKem) → (Dh : DHFun (BitVec 256) Pt) →
      (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
      (lam : Pt) → (qep q : ℕ) → ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
      fun C K Dh encPt encT decT lam qep q =>
        dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q)
    (hop2PrfParams : (C : Crypto) → (K : MlKem) → (Dh : DHFun (BitVec 256) Pt) →
      (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
      (lam : Pt) → (qep q : ℕ) → ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) :=
      fun C K Dh encPt encT decT lam qep q =>
        dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q)
    (xSFig8 : ℕ → ℕ := dynFig8XS ℓ n) : SessionRAMFamily Pt :=
  fun C K idA idB Dh encPt encT decT lam qep q =>
    wrapSessionRAMReds w idA idB
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        (hop2PrgParams C K Dh encPt encT decT lam qep q)
        (hop2PrfParams C K Dh encPt encT decT lam qep q)
        (xSFig8 q))

/-- **All 34 transducers in `dynSessionRAMRedsTight` satisfy `6 ≤ .r ∧ .r ≤ 256`
(`r = numRegs = 16`).** -/
theorem dynSessionRAMRedsTight_regs_bounds {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
      dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) :=
      dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q)
    (xSFig8 : ℕ := dynFig8XS ℓ n q) :
    let R := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
      hop2PrgParams hop2PrfParams xSFig8
    (6 ≤ R.spk.spkLeakRed.r ∧ R.spk.spkLeakRed.r ≤ 256) ∧
    (6 ≤ R.spk.spkLeakRedU.r ∧ R.spk.spkLeakRedU.r ≤ 256) ∧
    (∀ j, 6 ≤ (R.spk.hop2PrgRedK j).r ∧ (R.spk.hop2PrgRedK j).r ≤ 256) ∧
    (∀ j, 6 ≤ (R.spk.hop2PrfRedK j).r ∧ (R.spk.hop2PrfRedK j).r ≤ 256) ∧
    (6 ≤ R.fs.pubRed.r ∧ R.fs.pubRed.r ≤ 256) ∧
    (∀ m, 6 ≤ (R.fs.prgRedZero m).r ∧ (R.fs.prgRedZero m).r ≤ 256) ∧
    (∀ la, 6 ≤ (R.fs.multiRed la).r ∧ (R.fs.multiRed la).r ≤ 256) ∧
    (∀ m, 6 ≤ (R.fs.slotSaltRed m).r ∧ (R.fs.slotSaltRed m).r ≤ 256) ∧
    (6 ≤ R.fs.lSaltRed.r ∧ R.fs.lSaltRed.r ≤ 256) ∧
    (∀ m, 6 ≤ (R.fs.slotWireRed m).r ∧ (R.fs.slotWireRed m).r ≤ 256) ∧
    (6 ≤ R.fs.lWireRed.r ∧ R.fs.lWireRed.r ≤ 256) ∧
    (∀ m, 6 ≤ (R.fs.prgRedAuth m).r ∧ (R.fs.prgRedAuth m).r ≤ 256) ∧
    (∀ la, 6 ≤ (R.fs.multiRedAuth la).r ∧ (R.fs.multiRedAuth la).r ≤ 256) ∧
    (6 ≤ R.fig8.challSim.r ∧ R.fig8.challSim.r ≤ 256) ∧
    (∀ i, 6 ≤ (R.fig8.privRedB i).r ∧ (R.fig8.privRedB i).r ≤ 256) ∧
    (∀ tL, 6 ≤ (R.fig8.redCKAAuth tL).r ∧ (R.fig8.redCKAAuth tL).r ≤ 256) ∧
    (∀ tL t, 6 ≤ (R.fig8.redPRNGAuth tL t).r ∧ (R.fig8.redPRNGAuth tL t).r ≤ 256) ∧
    (∀ stage la j tL t, 6 ≤ (R.fig8.redFSAuth stage la j tL t).r ∧
      (R.fig8.redFSAuth stage la j tL t).r ≤ 256) ∧
    (∀ tL i, 6 ≤ (R.fig8.redCKAPriv tL i).r ∧ (R.fig8.redCKAPriv tL i).r ≤ 256) ∧
    (∀ tL i, 6 ≤ (R.fig8.redCKAPrivU tL i).r ∧ (R.fig8.redCKAPrivU tL i).r ≤ 256) ∧
    (∀ tL i, 6 ≤ (R.fig8.redPRNGPriv tL i).r ∧ (R.fig8.redPRNGPriv tL i).r ≤ 256) ∧
    (∀ i, 6 ≤ (R.fig8.redFSPriv i).r ∧ (R.fig8.redFSPriv i).r ≤ 256) ∧
    (∀ i, 6 ≤ (R.fig8.redFSPrivCoin i).r ∧ (R.fig8.redFSPrivCoin i).r ≤ 256) ∧
    (6 ≤ R.simFig8.r ∧ R.simFig8.r ≤ 256) ∧
    (6 ≤ R.simDeliverForge.r ∧ R.simDeliverForge.r ≤ 256) ∧
    (6 ≤ R.epoch0Red.r ∧ R.epoch0Red.r ≤ 256) ∧
    (6 ≤ R.uniformStartRed.r ∧ R.uniformStartRed.r ≤ 256) ∧
    (6 ≤ R.challSimDF.r ∧ R.challSimDF.r ≤ 256) ∧
    (∀ tL t, 6 ≤ (R.B_cka tL t).r ∧ (R.B_cka tL t).r ≤ 256) ∧
    (∀ tL t, 6 ≤ (R.B_prng tL t).r ∧ (R.B_prng tL t).r ≤ 256) ∧
    (∀ stage la j tL t, 6 ≤ (R.B_fs stage la j tL t).r ∧ (R.B_fs stage la j tL t).r ≤ 256) ∧
    (∀ tL par, 6 ≤ (R.B_cka_u tL par).r ∧ (R.B_cka_u tL par).r ≤ 256) ∧
    (∀ tL par t, 6 ≤ (R.B_prng_u tL par t).r ∧ (R.B_prng_u tL par t).r ≤ 256) ∧
    (∀ stage la j tL par t, 6 ≤ (R.B_fs_u stage la j tL par t).r ∧
      (R.B_fs_u stage la j tL par t).r ≤ 256) := by
  have hr : 6 ≤ numRegs ∧ numRegs ≤ 256 := ⟨by decide, by decide⟩
  exact ⟨hr, hr, fun _ => hr, fun _ => hr, hr, fun _ => hr, fun _ => hr, fun _ => hr, hr,
    fun _ => hr, hr, fun _ => hr, fun _ => hr, hr, fun _ => hr, fun _ => hr, fun _ _ => hr,
    fun _ _ _ _ _ => hr, fun _ _ => hr, fun _ _ => hr, fun _ _ => hr, fun _ => hr, fun _ => hr,
    hr, hr, hr, hr, hr, fun _ _ => hr, fun _ _ => hr, fun _ _ _ _ _ => hr, fun _ _ => hr,
    fun _ _ _ => hr, fun _ _ _ _ _ _ => hr⟩

/-- **Exact `=` of `SessionMaps Pt ℓ` records** on `dynSessionRAMFamilyTight` across `64 ≤ w`. -/
theorem dynSessionRAMFamilyTight_toMaps_eq_dynSessionMapsAt {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {w : ℕ} (hw : 64 ≤ w) (n : ℕ)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ)
    (hop2PrgParams : (C : Crypto) → (K : MlKem) → (Dh : DHFun (BitVec 256) Pt) →
      (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
      (lam : Pt) → (qep q : ℕ) → ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
      fun C K Dh encPt encT decT lam qep q =>
        dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w (by omega) n qep q)
    (hop2PrfParams : (C : Crypto) → (K : MlKem) → (Dh : DHFun (BitVec 256) Pt) →
      (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
      (lam : Pt) → (qep q : ℕ) → ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) :=
      fun C K Dh encPt encT decT lam qep q =>
        dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w (by omega) n qep q)
    (xSFig8 : ℕ → ℕ := dynFig8XS ℓ n) :
    let hw0 : 0 < w := by omega
    let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
    ((dynSessionRAMFamilyTight ℓ Pt w hw0 n hop2PrgParams hop2PrfParams xSFig8)
      C K idA idB Dh encPt encT decT lam qep q).toMaps P w q qep =
    dynSessionMapsAt P w q qep idA idB
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        (hop2PrgParams C K Dh encPt encT decT lam qep q)
        (hop2PrfParams C K Dh encPt encT decT lam qep q)
        (xSFig8 q)) := by
  intro hw0 P
  let R := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
    (hop2PrgParams C K Dh encPt encT decT lam qep q)
    (hop2PrfParams C K Dh encPt encT decT lam qep q) (xSFig8 q)
  have hr : 6 ≤ numRegs := by decide
  obtain ⟨⟨hSpk, hFs, hF8⟩, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ :=
    wrapSessionRAMReds_toMaps_eq P hw q qep idA idB R hr hr hr hr hr (fun _ _ => hr)
      (fun _ _ => hr) (fun _ _ _ _ _ => hr) (fun _ _ => hr) (fun _ _ _ => hr)
      (fun _ _ _ _ _ _ => hr)
  have rSpk := wrapSpkRAMReds_toMaps_eq_record P hw q qep idA idB R.spk
    hr (fun _ => hr) (fun _ => hr)
  have rFs := wrapFsRAMReds_toMaps_eq_record P hw (fsQ q) (qep + 1) idA idB R.fs hr
    (fun _ => hr) (fun _ => hr) (fun _ => hr) hr (fun _ => hr) hr (fun _ => hr) (fun _ => hr)
  have rF8 := wrapFig8RAMReds_toMaps_eq_record P hw q (qep + 1) idA idB R.fig8 hr (fun _ => hr)
    (fun _ => hr) (fun _ _ => hr) (fun _ _ _ _ _ => hr) (fun _ _ => hr) (fun _ _ => hr)
    (fun _ _ => hr) (fun _ => hr) (fun _ => hr)
  change (wrapSessionRAMReds w idA idB R).toMaps P w q qep = dynSessionMapsAt P w q qep idA idB R
  cases hM : (wrapSessionRAMReds w idA idB R).toMaps P w q qep
  dsimp only [dynSessionMapsAt]
  rw [hM] at hSpk hFs hF8 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  congr 1
  · exact hSpk.trans rSpk
  · exact hF8.trans rF8
  · exact hFs.trans rFs
  · funext A; exact e1 A
  · funext A; exact e2 A
  · funext A rc; exact e3 A rc
  · funext A rc; exact e4 A rc
  · funext A; exact e5 A
  · funext tL t A; exact e6 tL t A
  · funext tL t A; exact e7 tL t A
  · funext stage la j tL t A; exact e8 stage la j tL t A
  · funext tL par A; exact e9 tL par A
  · funext tL par t A; exact e10 tL par t A
  · funext stage la j tL par t A; exact e11 stage la j tL par t A

end Bundles

/-! ## §2. Exact `size` & `cost` Shrinkage (`0` `+ 9` Drift) + Dynamic Query Bounds -/

section SizeCostAndQueries

section SizeCostHelpers

variable {ℓ : ℕ} {Pt : Type}

private def hasTopIdKeyE {O : Ops (atomicSig ℓ Pt)} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
      Expr (dynExtOps O) Γ t → Bool
  | _, _, .op o _ => match o with | .inr (.idKey _) => true | _ => false
  | _, _, .pair a b | _, _, .letE a b => hasTopIdKeyE a || hasTopIdKeyE b
  | _, _, .fst a | _, _, .snd a => hasTopIdKeyE a
  | _, _, _ => false

private def hasTopIdKeyC {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
      Comp (dynExtOps O) I Γ t → Bool
  | _, _, .ret e => hasTopIdKeyE e
  | _, _, .bind c k => hasTopIdKeyC c || hasTopIdKeyC k
  | _, _, _ => false

private theorem vecU8_len32_local (ik : IdentityKey) :
    (CryptoVerification.E2E.vecU8 ik.publicKey.bytes).length = 32 := by
  simp [CryptoVerification.E2E.vecU8, CryptoVerification.E2E.toU8, ik.publicKey.bytes.toList_length]

private theorem sc_drop {a b c d x y : ℕ} {p : Bool}
    (h : a + cond p c 0 ≤ b ∧ x + cond p d 0 ≤ y) : a ≤ b ∧ x ≤ y :=
  ⟨le_trans (Nat.le_add_right _ _) h.1, le_trans (Nat.le_add_right _ _) h.2⟩

private theorem sc_or {a₁ b₁ a₂ b₂ c : ℕ} {p q : Bool}
    (h1 : a₁ + cond p c 0 ≤ b₁) (h2 : a₂ + cond q c 0 ≤ b₂) :
    a₁ + a₂ + cond (p || q) c 0 ≤ b₁ + b₂ := by
  cases p <;> cases q <;> simp only [Bool.false_or, Bool.true_or, cond] at h1 h2 ⊢ <;> omega

local macro "sc_expr_close" : tactic =>
  `(tactic| (
    simp only [elimDynExpr, instDynExpr, hasTopIdKeyE, cond, Expr.size, Expr.cost]
    exact ⟨by omega, by omega⟩))

local macro "sc_comp_close" : tactic =>
  `(tactic| (
    simp only [elimDynComp, instDynComp, hasTopIdKeyC, cond, Comp.size, Comp.cost]
    exact ⟨by omega, by omega⟩))

private theorem elimDynExpr_size_cost_le_inst_bonus {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O)
    (hSzPure : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (p : AtomicPureOp)
      (e : Expr O Γ (p.dom ℓ Pt)), (L.mkPure p e).size = e.size + p.opSize + 1)
    (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps O) Γ t) (hno : noLIdsE e = true) :
    (elimDynExpr L e).size + cond (hasTopIdKeyE e) 31 0 ≤ (instDynExpr L idA idB e).size ∧
    (elimDynExpr L e).cost + cond (hasTopIdKeyE e) 34 0 ≤ (instDynExpr L idA idB e).cost := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => sc_expr_close
  | fst _ ih | snd _ ih =>
      obtain ⟨hs, hc⟩ := ih hno
      dsimp only [elimDynExpr, instDynExpr, hasTopIdKeyE, Expr.size, Expr.cost]
      exact ⟨by omega, by omega⟩
  | pair _ _ ih1 ih2 | letE _ _ ih1 ih2 =>
      simp only [noLIdsE, Bool.and_eq_true] at hno
      obtain ⟨hs1, hc1⟩ := ih1 hno.1; obtain ⟨hs2, hc2⟩ := ih2 hno.2
      dsimp only [elimDynExpr, instDynExpr, hasTopIdKeyE, Expr.size, Expr.cost]
      exact ⟨by have := sc_or hs1 hs2; omega, by have := sc_or hc1 hc2; omega⟩
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | inl _ ih | inr _ ih
  | some _ ih | len _ ih | tconst _ ih => obtain ⟨hs, hc⟩ := sc_drop (ih hno); sc_expr_close
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2 | tget _ _ ih1 ih2 =>
      simp only [noLIdsE, Bool.and_eq_true] at hno
      obtain ⟨hs1, hc1⟩ := sc_drop (ih1 hno.1); obtain ⟨hs2, hc2⟩ := sc_drop (ih2 hno.2)
      sc_expr_close
  | findB K _ _ ih1 ih2 | anyB K _ _ ih1 ih2 | mapB K _ _ ih1 ih2 =>
      simp only [noLIdsE, Bool.and_eq_true] at hno
      obtain ⟨hs1, hc1⟩ := sc_drop (ih1 hno.1); obtain ⟨hs2, hc2⟩ := sc_drop (ih2 hno.2)
      have := Nat.mul_le_mul_left K (Nat.add_le_add_right hs2 1)
      have := Nat.mul_le_mul_left K (Nat.add_le_add_right hc2 1); sc_expr_close
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3 =>
      simp only [noLIdsE, Bool.and_eq_true] at hno
      obtain ⟨hs1, hc1⟩ := sc_drop (ih1 hno.1.1); obtain ⟨hs2, hc2⟩ := sc_drop (ih2 hno.1.2)
      obtain ⟨hs3, hc3⟩ := sc_drop (ih3 hno.2); have := max_le_max hc2 hc3; sc_expr_close
  | foldrB K _ _ _ ih1 ih2 ih3 =>
      simp only [noLIdsE, Bool.and_eq_true] at hno
      obtain ⟨hs1, hc1⟩ := sc_drop (ih1 hno.1.1); obtain ⟨hs2, hc2⟩ := sc_drop (ih2 hno.1.2)
      obtain ⟨hs3, hc3⟩ := sc_drop (ih3 hno.2)
      have := Nat.mul_le_mul_left K (Nat.add_le_add_right hs3 1)
      have := Nat.mul_le_mul_left K (Nat.add_le_add_right hc3 1); sc_expr_close
  | tset _ _ _ ih1 ih2 ih3 =>
      simp only [noLIdsE, Bool.and_eq_true] at hno
      obtain ⟨hs1, hc1⟩ := sc_drop (ih1 hno.1.1); obtain ⟨hs2, hc2⟩ := sc_drop (ih2 hno.1.2)
      obtain ⟨hs3, hc3⟩ := sc_drop (ih3 hno.2); sc_expr_close
  | op o a ih =>
      rcases o with o | (isB | _)
      · obtain ⟨hs, hc⟩ := sc_drop (ih hno)
        simp only [elimDynExpr, instDynExpr, dynExtOps, hasTopIdKeyE, cond, Expr.size, Expr.cost]
        exact ⟨by omega, by omega⟩
      · obtain ⟨hs, hc⟩ := sc_drop (ih hno); rw [instDynExpr_cost L idA idB a] at hc
        have hcost : (instDynExpr L idA idB
            (Expr.op (O := dynExtOps O) (Sum.inr (.idKey isB)) a)).cost = a.cost + 97 := by
          rw [instDynExpr_cost]; rfl
        have hsz : (instDynExpr L idA idB
            (Expr.op (O := dynExtOps O) (Sum.inr (.idKey isB)) a)).size =
            (instDynExpr L idA idB a).size + 34 := by
          dsimp only [instDynExpr]; rw [hSzPure, hSzPure]
          have hlen := vecU8_len32_local (if isB then idB else idA)
          dsimp only [AtomicPureOp.opSize]; omega
        rw [hsz, hcost]
        cases isB <;> (simp only [elimDynExpr, hasTopIdKeyE, cond, ↓reduceIte, Bool.false_eq_true,
          Expr.size, Expr.cost]; exact ⟨by omega, by omega⟩)
      · exact Bool.noConfusion hno

private theorem elimDynComp_size_cost_le_inst_bonus {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O)
    (hSzPure : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (p : AtomicPureOp)
      (e : Expr O Γ (p.dom ℓ Pt)), (L.mkPure p e).size = e.size + p.opSize + 1)
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I Γ t) (hno : noLIdsC c = true) :
    (elimDynComp L c).size + cond (hasTopIdKeyC c) 31 0 ≤ (instDynComp L idA idB c).size ∧
    (elimDynComp L c).cost + cond (hasTopIdKeyC c) 34 0 ≤ (instDynComp L idA idB c).cost := by
  have hE := fun {Γ' t'} (e : Expr (dynExtOps O) Γ' t') he =>
    sc_drop (elimDynExpr_size_cost_le_inst_bonus L hSzPure idA idB e he)
  induction c with
  | ret e =>
      obtain ⟨hs, hc⟩ := elimDynExpr_size_cost_le_inst_bonus L hSzPure idA idB e hno
      dsimp only [elimDynComp, instDynComp, hasTopIdKeyC, Comp.size, Comp.cost]
      exact ⟨by omega, by omega⟩
  | sample _ e | query _ e => obtain ⟨hs, hc⟩ := hE e hno; sc_comp_close
  | bind _ _ ih1 ih2 =>
      simp only [noLIdsC, Bool.and_eq_true] at hno
      obtain ⟨hs1, hc1⟩ := ih1 hno.1; obtain ⟨hs2, hc2⟩ := ih2 hno.2
      dsimp only [elimDynComp, instDynComp, hasTopIdKeyC, Comp.size, Comp.cost]
      exact ⟨by have := sc_or hs1 hs2; omega, by have := sc_or hc1 hc2; omega⟩
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
      simp only [noLIdsC, Bool.and_eq_true] at hno
      obtain ⟨hsb, hcb⟩ := hE b hno.1.1; obtain ⟨hs1, hc1⟩ := sc_drop (ih1 hno.1.2)
      obtain ⟨hs2, hc2⟩ := sc_drop (ih2 hno.2); have := max_le_max hc1 hc2; sc_comp_close
  | iter K e _ ih | findM K e _ ih | anyM K e _ ih | mapM K e _ ih =>
      simp only [noLIdsC, Bool.and_eq_true] at hno
      obtain ⟨hse, hce⟩ := hE e hno.1; obtain ⟨hs, hc⟩ := sc_drop (ih hno.2)
      have := Nat.mul_le_mul_left K (Nat.add_le_add_right hs 1)
      have := Nat.mul_le_mul_left K (Nat.add_le_add_right hc 1); sc_comp_close
  | consumeFirstM K l _ mk ih =>
      simp only [noLIdsC, Bool.and_eq_true] at hno
      obtain ⟨hsl, hcl⟩ := hE l hno.1.1; obtain ⟨hs, hc⟩ := sc_drop (ih hno.1.2)
      obtain ⟨hsm, hcm⟩ := hE mk hno.2
      have := Nat.mul_le_mul_left K (Nat.add_le_add_right (Nat.add_le_add hs hsm) 1)
      have := Nat.mul_le_mul_left K (Nat.add_le_add_right hs 1)
      have := Nat.mul_le_mul_left K (Nat.add_le_add_right (Nat.add_le_add hc hcm) 1); sc_comp_close
  | foldM K l z _ ih =>
      simp only [noLIdsC, Bool.and_eq_true] at hno
      obtain ⟨hsl, hcl⟩ := hE l hno.1.1; obtain ⟨hsz, hcz⟩ := hE z hno.1.2
      obtain ⟨hs, hc⟩ := sc_drop (ih hno.2)
      have := Nat.mul_le_mul_left K (Nat.add_le_add_right hs 1)
      have := Nat.mul_le_mul_left K (Nat.add_le_add_right hc 1); sc_comp_close

private theorem expr_renameM_size_cost {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t) :
    (e.renameM ξ).size = e.size ∧ (e.renameM ξ).cost = e.cost :=
  ⟨by induction e generalizing Δ <;> simp only [Expr.renameM, Expr.size, *],
   by induction e generalizing Δ <;> simp only [Expr.renameM, Expr.cost, *]⟩

private theorem comp_renameM_size_cost {S : Sig} {O : Ops S}
    {ι : Type} {T : OracleSpec ι} {I : Iface S T} {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t) :
    (c.renameM ξ).size = c.size ∧ (c.renameM ξ).cost = c.cost :=
  ⟨by induction c generalizing Δ <;>
        simp only [Comp.renameM, Comp.size, (expr_renameM_size_cost _ _).1, *],
   by induction c generalizing Δ <;>
        simp only [Comp.renameM, Comp.cost, (expr_renameM_size_cost _ _).2, *]⟩

private theorem dynPatchInitOnlyRed_size_and_cost_le [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I G Cd
      rIn aIn aOut out)
    (hInst : instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
      defaultIdKey defaultIdKey (patchIdsInComp R₀.init) = R₀.init)
    (hHas : hasTopIdKeyC (patchIdsInComp R₀.init) = true) :
    let R_dyn := dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀
    R_dyn.size ≤ R₀.size ∧ R_dyn.init.cost ≤ R₀.init.cost ∧
    R_dyn.handle.cost = R₀.handle.cost ∧ R_dyn.finish.cost = R₀.finish.cost ∧
    ∀ q, R_dyn.totalCost q ≤ R₀.totalCost q := by
  intro R_dyn
  obtain ⟨hs, hc⟩ := elimDynComp_size_cost_le_inst_bonus
    (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) (fun _ _ => rfl)
    defaultIdKey defaultIdKey (patchIdsInComp R₀.init) (noLIdsC_patchIdsInComp R₀.init)
  simp only [hInst, hHas, cond] at hs hc
  have hInitSz : R_dyn.init.size ≤ R₀.init.size := by
    dsimp only [R_dyn, dynPatchInitOnlyRed, elimDynInitOnlyRed, mkInitOnlyDynRed,
      Comp.size, Expr.size, Expr.v0, Expr.v1]
    rw [(comp_renameM_size_cost _ _).1]; omega
  have hInitCost : R_dyn.init.cost ≤ R₀.init.cost := by
    dsimp only [R_dyn, dynPatchInitOnlyRed, elimDynInitOnlyRed, mkInitOnlyDynRed,
      Comp.cost, Expr.cost, Expr.v0, Expr.v1]
    rw [(comp_renameM_size_cost _ _).2]; omega
  refine ⟨?_, hInitCost, rfl, rfl, fun q => ?_⟩
  · dsimp only [R_dyn, dynPatchInitOnlyRed, elimDynInitOnlyRed, mkInitOnlyDynRed,
      CostedReduction.size] at hInitSz ⊢; omega
  · dsimp only [R_dyn, dynPatchInitOnlyRed, elimDynInitOnlyRed, mkInitOnlyDynRed,
      CostedReduction.totalCost] at hInitCost ⊢; omega

private def noIdPairLetE {O : Ops (atomicSig ℓ Pt)} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} → Expr O Γ t → Bool
  | _, _, .pair a b => noIdPairLetE a && noIdPairLetE b
  | _, _, .fst a => noIdPairLetE a
  | _, _, .letE a b => (patchIdPairExpr a).isNone && noIdPairLetE a && noIdPairLetE b
  | _, _, _ => true

private theorem instDynExpr_patchIdsInExpr_of_noIdPairLet_local {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr O Γ t) (h : noIdPairLetE e = true) :
    instDynExpr L idA idB (patchIdsInExpr e) = e := by
  induction e with
  | pair _ _ iha ihb =>
      simp only [noIdPairLetE, Bool.and_eq_true] at h
      simp only [patchIdsInExpr, instDynExpr, iha h.1, ihb h.2]
  | fst _ iha =>
      simp only [noIdPairLetE] at h; simp only [patchIdsInExpr, instDynExpr, iha h]
  | letE _ _ iha ihb =>
      simp only [noIdPairLetE, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
      simp only [patchIdsInExpr, h.1.1, instDynExpr, iha h.1.2, ihb h.2]
  | _ => exact instDynExpr_liftStaticE L idA idB _

end SizeCostHelpers

section InstDynPatchLocal

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (ℓ : ℕ)
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (idA idB : IdentityKey)

local macro "close_inst_patch" idA:ident "," idB:ident : tactic =>
  `(tactic| (
    repeat rw [instDynExpr_patchIdsInExpr_of_noIdPairLet_local _ $idA $idB _ rfl]
    repeat rw [instDynExpr_liftStaticE]
    rfl))

private theorem instDynComp_patch_spkInitHaltedC_local :
    instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (patchIdsInComp
        (spkInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam)) =
      spkInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam := by
  dsimp only [spkInitHaltedC, atomicDraw256, liftTy, wk1Expr, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
    Expr.v4, Expr.v5, patchIdsInComp, patchIdsInExpr, patchIdPairExpr, patchIdPairFst,
    patchIdPairBound, liftStaticC, liftStaticE, instDynComp, instDynExpr]
  rw [instDynExpr_patchIdsInExpr_of_noIdPairLet_local _ idA idB _ rfl]
  dsimp only [spkInitGsE2EE, spkInitAliceE2EE, initFixedSpkBobE, eLet, idKeyPairLitE, idKeyLitE,
    liftExpr, renExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
    patchIdsInExpr, patchIdPairExpr, patchIdPairFst, patchIdPairBound, instDynExpr, dynIdKeyE]
  close_inst_patch idA, idB

private theorem instDynComp_patch_hop2InitBodyTrackC_local (k : ℕ) :
    instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (patchIdsInComp
        (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam k)) =
      hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k := by
  cases k <;> {
    dsimp only [hop2InitBodyTrackC, drawBoolCoin, draw256Coin, atomicDraw256, liftTy, stMk, hstMk,
      hop2InitGsE2EE, hop2InitAliceE2EE, initFixedSpkBobE, eLet, idKeyPairLitE, idKeyLitE,
      liftExpr, renExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
      wk1Expr, patchIdsInComp, patchIdsInExpr, patchIdPairExpr, patchIdPairFst, patchIdPairBound,
      liftStaticC, liftStaticE, instDynComp, instDynExpr, dynIdKeyE]
    close_inst_patch idA, idB }

private theorem instDynComp_patch_hop2InitPrfTrackC_local (k : ℕ) :
    instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (patchIdsInComp
        (hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam k)) =
      hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k := by
  cases k <;> {
    dsimp only [hop2InitPrfTrackC, compCoinToPrf, wk1Comp, renComp, drawBoolCoin, draw256Coin,
      atomicDraw256, liftTy, hop2InitBodyTrackC, stMk, hstMk, hop2InitGsE2EE, hop2InitAliceE2EE,
      initFixedSpkBobE, eLet, idKeyPairLitE, idKeyLitE, liftExpr, Expr.v0, Expr.v1, Expr.v2,
      Expr.v3, Expr.v4, Expr.v5, Expr.v6, wk1Expr, Comp.renameM, renExpr, patchIdsInComp,
      patchIdsInExpr, patchIdPairExpr, patchIdPairFst, patchIdPairBound, liftStaticC, liftStaticE,
      instDynComp, instDynExpr, dynIdKeyE]
    close_inst_patch idA, idB }

private theorem instDynComp_patch_initEpoch0GsTrackC_local :
    instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (patchIdsInComp
        (initEpoch0GsTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) defaultIdKey defaultIdKey)) =
      initEpoch0GsTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB := by
  dsimp only [initEpoch0GsTrackC, initEpoch0GsWithPqrE2EC, liftCompCoins, initFixedSpkGsE, eLet,
    idKeyPairLitE, idKeyLitE, liftExpr, patchIdsInComp, patchIdsInExpr, patchIdPairExpr,
    patchIdPairFst, patchIdPairBound, instDynComp, instDynExpr, dynIdKeyE]
  repeat rw [instDynExpr_liftStaticE]
  rw [instDynExpr_patchIdsInExpr_of_noIdPairLet_local _ idA idB _ rfl]; rfl

end InstDynPatchLocal

section SizeAndCosts

variable {ℓ w n qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

private theorem dynCoin_size_and_costs_core
    (R₀ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) BV256) .unit .bool .bool)
    (hInst : instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
      defaultIdKey defaultIdKey (patchIdsInComp R₀.init) = R₀.init)
    (hHas : hasTopIdKeyC (patchIdsInComp R₀.init) = true)
    (hBnd : R₀.size ≤ 2 ^ 25 ∧ R₀.init.cost ≤ 2 ^ 29 * (q + 1) ∧
      R₀.handle.cost ≤ 2 ^ 29 * (q + 1) ∧ R₀.finish.cost ≤ 2 ^ 22 * (q + 1))
    (hTot : R₀.totalCost q ≤ ratchetCostBudgetN q (qep + 1)) :
    let R := dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀
    R.size ≤ 2 ^ 25 ∧ R.init.cost ≤ 2 ^ 29 * (q + 1) ∧
    R.handle.cost ≤ 2 ^ 29 * (q + 1) ∧ R.finish.cost ≤ 2 ^ 22 * (q + 1) ∧
    R.totalCost q ≤ ratchetCostBudgetN q (qep + 1) := by
  obtain ⟨hSzD, hcID, hcSD, hcFD, hTotD⟩ := dynPatchInitOnlyRed_size_and_cost_le R₀ hInst hHas
  exact ⟨hSzD.trans hBnd.1, hcID.trans hBnd.2.1, hcSD.symm ▸ hBnd.2.2.1,
    hcFD.symm ▸ hBnd.2.2.2, (hTotD q).trans hTot⟩

include hWin hW hℓ

/-- Size and phase-cost ceilings for `dynSpkLeakRedTier1` (`#27`). -/
theorem dynSpkLeakRedTier1_size_and_costs :
    let R := dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q
    R.size ≤ 2 ^ 25 ∧ R.init.cost ≤ 2 ^ 29 * (q + 1) ∧
    R.handle.cost ≤ 2 ^ 29 * (q + 1) ∧ R.finish.cost ≤ 2 ^ 22 * (q + 1) := by
  let R₀ := spkLeakRedHaltedTier1 (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam
    ℓ q (qepClamp qep q)
  have hR_id : (v1SpkHaltedTier1 (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
      Dh encPt encT decT lam qep q).spkLeakRed = R₀ :=
    mkSpkCostedRedsHalted_spkLeakRed _ _ _ _
  have h0 : R₀ = spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT
      defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) := by
    dsimp only [R₀]; unfold spkLeakRedHaltedTier1; simp only [hℓ, ↓reduceIte]
  obtain ⟨hSzD, hcID, hcSD, hcFD, _⟩ := dynPatchInitOnlyRed_size_and_cost_le R₀
    (by rw [h0]; exact instDynComp_patch_spkInitHaltedC_local ℓ C K Dh encPt encT decT lam _ _)
    (by rw [h0]; rfl)
  obtain ⟨hSz0, hcI0, hcS0, hcF0⟩ := v1SpkHaltedTier1_spkLeakRed_size_and_costs hWin hW hℓ
    C K defaultIdKey defaultIdKey Dh encPt encT decT lam
  dsimp only at hSz0 hcI0 hcS0 hcF0; rw [hR_id] at hSz0 hcI0 hcS0 hcF0
  exact ⟨hSzD.trans hSz0, hcID.trans hcI0, hcSD.symm ▸ hcS0,
    (hcFD.symm ▸ hcF0).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos q))⟩

/-- Size, phase-cost, and `ratchetCostBudgetN` `totalCost` ceilings for `dynEpoch0Red` (`#25`). -/
theorem dynEpoch0Red_size_and_costs :
    let R := dynEpoch0Red (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q
    R.size ≤ 2 ^ 25 ∧ R.init.cost ≤ 2 ^ 29 * (q + 1) ∧
    R.handle.cost ≤ 2 ^ 29 * (q + 1) ∧ R.finish.cost ≤ 2 ^ 22 * (q + 1) ∧
    R.totalCost q ≤ ratchetCostBudgetN q (qep + 1) := by
  let R₀ := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).epoch0Red
  have h0 : R₀ = epoch0DistinguisherProgHaltedReal (Pt := Pt) C K Dh encPt encT decT
      defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) := by
    dsimp only [R₀]; rw [v1SessionRedsHaltedClamped_epoch0Red]
    unfold epoch0DistinguisherProgHalted; simp only [hℓ, ↓reduceIte]
  rcases v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q with ⟨_, _, _, _, _, hE, _, _⟩
  exact dynCoin_size_and_costs_core C K Dh encPt encT decT lam R₀
    (by rw [h0]; exact instDynComp_patch_initEpoch0GsTrackC_local ℓ C K Dh encPt encT decT lam _ _)
    (by rw [h0]; rfl)
    (v1SessionRedsHaltedClamped_epoch0Red_size_and_costs hWin hW hℓ C K defaultIdKey defaultIdKey
      Dh encPt encT decT lam) hE.1

/-- Size, phase-cost, and `ratchetCostBudgetN` `totalCost` ceilings for `dynUniformStartRed` (`#26`). -/
theorem dynUniformStartRed_size_and_costs :
    let R := dynUniformStartRed (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q
    R.size ≤ 2 ^ 25 ∧ R.init.cost ≤ 2 ^ 29 * (q + 1) ∧
    R.handle.cost ≤ 2 ^ 29 * (q + 1) ∧ R.finish.cost ≤ 2 ^ 22 * (q + 1) ∧
    R.totalCost q ≤ ratchetCostBudgetN q (qep + 1) := by
  let R₀ := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).uniformStartRed
  have h0 : R₀ = uniformStartRedHaltedReal (Pt := Pt) C K Dh encPt encT decT
      defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) := by
    dsimp only [R₀]; rw [v1SessionRedsHaltedClamped_uniformStartRed]
    unfold uniformStartRedHalted; simp only [hℓ, ↓reduceIte]
  obtain ⟨hSz0, hcI0, hcS0, hcF0⟩ := v1SessionRedsHaltedClamped_uniformStartRed_size_and_costs
    hWin hW hℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam
  rcases v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q with ⟨_, _, _, _, _, _, hU, _⟩
  exact dynCoin_size_and_costs_core C K Dh encPt encT decT lam R₀
    (by rw [h0]; exact instDynComp_patch_initEpoch0GsTrackC_local ℓ C K Dh encPt encT decT lam _ _)
    (by rw [h0]; rfl)
    ⟨hSz0, hcI0, hcS0, hcF0.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos q))⟩ hU.1

/-- Size and phase-cost ceilings for `dynHop2PrgRedKTier1` (`#28`). -/
theorem dynHop2PrgRedKTier1_size_and_costs {j : ℕ} (hj : j < spkSwapHybridCount) :
    let R := dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j
    R.size ≤ 2 ^ 25 ∧ R.init.cost ≤ 2 ^ 29 * (q + 1) ∧
    R.handle.cost ≤ 2 ^ 29 * (q + 1) ∧ R.finish.cost ≤ 2 ^ 22 * (q + 1) :=
  let h := SpkHop2PrfDynInst.dynHop2PrgRedKTier1_size_and_costs
    hWin hW hℓ C K Dh encPt encT decT lam hj
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos q))⟩

/-- Size and phase-cost ceilings for `dynHop2PrfRedKTier1` (`#29`). -/
theorem dynHop2PrfRedKTier1_size_and_costs {j : ℕ} (hj : j < spkSwapHybridCount) :
    let R := dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j
    R.size ≤ 2 ^ 25 ∧ R.init.cost ≤ 2 ^ 29 * (q + 1) ∧
    R.handle.cost ≤ 2 ^ 29 * (q + 1) ∧ R.finish.cost ≤ 2 ^ 22 * (q + 1) :=
  let h := SpkHop2PrfDynInst.dynHop2PrfRedKTier1_size_and_costs
    hWin hW hℓ C K Dh encPt encT decT lam hj
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos q))⟩

end SizeAndCosts

private theorem ptStblC_sCost_pos {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    (s : (coinOnlyIface ℓ Pt).smp.Samp) (hs : (ptStblC ℓ Pt s).isSome = true) :
    1 ≤ (coinOnlyIface ℓ Pt).smp.sCost s := by
  rcases s with _ | _ | (_ | _ | _ | _) <;>
    first | exact Bool.noConfusion hs | (show 1 ≤ 12; decide)

section QueryBounds

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (lam : Pt) (qep q : ℕ)

/-- Primitive `wOpSamp` query bound (`≤ ratchetCostBudgetN q (qep + 1)`) for `dynEpoch0Red`. -/
theorem dynEpoch0Red_wOpSamp_le :
    (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam
      (dynEpoch0Red (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)).totalQueries
      (wOpSamp (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt))
      (fun _ => 0) q ≤ ratchetCostBudgetN q (qep + 1) := by
  rw [liftSessCoinBaseRed_totalQueries,
    liftRed_dynEpoch0Red_totalQueries_eq (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q]
  rcases v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q with ⟨_, _, _, _, _, hE, _, _⟩
  exact (liftRed_totalQueries_wOpSamp_le_totalCost (I := coinOnlyIface ℓ Pt)
    (Emb := coinEmb (sessPrimSpec ℓ Pt)) (tbl := sessTblC ℓ Pt C K Dh encPt encT decT lam)
    (stbl := ptStblC ℓ Pt) (fun o _ => atomicSessionOps_cost_pos o) ptStblC_sCost_pos
    _ q).trans hE.1

/-- Primitive `wOpSamp` query bound (`≤ ratchetCostBudgetN q (qep + 1)`) for `dynUniformStartRed`. -/
theorem dynUniformStartRed_wOpSamp_le :
    (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam
      (dynUniformStartRed (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)).totalQueries
      (wOpSamp (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt))
      (fun _ => 0) q ≤ ratchetCostBudgetN q (qep + 1) := by
  rw [liftSessCoinBaseRed_totalQueries,
    liftRed_dynUniformStartRed_totalQueries_eq (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q]
  rcases v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q with ⟨_, _, _, _, _, _, hU, _⟩
  exact (liftRed_totalQueries_wOpSamp_le_totalCost (I := coinOnlyIface ℓ Pt)
    (Emb := coinEmb (sessPrimSpec ℓ Pt)) (tbl := sessTblC ℓ Pt C K Dh encPt encT decT lam)
    (stbl := ptStblC ℓ Pt) (fun o _ => atomicSessionOps_cost_pos o) ptStblC_sCost_pos
    _ q).trans hU.1

/-- Linear `wOpSampNonPtEq` primitive-query bound (`≤ spkHopBudgetN q qep ℓ`) for
`dynHop2PrgRedKTier1` (`#28`). -/
theorem dynHop2PrgRedKTier1_wOpSampNonPtEq_le {j : ℕ} (hj : j < spkSwapHybridCount) :
    (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam
      (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j)).totalQueries
      (wOpSampNonPtEq (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt))
      (fun _ => 0) q ≤ spkHopBudgetN q qep ℓ :=
  SpkHop2PrfDynInst.dynHop2PrgRedKTier1_wOpSampNonPtEq_le C K Dh encPt encT decT lam qep q hj

/-- Linear `wOpSampNonPtEq` primitive-query bound (`≤ spkHopBudgetN q qep ℓ`) for
`dynHop2PrfRedKTier1` (`#29`). -/
theorem dynHop2PrfRedKTier1_wOpSampNonPtEq_le {j : ℕ} (hj : j < spkSwapHybridCount) :
    (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)
      (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j)).totalQueries
      (wOpSampNonPtEq (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)))
      (fun _ => 0) q ≤ spkHopBudgetN q qep ℓ :=
  SpkHop2PrfDynInst.dynHop2PrfRedKTier1_wOpSampNonPtEq_le C K Dh encPt encT decT lam qep q hj

/-- Game-challenge (`PtPrfG Pt`) query bound (`≤ q`) for `dynHop2PrfRedKTier1` (`#29`). -/
theorem dynHop2PrfRedKTier1_totalQueries_le {j : ℕ} (_hj : j < spkSwapHybridCount) :
    (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j).totalQueries
      (fun _ => 1) (fun _ => 0) q ≤ q :=
  SpkHop2PrfDynInst.dynHop2PrfRedKTier1_totalQueries_le C K Dh encPt encT decT lam qep q _hj

end QueryBounds

end SizeCostAndQueries

/-! ## §3. Closed Dynamic Runtime Bounds, `SimHoles`, & Agreements -/

section DynamicRuntimeAndAgree

private theorem valFitsW_bv256 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw64 : 64 ≤ w)
    (x : BitVec 256) : ValFitsW w (aEnc ℓ Pt) BV256 x := by
  change Fits w (BitCodec.encode x).length
  rw [encode_bitVec_length]
  exact lt_of_lt_of_le (by decide : 256 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)

private theorem pt768_of_fixed {Pt : Type} [BitCodec Pt]
    (h : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) :
    ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := by
  obtain ⟨k, hk, hEq⟩ := h; exact fun p => (hEq p).trans_le (hk.trans (by decide))

/-- **Closed dynamic `#27` (`dynSpkLeakRedTier1`) `SessBaseTightRuntimeBounds`** (`0` residual
hypotheses). -/
noncomputable def dynSpkLeakRedTier1_tightRuntime {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hnMin : sessionWireMin ≤ n)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    SessBaseTightRuntimeBounds n q hLaw hWin
      (dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) := by
  let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
  let R_real := fun a b => spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT a b lam
    ℓ q (qepClamp qep q)
  have hTier : ∀ a b,
      spkLeakRedHaltedTier1 (Pt := Pt) C K Dh encPt encT decT a b lam ℓ q (qepClamp qep q) =
        R_real a b := fun _ _ => by unfold spkLeakRedHaltedTier1; simp only [hℓ, ↓reduceIte]; rfl
  have hR_id : ∀ a b,
      (v1SpkHaltedTier1 (Pt := Pt) ℓ C K a b Dh encPt encT decT lam qep q).spkLeakRed =
        R_real a b := fun a b => (mkSpkCostedRedsHalted_spkLeakRed _ _ _ _).trans (hTier a b)
  have hOps₀ : RedOps (fun o => sessOkOpB o = true) (R_real defaultIdKey defaultIdKey) := by
    have h := v1SpkHaltedTier1_spkLeakRed_redOps_spqrSplit (ℓ := ℓ) (Pt := Pt)
      C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q
    rwa [hR_id] at h
  dsimp only [dynSpkLeakRedTier1]
  exact (congrArg (dynPatchInitOnlyRed L) (hTier defaultIdKey defaultIdKey).symm) ▸
    sessBaseTightRuntimeBounds_dynPatchInitOnlyRed n q hLaw hWin (valFitsW_bv256 hWin.1)
      (R_real defaultIdKey defaultIdKey) hOps₀ R_real (fun _ _ => rfl)
      (fun a b => instDynComp_patch_spkInitHaltedC_local ℓ C K Dh encPt encT decT lam a b)
      (fun _ _ => rfl) (fun _ _ => rfl)
      (fun a b => (hR_id a b) ▸ v1SpkHaltedTier1_spkLeakRed_tightRuntime_lam hWin hLaw hPtFixed
        hnMin C K a b Dh encPt encT decT lam qep q hℓ hq32 hW)

/-- **Closed `SessBaseAdvSimHoles` for `dynSpkLeakRedTier1` (`#27`)**. -/
theorem dynSpkLeakRedTier1_simHoles {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hnMin : sessionWireMin ≤ n)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 := pos_of_ramWordWindow hWin
    let R := dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q
    SessBaseAdvSimHoles (extractPtPrfBaseWireBij ℓ Pt) (gameOf (SessG ℓ))
      ((defaultIdKey, defaultIdKey), (0 : BitVec 256))
      hw0 q ((sessionClassesAbs Pt ℓ w n q).sess)
      (mkSpkSessBaseParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R := by
  obtain ⟨hSz, hcI, hcS, hcF⟩ := dynSpkLeakRedTier1_size_and_costs hWin hW hℓ C K Dh encPt encT
    decT lam
  exact sessBaseAdvSimHoles_tight_of_runtime hLaw hPtFixed hWin hW hℓ
    ((defaultIdKey, defaultIdKey), (0 : BitVec 256))
    (spkFlatInputTy2048_dynInTy_bv256 ℓ w n Pt hWin.2) _
    (dynSpkLeakRedTier1_redOps_spqrSplit C K Dh encPt encT decT lam qep q) hSz hcI hcS hcF
    (dynSpkLeakRedTier1_tightRuntime hWin hLaw hPtFixed hnMin C K Dh encPt encT decT lam qep q
      hℓ hq32 hW)

/-- **Closed `AdvEq` agreement for dynamic `#27` (`dynSpkLeakRedTier1`) on `dynSessionRAMRedsTight`**. -/
theorem dynSpkLeakRed_agree_tight {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hnMin : sessionWireMin ≤ n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT 0 :=
      dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) n qep q)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0
        (extractPtPrfBaseIface ℓ Pt) :=
      dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) n qep q)
    (xSFig8 : ℕ := dynFig8XS ℓ n q) :
    let hw0 := pos_of_ramWordWindow hWin
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let R_dyn := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q
      hop2PrgParams hop2PrfParams xSFig8
    let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
    let R_spk := v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
    ∀ s X, (sessionClassesAbs Pt ℓ w n q).sess X →
      AdvEq (M.spk.spkLeakRed s X) (evalSpkLeakRed R_spk.spkLeakRed s X) := by
  intro hw0 P_args R_dyn M R_spk s X hX
  have hR_id : R_spk.spkLeakRed =
      spkLeakRedHaltedTier1 (Pt := Pt) C K Dh encPt encT decT idA idB 0 ℓ q (qepClamp qep q) :=
    mkSpkCostedRedsHalted_spkLeakRed _ _ _ _
  have hRes := compileSessBaseAdv_runAdv_of_wOpSamp (extractPtPrfBaseWireBij ℓ Pt)
    (extractPtPrfBase_fwdU ℓ Pt) (gameOf (SessG ℓ))
    ((defaultIdKey, defaultIdKey), (0 : BitVec 256)) hw0 q (q + 1) (spkHopBudgetN q qep ℓ)
    ((sessionClassesAbs Pt ℓ w n q).sess) _ _
    (dynSpkLeakRedTier1_wOpSamp_le C K Dh encPt encT decT 0 qep q)
    (dynSpkLeakRedTier1_gameQueries_le C K Dh encPt encT decT 0 qep q)
    (dynSpkLeakRedTier1_simHoles hWin hLaw hPtFixed hnMin C K Dh encPt encT decT 0 qep q hℓ hq32 hW)
    ((idA, idB), s) X hX
  dsimp only [evalSpkLeakRed]
  rw [hR_id, ← dynSpkLeakRedTier1_eval ℓ C K idA idB Dh encPt encT decT 0 qep q s]
  exact hRes

private noncomputable def dynOuterCoin_tightRuntime_core {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n q : ℕ} (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (R_cl R_real : IdentityKey → IdentityKey →
      CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt)
        (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) BV256) .unit .bool .bool)
    (hR_id : ∀ a b, R_cl a b = R_real a b)
    (hσ : ∀ a b, (R_real a b).σ = (R_real defaultIdKey defaultIdKey).σ)
    (hInit : ∀ a b,
      instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) a b
        (patchIdsInComp (R_real defaultIdKey defaultIdKey).init) =
      hσ a b ▸ (R_real a b).init)
    (hHdl : ∀ a b, hσ a b ▸ (R_real a b).handle = (R_real defaultIdKey defaultIdKey).handle)
    (hFin : ∀ a b, hσ a b ▸ (R_real a b).finish = (R_real defaultIdKey defaultIdKey).finish)
    (hOps : RedOps (fun o => sessOkOpB o = true) (R_cl defaultIdKey defaultIdKey))
    (hRun : ∀ a b, SessCoinTightRuntimeBounds n q hLaw hWin (R_cl a b)) :
    SessCoinTightRuntimeBounds n q hLaw hWin
      (dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
        (R_cl defaultIdKey defaultIdKey)) := by
  let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
  have hOps₀ : RedOps (fun o => sessOkOpB o = true) (R_real defaultIdKey defaultIdKey) := by
    rwa [hR_id defaultIdKey defaultIdKey] at hOps
  exact (congrArg (dynPatchInitOnlyRed L) (hR_id defaultIdKey defaultIdKey).symm) ▸
    sessCoinTightRuntimeBounds_dynPatchInitOnlyRed n q hLaw hWin
      (fun x : (Ty.prod (BV256 (ℓ := ℓ) (Pt := Pt)) BV256).denote =>
        ⟨valFitsW_bv256 hWin.1 x.1, valFitsW_bv256 hWin.1 x.2⟩)
      (R_real defaultIdKey defaultIdKey) hOps₀ R_real hσ hInit hHdl hFin
      (fun a b => hR_id a b ▸ hRun a b)

section DynCoinRun

variable {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ}
  (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
  (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  (qep q : ℕ) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
include hWin hLaw hPtFixed hℓ hq32 hW

/-- **Closed dynamic `#25` (`dynEpoch0Red`) `SessCoinTightRuntimeBounds`** (`0` residual
hypotheses). -/
noncomputable def dynEpoch0Red_tightRuntime :
    SessCoinTightRuntimeBounds n q hLaw hWin
      (dynEpoch0Red (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) :=
  dynOuterCoin_tightRuntime_core hWin hLaw C K Dh encPt encT decT lam
    (fun a b => (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K a b Dh encPt encT decT lam qep q).epoch0Red)
    (fun a b => epoch0DistinguisherProgHaltedReal (Pt := Pt) C K Dh encPt encT decT a b lam ℓ q
      (qepClamp qep q))
    (fun _ _ => by rw [v1SessionRedsHaltedClamped_epoch0Red]; unfold epoch0DistinguisherProgHalted
                   simp only [hℓ, ↓reduceIte])
    (fun _ _ => rfl) (fun a b => instDynComp_patch_initEpoch0GsTrackC_local ℓ C K Dh encPt encT decT lam a b)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (v1SessionRedsHaltedClamped_epoch0Red_redOps_spqrSplit (ℓ := ℓ) C K defaultIdKey defaultIdKey
      Dh encPt encT decT lam qep q)
    (fun a b => epoch0Red_tightRuntime ℓ w Pt hLaw hWin (pt768_of_fixed hPtFixed)
      C K Dh encPt encT decT lam a b hℓ hq32 hW)

/-- **Closed dynamic `#26` (`dynUniformStartRed`) `SessCoinTightRuntimeBounds`** (`0` residual
hypotheses). -/
noncomputable def dynUniformStartRed_tightRuntime :
    SessCoinTightRuntimeBounds n q hLaw hWin
      (dynUniformStartRed (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) :=
  dynOuterCoin_tightRuntime_core hWin hLaw C K Dh encPt encT decT lam
    (fun a b => (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K a b Dh encPt encT decT lam qep q).uniformStartRed)
    (fun a b => uniformStartRedHaltedReal (Pt := Pt) C K Dh encPt encT decT a b lam ℓ q
      (qepClamp qep q))
    (fun _ _ => by rw [v1SessionRedsHaltedClamped_uniformStartRed]; unfold uniformStartRedHalted
                   simp only [hℓ, ↓reduceIte])
    (fun _ _ => rfl) (fun a b => instDynComp_patch_initEpoch0GsTrackC_local ℓ C K Dh encPt encT decT lam a b)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (v1SessionRedsHaltedClamped_uniformStartRed_redOps_spqrSplit (ℓ := ℓ) C K defaultIdKey defaultIdKey
      Dh encPt encT decT lam qep q)
    (fun a b => uniformStartRed_tightRuntime ℓ w Pt hLaw hWin (pt768_of_fixed hPtFixed)
      C K Dh encPt encT decT lam a b hℓ hq32 hW)

end DynCoinRun

section DynCoinSim

variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ w n : ℕ} (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
  (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  (qep q : ℕ) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
include hWin hLaw hPtFixed hℓ hq32 hW

/-- **Closed `SessCoinBaseSimHoles` for `dynEpoch0Red` (`#25`)**. -/
theorem dynEpoch0Red_simHoles :
    let hw0 := pos_of_ramWordWindow hWin
    let R := dynEpoch0Red (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q
    SessCoinBaseSimHoles (gameOf (SessG ℓ))
      (fun x : (dynInTy (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) BV256)).denote =>
        ((defaultIdKey, defaultIdKey), x.2))
      hw0 q ((sessionClassesAbs Pt ℓ w n q).sess)
      (mkSpkSessCoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R := by
  obtain ⟨hSz, hcI, hcS, hcF, _⟩ := dynEpoch0Red_size_and_costs hWin hW hℓ C K Dh encPt encT decT lam
  exact sessCoinBaseSimHoles_tight_of_runtime hLaw hPtFixed hWin hW hℓ _
    (spkFlatInputTy2048_dynInTy_prod_bv256 ℓ w n Pt hWin.2) _
    (dynEpoch0Red_redOps_spqrSplit C K Dh encPt encT decT lam qep q) hSz hcI hcS hcF
    (dynEpoch0Red_tightRuntime hWin hLaw hPtFixed C K Dh encPt encT decT lam qep q hℓ hq32 hW)

/-- **Closed `SessCoinBaseSimHoles` for `dynUniformStartRed` (`#26`)**. -/
theorem dynUniformStartRed_simHoles :
    let hw0 := pos_of_ramWordWindow hWin
    let R := dynUniformStartRed (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q
    SessCoinBaseSimHoles (gameOf (SessG ℓ))
      (fun x : (dynInTy (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) BV256)).denote =>
        ((defaultIdKey, defaultIdKey), x.2))
      hw0 q ((sessionClassesAbs Pt ℓ w n q).sess)
      (mkSpkSessCoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R := by
  obtain ⟨hSz, hcI, hcS, hcF, _⟩ := dynUniformStartRed_size_and_costs hWin hW hℓ C K Dh encPt encT
    decT lam
  exact sessCoinBaseSimHoles_tight_of_runtime hLaw hPtFixed hWin hW hℓ _
    (spkFlatInputTy2048_dynInTy_prod_bv256 ℓ w n Pt hWin.2) _
    (dynUniformStartRed_redOps_spqrSplit C K Dh encPt encT decT lam qep q) hSz hcI hcS hcF
    (dynUniformStartRed_tightRuntime hWin hLaw hPtFixed C K Dh encPt encT decT lam qep q hℓ hq32 hW)

end DynCoinSim

/-- **Closed `PrgEq` agreements for dynamic `#25` (`epoch0Red`) and `#26` (`uniformStartRed`)
on `dynSessionRAMRedsTight`**. -/
theorem dynOuterCoin_agree_tight {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT 0 :=
      dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) n qep q)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0
        (extractPtPrfBaseIface ℓ Pt) :=
      dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) n qep q)
    (xSFig8 : ℕ := dynFig8XS ℓ n q) :
    let hw0 := pos_of_ramWordWindow hWin
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let R_dyn := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q
      hop2PrgParams hop2PrfParams xSFig8
    let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
    let M_cl := dslMaps q
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)
    (∀ X, (sessionClassesAbs Pt ℓ w n q).sess X → PrgEq (M.epoch0Red X) (M_cl.epoch0Red X)) ∧
    (∀ X, (sessionClassesAbs Pt ℓ w n q).sess X →
      PrgEq (M.uniformStartRed X) (M_cl.uniformStartRed X)) := by
  intro hw0 P_args R_dyn M M_cl
  obtain ⟨_, _, _, _, hTotE⟩ := dynEpoch0Red_size_and_costs hWin hW hℓ C K Dh encPt encT decT 0
  obtain ⟨_, _, _, _, hTotU⟩ := dynUniformStartRed_size_and_costs hWin hW hℓ C K Dh encPt encT decT 0
  refine ⟨fun X hX rc => ?_, fun X hX rc => ?_⟩
  · have hRes := compileSessCoinBase_runCoin (gameOf (SessG ℓ))
      (fun x : (dynInTy (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) BV256)).denote =>
        ((defaultIdKey, defaultIdKey), x.2)) hw0 q (ratchetCostBudgetN q (qep + 1))
      ((sessionClassesAbs Pt ℓ w n q).sess) _ _ hTotE
      (dynEpoch0Red_simHoles hWin hLaw hPtFixed C K Dh encPt encT decT 0 qep q hℓ hq32 hW)
      ((idA, idB), rc) X hX
    dsimp only [M_cl, dslMaps]
    rwa [← dynEpoch0Red_eval ℓ C K idA idB Dh encPt encT decT 0 qep q rc (fun _ => X)]
  · have hRes := compileSessCoinBase_runCoin (gameOf (SessG ℓ))
      (fun x : (dynInTy (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) BV256)).denote =>
        ((defaultIdKey, defaultIdKey), x.2)) hw0 q (ratchetCostBudgetN q (qep + 1))
      ((sessionClassesAbs Pt ℓ w n q).sess) _ _ hTotU
      (dynUniformStartRed_simHoles hWin hLaw hPtFixed C K Dh encPt encT decT 0 qep q hℓ hq32 hW)
      ((idA, idB), rc) X hX
    dsimp only [M_cl, dslMaps]
    rwa [← dynUniformStartRed_eval ℓ C K idA idB Dh encPt encT decT 0 qep q rc (fun _ => X)]

section NoPtEqAndPatch

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "LSess" => pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam

private theorem noPtEqE_elimDynExpr_patchIdsInExpr {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} (e : Expr AOps Γ t) (h : noPtEqE e = true) :
    noPtEqE (elimDynExpr LSess (patchIdsInExpr e)) = true := by
  induction e with
  | pair _ _ iha ihb =>
      simp only [noPtEqE, Bool.and_eq_true] at h
      simp only [patchIdsInExpr, elimDynExpr, noPtEqE, iha h.1, ihb h.2, Bool.and_self]
  | fst _ iha => simp only [patchIdsInExpr, elimDynExpr, noPtEqE, iha h]
  | letE a b iha ihb =>
      simp only [noPtEqE, Bool.and_eq_true] at h; dsimp only [patchIdsInExpr]
      cases hp : patchIdPairExpr a with
      | none => simp only [elimDynExpr, noPtEqE, iha h.1, ihb h.2, Bool.and_self]
      | some a' =>
          cases a with
          | pair p restE =>
              cases p with
              | pair _ _ =>
                  have hr : noPtEqE restE = true := (Bool.and_eq_true_iff.mp h.1).2
                  dsimp only [patchIdPairExpr, patchIdPairFst] at hp
                  unfold patchIdPairBound at hp; split at hp
                  · cases hp
                    simp only [elimDynExpr, dynIdKeyE, elimDynExpr_liftStaticE, noPtEqE,
                      ↓reduceIte, Bool.false_eq_true, noPtEqE_renameM, hr, h.2, Bool.and_self]
                  · cases hp
              | _ => cases hp
          | _ => cases hp
  | _ => dsimp only [patchIdsInExpr]; rw [elimDynExpr_liftStaticE, noPtEqE_renameM]; exact h

private theorem noPtEqC_elimDynComp_patchIdsInComp {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp AOps I Γ t) (h : noPtEqC c = true) :
    noPtEqC (elimDynComp LSess (patchIdsInComp c)) = true := by
  induction c with
  | ret e => exact noPtEqE_elimDynExpr_patchIdsInExpr e h
  | bind _ _ ihc ihk =>
      simp only [noPtEqC, Bool.and_eq_true] at h
      simp only [patchIdsInComp, elimDynComp, noPtEqC, ihc h.1, ihk h.2, Bool.and_self]
  | _ => dsimp only [patchIdsInComp]; rw [elimDynComp_liftStaticC, noPtEqC_renameM]; exact h

private theorem noPtEqC_compCoinToPrf [SampleableType Pt] {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} (c : Comp AOps (coinOnlyIface ℓ Pt) Γ t) :
    noPtEqC (compCoinToPrf c) = noPtEqC c := by
  induction c with
  | query q _ => exact Empty.elim q
  | _ => simp only [compCoinToPrf, noPtEqC, *]

private theorem noPtEqC_hop2InitBodyTrackC [SampleableType Pt] (idA' idB' : IdentityKey) (j : ℕ) :
    noPtEqC (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA' idB' lam j) =
      true := by
  let Γ6 : List (Ty (atomicSig ℓ Pt)) :=
    [BV256, BV256, BV256, BV256, BV256, .bool, .prod BV256 (hop2ChallTy ℓ Pt)]
  have hno_gs : noPtEqE (wk1Expr (Γ := Γ6) (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA' idB'))) =
      true := by rw [wk1Expr_eq_renameM, noPtEqE_renameM]; exact noPtEqE_liftExpr _
  have hB : ∀ {Γ}, noPtEqC (drawBoolCoin (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Γ := Γ)) = true := rfl
  have h256 : ∀ {Γ}, noPtEqC (draw256Coin (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Γ := Γ)) = true := rfl
  cases j <;> {
    dsimp only [hop2InitBodyTrackC, ↓reduceIte, Nat.add_one_ne_zero, hstMk, stMk, auxMk,
      initKemTrackAtomicE, initV1BraidStAtomicE,
      Computational.Proofs.Game.PromotedCostedReds.SimFig8State.eLet, sPureOp, sessPureOp,
      sessSpqrKemOp, sGroupOp, sessGroupOp, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
      Expr.v6, noPtEqC, noPtEqE, isPtEqOp]
    rw [hB, h256, h256, h256, h256, h256, hno_gs]; rfl }

private theorem noPtEqC_hop2InitPrfTrackC [SampleableType Pt] (idA' idB' : IdentityKey) (j : ℕ) :
    noPtEqC (hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA' idB' lam j) =
      true := by
  dsimp only [hop2InitPrfTrackC]; rw [noPtEqC_compCoinToPrf]; dsimp only [noPtEqC, noPtEqE]
  have h256 : ∀ {Γ}, noPtEqC (draw256Coin (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Γ := Γ)) = true := rfl
  rw [h256, h256, wk1Comp_eq_renameM, noPtEqC_renameM, noPtEqC_hop2InitBodyTrackC]; rfl

private theorem exprOps_of_noPtEqE_local {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr AOps Γ t) (h : noPtEqE e = true) : ExprOps (fun o => isPtEqOp o = false) e := by
  induction e with
  | op _ _ ih =>
      simp only [noPtEqE, Bool.and_eq_true, Bool.not_eq_true'] at h; exact ⟨h.1, ih h.2⟩
  | _ => simp_all [noPtEqE, ExprOps]

private theorem compOps_of_noPtEqC_local {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp AOps I Γ t)
    (h : noPtEqC c = true) : CompOps (fun o => isPtEqOp o = false) c := by
  induction c <;> simp_all [noPtEqC, CompOps, exprOps_of_noPtEqE_local]

private theorem unqueryPtEqC_eq_self_of_queriesIn_local {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (cm : Comp AOps J Γ t)
    (h : QueriesIn (fun g => (ptEqTag? g).isNone = true) cm) :
    unqueryPtEqC ptEqTag? cm = cm := by
  induction cm with
  | query g _ =>
      dsimp only [unqueryPtEqC]; cases hp : ptEqTag? g with
      | none => rfl | some _ => simp [QueriesIn, hp] at h
  | _ => simp_all [unqueryPtEqC, QueriesIn]

private theorem queriesIn_dropSamplePtC_local [SampleableType Pt] {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} {U : J.Tag → Prop} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (cm : Comp AOps (withAtomicSmp J) Γ t) (hno : noSamp isSamplePt cm = true),
      QueriesIn (I := withAtomicSmp J) U cm → QueriesIn (I := withBaseSmp J) U (dropSamplePtC cm hno)
  | _, _, .ret _ => fun _ _ => trivial
  | _, _, .sample s _ => by
      rcases s with _ | _ | (_ | _ | _ | _) <;>
        exact fun hno _ => by first | exact Bool.noConfusion hno | exact trivial
  | _, _, .query _ _ => fun _ h => h
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      fun _ h => ⟨queriesIn_dropSamplePtC_local c _ h.1, queriesIn_dropSamplePtC_local k _ h.2⟩
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      fun _ h => queriesIn_dropSamplePtC_local b _ h

private theorem unqueryPtEqC_lift_local [SampleableType Pt] {ι₀ ι' : Type}
    {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'}
    (I₀ : Iface (atomicSig ℓ Pt) T₀) (Emb : TEmbed T₀ T')
    (tbl : OpQTbl AOps T') (stbl : SampQTbl (withAtomicSmp I₀) T')
    (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
    (ptEqTag? : (g : (reSampI _ f).Tag) →
      Option (PtEqTagWit ((reSampI _ f).dom g) ((reSampI _ f).cod g)))
    (hTag : ∀ g : (withOpQ (withAtomicSmp I₀) Emb tbl stbl).Tag,
      (match g with | .inl ⟨o, _⟩ => isPtEqOp o = false | _ => True) →
      (ptEqTag? g).isNone = true)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp AOps (withAtomicSmp I₀) Γ t)
    (hno_s : noSamp (J := withOpQ (withAtomicSmp I₀) Emb tbl stbl) isSamplePt
      (liftC (withAtomicSmp I₀) Emb tbl stbl c) = true)
    (hno : noPtEqC c = true) :
    unqueryPtEqC (J := reSampI _ f) ptEqTag?
      (reSampC f (dropSamplePtC (J := withOpQ (withAtomicSmp I₀) Emb tbl stbl)
        (liftC (withAtomicSmp I₀) Emb tbl stbl c) hno_s)) =
    reSampC f (dropSamplePtC (J := withOpQ (withAtomicSmp I₀) Emb tbl stbl)
      (liftC (withAtomicSmp I₀) Emb tbl stbl c) hno_s) := by
  apply unqueryPtEqC_eq_self_of_queriesIn_local
  refine (queriesIn_reSampC f _ _).mpr ?_
  apply queriesIn_dropSamplePtC_local (J := withOpQ (withAtomicSmp I₀) Emb tbl stbl)
  refine QueriesIn.mono hTag _ (queriesIn_liftC
    (U := fun g : (withOpQ (withAtomicSmp I₀) Emb tbl stbl).Tag =>
      match g with | .inl ⟨o, _⟩ => isPtEqOp o = false | _ => True)
    (fun _ _ => trivial) c ?_ (queriesIn_true c))
  exact CompOps.mono (P := fun o => isPtEqOp o = false)
    (Q := fun o => ∀ h : (tbl o).isSome = true,
      match (Sum.inl ⟨o, h⟩ : (withOpQ (withAtomicSmp I₀) Emb tbl stbl).Tag) with
      | .inl ⟨o', _⟩ => isPtEqOp o' = false | _ => True)
    (fun _ h _ => h) c (compOps_of_noPtEqC_local c hno)

private theorem noPtEqC_dynPatchInitOnlyRed_init {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {rIn : Ty (atomicSig ℓ Pt)}
    {R₀' : CostedReduction AOps I (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool}
    (h : noPtEqC R₀'.init = true) :
    noPtEqC (dynPatchInitOnlyRed LSess R₀').init = true := by
  dsimp only [dynPatchInitOnlyRed, elimDynInitOnlyRed, mkInitOnlyDynRed, noPtEqC, noPtEqE]
  rw [noPtEqC_renameM, noPtEqC_elimDynComp_patchIdsInComp _ h]; rfl

end NoPtEqAndPatch

section Hop2DynPatch

variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "LSess" => pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam

/-- Unified top-level `SessOK` init transfer across `dynPatchInitOnlyRed` for both Hop-2 coin
(`#28`) and base (`#29`) regimes; kept as a top-level `private theorem` so `whnf` never inspects
its proof term inside `noncomputable def`s. -/
private theorem hop2_dynPatch_initOK (hWin : RAMWordWindow w) {rIn : Ty (atomicSig ℓ Pt)}
    {ι₀ ι' : Type} {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'}
    (I₀ : Iface (atomicSig ℓ Pt) T₀) (Emb : TEmbed T₀ T')
    (tbl : OpQTbl AOps T') (stbl : SampQTbl (withAtomicSmp I₀) T')
    (hPure : ∀ p : AtomicPureOp, qFree tbl ((LSess).mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    (hStbl : ∀ s, isSamplePt s = true → (stbl s).isSome = true)
    (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
    (A : AnsPred (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f))
    (hFin : GsuppFiniteAll (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f) A)
    (W W_h2 : SiteD AOps (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f))
    (hW_eq : W_h2 = W)
    (ptEqTag? : (g : (reSampI _ f).Tag) →
      Option (PtEqTagWit ((reSampI _ f).dom g) ((reSampI _ f).cod g)))
    (hTag : ∀ g : (withOpQ (withAtomicSmp I₀) Emb tbl stbl).Tag,
      (match g with | .inl ⟨o, _⟩ => isPtEqOp o = false | _ => True) →
      (ptEqTag? g).isNone = true)
    (hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
    (R₀ : CostedReduction AOps (withAtomicSmp I₀) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool)
    (init_id : IdentityKey → IdentityKey → Comp AOps (withAtomicSmp I₀) [rIn] (.prod .unit R₀.σ))
    (hno_id : ∀ a b, noSamp (J := withOpQ (withAtomicSmp I₀) Emb tbl stbl) isSamplePt
      (liftC (withAtomicSmp I₀) Emb tbl stbl (init_id a b)) = true)
    (hno_dyn : noSamp (J := withOpQ (withAtomicSmp I₀) Emb tbl stbl) isSamplePt
      (liftC (withAtomicSmp I₀) Emb tbl stbl (dynPatchInitOnlyRed LSess R₀).init) = true)
    (hNoPtStatic : ∀ a b, noPtEqC (init_id a b) = true)
    (hInstPatch : ∀ a b, instDynComp LSess a b (patchIdsInComp R₀.init) = init_id a b)
    (Reach_id : IdentityKey → IdentityKey → rIn.denote → ℕ → R₀.σ.denote → Prop)
    (hFits_id : ∀ a b x₀,
      compFitsW w (aEnc ℓ Pt) A
        (unqueryPtEqC (J := reSampI _ f) ptEqTag?
          (reSampC f (dropSamplePtC (J := withOpQ (withAtomicSmp I₀) Emb tbl stbl)
            (liftC (withAtomicSmp I₀) Emb tbl stbl (init_id a b)) (hno_id a b))))
        (.cons x₀ .nil))
    (hDyn_id : ∀ a b x₀,
      dynX A W_h2
        (unqueryPtEqC (J := reSampI _ f) ptEqTag?
          (reSampC f (dropSamplePtC (J := withOpQ (withAtomicSmp I₀) Emb tbl stbl)
            (liftC (withAtomicSmp I₀) Emb tbl stbl (init_id a b)) (hno_id a b))))
        (.cons x₀ .nil) ≤ spkSessXI ℓ q n)
    (hReach_id : ∀ a b x₀ v,
      v ∈ gsupp (reSampI _ f) A
        (wireEval (unqueryPtEqC (J := reSampI _ f) ptEqTag?
          (reSampC f (dropSamplePtC (J := withOpQ (withAtomicSmp I₀) Emb tbl stbl)
            (liftC (withAtomicSmp I₀) Emb tbl stbl (init_id a b)) (hno_id a b))))
          (.cons x₀ .nil)) →
      Reach_id a b x₀ q v.2) :
    SessOK (I := reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f)
      w (aEnc ℓ Pt) A W (fun _ => True)
      (reSampC f (dropSamplePtC (J := withOpQ (withAtomicSmp I₀) Emb tbl stbl)
        (liftC (withAtomicSmp I₀) Emb tbl stbl (dynPatchInitOnlyRed LSess R₀).init) hno_dyn))
      (fun ρ v => Reach_id (ρ.get .zero).1.1 (ρ.get .zero).1.2 (ρ.get .zero).2 q v.2)
      (spkSessXI ℓ q n) := by
  have hTr (a b : IdentityKey) (x₀ : rIn.denote) := by
    have hUq := unqueryPtEqC_lift_local I₀ Emb tbl stbl f ptEqTag?
      (fun g hg => hTag g (by cases g <;> exact hg)) (init_id a b)
      (hno_id a b) (hNoPtStatic a b)
    exact spkTight_transfer_init n q hWin I₀ Emb tbl stbl hPure hStbl f A hFin W hInFit
      R₀ (init_id a b) a b x₀ (hInstPatch a b) (hno_id a b) hno_dyn (Reach_id a b x₀)
      (by have hf := hFits_id a b x₀; rwa [hUq] at hf)
      (by have hd := hDyn_id a b x₀; rwa [hUq, hW_eq] at hd)
      (fun v hv => hReach_id a b x₀ v (by rwa [hUq]))
  exact
    { fits := fun ρ _ _ => by rcases ρ with _ | ⟨⟨⟨a, b⟩, x₀⟩, _ | _⟩; exact (hTr a b x₀).1
      post := fun ρ _ _ v hv => by rcases ρ with _ | ⟨⟨⟨a, b⟩, x₀⟩, _ | _⟩; exact (hTr a b x₀).2.2 v hv
      dyn := fun ρ _ _ => by rcases ρ with _ | ⟨⟨⟨a, b⟩, x₀⟩, _ | _⟩; exact (hTr a b x₀).2.1 }

private noncomputable def hop2PrfRedK_runtimeBounds_local {qep : ℕ}
    (hLaw : LawfulBitCodec Pt) (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) {j : ℕ} (hj : j < spkSwapHybridCount) :
    Hop2BaseRuntimeBounds n q hLaw hPt768 hWin
      (spkHop2PrfProgHaltedReal (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q
        (qepClamp qep q) j) := by
  have hj16 : j < 16 := by unfold spkSwapHybridCount at hj; omega
  obtain ⟨h2qFit, h2q144, hCapFit, _, hqepFit, hnFit⟩ := hop2_fits_bundle hWin hW hℓ
  let hctx := hop2PtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hTag : hctx.ptEqTag? =
      ptEqTagBase? (ℓ := ℓ) (Pt := Pt) (W := PtPrfG Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (I := extractPtPrfBaseIface ℓ Pt) := by
    funext g; rcases g with (⟨(((p | _) | o) | _) | _, _⟩ | _) <;> try rfl
    cases o <;> rfl
  have hOps0 : RedOps (fun o => sessOkOpB o = true)
      (spkHop2PrfProgHaltedReal (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q
        (qepClamp qep q) j) := by
    have h := v1SpkHaltedTier1_hop2PrfRedK_redOps_spqrSplit (ℓ := ℓ) (Pt := Pt)
      C K idA idB Dh encPt encT decT lam qep q hj
    dsimp only [v1SpkHaltedTier1] at h
    rw [mkSpkCostedRedsHalted_hop2PrfRedK_of_lt _ _ _ _ hj] at h
    unfold spkHop2PrfProgHaltedTier1 at h; simpa only [hℓ, hj16, and_self, ↓reduceIte] using h
  exact hop2BaseRuntimeBounds_of_sessOK (ℓ := ℓ) (rIn := BV256) hLaw hPt768 hWin
    (valFitsW_bv256 hWin.1) (fun t ht => (valFitsW_smQT Pt hWin.1 hℓ hnFit t ht).1) _ hOps0
    (fun _ rem st => Hop2Reach ℓ w Pt q rem st) (fun _ _ _ _ h => h.1)
    (fun x => by
      have hi := ok_hop2InitPrfTrackC hLaw hWin hPt768 hCapFit C K idA idB Dh encPt encT decT lam
        q n j (P := fun ρ => ρ.get .zero = x)
      dsimp only [Hop2LiftCtx.OK, Hop2LiftCtx.liftUqC] at hi; rwa [hTag] at hi)
    (fun x rem t hrem ht => by
      have hs := ok_hop2StepTrackC hctx
        (hop2PrfModeCerts hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
        (drSimFullCerts_inst hctx.base) (hop2RecvExprCerts_inst hctx) hℓ hj16 hrem h2qFit h2q144
        (hop2_wire4096_fit hWin hℓ hW) hqepFit hnFit t ht
        (P := fun ρ => Hop2Reach ℓ w Pt q (rem + 1) (ρ.get .zero) ∧
          ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t) (fun _ h => h)
      dsimp only [Hop2LiftCtx.OK, Hop2LiftCtx.liftUqC] at hs; rwa [hTag] at hs)
    (fun x rem b _ => by
      have hf := ok_hop2Finish hctx q n
        (P := fun ρ => Hop2Reach ℓ w Pt q rem (ρ.get .zero) ∧ ρ.get (.succ .zero) = b)
      dsimp only [Hop2LiftCtx.OK, Hop2LiftCtx.liftUqC] at hf; rwa [hTag] at hf)

private noncomputable def hop2Coin_dynPatch (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hWin : RAMWordWindow w)
    {rIn σ : Ty (atomicSig ℓ Pt)} (hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
    (init_id : IdentityKey → IdentityKey → Comp AOps (coinOnlyIface ℓ Pt) [rIn] (.prod .unit σ))
    (hdl₀ : Comp AOps (coinOnlyIface ℓ Pt) [σ, (e2eSessionCodec ℓ Pt).Q] (.prod (e2eSessionCodec ℓ Pt).R σ))
    (fin₀ : Comp AOps (coinOnlyIface ℓ Pt) [σ, .bool] .bool)
    (hOps₀ : RedOps (fun o => sessOkOpB o = true)
      (CostedReduction.mk (G := SessG ℓ) (C := e2eSessionCodec ℓ Pt)
        σ (init_id defaultIdKey defaultIdKey) hdl₀ fin₀))
    (hNoPt : ∀ a b, noPtEqC (init_id a b) = true)
    (hInst : ∀ a b, instDynComp LSess a b (patchIdsInComp (init_id defaultIdKey defaultIdKey)) = init_id a b)
    (hRun' : ∀ a b, Hop2CoinRuntimeBounds n q hLaw hPt768 hWin
      (CostedReduction.mk (G := SessG ℓ) (C := e2eSessionCodec ℓ Pt) σ (init_id a b) hdl₀ fin₀)) :
    Hop2CoinRuntimeBounds n q hLaw hPt768 hWin
      (dynPatchInitOnlyRed LSess
        (CostedReduction.mk (G := SessG ℓ) (C := e2eSessionCodec ℓ Pt)
          σ (init_id defaultIdKey defaultIdKey) hdl₀ fin₀)) :=
  let R_id : IdentityKey → IdentityKey →
      CostedReduction AOps (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool :=
    fun a b => ⟨σ, init_id a b, hdl₀, fin₀⟩
  hop2CoinRuntimeBounds_dynPatchInitOnlyRed n q hLaw hPt768 hWin hInFit
    (R_id defaultIdKey defaultIdKey) hOps₀
    (noPtEqC_dynPatchInitOnlyRed_init (R₀' := R_id defaultIdKey defaultIdKey) (hNoPt _ _))
    R_id (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hRun'
    (hop2_dynPatch_initOK (n := n) (q := q) hWin (coinOnlyIface ℓ Pt)
      (coinEmb (sessPrimSpec ℓ Pt)) (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt)
      (fun _ => rfl)
      (by rintro (_ | _ | (_ | _ | _ | _)) h <;> first | exact Bool.noConfusion h | rfl)
      (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (sessCoinBase_gsuppFiniteAll_tight hLaw w (pos_of_ramWordWindow hWin))
      (sessCoinBaseTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W _
      (hop2CoinDynKit_W_eq ℓ Pt hLaw hPt768 C K Dh encPt encT decT lam hWin.1) ptEqTagCoin?
      (by rintro (⟨(((p | _) | o) | _) | _, _⟩ | _) h <;>
            first | rfl | (cases o <;> first | exact Bool.noConfusion h | rfl))
      hInFit (R_id defaultIdKey defaultIdKey) init_id
      (fun a b => noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam (init_id a b))
      (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam _) hNoPt hInst
      (fun a b => (hRun' a b).Reach) (fun a b x₀ => (hRun' a b).fitsInit x₀)
      (fun a b x₀ => ((hRun' a b).hio x₀).dynInit) (fun a b x₀ v hv => (hRun' a b).reachInit x₀ v hv))

private noncomputable def hop2Base_dynPatch (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hWin : RAMWordWindow w)
    {rIn σ : Ty (atomicSig ℓ Pt)} (hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
    (init_id : IdentityKey → IdentityKey →
      Comp AOps (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) [rIn] (.prod .unit σ))
    (hdl₀ : Comp AOps (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
      [σ, (e2eSessionCodec ℓ Pt).Q] (.prod (e2eSessionCodec ℓ Pt).R σ))
    (fin₀ : Comp AOps (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) [σ, .bool] .bool)
    (hOps₀ : RedOps (fun o => sessOkOpB o = true)
      (CostedReduction.mk (G := SessG ℓ) (C := e2eSessionCodec ℓ Pt)
        σ (init_id defaultIdKey defaultIdKey) hdl₀ fin₀))
    (hNoPt : ∀ a b, noPtEqC (init_id a b) = true)
    (hInst : ∀ a b, instDynComp LSess a b (patchIdsInComp (init_id defaultIdKey defaultIdKey)) = init_id a b)
    (hRun' : ∀ a b, Hop2BaseRuntimeBounds n q hLaw hPt768 hWin
      (CostedReduction.mk (G := SessG ℓ) (C := e2eSessionCodec ℓ Pt) σ (init_id a b) hdl₀ fin₀)) :
    Hop2BaseRuntimeBounds n q hLaw hPt768 hWin
      (dynPatchInitOnlyRed LSess
        (CostedReduction.mk (G := SessG ℓ) (C := e2eSessionCodec ℓ Pt)
          σ (init_id defaultIdKey defaultIdKey) hdl₀ fin₀)) :=
  let R_id : IdentityKey → IdentityKey →
      CostedReduction AOps (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ)
        (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool :=
    fun a b => ⟨σ, init_id a b, hdl₀, fin₀⟩
  hop2BaseRuntimeBounds_dynPatchInitOnlyRed n q hLaw hPt768 hWin hInFit
    (R_id defaultIdKey defaultIdKey) hOps₀
    (noPtEqC_dynPatchInitOnlyRed_init (R₀' := R_id defaultIdKey defaultIdKey) (hNoPt _ _))
    R_id (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hRun'
    (hop2_dynPatch_initOK (n := n) (q := q) hWin (extractPtPrfBaseIface ℓ Pt)
      (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
      (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) (fun _ => rfl)
      (by rintro (_ | _ | (_ | _ | _ | _)) h <;> first | exact Bool.noConfusion h | rfl)
      (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)
        w (pos_of_ramWordWindow hWin))
      (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (sessBasePtPrf_gsuppFiniteAll_tight hLaw w (pos_of_ramWordWindow hWin))
      (sessBasePtPrfTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W _
      (hop2PtPrfDynKit_W_eq ℓ Pt hLaw hPt768 C K Dh encPt encT decT lam hWin.1) ptEqTagBase?
      (by rintro (⟨(((p | _) | o) | _) | _, _⟩ | (_ | _)) h <;>
            first | rfl | (cases o <;> first | exact Bool.noConfusion h | rfl))
      hInFit (R_id defaultIdKey defaultIdKey) init_id
      (fun a b => noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) (init_id a b))
      (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) _)
      hNoPt hInst
      (fun a b => (hRun' a b).Reach) (fun a b x₀ => (hRun' a b).fitsInit x₀)
      (fun a b x₀ => ((hRun' a b).hio x₀).dynInit) (fun a b x₀ v hv => (hRun' a b).reachInit x₀ v hv))

end Hop2DynPatch

section DynHop2Run

variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
  (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hWin : RAMWordWindow w)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hℓ : ℓ < 10 ^ 6)
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
include hLaw hPt768 hWin hW hℓ

/-- **Closed dynamic `#28` (`dynHop2PrgRedKTier1`) `Hop2CoinRuntimeBounds`** (`0` residual
hypotheses). -/
noncomputable def dynHop2PrgRedKTier1_runtimeBounds {j : ℕ} (hj : j < spkSwapHybridCount) :
    Hop2CoinRuntimeBounds n q hLaw hPt768 hWin
      (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j) := by
  have hj16 : j < 16 := by unfold spkSwapHybridCount at hj; omega
  let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
  have hTier : ∀ a b,
      spkHop2PrgProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT a b lam ℓ q (qepClamp qep q) j =
      spkHop2PrgProgHaltedReal (Pt := Pt) C K Dh encPt encT decT a b lam ℓ q (qepClamp qep q) j :=
    fun _ _ => by unfold spkHop2PrgProgHaltedTier1; simp only [hℓ, hj16, and_self, ↓reduceIte]
  have hR_id : ∀ a b,
      (v1SpkHaltedTier1 (Pt := Pt) ℓ C K a b Dh encPt encT decT lam qep q).hop2PrgRedK j =
        spkHop2PrgProgHaltedReal (Pt := Pt) C K Dh encPt encT decT a b lam ℓ q (qepClamp qep q) j :=
    fun a b => (mkSpkCostedRedsHalted_hop2PrgRedK_of_lt _ _ _ _ hj).trans (hTier a b)
  dsimp only [dynHop2PrgRedKTier1]
  exact (congrArg (dynPatchInitOnlyRed L) (hTier defaultIdKey defaultIdKey)).symm ▸
    hop2Coin_dynPatch hLaw hPt768 hWin
      (fun x : (Ty.prod (BV256 (ℓ := ℓ) (Pt := Pt)) (hop2ChallTy ℓ Pt)).denote =>
        ⟨valFitsW_bv256 hWin.1 x.1, valFitsW_bv256 hWin.1 x.2.1, valFitsW_bv256 hWin.1 x.2.2⟩)
      _ _ _
      (by have h := v1SpkHaltedTier1_hop2PrgRedK_redOps_spqrSplit (ℓ := ℓ) (Pt := Pt)
            C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q hj
          rwa [hR_id] at h)
      (fun a b => noPtEqC_hop2InitBodyTrackC a b j)
      (fun a b => instDynComp_patch_hop2InitBodyTrackC_local ℓ C K Dh encPt encT decT lam a b j)
      (fun a b => by
        have hr := hop2PrgRedK_runtimeBounds hLaw hPt768 hWin hW hℓ C K a b Dh encPt encT decT lam hj
        rwa [hR_id] at hr)

/-- **Closed dynamic `#29` (`dynHop2PrfRedKTier1`) `Hop2BaseRuntimeBounds`** (`0` residual
hypotheses). -/
noncomputable def dynHop2PrfRedKTier1_runtimeBounds {j : ℕ} (hj : j < spkSwapHybridCount) :
    Hop2BaseRuntimeBounds n q hLaw hPt768 hWin
      (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j) := by
  have hj16 : j < 16 := by unfold spkSwapHybridCount at hj; omega
  let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
  have hTier : ∀ a b,
      spkHop2PrfProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT a b lam ℓ q (qepClamp qep q) j =
      spkHop2PrfProgHaltedReal (Pt := Pt) C K Dh encPt encT decT a b lam ℓ q (qepClamp qep q) j :=
    fun _ _ => by unfold spkHop2PrfProgHaltedTier1; simp only [hℓ, hj16, and_self, ↓reduceIte]
  dsimp only [dynHop2PrfRedKTier1]
  exact (congrArg (dynPatchInitOnlyRed L) (hTier defaultIdKey defaultIdKey)).symm ▸
    hop2Base_dynPatch hLaw hPt768 hWin (valFitsW_bv256 hWin.1) _ _ _
      (by have h := v1SpkHaltedTier1_hop2PrfRedK_redOps_spqrSplit (ℓ := ℓ) (Pt := Pt)
            C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q hj
          dsimp only [v1SpkHaltedTier1] at h
          rwa [mkSpkCostedRedsHalted_hop2PrfRedK_of_lt _ _ _ _ hj, hTier] at h)
      (fun a b => noPtEqC_hop2InitPrfTrackC a b j)
      (fun a b => instDynComp_patch_hop2InitPrfTrackC_local ℓ C K Dh encPt encT decT lam a b j)
      (fun a b => hop2PrfRedK_runtimeBounds_local hLaw hPt768 hWin hW hℓ C K a b Dh encPt encT
        decT lam hj)

end DynHop2Run

section DynHop2Agree

variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ w n : ℕ} (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
  (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
  (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (qep q : ℕ) (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
include hWin hLaw hPtFixed hℓ hW

/-- **Closed `PrgEq` agreement for dynamic `#28` (`dynHop2PrgRedKTier1`) on
`dynSessionRAMRedsTight`**. -/
theorem dynHop2PrgRedKTier1_agree_tight
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0
        (extractPtPrfBaseIface ℓ Pt) :=
      dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) n qep q)
    (xSFig8 : ℕ := dynFig8XS ℓ n q) :
    let hw0 := pos_of_ramWordWindow hWin
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let R_dyn := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q
      (dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q)
      hop2PrfParams xSFig8
    let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
    let R_spk := v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
    ∀ j < spkSwapHybridCount, ∀ s X, (sessionClassesAbs Pt ℓ w n q).sess X →
      PrgEq (M.spk.hop2PrgRedK j s X) (evalSpkSwapPrgHybrid (R_spk.hop2PrgRedK j) s X) := by
  intro hw0 P_args R_dyn M R_spk j hj s X hX rc
  obtain ⟨hSz, hcI, hcS, hcF⟩ := dynHop2PrgRedKTier1_size_and_costs hWin hW hℓ
    C K Dh encPt encT decT 0 hj
  have hR_id : R_spk.hop2PrgRedK j =
      spkHop2PrgProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT idA idB 0 ℓ q
        (qepClamp qep q) j := mkSpkCostedRedsHalted_hop2PrgRedK_of_lt _ _ _ _ hj
  have hRes := compileHop2Prg_runCoin_at hLaw hPtFixed hWin hW hℓ
    (rIn := dynInTy (.prod BV256 (hop2ChallTy ℓ Pt)))
    (fun x => ((defaultIdKey, defaultIdKey), ((0 : BitVec 256), x.2.2)))
    (spkFlatInputTy2048_dynInTy_hop2Chall ℓ w n Pt hWin.2) _
    (dynHop2PrgRedKTier1_redOps_spqrSplit C K Dh encPt encT decT 0 qep q hj) hSz hcI hcS hcF
    (dynHop2PrgRedKTier1_wOpSampNonPtEq_le C K Dh encPt encT decT 0 qep q hj)
    (dynHop2PrgRedKTier1_runtimeBounds hLaw (pt768_of_fixed hPtFixed) hWin hW hℓ
      C K Dh encPt encT decT 0 hj) ((idA, idB), (s, rc)) X hX
  dsimp only [evalSpkSwapPrgHybrid]
  rwa [hR_id, ← dynHop2PrgRedKTier1_eval ℓ C K idA idB Dh encPt encT decT 0 qep q j (s, rc) (fun _ => X)]

/-- **Closed `AdvEq` agreement for dynamic `#29` (`dynHop2PrfRedKTier1`) on
`dynSessionRAMRedsTight`**. -/
theorem dynHop2PrfRedKTier1_agree_tight
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT 0 :=
      dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) n qep q)
    (xSFig8 : ℕ := dynFig8XS ℓ n q) :
    let hw0 := pos_of_ramWordWindow hWin
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let R_dyn := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q
      hop2PrgParams
      (dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q)
      xSFig8
    let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
    let R_spk := v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
    ∀ j < spkSwapHybridCount, ∀ s X, (sessionClassesAbs Pt ℓ w n q).sess X →
      AdvEq (M.spk.hop2PrfRedK j s X) (evalSpkSwapPrfHybrid (R_spk.hop2PrfRedK j) s X) := by
  intro hw0 P_args R_dyn M R_spk j hj s X hX
  obtain ⟨hSz, hcI, hcS, hcF⟩ := dynHop2PrfRedKTier1_size_and_costs hWin hW hℓ
    C K Dh encPt encT decT 0 hj
  have hR_id : R_spk.hop2PrfRedK j =
      spkHop2PrfProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT idA idB 0 ℓ q
        (qepClamp qep q) j := mkSpkCostedRedsHalted_hop2PrfRedK_of_lt _ _ _ _ hj
  have hRes := compileHop2Prf_runAdv hLaw hPtFixed hWin hW hℓ
    (rIn := dynInTy BV256) ((defaultIdKey, defaultIdKey), (0 : BitVec 256))
    (spkFlatInputTy2048_dynInTy_bv256 ℓ w n Pt hWin.2) _
    (dynHop2PrfRedKTier1_redOps_spqrSplit C K Dh encPt encT decT 0 qep q hj) hSz hcI hcS hcF
    (dynHop2PrfRedKTier1_totalQueries_le C K Dh encPt encT decT 0 qep q hj)
    (dynHop2PrfRedKTier1_wOpSampNonPtEq_le C K Dh encPt encT decT 0 qep q hj)
    (dynHop2PrfRedKTier1_runtimeBounds hLaw (pt768_of_fixed hPtFixed) hWin hW hℓ
      C K Dh encPt encT decT 0 hj) ((idA, idB), s) X hX
  dsimp only [evalSpkSwapPrfHybrid]
  rwa [hR_id, ← dynHop2PrfRedKTier1_eval ℓ C K idA idB Dh encPt encT decT 0 qep q j s (fun _ => X)]

end DynHop2Agree

end DynamicRuntimeAndAgree

/-! ## §4. Closed `SessHonestAns (128 * ℓ + 2 ^ 27) w` on `dynEpoch0Red` (`#25`) & `dynUniformStartRed` (`#26`) -/

section HonestAns

section HonestAnsCore

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hw0 : 0 < w)
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "CI" => coinOnlyIface ℓ Pt
local notation "CEmb" => coinEmb (sessPrimSpec ℓ Pt)
local notation "CTbl" => sessTblC ℓ Pt C K Dh encPt encT decT lam
local notation "CPtJ" => sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam
local notation "CBJ" => sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
local notation "CF" => sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
local notation "LE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam)

private noncomputable def liftCoinReE {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr AOps Γ t) : Comp AOps (reSampI CBJ CF) Γ t :=
  reSampC CF (dropSamplePtC (J := CPtJ) (liftE CI CEmb CTbl (ptStblC ℓ Pt) e)
    (noSamp_liftE_local CI CEmb CTbl (ptStblC ℓ Pt) isSamplePt e))

private noncomputable def liftCoinReC {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp AOps CI Γ t) : Comp AOps (reSampI CBJ CF) Γ t :=
  reSampC CF (dropSamplePtC (J := CPtJ) (liftC CI CEmb CTbl (ptStblC ℓ Pt) c)
    (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam c))

private abbrev coinGsupp {α : Type} (oa : OracleComp (unifSpec + wireSpec (reSampI CBJ CF)) α) :
    Set α :=
  gsupp (reSampI _ CF) (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam) oa

private theorem liftCoinRe_congr {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c₁ c₂ : Comp AOps (withAtomicSmp CPtJ) Γ t} (heq : c₁ = c₂)
    (h₁ : noSamp (J := CPtJ) isSamplePt c₁ = true) (h₂ : noSamp (J := CPtJ) isSamplePt c₂ = true) :
    reSampC CF (dropSamplePtC (J := CPtJ) c₁ h₁) = reSampC CF (dropSamplePtC (J := CPtJ) c₂ h₂) := by
  subst heq; rfl

private theorem liftCoinReC_ret {Γ t} (e : Expr AOps Γ t) :
    liftCoinReC hw0 (.ret e) = liftCoinReE hw0 e := rfl

private theorem liftCoinReC_bind {Γ a b} (c : Comp AOps CI Γ a) (k : Comp AOps CI (a :: Γ) b) :
    liftCoinReC hw0 (.bind c k) = .bind (liftCoinReC hw0 c) (liftCoinReC hw0 k) := rfl

private theorem liftCoinReE_of_qFree {Γ t} (e : Expr AOps Γ t) (hq : qFree CTbl e = true) :
    liftCoinReE hw0 e = .ret e :=
  liftCoinRe_congr hw0 (liftE_of_qFree_local CI CEmb CTbl (ptStblC ℓ Pt) e hq) _ rfl

private theorem liftCoinReC_ite_of_qFree {Γ t} (b : Expr AOps Γ .bool) (c d : Comp AOps CI Γ t)
    (hq : qFree CTbl b = true) :
    liftCoinReC hw0 (.ite b c d) = .ite b (liftCoinReC hw0 c) (liftCoinReC hw0 d) :=
  liftCoinRe_congr hw0
    (show liftC CI CEmb CTbl (ptStblC ℓ Pt) (.ite b c d) =
        .ite b (liftC CI CEmb CTbl (ptStblC ℓ Pt) c) (liftC CI CEmb CTbl (ptStblC ℓ Pt) d) from by
      dsimp only [liftC]; simp only [hq, ↓reduceIte]) _
    (Bool.and_eq_true_iff.mpr ⟨noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam c,
      noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam d⟩)

private theorem liftCoinReC_caseOpt_of_qFree {Γ a t} (e : Expr AOps Γ (.opt a))
    (n : Comp AOps CI Γ t) (s : Comp AOps CI (a :: Γ) t) (hq : qFree CTbl e = true) :
    liftCoinReC hw0 (.caseOpt e n s) = .caseOpt e (liftCoinReC hw0 n) (liftCoinReC hw0 s) :=
  liftCoinRe_congr hw0
    (show liftC CI CEmb CTbl (ptStblC ℓ Pt) (.caseOpt e n s) =
        .caseOpt e (liftC CI CEmb CTbl (ptStblC ℓ Pt) n) (liftC CI CEmb CTbl (ptStblC ℓ Pt) s) from by
      dsimp only [liftC]; simp only [hq, ↓reduceIte]) _
    (Bool.and_eq_true_iff.mpr ⟨noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam n,
      noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam s⟩)

private theorem liftCoinReC_caseSum_of_qFree {Γ a b t} (e : Expr AOps Γ (.sum a b))
    (l : Comp AOps CI (a :: Γ) t) (r : Comp AOps CI (b :: Γ) t) (hq : qFree CTbl e = true) :
    liftCoinReC hw0 (.caseSum e l r) = .caseSum e (liftCoinReC hw0 l) (liftCoinReC hw0 r) :=
  liftCoinRe_congr hw0
    (show liftC CI CEmb CTbl (ptStblC ℓ Pt) (.caseSum e l r) =
        .caseSum e (liftC CI CEmb CTbl (ptStblC ℓ Pt) l) (liftC CI CEmb CTbl (ptStblC ℓ Pt) r) from by
      dsimp only [liftC]; simp only [hq, ↓reduceIte]) _
    (Bool.and_eq_true_iff.mpr ⟨noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam l,
      noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam r⟩)

private theorem liftCoinReC_renameM {Γ Δ t} (c : Comp AOps CI Γ t)
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    liftCoinReC hw0 (c.renameM ξ) = (liftCoinReC hw0 c).renameM ξ := by
  have h1 := liftC_renameM_eq CI CEmb CTbl (ptStblC ℓ Pt) c ξ
  have hno := (noSamp_renameM_eq (J := CPtJ) isSamplePt _ (Δ := Δ) ξ).trans
    (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam c)
  exact (liftCoinRe_congr hw0 h1 _ hno).trans
    ((congrArg (reSampC CF) (dropSamplePtC_renameM_eq (J := CPtJ) _
      (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam c) ξ hno)).trans
      (reSampC_renameM_eq CF _ ξ))

private theorem gsupp_liftCoinReC_ret_pair_fst_eq {Γ ta tb} (a : Expr AOps Γ ta)
    (b : Expr AOps Γ tb) (hqa : qFree CTbl a = true) (ρ : Env Γ) {v : (Ty.prod ta tb).denote}
    (hv : v ∈ coinGsupp hw0 (wireEval (liftCoinReC hw0 (.ret (.pair a b))) ρ)) :
    v.1 = a.eval ρ := by
  by_cases hqp : qFree CTbl (.pair a b) = true
  · rw [liftCoinReC_ret, liftCoinReE_of_qFree hw0 (.pair a b) hqp] at hv
    cases mem_gsupp_pure hv; rfl
  · have hl : liftE CI CEmb CTbl (ptStblC ℓ Pt) (.pair a b) =
        .bind (.ret a) (.bind (liftE CI CEmb CTbl (ptStblC ℓ Pt) b).wk1
          (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
      dsimp only [liftE, guardQ]
      simp only [hqp, Bool.false_eq_true, ↓reduceIte,
        liftE_of_qFree_local CI CEmb CTbl (ptStblC ℓ Pt) a hqa]
    have hno_b_wk : noSamp (J := CPtJ) isSamplePt
        ((liftE CI CEmb CTbl (ptStblC ℓ Pt) b).wk1 (a := ta)) = true :=
      (noSamp_renameM_eq (J := CPtJ) isSamplePt _ (Δ := ta :: Γ) (fun ⦃_⦄ u => .succ u)).trans
        (noSamp_liftE_local CI CEmb CTbl (ptStblC ℓ Pt) isSamplePt b)
    have hre : liftCoinReC hw0 (.ret (.pair a b)) = .bind (.ret a)
        (.bind (reSampC CF (dropSamplePtC (J := CPtJ) _ hno_b_wk))
          (.ret (.pair (.var (.succ .zero)) (.var .zero)))) :=
      liftCoinRe_congr hw0 hl _
        (Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr ⟨hno_b_wk, rfl⟩⟩)
    rw [hre] at hv
    obtain ⟨_, hxa, hv1⟩ := mem_gsupp_bind hv; cases mem_gsupp_pure hxa
    obtain ⟨_, _, hv2⟩ := mem_gsupp_bind hv1; cases mem_gsupp_pure hv2; rfl

private theorem mem_gsupp_liftCoinReC_ite_any {Γ t} {b : Expr AOps Γ .bool}
    {c d : Comp AOps CI Γ t} {ρ : Env Γ} {v : t.denote}
    (hv : v ∈ coinGsupp hw0 (wireEval (liftCoinReC hw0 (.ite b c d)) ρ)) :
    v ∈ coinGsupp hw0 (wireEval (liftCoinReC hw0 c) ρ) ∨
    v ∈ coinGsupp hw0 (wireEval (liftCoinReC hw0 d) ρ) := by
  by_cases hqb : qFree CTbl b = true
  · rw [liftCoinReC_ite_of_qFree hw0 b c d hqb] at hv; dsimp only [wireEval] at hv
    split at hv <;> [exact Or.inl hv; exact Or.inr hv]
  · have hl : liftC CI CEmb CTbl (ptStblC ℓ Pt) (.ite b c d) =
        .bind (liftE CI CEmb CTbl (ptStblC ℓ Pt) b) (.ite (.var .zero)
          ((liftC CI CEmb CTbl (ptStblC ℓ Pt) c).wk1 (a := .bool))
          ((liftC CI CEmb CTbl (ptStblC ℓ Pt) d).wk1 (a := .bool))) := by
      dsimp only [liftC]; simp only [hqb, Bool.false_eq_true, ↓reduceIte]
    have hno_wk : ∀ (x : Comp AOps CI Γ t), noSamp (J := CPtJ) isSamplePt
        ((liftC CI CEmb CTbl (ptStblC ℓ Pt) x).wk1 (a := .bool)) = true := fun x =>
      (noSamp_renameM_eq (J := CPtJ) isSamplePt _ (Δ := .bool :: Γ) (fun ⦃_⦄ u => .succ u)).trans
        (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam x)
    have hwk : ∀ (x : Comp AOps CI Γ t),
        reSampC CF (dropSamplePtC (J := CPtJ) _ (hno_wk x)) = (liftCoinReC hw0 x).wk1 := fun x =>
      (congrArg (reSampC CF) (dropSamplePtC_renameM_eq (J := CPtJ) _
        (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam x) (fun ⦃_⦄ u => .succ u) _)).trans
        (reSampC_renameM_eq CF _ _)
    have hre : liftCoinReC hw0 (.ite b c d) = .bind (liftCoinReE hw0 b)
        (.ite (.var .zero) (liftCoinReC hw0 c).wk1 (liftCoinReC hw0 d).wk1) :=
      (liftCoinRe_congr hw0 hl _ (Bool.and_eq_true_iff.mpr
        ⟨noSamp_liftE_local CI CEmb CTbl (ptStblC ℓ Pt) isSamplePt b,
         Bool.and_eq_true_iff.mpr ⟨hno_wk c, hno_wk d⟩⟩)).trans
        (by dsimp only [dropSamplePtC, reSampC]; rw [hwk c, hwk d]; rfl)
    rw [hre] at hv; obtain ⟨bv, _, hvb⟩ := mem_gsupp_bind hv
    cases bv
    · exact Or.inr ((wireEval_renameM (Δ := .bool :: Γ) (liftCoinReC hw0 d) (fun ⦃_⦄ u => .succ u)
        ρ (.cons (false : Ty.bool.denote) ρ) (fun _ _ => rfl)) ▸ hvb)
    · exact Or.inl ((wireEval_renameM (Δ := .bool :: Γ) (liftCoinReC hw0 c) (fun ⦃_⦄ u => .succ u)
        ρ (.cons (true : Ty.bool.denote) ρ) (fun _ _ => rfl)) ▸ hvb)

private theorem reSampR_liftSessCoinBase_handle_eq_liftCoinReC {rIn : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction AOps CI (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool) :
    (reSampR CF (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)).handle =
      liftCoinReC hw0 R.handle := rfl

-- Seal `liftCoinReE` and `liftCoinReC` so unification / `whnf` never unfolds `liftC` on large ASTs.
attribute [local irreducible] liftCoinReE liftCoinReC

private theorem gsupp_liftCoinReC_ret_liftPair_fst_eq {Γ₀ : List (Ty (e2eSig ℓ))}
    {ta tb : Ty (e2eSig ℓ)} {a : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ₀ ta}
    {b : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ₀ tb} {ρ : Env (liftCtx (Pt := Pt) Γ₀)}
    {v : (Ty.prod (liftTy (Pt := Pt) ta) (liftTy (Pt := Pt) tb)).denote}
    (hv : v ∈ coinGsupp hw0 (wireEval (liftCoinReC hw0 (.ret (LE (.pair a b)))) ρ))
    (hqa : qFree CTbl (LE a) = true) : v.1 = (LE a).eval ρ :=
  gsupp_liftCoinReC_ret_pair_fst_eq hw0 _ _ hqa ρ hv

private theorem gsupp_caseOpt_some_mem {a outT Γ} (e : Expr AOps Γ (.opt a))
    (cn : Comp AOps CI Γ outT) (cs : Comp AOps CI (a :: Γ) outT) (hqe : qFree CTbl e = true)
    (ρ : Env Γ) {x : a.denote} (he : e.eval ρ = some x) {v : outT.denote}
    (hv : v ∈ coinGsupp hw0 (wireEval (liftCoinReC hw0 (.caseOpt e cn cs)) ρ)) :
    v ∈ coinGsupp hw0 (wireEval (liftCoinReC hw0 cs) (.cons x ρ)) := by
  rw [liftCoinReC_caseOpt_of_qFree hw0 e cn cs hqe] at hv; dsimp only [wireEval] at hv
  rwa [he] at hv

/-- Unified epoch ceiling for both `epoch0IjArmC` (`isEp0 = true`) and `drIjArmC` (`isEp0 = false`). -/
private theorem gsupp_ijArm_accepted_epoch_le (isEp0 : Bool) (q Δ qep' : ℕ)
    {cArm : Comp AOps CI [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32))]
      (.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ)))}
    (hcArm : cArm = liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (I' := CI) rfl
      (match isEp0 with
       | true => epoch0IjArmC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT)
           (coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT) CI) q Δ qep'
           (Γ := [.prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))])
           (.fst .v0) (.snd .v0)
       | false => drIjArmC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT)
           (coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT) CI) q Δ qep'
           (Γ := [.prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))])
           (.fst .v0) (.snd .v0)))
    (arg : (Ty.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32))).denote)
    {v : (Ty.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))).denote}
    {t' i' : ℕ} {m? : Option (Plain ℓ)}
    (hv : v ∈ coinGsupp hw0 (wireEval (liftCoinReC hw0 cArm) (.cons arg .nil)))
    (hAcc : v.1.2.1 = some (.inr (t', (i', m?)))) : t' ≤ qep' + 1 := by
  cases isEp0 <;> {
    rw [hcArm] at hv; dsimp only [epoch0IjArmC, drIjArmC, liftCompCoins] at hv
    rw [liftCoinReC_bind] at hv; obtain ⟨_, _, hv1⟩ := mem_gsupp_bind hv
    rcases mem_gsupp_liftCoinReC_ite_any hw0 hv1 with hRef | hGo
    · have hfst := gsupp_liftCoinReC_ret_liftPair_fst_eq hw0 hRef rfl
      dsimp only [liftExpr, smRRecvE, Expr.eval] at hfst; rw [hfst] at hAcc; cases hAcc
    · rw [liftCoinReC_bind] at hGo; obtain ⟨_, _, hv2⟩ := mem_gsupp_bind hGo
      rw [liftCoinReC_bind] at hv2; obtain ⟨outOpt, _, hv3⟩ := mem_gsupp_bind hv2
      rcases outOpt with _ | quad
      · rw [liftCoinReC_caseOpt_of_qFree hw0 _ _ _ rfl] at hv3
        have hfst := gsupp_liftCoinReC_ret_liftPair_fst_eq hw0 hv3 rfl
        dsimp only [liftExpr, smRRecvE, recvResultRejE, Expr.eval] at hfst
        rw [hfst] at hAcc; cases Option.some.inj hAcc
      · have hv4 := gsupp_caseOpt_some_mem hw0 _ _ _ rfl _ (x := quad) rfl hv3
        rw [liftCoinReC_ite_of_qFree hw0 _ _ _ rfl] at hv4; dsimp only [wireEval] at hv4
        split at hv4
        · have hfst := gsupp_liftCoinReC_ret_liftPair_fst_eq hw0 hv4 rfl
          dsimp only [liftExpr, smRRecvE, recvResultRejE, Expr.eval] at hfst
          rw [hfst] at hAcc; cases Option.some.inj hAcc
        · next hltF =>
          have hle : quad.2.1 ≤ qep' + 1 := Nat.not_lt.1 fun hlt => hltF (decide_eq_true hlt)
          rcases mem_gsupp_liftCoinReC_ite_any hw0 hv4 with hAccBr | hRejBr
          · have hfst := gsupp_liftCoinReC_ret_liftPair_fst_eq hw0 hAccBr rfl
            dsimp only [liftExpr, smRRecvE, recvResultAccE, Expr.eval, Env.get, Expr.v0] at hfst
            rw [hfst] at hAcc; cases hAcc; exact hle
          · have hfst := gsupp_liftCoinReC_ret_liftPair_fst_eq hw0 hRejBr rfl
            dsimp only [liftExpr, smRRecvE, recvResultRejE, Expr.eval] at hfst
            rw [hfst] at hAcc; cases Option.some.inj hAcc }

private theorem gsupp_bind_ret_qFree_mem {a b Γ} (e : Expr AOps Γ a) (k : Comp AOps CI (a :: Γ) b)
    (hqe : qFree CTbl e = true) (ρ : Env Γ) {v : b.denote}
    (hv : v ∈ coinGsupp hw0 (wireEval (liftCoinReC hw0 (.bind (.ret e) k)) ρ)) :
    v ∈ coinGsupp hw0 (wireEval (liftCoinReC hw0 k) (.cons (e.eval ρ) ρ)) := by
  rw [liftCoinReC_bind, liftCoinReC_ret, liftCoinReE_of_qFree hw0 e hqe] at hv
  obtain ⟨_, hx, hv1⟩ := mem_gsupp_bind hv; cases mem_gsupp_pure hx; exact hv1

private theorem gsupp_caseSum_inr_mem {a b outT Γ} (e : Expr AOps Γ (.sum a b))
    (cl : Comp AOps CI (a :: Γ) outT) (cr : Comp AOps CI (b :: Γ) outT)
    (hqe : qFree CTbl e = true) (ρ : Env Γ) {y : b.denote} (he : e.eval ρ = .inr y)
    {v : outT.denote}
    (hv : v ∈ coinGsupp hw0 (wireEval (liftCoinReC hw0 (.caseSum e cl cr)) ρ)) :
    v ∈ coinGsupp hw0 (wireEval (liftCoinReC hw0 cr) (.cons y ρ)) := by
  rw [liftCoinReC_caseSum_of_qFree hw0 e cl cr hqe] at hv; dsimp only [wireEval] at hv
  rwa [he] at hv

private theorem gsupp_caseSum_inl_mem {a b outT Γ} (e : Expr AOps Γ (.sum a b))
    (cl : Comp AOps CI (a :: Γ) outT) (cr : Comp AOps CI (b :: Γ) outT)
    (hqe : qFree CTbl e = true) (ρ : Env Γ) {x : a.denote} (he : e.eval ρ = .inl x)
    {v : outT.denote}
    (hv : v ∈ coinGsupp hw0 (wireEval (liftCoinReC hw0 (.caseSum e cl cr)) ρ)) :
    v ∈ coinGsupp hw0 (wireEval (liftCoinReC hw0 cl) (.cons x ρ)) := by
  rw [liftCoinReC_caseSum_of_qFree hw0 e cl cr hqe] at hv; dsimp only [wireEval] at hv
  rwa [he] at hv

private theorem gsupp_bind_renComp1_mem {t₀ outT Γ} (c : Comp AOps CI [t₀] outT)
    (arg : Expr AOps Γ t₀) (ξ : ∀ {u}, Var [t₀] u → Var (t₀ :: Γ) u) (hξ0 : ξ .zero = .zero)
    (ρ : Env Γ) {v : outT.denote}
    (hv : v ∈ coinGsupp hw0 (wireEval (liftCoinReC hw0 (.bind (.ret arg) (renComp ξ c))) ρ)) :
    ∃ x : t₀.denote, v ∈ coinGsupp hw0 (wireEval (liftCoinReC hw0 c) (.cons x .nil)) := by
  rw [liftCoinReC_bind] at hv; obtain ⟨x, _, hv1⟩ := mem_gsupp_bind hv
  rw [renComp_eq_renameM, liftCoinReC_renameM,
    wireEval_renameM (liftCoinReC hw0 c) _ (.cons x .nil) (.cons x ρ)
      (fun _ u => by cases u with | zero => rw [hξ0]; rfl | succ w' => cases w')] at hv1
  exact ⟨x, hv1⟩

private theorem gsupp_epoch0Step_ij_epoch_le (q qep' : ℕ) :
    let R₀ : CostedReduction AOps CI (SessG ℓ) (e2eSessionCodec ℓ Pt)
        (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) BV256) .unit .bool .bool :=
      epoch0DistinguisherProgHaltedReal (Pt := Pt) C K Dh encPt encT decT
        defaultIdKey defaultIdKey lam ℓ q qep'
    ∀ (s0 : R₀.σ.denote) (ij : CryptoGames.Party × Bytes) (t' i' : ℕ) (m? : Option (Plain ℓ))
      (v0 : (Ty.prod (e2eSessionCodec ℓ Pt).R R₀.σ).denote),
    v0 ∈ coinGsupp hw0 (wireEval (liftCoinReC hw0 R₀.handle)
      (.cons s0 (.cons ((e2eSessionCodec ℓ Pt).qenc (.inl (.inr ij))) .nil))) →
    v0.1.2.1 = some (.inr (t', (i', m?))) → t' ≤ qep' + 1 := by
  intro R₀ s0 ij t' i' m? v0 hv0 hAcc0
  dsimp only [R₀, epoch0DistinguisherProgHaltedReal] at hv0; unfold epoch0OracleStepTrackC at hv0
  have hv1 := gsupp_bind_ret_qFree_mem hw0 _ _ rfl _ hv0
  have hv2 := gsupp_caseSum_inr_mem hw0 _ _ _ rfl _ rfl hv1
  have hv3 := gsupp_caseSum_inr_mem hw0 _ _ _ rfl _ rfl hv2
  have hv4 := gsupp_caseSum_inr_mem hw0 _ _ _ rfl _ rfl hv3
  have hv5 := gsupp_caseSum_inl_mem hw0 _ _ _ rfl _ rfl hv4
  dsimp only [liftGsArmTrackC] at hv5
  rw [liftCoinReC_bind] at hv5; obtain ⟨_, _, hv6⟩ := mem_gsupp_bind hv5
  rw [liftCoinReC_bind] at hv6; obtain ⟨armOut, harmOut, hv7⟩ := mem_gsupp_bind hv6
  dsimp only [call1C] at harmOut
  obtain ⟨callArg, hMem⟩ := gsupp_bind_renComp1_mem hw0 _ _ _ rfl _ harmOut
  rw [liftCoinReC_ret, liftCoinReE_of_qFree hw0 _ rfl] at hv7
  rw [congrArg Prod.fst (mem_gsupp_pure hv7)] at hAcc0
  exact gsupp_ijArm_accepted_epoch_le hw0 true q (2 + 1) qep' rfl callArg hMem hAcc0

private theorem gsupp_r1Step_ij_epoch_le (q qep' : ℕ) :
    let R₀ : CostedReduction AOps CI (SessG ℓ) (e2eSessionCodec ℓ Pt)
        (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) BV256) .unit .bool .bool :=
      uniformStartRedHaltedReal (Pt := Pt) C K Dh encPt encT decT
        defaultIdKey defaultIdKey lam ℓ q qep'
    ∀ (s0 : R₀.σ.denote) (ij : CryptoGames.Party × Bytes) (t' i' : ℕ) (m? : Option (Plain ℓ))
      (v0 : (Ty.prod (e2eSessionCodec ℓ Pt).R R₀.σ).denote),
    v0 ∈ coinGsupp hw0 (wireEval (liftCoinReC hw0 R₀.handle)
      (.cons s0 (.cons ((e2eSessionCodec ℓ Pt).qenc (.inl (.inr ij))) .nil))) →
    v0.1.2.1 = some (.inr (t', (i', m?))) → t' ≤ qep' + 1 := by
  intro R₀ s0 ij t' i' m? v0 hv0 hAcc0
  dsimp only [R₀, uniformStartRedHaltedReal] at hv0; unfold r1OracleStepTrackC at hv0
  have hv1 := gsupp_caseSum_inr_mem hw0 _ _ _ rfl _
    (show (classifyQryE (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (Γ := [sessionHaltedStTy ℓ Pt, smQT])
        .v1).eval (.cons s0 (.cons ((e2eSessionCodec ℓ Pt).qenc (.inl (.inr ij))) .nil)) =
        .inr (.inr (.inl (ReductionDsl.partyToBool ij.1, ij.2))) from rfl) hv0
  have hv2 := gsupp_caseSum_inr_mem hw0 _ _ _ rfl _ rfl hv1
  have hv3 := gsupp_caseSum_inl_mem hw0 _ _ _ rfl _ rfl hv2
  rw [liftCoinReC_bind] at hv3; obtain ⟨armOut, harmOut, hv4⟩ := mem_gsupp_bind hv3
  dsimp only [callSub1C] at harmOut
  obtain ⟨callArg, hMem⟩ := gsupp_bind_renComp1_mem hw0 _ _ _ rfl _ harmOut
  rw [liftCoinReC_ret, liftCoinReE_of_qFree hw0 _ rfl] at hv4
  rw [congrArg Prod.fst (mem_gsupp_pure hv4)] at hAcc0
  exact gsupp_ijArm_accepted_epoch_le hw0 false q (2 + 1) qep' rfl callArg hMem hAcc0

private theorem sessHonestAns_of_real {n qep q : ℕ} (hLaw : LawfulBitCodec Pt)
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) {rIn₂ : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction AOps CI (SessG ℓ) (e2eSessionCodec ℓ Pt) (dynInTy rIn₂) .unit .bool .bool)
    {R₀ : CostedReduction AOps CI (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn₂ .unit .bool .bool}
    (hReal : R = dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀)
    (hIjR₀ : ∀ (s : R₀.σ.denote) (ij : CryptoGames.Party × Bytes) (t' i' : ℕ)
        (m? : Option (Plain ℓ)) (v : (Ty.prod (e2eSessionCodec ℓ Pt).R R₀.σ).denote),
      v ∈ coinGsupp (pos_of_ramWordWindow hWin)
        (wireEval (liftCoinReC (pos_of_ramWordWindow hWin) R₀.handle)
          (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc (.inl (.inr ij))) .nil))) →
      v.1.2.1 = some (.inr (t', (i', m?))) → t' ≤ qepClamp qep q + 1)
    (hRun : SessCoinTightRuntimeBounds n q hLaw hWin R)
    (x : (dynInTy rIn₂).denote) (k : ℕ) (t : (SessG ℓ).Domain) (s : R.σ.denote)
    (hk : k < q) (ht : (BitCodec.encode t).length ≤ n)
    (hR : hRun.Reach x (k + 1) s) (hsFit : ValFitsW w (aEnc ℓ Pt) R.σ s) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let R_rs := reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)
    ∀ v ∈ gsupp (reSampI _ f) (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (wireEval R_rs.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
      SessHonestAns (128 * ℓ + 2 ^ 27) w t ((e2eSessionCodec ℓ Pt).rdec t v.1) := by
  intro hw0 f R_rs v hv
  have hsm := hRun.smR x k t s hk ht hR v hv
  dsimp only [spkSessRespCap] at hsm
  rcases t with ((tr_ch | dl) | ij) | cr
  · have hEq : smRBits (.inl (.inl (.inl tr_ch))) v.1 = BitCodec.encode v.1.1 := by
      cases tr_ch <;> rfl
    rcases tr_ch with tr | ch <;> {
      dsimp only [e2eSessionCodec, ReductionDsl.smRdec]
      rcases hv1 : v.1.1 with _ | wire
      · trivial
      · dsimp only [SessHonestAns]
        rw [hEq, hv1] at hsm; change (true :: BitCodec.encode wire).length ≤ _ at hsm
        rw [List.length_cons] at hsm; omega }
  · trivial
  · dsimp only [e2eSessionCodec, ReductionDsl.smRdec]
    rcases hv2 : v.1.2.1 with _ | (⟨⟩ | ⟨t', i', m?⟩)
    · trivial
    · trivial
    · dsimp only [recvResultDec, Option.map_some, SessHonestAns]
      obtain ⟨_, _, _, _, _, hnFit⟩ := hop2_fits_bundle hWin hW hℓ
      have hvFit := compFitsW_val (I := reSampI CBJ f) w (aEnc ℓ Pt)
        (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam) R_rs.handle
        (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc (.inl (.inr ij))) .nil))
        ⟨hsFit, (valFitsW_smQT Pt hWin.1 hℓ hnFit (.inl (.inr ij)) ht).1, trivial⟩
        (hRun.fitsStep x k (.inl (.inr ij)) s hk ht hR) v hv
      have hiFit : i' < 2 ^ w := by have h21 := hvFit.1.2.1; rw [hv2] at h21; exact h21.2.1
      have hqepLt : qepClamp qep q + 1 < 2 ^ (w - 2) := by
        have h1 : qepClamp qep q + 1 < 2 ^ 62 := by
          unfold qepClamp; have : min qep (q + 4) ≤ q + 4 := Nat.min_le_right _ _; omega
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by have := hWin.1; omega))
      have htLe : t' ≤ qepClamp qep q + 1 := by
        subst hReal
        rw [reSampR_liftSessCoinBase_handle_eq_liftCoinReC hw0] at hv
        exact hIjR₀ s ij t' i' m? v hv hv2
      exact ⟨lt_of_le_of_lt htLe hqepLt, hiFit⟩
  · trivial

end HonestAnsCore

section HonestAnsPublic

variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hLaw : LawfulBitCodec Pt) (_hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
  (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
    (SessG ℓ) (e2eSessionCodec ℓ Pt) (dynInTy (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) BV256))
    .unit .bool .bool}
include _hPt768 hW hℓ hq32

/-- **Closed `SessHonestAns (128 * ℓ + 2 ^ 27) w` on `dynEpoch0Red` (`#25`)** for every step-phase
answer in the guarded wire support of `R_rs.handle`. -/
theorem dynEpoch0Red_sessHonestAns
    (hR_eq : R = dynEpoch0Red (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)
    (hRunDyn : SessCoinTightRuntimeBounds n q hLaw hWin R)
    (x : (dynInTy (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) BV256)).denote)
    (k : ℕ) (t : (SessG ℓ).Domain) (s : R.σ.denote) (hk : k < q) (ht : (BitCodec.encode t).length ≤ n)
    (hR : hRunDyn.Reach x (k + 1) s) (hsFit : ValFitsW w (aEnc ℓ Pt) R.σ s) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let R_rs := reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)
    ∀ v ∈ gsupp (reSampI _ f) (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (wireEval R_rs.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
      SessHonestAns (128 * ℓ + 2 ^ 27) w t ((e2eSessionCodec ℓ Pt).rdec t v.1) := by
  have h1 := sessHonestAns_of_real hLaw hWin hW hℓ hq32 R
    (hR_eq.trans (by
      dsimp only [dynEpoch0Red]; rw [v1SessionRedsHaltedClamped_epoch0Red]
      unfold epoch0DistinguisherProgHalted; simp only [hℓ, ↓reduceIte]))
    (gsupp_epoch0Step_ij_epoch_le (pos_of_ramWordWindow hWin) q (qepClamp qep q))
    hRunDyn x k t s hk ht hR hsFit
  let _ := _hPt768; exact h1

/-- **Closed `SessHonestAns (128 * ℓ + 2 ^ 27) w` on `dynUniformStartRed` (`#26`)** for every
step-phase answer in the guarded wire support of `R_rs.handle`. -/
theorem dynUniformStartRed_sessHonestAns
    (hR_eq : R = dynUniformStartRed (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)
    (hRunDyn : SessCoinTightRuntimeBounds n q hLaw hWin R)
    (x : (dynInTy (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) BV256)).denote)
    (k : ℕ) (t : (SessG ℓ).Domain) (s : R.σ.denote) (hk : k < q) (ht : (BitCodec.encode t).length ≤ n)
    (hR : hRunDyn.Reach x (k + 1) s) (hsFit : ValFitsW w (aEnc ℓ Pt) R.σ s) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let R_rs := reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)
    ∀ v ∈ gsupp (reSampI _ f) (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (wireEval R_rs.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
      SessHonestAns (128 * ℓ + 2 ^ 27) w t ((e2eSessionCodec ℓ Pt).rdec t v.1) := by
  have h1 := sessHonestAns_of_real hLaw hWin hW hℓ hq32 R
    (hR_eq.trans (by
      dsimp only [dynUniformStartRed]; rw [v1SessionRedsHaltedClamped_uniformStartRed]
      unfold uniformStartRedHalted; simp only [hℓ, ↓reduceIte]))
    (gsupp_r1Step_ij_epoch_le (pos_of_ramWordWindow hWin) q (qepClamp qep q))
    hRunDyn x k t s hk ht hR hsFit
  let _ := _hPt768; exact h1

end HonestAnsPublic

end HonestAns

end Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight
