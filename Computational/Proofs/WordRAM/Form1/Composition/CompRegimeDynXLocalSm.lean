/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXBounds  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedInit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSat  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
import Computational.Proofs.E2E.Dsl.DrSessionSimHooks
import Computational.Proofs.E2E.Dsl.DrSessionSimRecv
import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps
import Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.LocalSessionStep
import Computational.Proofs.E2E.Dsl.LocalSessionStepAux
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.E2E.Dsl.SpqrSim
import Computational.Proofs.E2E.Dsl.SpqrSimChain
import Computational.Proofs.E2E.Dsl.SpqrSimHist
import Computational.Proofs.E2E.Dsl.SpqrSimRecv
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase
import Computational.Proofs.ReductionDsl.CostAlg.IoWork
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindArms
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindH7Asm
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindReachKCOK
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindShp
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindV2Arms
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.FsSim2Base
import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import ProofLib.Solvers

/-!
# Decoupled Local-`SM` `dynX` Bounds (`CompRegimeDynXLocalSm`, #67)

Untrusted, proofs only (`Computational/Proofs/`, standard Lean kernel foundations `std3`, zero
option raises). Unifies the static Dr-prep/Dl-arm cost lower bound, `SameOpComp` `dynX` transport,
environment-depth state scrubbing, and decoupled `(epMax := u, k_sh := 2 * u, k_gs := 4 * u + 4)`
step-fuel assembly to expose `dynX_haltedStepLocalSmC_reach1_le` and
`dynX_haltedStepLocalSmC_reach2_le` across all `w ∈ [64, 192]`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.CompRegimeDynXLocalSm

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK natToBits)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey maxForwardJumps)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (bhE2ECostBudget bhE2ECostBudgetSplit e2eTargetGameCodec)
open CryptoVerification.E2E.Abstract (ModelPrimBundle)
open CryptoVerification.E2E.Costed (E2ECryptoOp E2EPureOp BV256 GhostStT PlainT U32 e2eOps e2eSig
  spqrPrevEntryT)
open SpecLemmas.Reductions.E2E.CompositionCostedTables (FinT)
open CryptoVerification.E2E.RAM (BhG SessG)
open _root_.ReductionDsl (AtomicPureOp B Comp Env Expr Iface Ops Sig Ty Var atomicE2EOps
  atomicPureOps atomicSig bits e2eSessionTargetIface foldML iterM liftRen recvResultT smQT smQenc)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drDlArmC)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (cost_bytesEqE cost_recvResultAccE
  cost_smRRecvE e2eAcceptE e2eChallContainsE e2eDeleteE e2eGsB e2eGsChall e2eGsComp e2eGsCorrs
  e2eGsEpoch e2eGsIdx e2eGsLeaks e2eGsMaxAcc e2eGsMk e2eGsSt e2eGsTL e2eGsTrans e2eGsTy e2eGsWin
  e2eInTransitE e2eRecCt e2eRecPos recvResultAccE smRRecvE)
open Computational.Proofs.E2E.Dsl.DrSessionSimHooks (advanceSingleChainC)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drReceiveC drRecvConsumeC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2EExpr)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (HaltedDrStepOps)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux (gsAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (atomicSmQT finishLocalSmE2EE
  prepLocalSmOutTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (dlCoreUnlifted haltedDrCrArmC
  haltedDrDlArmC haltedDrIjArmC haltedDrRecvTailC runLiftedDlCore runLiftedIjCore smRecvTailTy
  wk5Ren wk6Ren)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps (haltedDrChArmC haltedDrTrArmC)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvTy sessHTy)
open Computational.Proofs.E2E.Dsl.LocalSessionStep (corrTblOfListE drvInstCleanDrvStateE
  instIkACorrListE instIkACorrTblE)
open Computational.Proofs.E2E.Dsl.LocalSessionStepAux (emptySmRespE filterLocalSmQueryE
  isBobRecvSmQueryE listGetOptE)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (eLet e2eKeyIndStateTy)
open Computational.Proofs.E2E.Dsl.PrefixRedHalted (drvHaltedTy prefixHandlePostHalted
  prefixHandlePreHalted)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.E2E.Dsl.SpqrSimChain (cost_spqrChainNextKeyC)
open Computational.Proofs.E2E.Dsl.SpqrSimHist (spqrChainRecvKeyComp spqrDirKeyComp
  spqrDirKeyFwdComp spqrKeyAdvanceComp spqrKeyAdvanceFuelComp spqrKeyAdvanceStep spqrListRevExpr
  spqrPrevGcExpr spqrPrevGcFuelExpr)
open Computational.Proofs.E2E.Dsl.SpqrSimRecv (spqrRecvComp spqrRecvV1BodyComp
  spqrRunRecvChainComp)
open Computational.Proofs.E2E.Dsl.TablesHonest (cost_e2eCryptoOp cost_e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar
  renComp renExpr wk1Ren)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (KemTrackOpEmbed boolEqE
  findRevHonestWireIdxE honestWireEntryT kemOnDeliverPostE kemTrackT listNthOptB
  stepKemFailDeliverE)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls exprWork_mono_calls)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl guardQ liftC liftE qFree)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (ExprOps.mono exprOps_of_exprOpsB)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX loopX_mono)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll gsupp_finite_of_ansFinite)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.NatRange (Caps Sat valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase (OpFreeExpr
  dynX_compUnInl dynX_inlR exprCalls_true_all exprWork_eq_zero_of_opFree)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (prefixLiftQueryCode)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindArms (BqBraid17 bqBraidSend17
  crArmBudget17 dlArmB_eq dlBraidW dlCBw_mono dlPostB dlPostB_le drReceiveBudget17 drSendBds
  drSendKCOK_17_true ijArmBudget17 ijArmBudget17_eq postKem17_le_postKemB17 postKemB postKemB17
  postKem_keok recvTailBudget spqrQryOK_negInit_xq17_sharp trArm_candB_le trArm_hBraid17
  trArm_nextCand17)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore (finB
  gsTransWF_cost_regimeA stepQepC)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem (kindReachShp
  kindReach_iff)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindH7Asm (GlueHyps GsAllWF StepPre
  asmB dlArmBudget17 filterB finFuel fits_of_ramWidthOK inlFuel negInitBudget17 prepB prepFuel
  prepOuterB prepOuterB_le_1000_prepCost recvTailCtPre_holds smQenc_valFitsW topFuel trackFuel
  trackK)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindReachKCOK (dlCB dlCBw)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindShp (SessArmOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compFullEMFInst
  compKindAnsPred_active_finite)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KCOK.conseq
  isPure_liftE2E lowerKindC_renameM renComp_eq_renameM renExpr_eq_renameM)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst (kindQTot)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (compFullEMFInst_opX_le_rkPureOpW
  lowerKindC pureifyComp rkPureOpW rkSiteD)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK KindReach
  caps_kindUniformShp ghostSnapWFW_mono kindUniformShp xq17_op_eq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (KO activeT armCtx finRetE
  nInstOf outT prepOutAT stOps stepCtx stepOutT topT trkCtx)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (PrefixLiftQueryCodecSpec)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (two_pow_28_le_sessionIOBound)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXBounds (CSpec PrefixTrackAInv
  siteDInlR siteDPureE2E tightPureOpW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSat (PrefixReach1Inv
  PrefixReach2Inv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem (PrefixCanonicalPreInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase (expr_renameM_comp
  renameM_comp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem (lowerPrefixOpC
  prefixOpIface)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit (PrefixStateSem
  prefixReach1_iff prefixReach2_iff prefixReachShp prefixUniformShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem (MPrimGuardOn
  SameKeySessNoQ SameOpComp gsupp_sameOpComp_subset kindOpIface mprimGuardOn_prefixLiftAnsPred
  sameKeySessNoQ_haltedStepLocalSmGenC sameOpComp_lower_of_sameKeySessNoQ)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (e2eKeyIndTargetIfaceR hwPos
  isNonHmacE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (dynX_renameM exprWork_renameM
  wireEval_renameM)
open Computational.Proofs.WordRAM.Session.FsSim2Base (AnsPred.inl mem_gsupp_bind_iff)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (liftC_renameM_eq liftE_renameM_eq
  reSampC_renameM_eq)
open _root_.MainSecurity renaming RAMWordWindow → RWW
open CryptoVerification.E2E renaming bhE2ECostBudgetMin → bhMin, bhE2ECostBudgetByKindN → bhByK
open CryptoVerification.E2E.Abstract renaming sessionIOBound → sIOB
open CryptoVerification.E2E.RAM renaming ModelPrimArgs → MPA, modelRAMTime → mRamT,
  modelRAMTimeByKind → mRamK
open _root_.ReductionDsl renaming atomicBaseSamplers → aBaseS, e2eKeyIndTargetIface → kiIf
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds renaming haltedDrStepOps → drStOps,
  prefixSubprogramsHalted → pfxSubs
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter renaming liftE2ECoinComp → lfCoinC
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim renaming haltedStepLocalSmGenC → stepSmC,
  mkHaltedDrStepOps → mkDrOps
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch renaming prepLocalSmInTy → pSmInT,
  prepLocalSmE2EE → pSmE2E
open Computational.Proofs.E2E.Dsl.M3Interfaces renaming e2eModelInstTy → eMInstT,
  e2eInstMetaTy → eIMetaT
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind renaming onlineClampedBudget → onClmp
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer renaming compKindAnsPred → kAnsP
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain renaming
  mpArgsOfBundle → mpOfB
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindReachKCOK renaming
  haltedStepCtx → stCtx
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr renaming
  compKindQueryCode17 → qc17
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXBounds renaming
  tightLiftSiteD0 → tLSite0
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem renaming
  liftE_eq_ret_of_qFree → lfERet
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD renaming
  PrefixExecSigmaTy → PfxSigT
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem renaming
  lowerKindOpC → lowKOpC
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst renaming
  prefixLiftQueryCodecSpecInst → qcsInst
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 renaming e2eSessionTargetIfaceR → sIfR,
  e2eSessionReSampFn → sReSmp

/-! ## §1. Tightened Joint Dr-Prep + Dl-Arm Static Cost Lower Bound (`4,870,000`) -/

section CostLB

open _root_.CryptoGames.SM (boolEq leN maxAccGet maxAccSet maxN pGet pSet posEpoch posEq posIdx
  posSender posTy)

variable {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι}

local notation "EEO" => e2eOps ℓ P C K decT encT
local notation "EB32" => CryptoVerification.E2E.Costed.B 32

private theorem lb_keyAdv_tight (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (ctr0 : Expr EEO Γ U32) (next0 : Expr EEO Γ EB32)
    (entries0 : Expr EEO Γ (.list spqrPrevEntryT)) (atIdx maxOoo : Expr EEO Γ U32) :
    1720000 ≤ (spqrKeyAdvanceComp I ctr0 next0 entries0 atIdx maxOoo).cost := by
  have hb0 : bits 0 = 1 := by decide
  have hb1 : bits 1 = 1 := by decide
  have hb32 : bits 32 = 6 := by decide
  have hb2000 : bits 2000 = 11 := by decide
  have hp32 : ((32 : ℕ+) : ℕ) = 32 := rfl
  simp only [spqrKeyAdvanceComp, spqrKeyAdvanceFuelComp, spqrKeyAdvanceStep, spqrListRevExpr,
    Comp.cost, cost_spqrChainNextKeyC, Expr.cost, cost_e2ePureOp, E2EPureOp.cost, hp32, Expr.v0,
    Expr.v1, Expr.v2, Expr.v3, Expr.v4, hb0, hb1, hb32, hb2000]; omega

omit ι T in
private theorem lb_gc_tight {Γ : List (Ty (e2eSig ℓ))}
    (entries : Expr EEO Γ (.list spqrPrevEntryT)) (curKey maxOoo : Expr EEO Γ U32)
    (trimSize : Expr EEO Γ .nat) :
    2150000 ≤ (spqrPrevGcExpr entries curKey maxOoo trimSize).cost := by
  have hb0 : bits 0 = 1 := by decide
  have hb1 : bits 1 = 1 := by decide
  have hb4201 : bits 4201 = 13 := by decide
  simp only [spqrPrevGcExpr, spqrPrevGcFuelExpr, Expr.cost, cost_e2ePureOp, E2EPureOp.cost, Expr.v0,
    Expr.v1, Expr.v2, Expr.v3, Expr.v4, hb0, hb1, hb4201]; omega

private theorem lb_spqrRecv_tight (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr EEO Γ (.prod EB32 EB32)) : 3870000 ≤ (spqrRecvComp I e).cost := by
  cost_lb_walk unfold [spqrRecvComp, spqrRecvV1BodyComp, spqrRunRecvChainComp,
      spqrChainRecvKeyComp, spqrDirKeyComp, spqrDirKeyFwdComp]
    [lb_keyAdv_tight (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) I _ _ _ _ _,
     lb_gc_tight (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) _ _ _ _]

private theorem lb_adv_975k (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (ckInit : Expr EEO Γ (.prod BV256 U32)) (mksInit : Expr EEO Γ (.list (.prod BV256 U32)))
    (targetCtr : Expr EEO Γ U32) :
    1000000 ≤ (advanceSingleChainC (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      I ckInit mksInit targetCtr).cost := by
  simp only [advanceSingleChainC, Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
    cost_e2ePureOp, cost_e2eCryptoOp, E2EPureOp.cost, E2ECryptoOp.cost]
  have hb : bits 2000 = 11 := by decide
  rw [hb]; bound_solve

private theorem lb_drReceive_tight (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr EEO Γ (.prod GhostStT (.prod EB32 BV256))) :
    4870000 ≤ (drReceiveC (spqrDslHooks ℓ P C K decT encT) I e).cost := by
  cost_lb_walk unfold [drReceiveC, drRecvConsumeC]
    [lb_adv_975k (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) I _ _ _,
     lb_spqrRecv_tight (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) I _]

omit ι T in
private theorem lb_inTransit_82 {Γ : List (Ty (e2eSig ℓ))} (q : ℕ)
    (s : Expr EEO Γ (e2eGsTy ℓ)) (qParty : Expr EEO Γ .bool) (c : Expr EEO Γ EB32) :
    82 * q ≤ (e2eInTransitE q s qParty c).cost := by
  have hm34 : max (1 + 1 + 1) (1 + 1 + 1 + 1) = 4 := rfl
  simp only [e2eInTransitE, e2eGsTrans, e2eRecPos, e2eRecCt, posSender, boolEq, cost_bytesEqE,
    Expr.cost, Expr.v0, Expr.v1, hm34]; bound_solve

private theorem lb_accRet_152 {I : Iface (e2eSig ℓ) T} {Γ : List (Ty (e2eSig ℓ))} (q : ℕ)
    (t' i' : Expr EEO Γ .nat) (m' : Expr EEO Γ CryptoVerification.E2E.Costed.PlainT)
    (gs4 : Expr EEO Γ (e2eGsTy ℓ)) (p4 : Expr EEO Γ .bool) (st' : Expr EEO Γ GhostStT)
    (rPos : Expr EEO Γ posTy) :
    152 * q ≤ (Comp.ret (I := I)
      (.pair (smRRecvE (stT := GhostStT)
          (.some (recvResultAccE t' i' (.ite (e2eChallContainsE q gs4 rPos) .none (.some m')))))
        (e2eAcceptE q gs4 p4 st' rPos))).cost := by
  have hm34 : max (1 + 1 + 1) (1 + 1 + 1 + 1) = 4 := rfl
  have hm31 : max (1 + 1 + 1) 1 = 3 := rfl
  have h1 : 34 * q ≤ (e2eChallContainsE q gs4 rPos).cost := by
    simp only [e2eChallContainsE, e2eGsChall, posEq, posSender, posEpoch, posIdx, boolEq, Expr.cost,
      Expr.v0, Expr.v1, hm34]; bound_solve
  have h2 : 118 * q ≤ (e2eAcceptE q gs4 p4 st' rPos).cost := by
    simp only [e2eAcceptE, e2eDeleteE, e2eGsMk, e2eRecPos, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch,
      e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
      posEq, posSender, posEpoch, posIdx, boolEq, pSet, pGet, maxAccSet, maxAccGet, maxN, leN,
      Expr.cost, Expr.v0, Expr.v1, Expr.v2, hm34, hm31]; bound_solve
  simp only [Comp.cost, Expr.cost, cost_smRRecvE, cost_recvResultAccE]; bound_solve

omit P decT encT ι T in
private theorem lb_findRevG_loc {O : Ops (atomicSig ℓ Pt)} (emb : KemTrackOpEmbed ℓ Pt C K O) (L : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} (hwE : Expr O Γ (.list (honestWireEntryT ℓ Pt)))
    (qBE : Expr O Γ .bool) (wE : Expr O Γ (B 32)) :
    92 * L ≤ (findRevHonestWireIdxE emb L hwE qBE wE).cost := by
  simp [findRevHonestWireIdxE, boolEqE, emb.cost_pureE, AtomicPureOp.cost, Expr.cost, Expr.v0,
    Expr.v1, Expr.v2]; bound_solve

omit P C K decT encT ι T in
private theorem lb_listNthOptB {O : Ops (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} (L : ℕ) (xs : Expr O Γ (.list t)) (idx : Expr O Γ .nat) :
    20 * L ≤ (listNthOptB L xs idx).cost := by
  have hb0 : bits 0 = 1 := by decide
  have hb1 : bits 1 = 1 := by decide
  simp [listNthOptB, Expr.cost, Expr.v0, Expr.v1, Expr.v2, hb0, hb1]; bound_solve

omit P decT encT ι T in
private theorem lb_postG_loc {O : Ops (atomicSig ℓ Pt)} (emb : KemTrackOpEmbed ℓ Pt C K O) (L : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} (qBE : Expr O Γ .bool) (jOptE : Expr O Γ (.opt .nat))
    (rrOptE : Expr O Γ (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))) (trE : Expr O Γ (kemTrackT ℓ Pt)) :
    20 * L ≤ (kemOnDeliverPostE emb L qBE jOptE rrOptE trE).cost := by
  cost_lb_walk unfold [kemOnDeliverPostE, stepKemFailDeliverE]
    [lb_listNthOptB (ℓ := ℓ) (Pt := Pt) (O := O) L _ _]

private theorem lb_haltedDl_tight (I : Iface (atomicSig ℓ Pt) T) (hsmp : I.smp = aBaseS ℓ Pt)
    (q : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} (gsE shE dlArgE) :
    346 * q + 4870000 ≤ (haltedDrDlArmC (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      I hsmp q (Γ := Γ) gsE shE dlArgE).cost := by
  cost_lb_walk unfold [haltedDrDlArmC, runLiftedDlCore, dlCoreUnlifted, drDlArmC,
      Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.findRevHonestWireIdxAtomicE,
      Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.kemOnDeliverPostAtomicE]
    [lb_findRevG_loc (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) _ q _ _ _,
     lb_inTransit_82 (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) q _ _ _,
     lb_drReceive_tight (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) _ _,
     lb_accRet_152 (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) q _ _ _ _ _ _ _,
     lb_postG_loc (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) _ q _ _ _ _]

private theorem lb_stepGenDl_prep_tight {S : Setup} (I₀ : Iface (atomicSig ℓ Pt) T)
    (hsmp : I₀.smp = aBaseS ℓ Pt) (b : QueryBudget) (qStart qInst qep : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} (σHE idxE sqE) :
    (pSmE2E (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT) (min qStart (min b.q_total S.N_send_tot)) b.q_total b.q_total).cost +
      (346 * qInst + 4870000) ≤
      (stepSmC (S := S) (drStOps (Pt := Pt) ℓ P C K decT encT) I₀ hsmp b
        qStart qInst qep (Γ := Γ) σHE idxE sqE).cost := by
  have hprep : (pSmE2E (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) (min qStart (min b.q_total S.N_send_tot)) b.q_total b.q_total).cost ≤
      (pSmE2E (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) (min qStart (min b.q_total S.N_send_tot)) b.q_total b.q_total).cost := le_rfl
  cost_lb_walk unfold [stepSmC, drStOps, mkDrOps, haltedDrRecvTailC]
    [lb_haltedDl_tight (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      I₀ hsmp qInst _ _ _]

omit ℓ Pt P C K decT encT ι T in
private theorem redsHalted_prefixRed_min_handle_cost_ge_dl_prep {Pt : Type} (S : Setup) (ℓ : ℕ)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : QueryBudget)
    (qStart qDR qInst k : ℕ) :
    (pSmE2E (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT)
        (min qStart (min (onClmp b).q_total S.N_send_tot))
        (onClmp b).q_total (onClmp b).q_total).cost +
      (346 * qInst + 4870000) ≤
      min ((redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k).handlePre.cost
          ((redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k).handlePost.cost := by
  cost_lb_walk unfold [redsHalted, Computational.Proofs.E2E.Dsl.PrefixRedHalted.prefixRedHalted,
      prefixHandlePreHalted, prefixHandlePostHalted, pfxSubs]
    [lb_stepGenDl_prep_tight (S := S) (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) _ _ (onClmp b) qStart qInst qep _ _ _,
     lb_stepGenDl_prep_tight (S := S) (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) _ _ (onClmp b) qStart qInst qep _ _ _]

end CostLB

/-! ## §2. `SameOpComp` `dynX` Domination (`lowerPrefixOpC ≤ lowerKindC`) -/

section SameOpDynX

private theorem tightPureOpW_le_rkPureOpW (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ)
    (hWin : RWW w) (o : AtomicPureOp) (x : ((atomicPureOps ℓ Pt).dom o).denote) :
    tightPureOpW ℓ Pt w o x ≤ rkPureOpW ℓ Pt w o x := by
  cases o with
  | bytesEq _ _ | pbytesEq _ _ => rcases x with ⟨_, _⟩; exact le_rfl
  | parsePreKeyWire =>
      change (compFullEMFInst ℓ Pt w hWin).opX .parsePreKeyWire x ≤ _
      exact compFullEMFInst_opX_le_rkPureOpW ℓ Pt w hWin .parsePreKeyWire x
  | partneredInnerBytes =>
      rcases x with ⟨a, b, c, d⟩
      change (compFullEMFInst ℓ Pt w hWin).opX .partneredInnerBytes (a, b, c, d) ≤ _
      exact compFullEMFInst_opX_le_rkPureOpW ℓ Pt w hWin .partneredInnerBytes (a, b, c, d)
  | checkShortCiphertext =>
      change (compFullEMFInst ℓ Pt w hWin).opX .checkShortCiphertext x ≤ _
      exact compFullEMFInst_opX_le_rkPureOpW ℓ Pt w hWin .checkShortCiphertext x
  | _ => exact le_rfl

private noncomputable def kLSite0 (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : MPA ℓ Pt) (w : ℕ) (hw0 : 0 < w) (hw4 : 4 ≤ w) :
    SiteD (KO ℓ MP) (kindOpIface S ℓ Pt MP w hw0) :=
  siteDInlR (kindOpIface S ℓ Pt MP w hw0) (e2eRest ℓ Pt (keyIndSpec S))
    (siteDPureE2E (rkSiteD S ℓ Pt MP w hw0 (qc17 S ℓ Pt MP w hw0 hw4)))

private theorem eWTightLe {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [Inhabited Pt] (S : Setup) (ℓ w : ℕ) (MP : MPA ℓ Pt)
    (hWin : RWW w) {capS : ℕ} (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (KO ℓ MP) Γ t) (ρ : Env Γ) :
    exprWork (tLSite0 ℓ w MP (hwPos hWin) qcs).f e ρ ≤
      exprWork (kLSite0 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).f e ρ := by
  refine exprWork_mono_calls e ρ
    (ExprCalls.imp (fun o x _ => ?_) e ρ (exprCalls_true_all e ρ))
  rcases o with (opPure | _) | _
  · exact tightPureOpW_le_rkPureOpW ℓ Pt w hWin opPure x
  · exact le_rfl
  · exact le_rfl

private theorem prefixLiftQueryCode_XQ_op_eq_xq17 (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : MPA ℓ Pt) (w : ℕ) (hw0 : 0 < w) (hw4 : 4 ≤ w)
    (capM capS : ℕ) (o : (KO ℓ MP).Op)
    (hoK : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (hoP : (modelRawTbl ℓ Pt (SessG ℓ) MP o).isSome = true) (x : ((KO ℓ MP).dom o).denote) :
    (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS).XQ (.inl (.inl ⟨o, hoP⟩)) x =
      (qc17 S ℓ Pt MP w hw0 hw4).XQ (.inl (.inl ⟨o, hoK⟩)) x := by
  rw [xq17_op_eq S ℓ w (2 ^ 17) Pt MP hw0 hw4 ⟨o, hoK⟩ x]
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
  · exact nomatch hoK
  · rfl
  · rfl
  · rfl
  · rfl
  · cases os <;> rfl
  · cases osp <;> rfl
  · cases op <;> rfl

private theorem gsuppFiniteAll_kindOpIface {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    (hLaw : LawfulBitCodec Pt) (MP : MPA ℓ Pt) (hw0 : 0 < w) :
    GsuppFiniteAll (kindOpIface S ℓ Pt MP w hw0)
      (AnsPred.inl (kAnsP S ℓ Pt MP w hw0 cap)) := by
  refine gsupp_finite_of_ansFinite _ fun g x => ?_
  rcases g with ⟨o, ho⟩ | (s | ⟨⟩)
  · by_cases hnh : isNonHmacE2EOp o = true
    · exact compKindAnsPred_active_finite (S := S) (cap := cap) hLaw MP hw0 (.inl (.inl ⟨o, ho⟩)) hnh x
    · rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
      · exact nomatch ho
      · exact absurd rfl hnh
      · exact absurd rfl hnh
      · exact absurd rfl hnh
      · exact absurd rfl hnh
      · cases os with
        | hmacSha256Op _ => exact Set.toFinite (_ : Set (BitVec 256))
        | _ => exact absurd rfl hnh
      · cases osp <;> exact absurd rfl hnh
      · cases op <;> exact absurd rfl hnh
  · nomatch s
  · exact compKindAnsPred_active_finite (S := S) (cap := cap) hLaw MP hw0
      (.inl (.inr (.inr .keyInd))) trivial x

private theorem bdd_iter_loc {α : Type} (n : Nat) (U : Nat → Set α) (g : α → Nat)
    (hU : ∀ k, (U k).Finite) : BddAbove {v | ∃ k < n, ∃ a ∈ U k, v = g a} := by
  refine Set.Finite.bddAbove ((Set.finite_Iio n).biUnion fun k _ => (hU k).image g) |>.mono ?_
  rintro v ⟨k, hk, a, ha, rfl⟩; exact Set.mem_biUnion (x := k) hk ⟨a, ha, rfl⟩

private theorem bdd_fold_loc {α β : Type} (K : Nat) (L : List α) (U : Nat → Set β)
    (g : α → β → Nat) (hU : ∀ k, (U k).Finite) :
    BddAbove {v | ∃ k < K, ∃ x ∈ L, ∃ acc ∈ U k, v = g x acc} := by
  refine Set.Finite.bddAbove ((Set.finite_Iio K).biUnion fun k _ =>
    (List.finite_toSet L).biUnion fun x _ => (hU k).image (g x)) |>.mono ?_
  rintro v ⟨k, hk, x, hx, acc, ha, rfl⟩
  exact Set.mem_biUnion (x := k) hk (Set.mem_biUnion (x := x) hx ⟨acc, ha, rfl⟩)

private theorem dynX_castComp {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} (A₀ : AnsPred I₀) (W₀ : SiteD O₀ I₀) {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀}
    (h : t₁ = t₂) (c : Comp O₀ I₀ Γ t₁) (ρ : Env Γ) :
    dynX A₀ W₀ (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.castComp h c) ρ =
      dynX A₀ W₀ c ρ := by cases h; rfl

private theorem dynX_sameOpComp_le {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt] (S : Setup) (ℓ qep w n : ℕ) (MP : MPA ℓ Pt)
    (hWin : RWW w) (hLaw : LawfulBitCodec Pt)
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {cK : Comp (KO ℓ MP) (kindOpIface S ℓ Pt MP w (hwPos hWin)) Γ t}
    {cP : Comp (KO ℓ MP) (prefixOpIface ℓ Pt MP w (hwPos hWin)) Γ t}
    (h : SameOpComp cK cP) (ρ : Env Γ) :
    let qcs := qcsInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    dynX (AnsPred.inl qcs.A) (tLSite0 ℓ w MP (hwPos hWin) qcs) cP ρ ≤
      dynX (AnsPred.inl (kAnsP S ℓ Pt MP w (hwPos hWin) (2 ^ 17)))
        (kLSite0 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) cK ρ := by
  intro qcs
  let ew := @eWTightLe Pt _ _ _ _ _ S ℓ w MP hWin _ qcs
  let AK := AnsPred.inl (kAnsP S ℓ Pt MP w (hwPos hWin) (2 ^ 17))
  let WK := kLSite0 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)
  let IK := kindOpIface S ℓ Pt MP w (hwPos hWin)
  let IP := prefixOpIface ℓ Pt MP w (hwPos hWin)
  have hGuard : MPrimGuardOn qcs.A :=
    mprimGuardOn_prefixLiftAnsPred ℓ Pt MP w (hwPos hWin) (9 * ℓ + 2 ^ 23) (sIOB ℓ qep n)
  have hFin : GsuppFiniteAll IK AK :=
    gsuppFiniteAll_kindOpIface (S := S) (cap := 2 ^ 17) hLaw MP (hwPos hWin)
  induction h with
  | ret e => exact ew e ρ
  | sample _ e => exact Nat.add_le_add (ew e ρ) le_rfl
  | query_op o hoK hoP hK hP e =>
      refine (le_of_eq (dynX_castComp _ _ hP _ ρ)).trans
        (le_trans ?_ (le_of_eq (dynX_castComp _ _ hK _ ρ).symm))
      dsimp only [dynX]; refine Nat.add_le_add (ew e ρ) ?_
      change qcs.qc.XQ (.inl (.inl ⟨o, hoP⟩)) (e.eval ρ) + 6 ≤
        (qc17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ (.inl (.inl ⟨o, hoK⟩)) (e.eval ρ) + 6
      have hXQ := prefixLiftQueryCode_XQ_op_eq_xq17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)
        (9 * ℓ + 2 ^ 23) (sIOB ℓ qep n) o hoK hoP (e.eval ρ)
      dsimp only [qcs, qcsInst]; rw [hXQ]
  | @bind _ _ _ cK' cP' kK' kP' hc _ ih1 ih2 =>
      dsimp only [dynX]; refine Nat.add_le_add (ih1 ρ) (csSup_le' ?_)
      rintro _ ⟨x, hx, rfl⟩
      exact (ih2 (.cons x ρ)).trans (le_csSup
        ((hFin (wireEval cK' ρ)).image (fun y => dynX AK WK kK' (.cons y ρ))).bddAbove
        ⟨x, gsupp_sameOpComp_subset (2 ^ 17) hGuard hc ρ hx, rfl⟩)
  | ite b _ _ ih1 ih2 =>
      dsimp only [dynX]; refine Nat.add_le_add (ew b ρ) ?_
      cases b.eval ρ <;> [exact ih2 ρ; exact ih1 ρ]
  | caseOpt e _ _ ih1 ih2 =>
      dsimp only [dynX]; refine Nat.add_le_add (ew e ρ) ?_
      cases e.eval ρ with | none => exact ih1 ρ | some x => exact ih2 (.cons x ρ)
  | caseSum e _ _ ih1 ih2 =>
      dsimp only [dynX]; refine Nat.add_le_add (ew e ρ) ?_
      cases e.eval ρ with | inl x => exact ih1 (.cons x ρ) | inr x => exact ih2 (.cons x ρ)
  | iter m e hb ih =>
      rename_i bK bP; dsimp only [dynX]
      refine Nat.add_le_add (ew e ρ) (Nat.mul_le_mul_left m (csSup_le' ?_))
      have hloop : ∀ k z, gsupp IP (AnsPred.inl qcs.A) (iterM (fun x => wireEval bP (.cons x ρ)) k z) ⊆
          gsupp IK AK (iterM (fun x => wireEval bK (.cons x ρ)) k z) := by
        intro k; induction k with
        | zero => intro z v hv; simpa [iterM, gsupp] using hv
        | succ k' ihk =>
            intro z v hv
            rw [Computational.Proofs.WordRAM.Compile.CompIter.iterM_succ', mem_gsupp_bind_iff] at hv ⊢
            obtain ⟨x, hx, hv'⟩ := hv
            exact ⟨x, ihk z hx, gsupp_sameOpComp_subset (2 ^ 17) hGuard hb (.cons x ρ) hv'⟩
      have hBdd := bdd_iter_loc m (fun k => gsupp IK AK (iterM (fun a => wireEval bK (.cons a ρ)) k (e.eval ρ)))
        (fun a => dynX AK WK bK (.cons a ρ)) (fun _ => hFin _)
      rintro _ ⟨k, hk, a, ha, rfl⟩
      exact (ih (.cons a ρ)).trans (le_csSup hBdd ⟨k, hk, a, hloop k (e.eval ρ) ha, rfl⟩)
  | findM K l _ ih | anyM K l _ ih | mapM K l _ ih =>
      dsimp only [dynX]
      exact Nat.add_le_add (ew l ρ) (loopX_mono K (l.eval ρ) _ _ fun x _ => ih (.cons x ρ))
  | consumeFirstM K l mk _ ih =>
      dsimp only [dynX]
      exact Nat.add_le_add (ew l ρ) (loopX_mono K (l.eval ρ) _ _ fun x _ =>
        Nat.add_le_add (ih (.cons x ρ)) (ew mk (.cons x ρ)))
  | foldM K l z hf ih =>
      rename_i fK fP; dsimp only [dynX]
      refine Nat.add_le_add (Nat.add_le_add (ew l ρ) (ew z ρ)) (Nat.mul_le_mul_left K (csSup_le' ?_))
      have hfold : ∀ (xs : List _) z0,
          gsupp IP (AnsPred.inl qcs.A) (foldML (fun x acc => wireEval fP (.cons x (.cons acc ρ))) z0 xs) ⊆
          gsupp IK AK (foldML (fun x acc => wireEval fK (.cons x (.cons acc ρ))) z0 xs) := by
        intro xs; induction xs with
        | nil => intro z0 v hv; simpa [foldML, gsupp] using hv
        | cons x xs ihxs =>
            intro z0 v hv; dsimp only [foldML] at hv ⊢; rw [mem_gsupp_bind_iff] at hv ⊢
            obtain ⟨acc, hacc, hv'⟩ := hv
            exact ⟨acc, gsupp_sameOpComp_subset (2 ^ 17) hGuard hf (.cons x (.cons z0 ρ)) hacc, ihxs acc hv'⟩
      have hBdd := bdd_fold_loc K ((l.eval ρ).take K)
        (fun k => gsupp IK AK (foldML (fun x acc => wireEval fK (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take k)))
        (fun x acc => dynX AK WK fK (.cons x (.cons acc ρ))) (fun _ => hFin _)
      rintro _ ⟨k, hk, x, hx, acc, hacc, rfl⟩
      exact (ih (.cons x (.cons acc ρ))).trans
        (le_csSup hBdd ⟨k, hk, x, hx, acc, hfold ((l.eval ρ).take k) (z.eval ρ) hacc, rfl⟩)

private theorem dXLowEq {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ w : ℕ) (MP : MPA ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (KO ℓ MP) (kiIf S ℓ Pt) Γ t) (ρ : Env Γ) :
    dynX (AnsPred.inl (kAnsP S ℓ Pt MP w hw0 (2 ^ 17)))
      (kLSite0 S ℓ Pt MP w hw0 hw4) (lowKOpC S ℓ Pt MP w hw0 c) ρ =
    dynX (kAnsP S ℓ Pt MP w hw0 (2 ^ 17))
      (rkSiteD S ℓ Pt MP w hw0 (qc17 S ℓ Pt MP w hw0 hw4))
      (lowerKindC S ℓ MP w hw0 c) ρ := by
  dsimp only [lowerKindC, pureifyComp, kLSite0, siteDPureE2E]
  rw [dynX_compUnInl, dynX_compUnInl, dynX_inlR]; rfl

end SameOpDynX

/-! ## §3. Environment-Depth Congruence & `scrubDrv` / `min idx (2 ^ 34)` `dynX` Reduction -/

private abbrev EOps (ℓ : ℕ) {Pt : Type} (MP : MPA ℓ Pt) :=
  e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

private abbrev KiIf (S : Setup) (ℓ : ℕ) (Pt : Type) := kiIf S ℓ Pt

section ScrubInvariance

private abbrev exprNoOps {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀} :
    Expr O Γ t → Bool := OpFreeExpr

private theorem eWZero {S₀ : Sig} {O : Ops S₀}
    (w : (o : O.Op) → (O.dom o).denote → ℕ) {Γ : List (Ty S₀)} {t : Ty S₀}
    (e : Expr O Γ t) (ρ : Env Γ) (h : exprNoOps e = true) : exprWork w e ρ = 0 :=
  exprWork_eq_zero_of_opFree w e ρ h

private def varLt {S₀ : Sig} : ∀ {Γ : List (Ty S₀)} {t : Ty S₀}, ℕ → Var Γ t → Bool
  | _, _, 0, _ => false
  | _, _, _ + 1, .zero => true
  | _, _, k + 1, .succ v => varLt k v

private def exprDepthLt {S₀ : Sig} {O : Ops S₀} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀}, ℕ → Expr O Γ t → Bool
  | _, _, k, .var v => varLt k v
  | _, _, _, .unit | _, _, _, .bool _ | _, _, _, .nat _ | _, _, _, .none | _, _, _, .nil => true
  | _, _, k, .op _ a | _, _, k, .mulK _ a | _, _, k, .divK _ a | _, _, k, .modK _ a
  | _, _, k, .not a | _, _, k, .fst a | _, _, k, .snd a | _, _, k, .inl a | _, _, k, .inr a
  | _, _, k, .some a | _, _, k, .len a | _, _, k, .tconst a => exprDepthLt k a
  | _, _, k, .add a b | _, _, k, .sub a b | _, _, k, .lt a b | _, _, k, .eqN a b
  | _, _, k, .and a b | _, _, k, .pair a b | _, _, k, .cons a b | _, _, k, .take a b
  | _, _, k, .appendL _ a b | _, _, k, .tget a b => exprDepthLt k a && exprDepthLt k b
  | _, _, k, .letE a b | _, _, k, .findB _ a b | _, _, k, .anyB _ a b | _, _, k, .mapB _ a b =>
      exprDepthLt k a && exprDepthLt (k + 1) b
  | _, _, k, .ite a b c | _, _, k, .tset a b c =>
      exprDepthLt k a && exprDepthLt k b && exprDepthLt k c
  | _, _, k, .caseOpt a b c => exprDepthLt k a && exprDepthLt k b && exprDepthLt (k + 1) c
  | _, _, k, .caseSum a b c => exprDepthLt k a && exprDepthLt (k + 1) b && exprDepthLt (k + 1) c
  | _, _, k, .foldrB _ a b c => exprDepthLt k a && exprDepthLt k b && exprDepthLt (k + 2) c

private def EnvAgree {S₀ : Sig} : ∀ {Γ : List (Ty S₀)}, ℕ → Env Γ → Env Γ → Prop
  | _, 0, _, _ => True
  | [], _ + 1, _, _ => True
  | _ :: _, k + 1, .cons x₁ ρ₁, .cons x₂ ρ₂ => x₁ = x₂ ∧ EnvAgree k ρ₁ ρ₂

private theorem envAgree_get {S₀ : Sig} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} {k : ℕ} (v : Var Γ t) {ρ₁ ρ₂ : Env Γ},
      EnvAgree k ρ₁ ρ₂ → varLt k v = true → ρ₁.get v = ρ₂.get v
  | _, _, 0, _, _, _, _, hv => nomatch hv
  | _ :: _, _, _ + 1, .zero, .cons _ _, .cons _ _, h, _ => h.1
  | _ :: _, _, _ + 1, .succ v, .cons _ _, .cons _ _, h, hv => envAgree_get v h.2 hv

private theorem eCongD {S₀ : Sig} {O : Ops S₀}
    (w : (o : O.Op) → (O.dom o).denote → ℕ) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} {k : ℕ} (e : Expr O Γ t) {ρ₁ ρ₂ : Env Γ},
      EnvAgree k ρ₁ ρ₂ → exprDepthLt k e = true →
      e.eval ρ₁ = e.eval ρ₂ ∧ exprWork w e ρ₁ = exprWork w e ρ₂
  | _, _, _, .var v, _, _, hρ, he => ⟨envAgree_get v hρ he, rfl⟩
  | _, _, _, .unit, _, _, _, _ | _, _, _, .bool _, _, _, _, _ | _, _, _, .nat _, _, _, _, _
  | _, _, _, .none, _, _, _, _ | _, _, _, .nil, _, _, _, _ => ⟨rfl, rfl⟩
  | _, _, _, .op _ a, _, _, hρ, he | _, _, _, .mulK _ a, _, _, hρ, he
  | _, _, _, .divK _ a, _, _, hρ, he | _, _, _, .modK _ a, _, _, hρ, he
  | _, _, _, .not a, _, _, hρ, he | _, _, _, .fst a, _, _, hρ, he
  | _, _, _, .snd a, _, _, hρ, he | _, _, _, .inl a, _, _, hρ, he
  | _, _, _, .inr a, _, _, hρ, he | _, _, _, .some a, _, _, hρ, he
  | _, _, _, .len a, _, _, hρ, he | _, _, _, .tconst a, _, _, hρ, he => by
      obtain ⟨ea, wa⟩ := eCongD w a hρ he; dsimp only [Expr.eval, exprWork]; rw [ea, wa]; exact ⟨rfl, rfl⟩
  | _, _, _, .add a b, _, _, hρ, he | _, _, _, .sub a b, _, _, hρ, he
  | _, _, _, .lt a b, _, _, hρ, he | _, _, _, .eqN a b, _, _, hρ, he
  | _, _, _, .and a b, _, _, hρ, he | _, _, _, .pair a b, _, _, hρ, he
  | _, _, _, .cons a b, _, _, hρ, he | _, _, _, .take a b, _, _, hρ, he
  | _, _, _, .appendL _ a b, _, _, hρ, he | _, _, _, .tget a b, _, _, hρ, he => by
      simp only [exprDepthLt, Bool.and_eq_true] at he
      obtain ⟨ea, wa⟩ := eCongD w a hρ he.1; obtain ⟨eb, wb⟩ := eCongD w b hρ he.2
      dsimp only [Expr.eval, exprWork]; rw [ea, eb, wa, wb]; exact ⟨rfl, rfl⟩
  | _, _, k, .letE a b, ρ₁, ρ₂, hρ, he => by
      simp only [exprDepthLt, Bool.and_eq_true] at he
      obtain ⟨ea, wa⟩ := eCongD w a hρ he.1
      obtain ⟨eb, wb⟩ := eCongD (k := k + 1) w b (ρ₁ := .cons (a.eval ρ₁) ρ₁) (ρ₂ := .cons (a.eval ρ₂) ρ₂) ⟨ea, hρ⟩ he.2
      dsimp only [Expr.eval, exprWork]; rw [wa, wb]; exact ⟨eb, rfl⟩
  | _, _, _, .ite c a b, _, _, hρ, he | _, _, _, .tset c a b, _, _, hρ, he => by
      simp only [exprDepthLt, Bool.and_eq_true] at he
      obtain ⟨ec, wc⟩ := eCongD w c hρ he.1.1; obtain ⟨ea, wa⟩ := eCongD w a hρ he.1.2
      obtain ⟨eb, wb⟩ := eCongD w b hρ he.2
      dsimp only [Expr.eval, exprWork]; rw [ec, ea, eb, wc, wa, wb]; exact ⟨rfl, rfl⟩
  | _, _, k, .caseOpt e n s, ρ₁, ρ₂, hρ, he => by
      simp only [exprDepthLt, Bool.and_eq_true] at he
      obtain ⟨ee, we⟩ := eCongD w e hρ he.1.1; dsimp only [Expr.eval, exprWork]; rw [ee, we]
      cases e.eval ρ₂ with
      | none => obtain ⟨en, wn⟩ := eCongD w n hρ he.1.2; exact ⟨en, congrArg (_ + ·) wn⟩
      | some v =>
          obtain ⟨es, ws⟩ := eCongD (k := k + 1) w s (ρ₁ := .cons v ρ₁) (ρ₂ := .cons v ρ₂) ⟨rfl, hρ⟩ he.2
          exact ⟨es, congrArg (_ + ·) ws⟩
  | _, _, k, .caseSum e l r, ρ₁, ρ₂, hρ, he => by
      simp only [exprDepthLt, Bool.and_eq_true] at he
      obtain ⟨ee, we⟩ := eCongD w e hρ he.1.1; dsimp only [Expr.eval, exprWork]; rw [ee, we]
      cases e.eval ρ₂ with
      | inl a =>
          obtain ⟨el, wl⟩ := eCongD (k := k + 1) w l (ρ₁ := .cons a ρ₁) (ρ₂ := .cons a ρ₂) ⟨rfl, hρ⟩ he.1.2
          exact ⟨el, congrArg (_ + ·) wl⟩
      | inr b =>
          obtain ⟨er, wr⟩ := eCongD (k := k + 1) w r (ρ₁ := .cons b ρ₁) (ρ₂ := .cons b ρ₂) ⟨rfl, hρ⟩ he.2
          exact ⟨er, congrArg (_ + ·) wr⟩
  | _, _, k, .findB _ l p, ρ₁, ρ₂, hρ, he | _, _, k, .anyB _ l p, ρ₁, ρ₂, hρ, he
  | _, _, k, .mapB _ l p, ρ₁, ρ₂, hρ, he => by
      simp only [exprDepthLt, Bool.and_eq_true] at he
      obtain ⟨el, wl⟩ := eCongD w l hρ he.1
      have hp := fun x => eCongD (k := k + 1) w p (ρ₁ := .cons x ρ₁) (ρ₂ := .cons x ρ₂) ⟨rfl, hρ⟩ he.2
      dsimp only [Expr.eval, exprWork]
      rw [el, wl, show (fun x => p.eval (.cons x ρ₁)) = _ from funext fun x => (hp x).1,
        show (fun x => exprWork w p (.cons x ρ₁)) = _ from funext fun x => (hp x).2]; exact ⟨rfl, rfl⟩
  | _, _, k, .foldrB _ l z f, ρ₁, ρ₂, hρ, he => by
      simp only [exprDepthLt, Bool.and_eq_true] at he
      obtain ⟨el, wl⟩ := eCongD w l hρ he.1.1; obtain ⟨ez, wz⟩ := eCongD w z hρ he.1.2
      have hf := fun x acc => eCongD (k := k + 2) w f
        (ρ₁ := .cons x (.cons acc ρ₁)) (ρ₂ := .cons x (.cons acc ρ₂)) ⟨rfl, rfl, hρ⟩ he.2
      dsimp only [Expr.eval, exprWork]
      rw [el, ez, wl, wz,
        show (fun x acc => f.eval (.cons x (.cons acc ρ₁))) = _ from funext fun x => funext fun acc => (hf x acc).1,
        show (fun x acc => exprWork w f (.cons x (.cons acc ρ₁))) = _ from funext fun x => funext fun acc => (hf x acc).2]
      exact ⟨rfl, rfl⟩

private theorem lowKOpC_renameM {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : MPA ℓ Pt) (hw0 : 0 < w) {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (KO ℓ MP) (KiIf S ℓ Pt) Γ t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    lowKOpC S ℓ Pt MP w hw0 (c.renameM ξ) = (lowKOpC S ℓ Pt MP w hw0 c).renameM ξ := by
  dsimp only [lowKOpC]; rw [reSampC_renameM_eq, liftC_renameM_eq]

private def scrubDrv (S : Setup) (ℓ : ℕ) (Pt : Type)
    (s : (PfxSigT S ℓ Pt).denote) : (PfxSigT S ℓ Pt).denote :=
  let emptySt : (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)).denote :=
    (false, ([], ([], ([], ([], ([], ([], ([], ([], ([], []))))))))))
  (((s.1.1.1, (s.1.1.2.1, (s.1.1.2.2.1, []))),
    (s.1.2.1, (s.1.2.2.1, (s.1.2.2.2.1, (s.1.2.2.2.2.1, (emptySt, s.1.2.2.2.2.2.2)))))), s.2)

private def ScrubPost {α β : Type} (v₁ v₂ : α ⊕ β) : Prop :=
  (∃ a₁ a₂, v₁ = .inl a₁ ∧ v₂ = .inl a₂) ∨ (∃ act, v₁ = .inr act ∧ v₂ = .inr act)

private theorem qFree_of_isPure_loc {ℓ : ℕ} {Pt : Type} {MP : MPA ℓ Pt}
    {ιW : Type} (W : OracleSpec ιW) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (KO ℓ MP) Γ t),
      ExprOps IsPureE2EOp e → qFree (modelRawTbl ℓ Pt W MP) e = true := by
  intro _ _ e; induction e with
  | op o _ iha => intro h; rcases o with (_ | _) | _ <;> [exact iha h.2; exact nomatch h.1; exact nomatch h.1]
  | _ => intro h; simp_all [ExprOps, qFree]

private theorem qFree_renameM_loc {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      qFree tbl (e.renameM ξ) = qFree tbl e := by
  intro _ Δ _ e; induction e generalizing Δ <;> intro ξ <;> simp_all [Expr.renameM, qFree]

private theorem qFree_prepLocalSm {S : Setup} {ℓ : ℕ} {Pt : Type} {ιW : Type} (W : OracleSpec ιW)
    (MP : MPA ℓ Pt) (qSt nC nP : ℕ) :
    qFree (modelRawTbl ℓ Pt W MP) (liftE2EExpr (Pt := Pt) (pSmE2E (S := S) (ℓ := ℓ)
      (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
      qSt nC nP)) = true :=
  qFree_of_isPure_loc W _ (isPure_liftE2E _ (ExprOps.mono
    (fun o ho => by rcases o with _ | _ <;> [trivial; exact nomatch ho]) _
    (exprOps_of_exprOpsB (fun (o : (EOps ℓ MP).Op) =>
      match o with | .inl _ => true | .inr _ => false) _ (by rfl))))

private theorem foldGetOpt_oob {α : Type} (L ix : ℕ) (hL : L < ix) :
    ∀ (xs : List α),
      (xs.foldr (fun x (acc : ℕ × Option α) =>
        (acc.1 + 1, if decide (acc.1 + 1 + ix = L) = true then some x else acc.2)) (0, none)).1 =
        xs.length ∧
      (xs.foldr (fun x (acc : ℕ × Option α) =>
        (acc.1 + 1, if decide (acc.1 + 1 + ix = L) = true then some x else acc.2)) (0, none)).2 = none
  | [] => ⟨rfl, rfl⟩
  | _ :: xs => by
      obtain ⟨ih1, ih2⟩ := foldGetOpt_oob L ix hL xs
      simp only [List.foldr_cons, ih1, ih2]
      have hne : ¬ (xs.length + 1 + ix = L) := by bound_solve
      simp [hne]

section ScrubLift
variable {S : Setup} {ℓ : ℕ} {Pt : Type} {MP : MPA ℓ Pt}

local notation "LfE" => liftE2EExpr (Pt := Pt)
local notation "eZ" => eWZero

private theorem listGetOptE_lift_oob {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (K : ℕ)
    (lE : Expr (EOps ℓ MP) Γ (.list t)) (iE : Expr (EOps ℓ MP) Γ .nat)
    (hlNo : exprNoOps (LfE lE) = true) (hiNo : exprNoOps (LfE iE) = true)
    (w : (o : (KO ℓ MP).Op) → ((KO ℓ MP).dom o).denote → ℕ) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hOob : ((LfE lE).eval ρ).length < (LfE iE).eval ρ) :
    (LfE (listGetOptE K lE iE)).eval ρ = none ∧ exprWork w (LfE (listGetOptE K lE iE)) ρ = 0 := by
  have hNo : exprNoOps (LfE (listGetOptE K lE iE)) = true := by
    dsimp only [listGetOptE, liftE2EExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, exprNoOps, OpFreeExpr]
    simp [hlNo, hiNo]
  refine ⟨?_, eZ w _ ρ hNo⟩
  dsimp only [listGetOptE, liftE2EExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, liftVar, Env.get]
  exact (foldGetOpt_oob _ _ hOob _).2

omit S ℓ Pt MP in
private theorem cOptEW {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {a b : Ty S₀}
    (w : (o : O.Op) → (O.dom o).denote → ℕ)
    (e : Expr O Γ (.opt a)) (n : Expr O Γ b) (s : Expr O (a :: Γ) b) (ρ : Env Γ) :
    (Expr.caseOpt e n s).eval ρ = Option.elim (e.eval ρ) (n.eval ρ) (fun v => s.eval (.cons v ρ)) ∧
    exprWork w (Expr.caseOpt e n s) ρ =
      exprWork w e ρ + Option.elim (e.eval ρ) (exprWork w n ρ) (fun v => exprWork w s (.cons v ρ)) := by
  dsimp only [Expr.eval, exprWork]; cases e.eval ρ <;> exact ⟨rfl, rfl⟩

omit S MP in
private theorem varLt_liftVar :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (k : ℕ) (v : Var Γ t),
      varLt k (liftVar (Pt := Pt) v) = varLt k v
  | _, _, 0, _ | _, _, _ + 1, .zero => rfl
  | _, _, k + 1, .succ v => varLt_liftVar k v

omit S ℓ Pt MP in
private theorem exprDepthLt_castExprTy {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {t u : Ty S₀}
    (h : t = u) (k : ℕ) (e : Expr O Γ t) :
    exprDepthLt k (Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.castExprTy h e) =
      exprDepthLt k e := by cases h; rfl

omit S in
private theorem exprDepthLt_liftE2EExpr :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (k : ℕ) (e : Expr (EOps ℓ MP) Γ t),
      exprDepthLt k (LfE e) = exprDepthLt k e := by
  intro _ _ k e; induction e generalizing k <;>
    simp_all [liftE2EExpr, exprDepthLt, varLt_liftVar, exprDepthLt_castExprTy]

omit S in
private theorem exprNoOps_lfE :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (e : Expr (EOps ℓ MP) Γ t),
      exprNoOps e = true → exprNoOps (LfE e) = true := by
  intro _ _ e; induction e with
  | op _ _ => intro h; cases h
  | _ => intro h; simp_all [liftE2EExpr, exprNoOps, OpFreeExpr]

omit S in
private theorem letE_lift_eval_work_eq' {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    (w : (o : (KO ℓ MP).Op) → ((KO ℓ MP).dom o).denote → ℕ)
    (xE : Expr (EOps ℓ MP) Γ a) (bodyE : Expr (EOps ℓ MP) (a :: Γ) b)
    (ρ₁ ρ₂ : Env (liftCtx (Pt := Pt) Γ))
    (hxEv : (LfE xE).eval ρ₁ = (LfE xE).eval ρ₂)
    (hxWk : exprWork w (LfE xE) ρ₁ = exprWork w (LfE xE) ρ₂)
    (hbDepth : exprDepthLt 1 bodyE = true) :
    (LfE (.letE xE bodyE)).eval ρ₁ = (LfE (.letE xE bodyE)).eval ρ₂ ∧
    exprWork w (LfE (.letE xE bodyE)) ρ₁ = exprWork w (LfE (.letE xE bodyE)) ρ₂ := by
  have hbD : exprDepthLt 1 (LfE bodyE) = true := (exprDepthLt_liftE2EExpr (MP := MP) 1 bodyE).trans hbDepth
  change (LfE bodyE).eval (.cons ((LfE xE).eval ρ₁) ρ₁) = (LfE bodyE).eval (.cons ((LfE xE).eval ρ₂) ρ₂) ∧
    exprWork w (LfE xE) ρ₁ + exprWork w (LfE bodyE) (.cons ((LfE xE).eval ρ₁) ρ₁) =
    exprWork w (LfE xE) ρ₂ + exprWork w (LfE bodyE) (.cons ((LfE xE).eval ρ₂) ρ₂)
  obtain ⟨hev, hwk⟩ := eCongD w (LfE bodyE)
    (show EnvAgree 1 (.cons ((LfE xE).eval ρ₁) ρ₁) (.cons ((LfE xE).eval ρ₂) ρ₂) from ⟨hxEv, trivial⟩) hbD
  exact ⟨hev, congrArg₂ Nat.add hxWk hwk⟩

omit S in
private theorem letE_lift_eval_work_eq {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    (w : (o : (KO ℓ MP).Op) → ((KO ℓ MP).dom o).denote → ℕ)
    (xE : Expr (EOps ℓ MP) Γ a) (bodyE : Expr (EOps ℓ MP) (a :: Γ) b)
    (ρ₁ ρ₂ : Env (liftCtx (Pt := Pt) Γ))
    (hxEv : (LfE xE).eval ρ₁ = (LfE xE).eval ρ₂)
    (hxNo : exprNoOps (LfE xE) = true) (hbDepth : exprDepthLt 1 bodyE = true) :
    (LfE (.letE xE bodyE)).eval ρ₁ = (LfE (.letE xE bodyE)).eval ρ₂ ∧
    exprWork w (LfE (.letE xE bodyE)) ρ₁ = exprWork w (LfE (.letE xE bodyE)) ρ₂ :=
  letE_lift_eval_work_eq' w xE bodyE ρ₁ ρ₂ hxEv ((eZ w _ ρ₁ hxNo).trans (eZ w _ ρ₂ hxNo).symm) hbDepth

private theorem scrubPost_lfE_inl {Γ : List (Ty (e2eSig ℓ))}
    (x : Expr (EOps ℓ MP) Γ (.prod (SpecLemmas.Reductions.E2E.CompositionCostedTables.smRT
      SpecLemmas.Reductions.E2E.CompositionCostedTables.GhostStT)
      (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy S ℓ)))
    (ρ₁ ρ₂ : Env (liftCtx (Pt := Pt) Γ)) :
    ScrubPost ((LfE (.inl x : Expr (EOps ℓ MP) Γ (prepLocalSmOutTy S ℓ))).eval ρ₁)
      ((LfE (.inl x : Expr (EOps ℓ MP) Γ (prepLocalSmOutTy S ℓ))).eval ρ₂) :=
  Or.inl ⟨(LfE x).eval ρ₁, (LfE x).eval ρ₂, rfl, rfl⟩

omit S in
private theorem ite_not_caseOpt_oob {Γ : List (Ty (e2eSig ℓ))} {a u : Ty (e2eSig ℓ)}
    (w : (o : (KO ℓ MP).Op) → ((KO ℓ MP).dom o).denote → ℕ)
    (cE : Expr (EOps ℓ MP) Γ .bool) (getE : Expr (EOps ℓ MP) Γ (.opt a))
    (earlyE : Expr (EOps ℓ MP) Γ u) (restE : Expr (EOps ℓ MP) (a :: Γ) u)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hc : (LfE cE).eval ρ = true ∧ exprWork w (LfE cE) ρ = 0)
    (hg : (LfE getE).eval ρ = none ∧ exprWork w (LfE getE) ρ = 0)
    (he : exprNoOps (LfE earlyE) = true) :
    (LfE (.ite (.not cE) earlyE (.caseOpt getE earlyE restE))).eval ρ = (LfE earlyE).eval ρ ∧
    exprWork w (LfE (.ite (.not cE) earlyE (.caseOpt getE earlyE restE))) ρ = 0 := by
  change (if !((LfE cE).eval ρ) then (LfE earlyE).eval ρ
      else (Expr.caseOpt (LfE getE) (LfE earlyE) (LfE restE)).eval ρ) = _ ∧
    exprWork w (LfE cE) ρ + max (exprWork w (LfE earlyE) ρ)
      (exprWork w (Expr.caseOpt (LfE getE) (LfE earlyE) (LfE restE)) ρ) = 0
  rw [hc.1, hc.2, eZ w _ ρ he, (cOptEW w _ _ _ ρ).1, (cOptEW w _ _ _ ρ).2, hg.1, hg.2, eZ w _ ρ he]
  exact ⟨rfl, rfl⟩

omit S in
private theorem letE_caseOpt_none_oob {Γ : List (Ty (e2eSig ℓ))} {a b u : Ty (e2eSig ℓ)}
    (w : (o : (KO ℓ MP).Op) → ((KO ℓ MP).dom o).denote → ℕ)
    (argE : Expr (EOps ℓ MP) Γ a) (getE : Expr (EOps ℓ MP) (a :: Γ) (.opt b))
    (nE : Expr (EOps ℓ MP) (a :: Γ) u) (sE : Expr (EOps ℓ MP) (b :: a :: Γ) u)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hArgNo : exprNoOps (LfE argE) = true)
    (hg : (LfE getE).eval (.cons ((LfE argE).eval ρ) ρ) = none ∧
      exprWork w (LfE getE) (.cons ((LfE argE).eval ρ) ρ) = 0)
    (hnNo : exprNoOps (LfE nE) = true) :
    (LfE (.letE argE (.caseOpt getE nE sE))).eval ρ = (LfE nE).eval (.cons ((LfE argE).eval ρ) ρ) ∧
    exprWork w (LfE (.letE argE (.caseOpt getE nE sE))) ρ = 0 := by
  change (Expr.caseOpt (LfE getE) (LfE nE) (LfE sE)).eval (.cons ((LfE argE).eval ρ) ρ) = _ ∧
    exprWork w (LfE argE) ρ + exprWork w (Expr.caseOpt (LfE getE) (LfE nE) (LfE sE)) (.cons ((LfE argE).eval ρ) ρ) = 0
  rw [eZ w _ ρ hArgNo, Nat.zero_add, (cOptEW w _ _ _ _).1, (cOptEW w _ _ _ _).2,
    hg.1, hg.2, eZ w _ _ hnNo]
  exact ⟨rfl, rfl⟩

private theorem ite_lift_scrub_step {Γ : List (Ty (e2eSig ℓ))}
    (w : (o : (KO ℓ MP).Op) → ((KO ℓ MP).dom o).denote → ℕ)
    (cE : Expr (EOps ℓ MP) Γ .bool) (tE eE : Expr (EOps ℓ MP) Γ (prepLocalSmOutTy S ℓ))
    (ρ₁ ρ₂ : Env (liftCtx (Pt := Pt) Γ))
    (hc : (LfE cE).eval ρ₁ = (LfE cE).eval ρ₂ ∧ exprWork w (LfE cE) ρ₁ = exprWork w (LfE cE) ρ₂)
    (htNo : exprNoOps (LfE tE) = true) (ht : ScrubPost ((LfE tE).eval ρ₁) ((LfE tE).eval ρ₂))
    (he : exprWork w (LfE eE) ρ₁ = exprWork w (LfE eE) ρ₂ ∧ ScrubPost ((LfE eE).eval ρ₁) ((LfE eE).eval ρ₂)) :
    exprWork w (LfE (.ite cE tE eE)) ρ₁ = exprWork w (LfE (.ite cE tE eE)) ρ₂ ∧
    ScrubPost ((LfE (.ite cE tE eE)).eval ρ₁) ((LfE (.ite cE tE eE)).eval ρ₂) := by
  change exprWork w (LfE cE) ρ₁ + max (exprWork w (LfE tE) ρ₁) (exprWork w (LfE eE) ρ₁) =
    exprWork w (LfE cE) ρ₂ + max (exprWork w (LfE tE) ρ₂) (exprWork w (LfE eE) ρ₂) ∧
    ScrubPost (if (LfE cE).eval ρ₁ then (LfE tE).eval ρ₁ else (LfE eE).eval ρ₁)
      (if (LfE cE).eval ρ₂ then (LfE tE).eval ρ₂ else (LfE eE).eval ρ₂)
  rw [eZ w _ ρ₁ htNo, eZ w _ ρ₂ htNo, Nat.zero_max, Nat.zero_max, hc.1, hc.2]
  refine ⟨congrArg (_ + ·) he.1, ?_⟩
  cases (LfE cE).eval ρ₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> [exact he.2; exact ht]

private theorem letE_lift_scrub_step {Γ : List (Ty (e2eSig ℓ))} {a : Ty (e2eSig ℓ)}
    (w : (o : (KO ℓ MP).Op) → ((KO ℓ MP).dom o).denote → ℕ)
    (xE : Expr (EOps ℓ MP) Γ a) (bodyE : Expr (EOps ℓ MP) (a :: Γ) (prepLocalSmOutTy S ℓ))
    (ρ₁ ρ₂ : Env (liftCtx (Pt := Pt) Γ))
    (hx : (LfE xE).eval ρ₁ = (LfE xE).eval ρ₂ ∧ exprWork w (LfE xE) ρ₁ = exprWork w (LfE xE) ρ₂)
    (hb : ∀ v : (liftTy (Pt := Pt) a).denote,
      exprWork w (LfE bodyE) (.cons v ρ₁) = exprWork w (LfE bodyE) (.cons v ρ₂) ∧
      ScrubPost ((LfE bodyE).eval (.cons v ρ₁)) ((LfE bodyE).eval (.cons v ρ₂))) :
    exprWork w (LfE (.letE xE bodyE)) ρ₁ = exprWork w (LfE (.letE xE bodyE)) ρ₂ ∧
    ScrubPost ((LfE (.letE xE bodyE)).eval ρ₁) ((LfE (.letE xE bodyE)).eval ρ₂) := by
  change exprWork w (LfE xE) ρ₁ + exprWork w (LfE bodyE) (.cons ((LfE xE).eval ρ₁) ρ₁) =
    exprWork w (LfE xE) ρ₂ + exprWork w (LfE bodyE) (.cons ((LfE xE).eval ρ₂) ρ₂) ∧ _
  rw [hx.1, hx.2]; have h := hb ((LfE xE).eval ρ₂)
  exact ⟨congrArg (exprWork w (LfE xE) ρ₂ + ·) h.1, by
    change ScrubPost ((LfE bodyE).eval (.cons ((LfE xE).eval ρ₁) ρ₁))
      ((LfE bodyE).eval (.cons ((LfE xE).eval ρ₂) ρ₂)); rw [hx.1]; exact h.2⟩

private theorem cOptScrub {Γ : List (Ty (e2eSig ℓ))} {a : Ty (e2eSig ℓ)}
    (w : (o : (KO ℓ MP).Op) → ((KO ℓ MP).dom o).denote → ℕ)
    (e : Expr (EOps ℓ MP) Γ (.opt a))
    (nE : Expr (EOps ℓ MP) Γ (prepLocalSmOutTy S ℓ)) (sE : Expr (EOps ℓ MP) (a :: Γ) (prepLocalSmOutTy S ℓ))
    (ρ₁ ρ₂ : Env (liftCtx (Pt := Pt) Γ))
    (he : (LfE e).eval ρ₁ = (LfE e).eval ρ₂ ∧ exprWork w (LfE e) ρ₁ = exprWork w (LfE e) ρ₂)
    (hn : exprWork w (LfE nE) ρ₁ = exprWork w (LfE nE) ρ₂ ∧ ScrubPost ((LfE nE).eval ρ₁) ((LfE nE).eval ρ₂))
    (hs : ∀ v : (liftTy (Pt := Pt) a).denote,
      exprWork w (LfE sE) (.cons v ρ₁) = exprWork w (LfE sE) (.cons v ρ₂) ∧
      ScrubPost ((LfE sE).eval (.cons v ρ₁)) ((LfE sE).eval (.cons v ρ₂))) :
    exprWork w (LfE (.caseOpt e nE sE)) ρ₁ = exprWork w (LfE (.caseOpt e nE sE)) ρ₂ ∧
    ScrubPost ((LfE (.caseOpt e nE sE)).eval ρ₁) ((LfE (.caseOpt e nE sE)).eval ρ₂) := by
  change exprWork w (.caseOpt (LfE e) (LfE nE) (LfE sE)) ρ₁ = exprWork w (.caseOpt (LfE e) (LfE nE) (LfE sE)) ρ₂ ∧ _
  rw [(cOptEW w _ _ _ ρ₁).2, (cOptEW w _ _ _ ρ₂).2,
    show (LfE (.caseOpt e nE sE)).eval ρ₁ = _ from (cOptEW w _ _ _ ρ₁).1,
    show (LfE (.caseOpt e nE sE)).eval ρ₂ = _ from (cOptEW w _ _ _ ρ₂).1, he.1, he.2]
  cases (LfE e).eval ρ₂ with
  | none => dsimp only [Option.elim]; exact ⟨congrArg (_ + ·) hn.1, hn.2⟩
  | some v => dsimp only [Option.elim]; exact ⟨congrArg (_ + ·) (hs v).1, (hs v).2⟩

omit S in
private theorem listGetOptE_lift_eval_eq {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (K : ℕ)
    (lE : Expr (EOps ℓ MP) Γ (.list t)) (iE : Expr (EOps ℓ MP) Γ .nat) {ρ₁ ρ₂ : Env (liftCtx (Pt := Pt) Γ)}
    (hl : (LfE lE).eval ρ₁ = (LfE lE).eval ρ₂) (hi : (LfE iE).eval ρ₁ = (LfE iE).eval ρ₂) :
    (LfE (listGetOptE K lE iE)).eval ρ₁ = (LfE (listGetOptE K lE iE)).eval ρ₂ := by
  unfold listGetOptE
  change (Expr.letE (Expr.pair (LfE lE) (LfE iE)) _).eval ρ₁ = (Expr.letE (Expr.pair (LfE lE) (LfE iE)) _).eval ρ₂
  dsimp only [Expr.eval]; rw [hl, hi]
  exact (eCongD (k := 1) (fun _ _ => 0) _ (by exact ⟨rfl, trivial⟩) rfl).1

private theorem prepLocalSm_lift_oob (MP : MPA ℓ Pt)
    (qSt nC nP : ℕ) (w : (o : (KO ℓ MP).Op) → ((KO ℓ MP).dom o).denote → ℕ)
    (drv : (drvTy S ℓ Pt).denote) (ix : ℕ) (sq : (atomicSmQT ℓ Pt).denote)
    (hOob : drv.2.2.2.1.length < ix) :
    ∃ a, (LfE (pSmE2E (S := S) (ℓ := ℓ)
        (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
        qSt nC nP)).eval (.cons (drv, (ix, sq)) .nil) = .inl a ∧
      exprWork w (LfE (pSmE2E (S := S) (ℓ := ℓ)
        (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
        qSt nC nP)) (.cons (drv, (ix, sq)) .nil) = 0 := by
  let ρ0 : Env (liftCtx (Pt := Pt) [pSmInT S ℓ]) := .cons (drv, (ix, sq)) .nil
  let eC := drvInstCleanDrvStateE (S := S) (ℓ := ℓ)
    (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
    (Γ := [pSmInT S ℓ]) qSt nC (.fst (.fst (.snd (.snd (.fst .v0)))))
    (.fst (.snd (.snd (.snd (.fst .v0))))) (.fst (.snd (.snd (.snd (.snd (.fst .v0)))))) (.fst (.snd .v0))
  have hClean : (LfE eC).eval ρ0 = true ∧ exprWork w (LfE eC) ρ0 = 0 := by
    dsimp only [eC]; unfold drvInstCleanDrvStateE eLet
    exact letE_caseOpt_none_oob w _ _ (.bool true) _ ρ0 rfl
      (listGetOptE_lift_oob (Pt := Pt) (MP := MP) qSt (.fst (.snd .v0)) (.snd (.snd (.snd .v0))) rfl rfl w _ hOob)
      rfl
  have hgTop := listGetOptE_lift_oob (Pt := Pt) (MP := MP) (Γ := [pSmInT S ℓ])
    qSt (.fst (.snd (.snd (.snd (.fst .v0))))) (.fst (.snd .v0)) rfl rfl w ρ0 hOob
  let earlyIn : Expr (EOps ℓ MP) [pSmInT S ℓ] _ := .pair emptySmRespE (.fst .v0)
  have hEarlyNo : exprNoOps (LfE (.inl earlyIn : Expr (EOps ℓ MP) [pSmInT S ℓ] (prepLocalSmOutTy S ℓ))) = true :=
    exprNoOps_lfE _ (by dsimp only [earlyIn, emptySmRespE, exprNoOps, OpFreeExpr]; rfl)
  unfold pSmE2E
  exact ⟨(LfE earlyIn).eval ρ0, ite_not_caseOpt_oob w eC _ (.inl earlyIn) _ ρ0 hClean hgTop hEarlyNo⟩

private theorem filterLocalSmQueryE_lift_eval_work_eq {Γ : List (Ty (e2eSig ℓ))}
    (w : (o : (KO ℓ MP).Op) → ((KO ℓ MP).dom o).denote → ℕ)
    (ba : Expr (EOps ℓ MP) Γ .bool)
    (sid : Expr (EOps ℓ MP) Γ (SpecLemmas.Reductions.E2E.CompositionCostedTables.sidT S))
    (hdr : Expr (EOps ℓ MP) Γ SpecLemmas.Reductions.E2E.CompositionCostedTables.hdrT)
    (qE : Expr (EOps ℓ MP) Γ SpecLemmas.Reductions.E2E.CompositionCostedTables.smQT)
    {ρ₁ ρ₂ : Env (liftCtx (Pt := Pt) Γ)}
    (h1 : (LfE ba).eval ρ₁ = (LfE ba).eval ρ₂) (h2 : (LfE sid).eval ρ₁ = (LfE sid).eval ρ₂)
    (h3 : (LfE hdr).eval ρ₁ = (LfE hdr).eval ρ₂) (h4 : (LfE qE).eval ρ₁ = (LfE qE).eval ρ₂)
    (n1 : exprNoOps (LfE ba) = true) (n2 : exprNoOps (LfE sid) = true)
    (n3 : exprNoOps (LfE hdr) = true) (n4 : exprNoOps (LfE qE) = true) :
    (LfE (filterLocalSmQueryE ba sid hdr qE)).eval ρ₁ = (LfE (filterLocalSmQueryE ba sid hdr qE)).eval ρ₂ ∧
    exprWork w (LfE (filterLocalSmQueryE ba sid hdr qE)) ρ₁ =
      exprWork w (LfE (filterLocalSmQueryE ba sid hdr qE)) ρ₂ := by
  unfold filterLocalSmQueryE eLet
  exact letE_lift_eval_work_eq w _ _ ρ₁ ρ₂ (by dsimp only [liftE2EExpr, Expr.eval]; rw [h1, h2, h3, h4])
    (by dsimp only [liftE2EExpr, exprNoOps, OpFreeExpr]; simp only [n1, n2, n3, n4, Bool.and_self]) rfl

private theorem drvInstClean_scrub_eq (MP : MPA ℓ Pt) (qSt nC : ℕ)
    (w : (o : (KO ℓ MP).Op) → ((KO ℓ MP).dom o).denote → ℕ)
    (s : (PfxSigT S ℓ Pt).denote) (ix : ℕ) (sq : (atomicSmQT ℓ Pt).denote) :
    let ρ₁ : Env (liftCtx (Pt := Pt) [pSmInT S ℓ]) := .cons (s.1, (ix, sq)) .nil
    let ρ₂ : Env (liftCtx (Pt := Pt) [pSmInT S ℓ]) := .cons ((scrubDrv S ℓ Pt s).1, (ix, sq)) .nil
    let eC := LfE (drvInstCleanDrvStateE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := [pSmInT S ℓ]) qSt nC
      (.fst (.fst (.snd (.snd (.fst .v0))))) (.fst (.snd (.snd (.snd (.fst .v0)))))
      (.fst (.snd (.snd (.snd (.snd (.fst .v0)))))) (.fst (.snd .v0)))
    eC.eval ρ₁ = eC.eval ρ₂ ∧ exprWork w eC ρ₁ = exprWork w eC ρ₂ := by
  intro ρ₁ ρ₂ eC; dsimp only [eC]; unfold drvInstCleanDrvStateE eLet
  exact letE_lift_eval_work_eq w _ _ ρ₁ ρ₂ rfl rfl rfl

private theorem corrTblOfListE_lift_eval_work_eq {Γ : List (Ty (e2eSig ℓ))} (nC : ℕ)
    (w : (o : (KO ℓ MP).Op) → ((KO ℓ MP).dom o).denote → ℕ)
    (cpE : Expr (EOps ℓ MP) Γ (.list (FinT S.N_id)))
    {ρ₁ ρ₂ : Env (liftCtx (Pt := Pt) Γ)}
    (hcp : (LfE cpE).eval ρ₁ = (LfE cpE).eval ρ₂)
    (hwk : exprWork w (LfE cpE) ρ₁ = exprWork w (LfE cpE) ρ₂) :
    (LfE (corrTblOfListE (S := S) nC cpE)).eval ρ₁ = (LfE (corrTblOfListE (S := S) nC cpE)).eval ρ₂ ∧
    exprWork w (LfE (corrTblOfListE (S := S) nC cpE)) ρ₁ =
      exprWork w (LfE (corrTblOfListE (S := S) nC cpE)) ρ₂ := by
  unfold corrTblOfListE
  let zE : Expr (EOps ℓ MP) Γ (.tbl .bool) := .tconst (.bool false)
  let fE : Expr (EOps ℓ MP) (FinT S.N_id :: .tbl .bool :: Γ) (.tbl .bool) :=
    .tset .v1 (Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp (.finVal S.N_id) .v0) (.bool true)
  have hf : ∀ x acc, (LfE fE).eval (.cons x (.cons acc ρ₁)) = (LfE fE).eval (.cons x (.cons acc ρ₂)) ∧
      exprWork w (LfE fE) (.cons x (.cons acc ρ₁)) = exprWork w (LfE fE) (.cons x (.cons acc ρ₂)) :=
    fun x acc => eCongD (k := 2) w (LfE fE) ⟨rfl, rfl, trivial⟩
      ((exprDepthLt_liftE2EExpr (MP := MP) 2 fE).trans rfl)
  change (Expr.foldrB nC (LfE cpE) (LfE zE) (LfE fE)).eval ρ₁ =
      (Expr.foldrB nC (LfE cpE) (LfE zE) (LfE fE)).eval ρ₂ ∧
    exprWork w (Expr.foldrB nC (LfE cpE) (LfE zE) (LfE fE)) ρ₁ =
      exprWork w (Expr.foldrB nC (LfE cpE) (LfE zE) (LfE fE)) ρ₂
  dsimp only [Expr.eval, exprWork]
  rw [hcp, hwk,
    show (LfE zE).eval ρ₁ = (LfE zE).eval ρ₂ from rfl,
    show exprWork w (LfE zE) ρ₁ = exprWork w (LfE zE) ρ₂ from rfl,
    show (fun x acc => (LfE fE).eval (.cons x (.cons acc ρ₁))) = _ from
      funext fun x => funext fun acc => (hf x acc).1,
    show (fun x acc => exprWork w (LfE fE) (.cons x (.cons acc ρ₁))) = _ from
      funext fun x => funext fun acc => (hf x acc).2]
  exact ⟨rfl, rfl⟩

private theorem instIkACorr_scrub_eq (MP : MPA ℓ Pt) (nC nP : ℕ)
    (w : (o : (KO ℓ MP).Op) → ((KO ℓ MP).dom o).denote → ℕ)
    (s : (PfxSigT S ℓ Pt).denote) (ix : ℕ) (sq : (atomicSmQT ℓ Pt).denote)
    (d : (liftTy (Pt := Pt) (eMInstT S ℓ)).denote)
    (im : (liftTy (Pt := Pt) (eIMetaT S ℓ)).denote) :
    let τ₁ : Env (liftCtx (Pt := Pt) [eIMetaT S ℓ, eMInstT S ℓ, pSmInT S ℓ]) :=
      .cons im (.cons d (.cons (s.1, (ix, sq)) .nil))
    let τ₂ : Env (liftCtx (Pt := Pt) [eIMetaT S ℓ, eMInstT S ℓ, pSmInT S ℓ]) :=
      .cons im (.cons d (.cons ((scrubDrv S ℓ Pt s).1, (ix, sq)) .nil))
    let eIk := LfE (instIkACorrListE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C)
      (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) nC nP (.fst .v1)
      (.fst (.fst (.snd .v1))) (.fst (.snd (.fst .v2))) (.fst (.fst (.fst .v2))) :
      Expr _ [eIMetaT S ℓ, eMInstT S ℓ, pSmInT S ℓ] .bool)
    eIk.eval τ₁ = eIk.eval τ₂ ∧ exprWork w eIk τ₁ = exprWork w eIk τ₂ := by
  intro τ₁ τ₂ eIk
  have hct := corrTblOfListE_lift_eval_work_eq (S := S) (MP := MP) nC w
    (.fst (.snd (.fst .v2))) (ρ₁ := τ₁) (ρ₂ := τ₂) rfl rfl
  dsimp only [eIk]; unfold instIkACorrListE instIkACorrTblE eLet
  refine letE_lift_eval_work_eq' w _ _ τ₁ τ₂ ?_ ?_ rfl
  · change (_, (_, (_, _))) = (_, (_, (_, _))); rw [hct.1]; rfl
  · change 0 + (0 + (exprWork w _ τ₁ + 0)) = 0 + (0 + (exprWork w _ τ₂ + 0)); rw [hct.2]

omit S in
private theorem isBobRecvSmQueryE_lfE_eval_eq {Γ : List (Ty (e2eSig ℓ))}
    (qE : Expr (EOps ℓ MP) Γ SpecLemmas.Reductions.E2E.CompositionCostedTables.smQT)
    {ρ₁ ρ₂ : Env (liftCtx (Pt := Pt) Γ)}
    (hq : (LfE qE).eval ρ₁ = (LfE qE).eval ρ₂) :
    (LfE (isBobRecvSmQueryE qE)).eval ρ₁ = (LfE (isBobRecvSmQueryE qE)).eval ρ₂ := by
  unfold isBobRecvSmQueryE Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseSum
  dsimp only [liftE2EExpr, Expr.eval]
  rw [hq]
  rcases (LfE qE).eval ρ₂ with _ | (_ | (_ | (_ | _))) <;> rfl

private theorem exprNoOps_lfE_listGetOptE {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (K : ℕ)
    (lE : Expr (EOps ℓ MP) Γ (.list t)) (iE : Expr (EOps ℓ MP) Γ .nat)
    (hl : exprNoOps lE = true) (hi : exprNoOps iE = true) :
    exprNoOps (LfE (listGetOptE K lE iE)) = true :=
  exprNoOps_lfE _ (by dsimp only [listGetOptE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, exprNoOps, OpFreeExpr]; simp only [hl, hi, Bool.and_self])

omit S in
private theorem exprNoOps_lfE_early {Γ : List (Ty (e2eSig ℓ))} {u vTy : Ty (e2eSig ℓ)}
    (e : Expr (EOps ℓ MP) Γ u) (he : exprNoOps e = true) :
    exprNoOps (LfE (.inl (.pair emptySmRespE e) :
      Expr (EOps ℓ MP) Γ (.sum (.prod (SpecLemmas.Reductions.E2E.CompositionCostedTables.smRT
        SpecLemmas.Reductions.E2E.CompositionCostedTables.GhostStT) u) vTy))) = true :=
  exprNoOps_lfE _ (by dsimp only [emptySmRespE, exprNoOps, OpFreeExpr]; simp only [he, Bool.and_self])

private theorem prepLocalSm_lift_scrub (MP : MPA ℓ Pt)
    (qSt nC nP : ℕ) (w : (o : (KO ℓ MP).Op) → ((KO ℓ MP).dom o).denote → ℕ)
    (s : (PfxSigT S ℓ Pt).denote) (ix : ℕ) (sq : (atomicSmQT ℓ Pt).denote) :
    let eP := LfE (pSmE2E (S := S) (ℓ := ℓ)
      (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) qSt nC nP)
    let ρ₁ : Env (liftCtx (Pt := Pt) [pSmInT S ℓ]) := .cons (s.1, (ix, sq)) .nil
    let ρ₂ : Env (liftCtx (Pt := Pt) [pSmInT S ℓ]) := .cons ((scrubDrv S ℓ Pt s).1, (ix, sq)) .nil
    exprWork w eP ρ₁ = exprWork w eP ρ₂ ∧ ScrubPost (eP.eval ρ₁) (eP.eval ρ₂) := by
  intro eP ρ₁ ρ₂
  have hClean := drvInstClean_scrub_eq MP qSt nC w s ix sq
  have hZ : ∀ {Δ u} (e : Expr (KO ℓ MP) Δ u) (a b : Env Δ), exprNoOps e = true →
      exprWork w e a = exprWork w e b := fun e a b h => (eZ w e a h).trans (eZ w e b h).symm
  dsimp only [eP]; unfold pSmE2E
  refine ite_lift_scrub_step w _ _ _ ρ₁ ρ₂ ⟨congrArg Bool.not hClean.1, hClean.2⟩
    (exprNoOps_lfE_early (MP := MP) _ rfl) (scrubPost_lfE_inl _ ρ₁ ρ₂) ?_
  refine cOptScrub w _ _ _ ρ₁ ρ₂
    ⟨listGetOptE_lift_eval_eq (Pt := Pt) (MP := MP) (ρ₁ := ρ₁) (ρ₂ := ρ₂) qSt _ _ rfl rfl,
      hZ _ _ _ (exprNoOps_lfE_listGetOptE (MP := MP) qSt _ _ rfl rfl)⟩
    ⟨hZ _ _ _ (exprNoOps_lfE_early (MP := MP) _ rfl), scrubPost_lfE_inl _ ρ₁ ρ₂⟩ fun d => ?_
  let δ₁ : Env (liftCtx (Pt := Pt) [eMInstT S ℓ, pSmInT S ℓ]) := .cons d ρ₁
  let δ₂ : Env (liftCtx (Pt := Pt) [eMInstT S ℓ, pSmInT S ℓ]) := .cons d ρ₂
  refine cOptScrub w _ _ _ δ₁ δ₂
    ⟨listGetOptE_lift_eval_eq (Pt := Pt) (MP := MP) (ρ₁ := δ₁) (ρ₂ := δ₂) qSt _ _ rfl rfl,
      hZ _ _ _ (exprNoOps_lfE_listGetOptE (MP := MP) qSt _ _ rfl rfl)⟩
    ⟨hZ _ _ _ (exprNoOps_lfE_early (MP := MP) _ rfl), scrubPost_lfE_inl _ δ₁ δ₂⟩ fun im => ?_
  let τ₁ : Env (liftCtx (Pt := Pt) [eIMetaT S ℓ, eMInstT S ℓ, pSmInT S ℓ]) := .cons im δ₁
  let τ₂ : Env (liftCtx (Pt := Pt) [eIMetaT S ℓ, eMInstT S ℓ, pSmInT S ℓ]) := .cons im δ₂
  refine letE_lift_scrub_step w _ _ τ₁ τ₂ (instIkACorr_scrub_eq MP nC nP w s ix sq d im) fun ikc => ?_
  let σ₁ : Env (liftCtx (Pt := Pt) [.bool, eIMetaT S ℓ, eMInstT S ℓ, pSmInT S ℓ]) := .cons ikc τ₁
  let σ₂ : Env (liftCtx (Pt := Pt) [.bool, eIMetaT S ℓ, eMInstT S ℓ, pSmInT S ℓ]) := .cons ikc τ₂
  have hBob : (LfE (isBobRecvSmQueryE (.snd (.snd .v3)) :
      Expr (EOps ℓ MP) [.bool, eIMetaT S ℓ, eMInstT S ℓ, pSmInT S ℓ] .bool)).eval σ₁ =
      (LfE (isBobRecvSmQueryE (.snd (.snd .v3)) :
      Expr (EOps ℓ MP) [.bool, eIMetaT S ℓ, eMInstT S ℓ, pSmInT S ℓ] .bool)).eval σ₂ :=
    isBobRecvSmQueryE_lfE_eval_eq (MP := MP) (.snd (.snd .v3)) rfl
  refine ite_lift_scrub_step w _ _ _ σ₁ σ₂
    ⟨congrArg₂ Bool.and rfl (congrArg₂ Bool.and hBob rfl), hZ _ _ _ (exprNoOps_lfE _ rfl)⟩
    (exprNoOps_lfE_early (MP := MP) _ rfl) (scrubPost_lfE_inl _ σ₁ σ₂) ?_
  refine cOptScrub w _ _ _ σ₁ σ₂ ⟨rfl, hZ _ _ _ (exprNoOps_lfE _ rfl)⟩
    ⟨hZ _ _ _ (exprNoOps_lfE_early (MP := MP) _ rfl), scrubPost_lfE_inl _ σ₁ σ₂⟩ fun gs => ?_
  let γ₁ : Env (liftCtx (Pt := Pt) [e2eGsTy ℓ, .bool, eIMetaT S ℓ, eMInstT S ℓ, pSmInT S ℓ]) := .cons gs σ₁
  let γ₂ : Env (liftCtx (Pt := Pt) [e2eGsTy ℓ, .bool, eIMetaT S ℓ, eMInstT S ℓ, pSmInT S ℓ]) := .cons gs σ₂
  refine cOptScrub w _ _ _ γ₁ γ₂
    (filterLocalSmQueryE_lift_eval_work_eq (S := S) w _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl)
    ⟨hZ _ _ _ (exprNoOps_lfE_early (MP := MP) _ rfl), scrubPost_lfE_inl _ γ₁ γ₂⟩ fun q' =>
      ⟨hZ _ _ _ (exprNoOps_lfE _ rfl), Or.inr ⟨(gs, (q', (d, (im, ikc)))), rfl, rfl⟩⟩

end ScrubLift

private theorem appLiftPrep_eval_work {S : Setup} {ℓ : ℕ} {Pt : Type} (MP : MPA ℓ Pt)
    (qSt nC nP : ℕ) (w : (o : (KO ℓ MP).Op) → ((KO ℓ MP).dom o).denote → ℕ)
    {Γ' : List (Ty (atomicSig ℓ Pt))} (ρ' : Env Γ')
    (s : (PfxSigT S ℓ Pt).denote) (ix : ℕ) (sq : (atomicSmQT ℓ Pt).denote) :
    let eA : Expr (KO ℓ MP) (topT S ℓ Pt :: stCtx S ℓ Pt Γ') _ :=
      (stOps ℓ MP).appLiftE (pSmE2E (S := S) qSt nC nP) (.pair (.fst (.fst .v0)) (.snd .v0))
    let ρ0 : Env (topT S ℓ Pt :: stCtx S ℓ Pt Γ') := .cons (s, (ix, sq)) (.cons (ix, sq) (.cons s ρ'))
    let eL := liftE2EExpr (Pt := Pt) (pSmE2E (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C)
      (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) qSt nC nP)
    eA.eval ρ0 = eL.eval (.cons (s.1, (ix, sq)) .nil) ∧
      exprWork w eA ρ0 = exprWork w eL (.cons (s.1, (ix, sq)) .nil) := by
  intro eA ρ0 eL
  dsimp only [eA, stOps, drStOps, mkDrOps,
    Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux.appLiftE,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.wk1Expr]
  rw [renExpr_eq_renameM]
  have hξ : ∀ ⦃u⦄ (v : Var [liftTy (Pt := Pt) (pSmInT S ℓ)] u),
      (Env.cons (t := liftTy (Pt := Pt) (pSmInT S ℓ)) (s.1, (ix, sq)) ρ0).get (wk1Ren v) =
      (Env.cons (t := liftTy (Pt := Pt) (pSmInT S ℓ)) (s.1, (ix, sq)) .nil).get v :=
    fun _ v => by cases v with | zero => rfl | succ v => exact nomatch v
  have hLetW : ∀ {a b : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
      (x : Expr (KO ℓ MP) Γ a) (body : Expr (KO ℓ MP) (a :: Γ) b) (ρ : Env Γ),
      (Expr.letE x body).eval ρ = body.eval (.cons (x.eval ρ) ρ) ∧
      exprWork w (.letE x body) ρ = exprWork w x ρ + exprWork w body (.cons (x.eval ρ) ρ) :=
    fun _ _ _ => ⟨rfl, rfl⟩
  have hArg : (Expr.pair (.fst (.fst .v0)) (.snd .v0) :
      Expr (KO ℓ MP) (topT S ℓ Pt :: stCtx S ℓ Pt Γ') (liftTy (Pt := Pt) (pSmInT S ℓ))).eval ρ0 =
      (s.1, (ix, sq)) := rfl
  exact ⟨by rw [(hLetW _ _ ρ0).1, hArg, Expr.renameM_eval (ξ := fun ⦃_⦄ v => wk1Ren v) _ hξ],
    by rw [(hLetW _ _ ρ0).2, eWZero w _ ρ0 rfl, Nat.zero_add, hArg,
         exprWork_renameM w _ (fun ⦃_⦄ v => wk1Ren v)
           (.cons (t := liftTy (Pt := Pt) (pSmInT S ℓ)) (s.1, (ix, sq)) .nil)
           (.cons (t := liftTy (Pt := Pt) (pSmInT S ℓ)) (s.1, (ix, sq)) ρ0) hξ]⟩

section IrredStep
variable {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}

private theorem dXBindR (A : AnsPred I) (W : SiteD O I) {Γ : List (Ty S₀)} {a b : Ty S₀}
    (e : Expr O Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ) :
    dynX A W (.bind (.ret e) k) ρ = exprWork W.f e ρ + dynX A W k (.cons (e.eval ρ) ρ) := by
  have hg : gsupp I A (wireEval (.ret e) ρ) = {e.eval ρ} := by ext z; simp [wireEval, gsupp]
  change exprWork W.f e ρ + sSup ((fun x => dynX A W k (.cons x ρ)) '' gsupp I A (wireEval (.ret e) ρ)) = _
  rw [hg, Set.image_singleton, csSup_singleton]

private theorem wEvBindR {Γ : List (Ty S₀)} {a b : Ty S₀} (e : Expr O Γ a) (k : Comp O I (a :: Γ) b)
    (ρ : Env Γ) : wireEval (.bind (.ret e) k) ρ = wireEval k (.cons (e.eval ρ) ρ) := pure_bind _ _

private theorem wEvCaseOpt0None {Γ : List (Ty S₀)} {a b : Ty S₀} (n : Comp O I (.opt a :: Γ) b)
    (s : Comp O I (a :: .opt a :: Γ) b) (ρ : Env Γ) :
    wireEval (.caseOpt (.var .zero) n s) (.cons none ρ) = wireEval n (.cons none ρ) := rfl

private theorem wEvCaseOpt0Some {Γ : List (Ty S₀)} {a b : Ty S₀} (n : Comp O I (.opt a :: Γ) b)
    (s : Comp O I (a :: .opt a :: Γ) b) (x : a.denote) (ρ : Env Γ) :
    wireEval (.caseOpt (.var .zero) n s) (.cons (some x) ρ) = wireEval s (.cons x (.cons (some x) ρ)) := rfl

private theorem dXCaseOpt0None (A : AnsPred I) (W : SiteD O I) {Γ : List (Ty S₀)} {a b : Ty S₀}
    (n : Comp O I (.opt a :: Γ) b) (s : Comp O I (a :: .opt a :: Γ) b) (ρ : Env Γ) :
    dynX A W (.caseOpt (.var .zero) n s) (.cons none ρ) = 0 + dynX A W n (.cons none ρ) := rfl

private theorem dXCaseOpt0Some (A : AnsPred I) (W : SiteD O I) {Γ : List (Ty S₀)} {a b : Ty S₀}
    (n : Comp O I (.opt a :: Γ) b) (s : Comp O I (a :: .opt a :: Γ) b) (x : a.denote) (ρ : Env Γ) :
    dynX A W (.caseOpt (.var .zero) n s) (.cons (some x) ρ) = 0 + dynX A W s (.cons x (.cons (some x) ρ)) := rfl

private theorem wEvRet {Γ : List (Ty S₀)} {a : Ty S₀} (e : Expr O Γ a) (ρ : Env Γ) :
    wireEval (I := I) (.ret e) ρ = pure (e.eval ρ) := rfl

private theorem dXRet (A : AnsPred I) (W : SiteD O I) {Γ : List (Ty S₀)} {a : Ty S₀}
    (e : Expr O Γ a) (ρ : Env Γ) : dynX A W (.ret e) ρ = exprWork W.f e ρ := rfl

private theorem dXBind (A : AnsPred I) (W : SiteD O I) {Γ : List (Ty S₀)} {a b : Ty S₀}
    (c : Comp O I Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ) :
    dynX A W (.bind c k) ρ =
      dynX A W c ρ + sSup ((fun y => dynX A W k (.cons y ρ)) '' gsupp I A (wireEval c ρ)) := rfl

private theorem dXCaseSum0 (A : AnsPred I) (W : SiteD O I) {Γ : List (Ty S₀)} {a b t : Ty S₀}
    (l : Comp O I (a :: .sum a b :: Γ) t) (r : Comp O I (b :: .sum a b :: Γ) t) (x : (Ty.sum a b).denote) (ρ : Env Γ) :
    dynX A W (.caseSum .v0 l r) (.cons x ρ) =
      0 + Sum.elim (fun va => dynX A W l (.cons va (.cons x ρ)))
        (fun vb => dynX A W r (.cons vb (.cons x ρ))) x := rfl

end IrredStep

private def armCtxRen (S : Setup) (ℓ : ℕ) (Pt : Type) (Γ' : List (Ty (atomicSig ℓ Pt))) :
    ∀ ⦃u⦄, Var [sessHTy ℓ Pt, activeT S ℓ Pt] u → Var (armCtx S ℓ Pt Γ') u :=
  liftRen (liftRen fun ⦃_⦄ (v : Var [] _) => nomatch v)

section
attribute [local irreducible] wireEval dynX

private theorem qFree_caseOpt_false_mid {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') {Γ : List (Ty S₀)} {a t : Ty S₀}
    (e : Expr O Γ (.opt a)) (n : Expr O Γ t) (s : Expr O (a :: Γ) t)
    (hn : qFree tbl n = false) : qFree tbl (.caseOpt e n s) = false := by
  simp only [qFree, hn, Bool.and_false, Bool.false_and]

private theorem qFree_atomicListGetOptE {Pt : Type} (S : Setup) (ℓ : ℕ) (MP : MPA ℓ Pt)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (nInst : ℕ)
    (lE : Expr (KO ℓ MP) Γ (.list t)) (iE : Expr (KO ℓ MP) Γ .nat)
    (hl : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) lE = true)
    (hi : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) iE = true) :
    qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) ((stOps ℓ MP).listGetOptE nInst lE iE) = true := by
  dsimp only [stOps, drStOps, mkDrOps,
    Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.atomicListGetOptE, qFree, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
  simp only [hl, hi, Bool.and_self]

private theorem exprNoOps_atomicListGetOptE {Pt : Type} (ℓ : ℕ) (MP : MPA ℓ Pt)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (nInst : ℕ)
    (lE : Expr (KO ℓ MP) Γ (.list t)) (iE : Expr (KO ℓ MP) Γ .nat)
    (hl : exprNoOps lE = true) (hi : exprNoOps iE = true) :
    exprNoOps ((stOps ℓ MP).listGetOptE nInst lE iE) = true := by
  dsimp only [stOps, drStOps, mkDrOps,
    Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.atomicListGetOptE, exprNoOps, OpFreeExpr,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3]
  simp only [hl, hi, Bool.and_self]

private theorem qFree_initTrackZeroE_false {Pt : Type} (S : Setup) (ℓ : ℕ) (MP : MPA ℓ Pt)
    {Γ : List (Ty (atomicSig ℓ Pt))} :
    qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) ((stOps ℓ MP).initTrackZeroE (Γ := Γ)) = false := by
  dsimp only [stOps, drStOps, mkDrOps,
    Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.initKemFailSessionTrackAtomicE]
  rfl

private theorem liftE_caseOpt_of_qFree_false {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {ι' : Type} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : Computational.Proofs.ReductionDsl.OpQuery.TEmbed T T')
    (tbl : OpQTbl O T') (stbl : Computational.Proofs.ReductionDsl.OpQuery.SampQTbl I T')
    {Γ : List (Ty S₀)} {a t : Ty S₀}
    (e : Expr O Γ (.opt a)) (n : Expr O Γ t) (s : Expr O (a :: Γ) t)
    (he : qFree tbl e = true) (hn : qFree tbl n = false) :
    liftE I E tbl stbl (.caseOpt e n s) =
      .bind (.ret e) (.caseOpt (.var .zero)
        ((liftE I E tbl stbl n).wk1 (a := .opt a))
        ((liftE I E tbl stbl s).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
  dsimp only [liftE, guardQ]
  rw [qFree_caseOpt_false_mid tbl e n s hn]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [lfERet I E tbl stbl e he]

private theorem initTrackZeroE_renameM {Pt : Type} (ℓ : ℕ) (MP : MPA ℓ Pt)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    ((stOps ℓ MP).initTrackZeroE (Γ := Γ)).renameM ξ = (stOps ℓ MP).initTrackZeroE (Γ := Δ) := by
  dsimp only [stOps, drStOps, mkDrOps,
    Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.initKemFailSessionTrackAtomicE,
    Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.initKemFailSessionTrackE,
    Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.initKemFailTrackE,
    Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.initV1BraidStE,
    Expr.renameM]
  rfl

private theorem atomicListGetOptE_eval_congr {Pt : Type} (ℓ : ℕ) (MP : MPA ℓ Pt)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (nInst : ℕ)
    (lE : Expr (KO ℓ MP) Γ (.list t)) (iE : Expr (KO ℓ MP) Γ .nat)
    {ρ₁ ρ₂ : Env Γ} (hl : lE.eval ρ₁ = lE.eval ρ₂) (hi : iE.eval ρ₁ = iE.eval ρ₂) :
    ((stOps ℓ MP).listGetOptE nInst lE iE).eval ρ₁ = ((stOps ℓ MP).listGetOptE nInst lE iE).eval ρ₂ := by
  have hLetP : ∀ {a b c : Ty (atomicSig ℓ Pt)} (x : Expr (KO ℓ MP) Γ a) (y : Expr (KO ℓ MP) Γ b)
      (body : Expr (KO ℓ MP) (.prod a b :: Γ) c) (ρ : Env Γ),
      (Expr.letE (.pair x y) body).eval ρ = body.eval (.cons (x.eval ρ, y.eval ρ) ρ) := fun _ _ _ _ => rfl
  dsimp only [stOps, drStOps, mkDrOps,
    Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.atomicListGetOptE]
  rw [hLetP, hLetP, hl, hi]
  refine (eCongD (k := 1) (fun _ _ => 0) _ ?_ rfl).1
  exact ⟨rfl, trivial⟩

private theorem trk_lift_scrub_core {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ w : ℕ) (MP : MPA ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w)
    {Γ : List (Ty (atomicSig ℓ Pt))} (ρ₁ ρ₂ : Env Γ)
    (getE : Expr (KO ℓ MP) Γ (.opt (sessHTy ℓ Pt)))
    (init0 : Expr (KO ℓ MP) [] (sessHTy ℓ Pt))
    (init1 : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt))
    (hEvGet : getE.eval ρ₁ = getE.eval ρ₂)
    (hNoGet : exprNoOps getE = true)
    (hqfGet : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) getE = true)
    (hqfInit : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) init1 = false)
    (ξ0 : ∀ ⦃u⦄, Var ([] : List (Ty (atomicSig ℓ Pt))) u → Var Γ u)
    (hInitRen : init0.renameM ξ0 = init1) :
    let AK := AnsPred.inl (kAnsP S ℓ Pt MP w hw0 (2 ^ 17))
    let WK := kLSite0 S ℓ Pt MP w hw0 hw4
    wireEval (lowKOpC S ℓ Pt MP w hw0 (.ret (.caseOpt getE init1 .v0))) ρ₁ =
      wireEval (lowKOpC S ℓ Pt MP w hw0 (.ret (.caseOpt getE init1 .v0))) ρ₂ ∧
    dynX AK WK (lowKOpC S ℓ Pt MP w hw0 (.ret (.caseOpt getE init1 .v0))) ρ₁ =
      dynX AK WK (lowKOpC S ℓ Pt MP w hw0 (.ret (.caseOpt getE init1 .v0))) ρ₂ := by
  intro AK WK
  dsimp only [lowKOpC, reSampC, liftC]
  have hCaseEq := liftE_caseOpt_of_qFree_false (e2eKeyIndTargetIfaceR S ℓ Pt w hw0) (modelE ℓ Pt (keyIndSpec S))
    (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl _) getE init1 .v0 hqfGet hqfInit
  rw [hCaseEq, wEvBindR, wEvBindR, dXBindR, dXBindR,
    eWZero WK.f _ ρ₁ hNoGet, eWZero WK.f _ ρ₂ hNoGet, Nat.zero_add, Nat.zero_add, hEvGet]
  generalize (getE.eval ρ₂ : Option (sessHTy ℓ Pt).denote) = optSh
  cases optSh with
  | none =>
      rw [wEvCaseOpt0None, wEvCaseOpt0None, dXCaseOpt0None, dXCaseOpt0None]
      let c0 := liftE (e2eKeyIndTargetIfaceR S ℓ Pt w hw0) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl _) init0
      have hWk : Comp.wk1 (a := .opt (sessHTy ℓ Pt)) (liftE (e2eKeyIndTargetIfaceR S ℓ Pt w hw0)
          (modelE ℓ Pt (keyIndSpec S)) (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl _) init1) =
          c0.renameM (fun ⦃_⦄ (v : Var [] _) => (ξ0 v).succ) := by
        rw [← hInitRen, Session.SpkSessOKLib.liftE_renameM_eq]; exact renameM_comp c0 ξ0 (fun ⦃_⦄ v => v.succ)
      rw [hWk]
      exact ⟨(wireEval_renameM c0 _ .nil _ (fun _ v => nomatch v)).trans
          (wireEval_renameM c0 _ .nil _ (fun _ v => nomatch v)).symm,
        congrArg (0 + ·) ((dynX_renameM AK WK c0 _ .nil _ (fun _ v => nomatch v)).trans
          (dynX_renameM AK WK c0 _ .nil _ (fun _ v => nomatch v)).symm)⟩
  | some sh =>
      rw [wEvCaseOpt0Some, wEvCaseOpt0Some, dXCaseOpt0Some, dXCaseOpt0Some,
        lfERet _ _ _ _ (.v0 : Expr (KO ℓ MP) (sessHTy ℓ Pt :: Γ) _) rfl]
      change wireEval (.ret (.var .zero)) (.cons sh (.cons (t := .opt (sessHTy ℓ Pt)) (some sh) ρ₁)) =
          wireEval (.ret (.var .zero)) (.cons sh (.cons (t := .opt (sessHTy ℓ Pt)) (some sh) ρ₂)) ∧
        0 + dynX AK WK (.ret (.var .zero)) (.cons sh (.cons (t := .opt (sessHTy ℓ Pt)) (some sh) ρ₁)) =
          0 + dynX AK WK (.ret (.var .zero)) (.cons sh (.cons (t := .opt (sessHTy ℓ Pt)) (some sh) ρ₂))
      rw [wEvRet, wEvRet, dXRet, dXRet]
      exact ⟨rfl, rfl⟩

private theorem trk_lift_scrub_eq {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ w : ℕ) (MP : MPA ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w)
    (nInst : ℕ) {Γ' : List (Ty (atomicSig ℓ Pt))} (ρ' : Env Γ')
    (s : (PfxSigT S ℓ Pt).denote) (ix : ℕ) (sq : (atomicSmQT ℓ Pt).denote)
    (act : (activeT S ℓ Pt).denote) :
    wireEval (lowKOpC S ℓ Pt MP w hw0 (.ret (.caseOpt
        ((stOps ℓ MP).listGetOptE nInst (.snd (.fst .v2)) (.fst (.snd .v2)))
        (stOps ℓ MP).initTrackZeroE .v0)))
      ((.cons act (.cons (.inr act) (.cons (s, (ix, sq)) (.cons (ix, sq) (.cons s ρ'))))) :
        Env (trkCtx S ℓ Pt Γ')) =
    wireEval (lowKOpC S ℓ Pt MP w hw0 (.ret (.caseOpt
        ((stOps ℓ MP).listGetOptE nInst (.snd (.fst .v2)) (.fst (.snd .v2)))
        (stOps ℓ MP).initTrackZeroE .v0)))
      ((.cons act (.cons (.inr act) (.cons (scrubDrv S ℓ Pt s, (ix, sq))
        (.cons (ix, sq) (.cons (scrubDrv S ℓ Pt s) ρ'))))) : Env (trkCtx S ℓ Pt Γ')) ∧
    dynX (AnsPred.inl (kAnsP S ℓ Pt MP w hw0 (2 ^ 17))) (kLSite0 S ℓ Pt MP w hw0 hw4)
      (lowKOpC S ℓ Pt MP w hw0 (.ret (.caseOpt
        ((stOps ℓ MP).listGetOptE nInst (.snd (.fst .v2)) (.fst (.snd .v2)))
        (stOps ℓ MP).initTrackZeroE .v0)))
      ((.cons act (.cons (.inr act) (.cons (s, (ix, sq)) (.cons (ix, sq) (.cons s ρ'))))) :
        Env (trkCtx S ℓ Pt Γ')) =
    dynX (AnsPred.inl (kAnsP S ℓ Pt MP w hw0 (2 ^ 17))) (kLSite0 S ℓ Pt MP w hw0 hw4)
      (lowKOpC S ℓ Pt MP w hw0 (.ret (.caseOpt
        ((stOps ℓ MP).listGetOptE nInst (.snd (.fst .v2)) (.fst (.snd .v2)))
        (stOps ℓ MP).initTrackZeroE .v0)))
      ((.cons act (.cons (.inr act) (.cons (scrubDrv S ℓ Pt s, (ix, sq))
        (.cons (ix, sq) (.cons (scrubDrv S ℓ Pt s) ρ'))))) : Env (trkCtx S ℓ Pt Γ')) :=
  trk_lift_scrub_core S ℓ w MP hw0 hw4 _ _ _ _ _
    (atomicListGetOptE_eval_congr ℓ MP nInst _ _ rfl rfl)
    (exprNoOps_atomicListGetOptE ℓ MP nInst _ _ rfl rfl)
    (qFree_atomicListGetOptE S ℓ MP nInst _ _ rfl rfl)
    (qFree_initTrackZeroE_false S ℓ MP)
    (fun _ v => nomatch v)
    (initTrackZeroE_renameM ℓ MP _)

private theorem dynX_stepLocalSm_scrub_inr {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ w : ℕ) (MP : MPA ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w)
    (nInst : ℕ) {Γ' : List (Ty (atomicSig ℓ Pt))} (ρ' : Env Γ')
    (s : (PfxSigT S ℓ Pt).denote) (ix : ℕ) (sq : (atomicSmQT ℓ Pt).denote)
    (act : (activeT S ℓ Pt).denote)
    (kArms0 : Comp (KO ℓ MP) (KiIf S ℓ Pt) [sessHTy ℓ Pt, activeT S ℓ Pt] (stepOutT ℓ Pt))
    (kArms : Comp (KO ℓ MP) (KiIf S ℓ Pt) (armCtx S ℓ Pt Γ') (stepOutT ℓ Pt))
    (finExpr : Expr (KO ℓ MP) (stepOutT ℓ Pt :: armCtx S ℓ Pt Γ') (outT S ℓ Pt))
    (hqfFin : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) finExpr = true)
    (hnoFin : exprNoOps finExpr = true)
    (hkArms : kArms = kArms0.renameM (armCtxRen S ℓ Pt Γ')) :
    let AK := AnsPred.inl (kAnsP S ℓ Pt MP w hw0 (2 ^ 17))
    let WK := kLSite0 S ℓ Pt MP w hw0 hw4
    let ρR₁ : Env (trkCtx S ℓ Pt Γ') :=
      .cons act (.cons (.inr act) (.cons (s, (ix, sq)) (.cons (ix, sq) (.cons s ρ'))))
    let ρR₂ : Env (trkCtx S ℓ Pt Γ') :=
      .cons act (.cons (.inr act) (.cons (scrubDrv S ℓ Pt s, (ix, sq))
        (.cons (ix, sq) (.cons (scrubDrv S ℓ Pt s) ρ'))))
    let body : Comp (KO ℓ MP) (KiIf S ℓ Pt) (trkCtx S ℓ Pt Γ') (outT S ℓ Pt) :=
      .bind (.ret (.caseOpt ((stOps ℓ MP).listGetOptE nInst (.snd (.fst .v2)) (.fst (.snd .v2)))
        (stOps ℓ MP).initTrackZeroE .v0)) (.bind kArms (.ret finExpr))
    dynX AK WK (lowKOpC S ℓ Pt MP w hw0 body) ρR₁ =
      dynX AK WK (lowKOpC S ℓ Pt MP w hw0 body) ρR₂ := by
  intro AK WK ρR₁ ρR₂ body
  have hTrkEq := trk_lift_scrub_eq S ℓ w MP hw0 hw4 nInst ρ' s ix sq act
  have hRetFin : lowKOpC S ℓ Pt MP w hw0 (.ret finExpr) = .ret finExpr := lfERet _ _ _ _ finExpr hqfFin
  have hArmL : lowKOpC S ℓ Pt MP w hw0 kArms =
      (lowKOpC S ℓ Pt MP w hw0 kArms0).renameM (armCtxRen S ℓ Pt Γ') := by
    rw [hkArms, lowKOpC_renameM]
  have hSup0 : ∀ {α : Type} (S0 : Set α) (f : α → ℕ), (∀ x, f x = 0) → sSup (f '' S0) = 0 :=
    fun S0 f hf => Nat.eq_zero_of_le_zero (csSup_le' (by rintro _ ⟨x, _, rfl⟩; exact le_of_eq (hf x)))
  have hBindL : ∀ {Δ a b} (c : Comp (KO ℓ MP) (KiIf S ℓ Pt) Δ a)
      (k : Comp (KO ℓ MP) (KiIf S ℓ Pt) (a :: Δ) b),
      lowKOpC S ℓ Pt MP w hw0 (.bind c k) = .bind (lowKOpC S ℓ Pt MP w hw0 c) (lowKOpC S ℓ Pt MP w hw0 k) :=
    fun _ _ => rfl
  have hBody : ∀ sh : (sessHTy ℓ Pt).denote,
      dynX AK WK (lowKOpC S ℓ Pt MP w hw0 (.bind kArms (.ret finExpr))) (.cons sh ρR₁) =
      dynX AK WK (lowKOpC S ℓ Pt MP w hw0 (.bind kArms (.ret finExpr))) (.cons sh ρR₂) := fun sh => by
    rw [hBindL, dXBind, dXBind]
    have hEnv1 : ∀ ⦃u⦄ (v : Var [sessHTy ℓ Pt, activeT S ℓ Pt] u),
        (Env.cons sh ρR₁).get (armCtxRen S ℓ Pt Γ' v) =
          (Env.cons sh (.cons act .nil)).get v := fun _ v => by
      cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => exact nomatch v
    have hEnv2 : ∀ ⦃u⦄ (v : Var [sessHTy ℓ Pt, activeT S ℓ Pt] u),
        (Env.cons sh ρR₂).get (armCtxRen S ℓ Pt Γ' v) =
          (Env.cons sh (.cons act .nil)).get v := fun _ v => by
      cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => exact nomatch v
    have hFin0 : ∀ (ρF : Env (stepOutT ℓ Pt :: armCtx S ℓ Pt Γ')),
        dynX AK WK (lowKOpC S ℓ Pt MP w hw0 (.ret finExpr)) ρF = 0 := fun ρF => by
      rw [hRetFin, dXRet]; exact eWZero WK.f _ ρF hnoFin
    rw [hArmL,
      (dynX_renameM AK WK _ _ (.cons sh (.cons act .nil)) (.cons sh ρR₁) hEnv1).trans
        (dynX_renameM AK WK _ _ (.cons sh (.cons act .nil)) (.cons sh ρR₂) hEnv2).symm,
      hSup0 _ _ (fun _ => hFin0 _), hSup0 _ _ (fun _ => hFin0 _)]
  dsimp only [body]; rw [hBindL, dXBind, dXBind]
  exact congrArg₂ (· + ·) hTrkEq.2
    (congrArg sSup (congrArg₂ Set.image (funext hBody) (congrArg (gsupp _ AK) hTrkEq.1)))

private theorem dynX_stepLocalSm_scrub_core {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ w : ℕ) (MP : MPA ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w)
    (nInst u : ℕ) {Γ' : List (Ty (atomicSig ℓ Pt))} (ρ' : Env Γ')
    (s : (PfxSigT S ℓ Pt).denote) (hsLen : s.1.2.2.2.1.length ≤ u)
    (ix : ℕ) (sq : (atomicSmQT ℓ Pt).denote)
    (prepExpr : Expr (KO ℓ MP) (topT S ℓ Pt :: stCtx S ℓ Pt Γ') (prepOutAT S ℓ Pt))
    (kArms0 : Comp (KO ℓ MP) (KiIf S ℓ Pt) [sessHTy ℓ Pt, activeT S ℓ Pt] (stepOutT ℓ Pt))
    (kArms : Comp (KO ℓ MP) (KiIf S ℓ Pt) (armCtx S ℓ Pt Γ') (stepOutT ℓ Pt))
    (finExpr : Expr (KO ℓ MP) (stepOutT ℓ Pt :: armCtx S ℓ Pt Γ') (outT S ℓ Pt))
    (hqfPrep : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) prepExpr = true)
    (hqfFin : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) finExpr = true)
    (hnoFin : exprNoOps finExpr = true)
    (hkArms : kArms = kArms0.renameM (armCtxRen S ℓ Pt Γ'))
    (hOob : ∀ ix0, s.1.2.2.2.1.length < ix0 →
      ∃ a, prepExpr.eval (.cons (s, (ix0, sq)) (.cons (ix0, sq) (.cons s ρ'))) = .inl a ∧
        exprWork (kLSite0 S ℓ Pt MP w hw0 hw4).f prepExpr
          (.cons (s, (ix0, sq)) (.cons (ix0, sq) (.cons s ρ'))) = 0)
    (hScrub : ∀ ix0,
      let s' := scrubDrv S ℓ Pt s
      let ρ₁ : Env (topT S ℓ Pt :: stCtx S ℓ Pt Γ') := .cons (s, (ix0, sq)) (.cons (ix0, sq) (.cons s ρ'))
      let ρ₂ : Env (topT S ℓ Pt :: stCtx S ℓ Pt Γ') := .cons (s', (ix0, sq)) (.cons (ix0, sq) (.cons s' ρ'))
      exprWork (kLSite0 S ℓ Pt MP w hw0 hw4).f prepExpr ρ₁ =
        exprWork (kLSite0 S ℓ Pt MP w hw0 hw4).f prepExpr ρ₂ ∧
        ScrubPost (prepExpr.eval ρ₁) (prepExpr.eval ρ₂)) :
    let AK := AnsPred.inl (kAnsP S ℓ Pt MP w hw0 (2 ^ 17))
    let WK := kLSite0 S ℓ Pt MP w hw0 hw4
    let stepC : Comp (KO ℓ MP) (KiIf S ℓ Pt) (stCtx S ℓ Pt Γ') (outT S ℓ Pt) :=
      .bind (.ret (.pair .v1 (.pair (.fst .v0) (.snd .v0))))
        (.bind (.ret prepExpr) (.caseSum .v0
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd (.fst .v2)))))
          (.bind (.ret (.caseOpt ((stOps ℓ MP).listGetOptE nInst (.snd (.fst .v2)) (.fst (.snd .v2)))
              (stOps ℓ MP).initTrackZeroE .v0)) (.bind kArms (.ret finExpr)))))
    dynX AK WK (lowKOpC S ℓ Pt MP w hw0 stepC) (.cons (ix, sq) (.cons s ρ')) ≤
      dynX AK WK (lowKOpC S ℓ Pt MP w hw0 stepC)
        (.cons (min ix (u + 1), sq) (.cons (scrubDrv S ℓ Pt s) ρ')) := by
  intro AK WK stepC
  have hBind : ∀ {Δ a b} (c : Comp (KO ℓ MP) (KiIf S ℓ Pt) Δ a)
      (k : Comp (KO ℓ MP) (KiIf S ℓ Pt) (a :: Δ) b),
      lowKOpC S ℓ Pt MP w hw0 (.bind c k) = .bind (lowKOpC S ℓ Pt MP w hw0 c) (lowKOpC S ℓ Pt MP w hw0 k) :=
    fun _ _ => rfl
  have hRetQ : ∀ {Δ t} (e : Expr (KO ℓ MP) Δ t), qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) e = true →
      lowKOpC S ℓ Pt MP w hw0 (.ret e) = .ret e := fun e hq => lfERet _ _ _ _ e hq
  have hCsQ : ∀ {Δ a b t} (e : Expr (KO ℓ MP) Δ (.sum a b)) (l : Comp (KO ℓ MP) (KiIf S ℓ Pt) (a :: Δ) t)
      (r : Comp (KO ℓ MP) (KiIf S ℓ Pt) (b :: Δ) t),
      qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) e = true →
      lowKOpC S ℓ Pt MP w hw0 (.caseSum e l r) =
        .caseSum e (lowKOpC S ℓ Pt MP w hw0 l) (lowKOpC S ℓ Pt MP w hw0 r) := fun e l r hq => by
    simp only [lowKOpC, reSampC, liftC, hq, ↓reduceIte]
  have hEvPair1 : (Expr.v1.pair (Expr.v0.fst.pair Expr.v0.snd) :
      Expr (KO ℓ MP) (stCtx S ℓ Pt Γ') (topT S ℓ Pt)).eval (.cons (ix, sq) (.cons s ρ')) = (s, (ix, sq)) := rfl
  have hEvPair2 : (Expr.v1.pair (Expr.v0.fst.pair Expr.v0.snd) :
      Expr (KO ℓ MP) (stCtx S ℓ Pt Γ') (topT S ℓ Pt)).eval (.cons (ix, sq) (.cons (scrubDrv S ℓ Pt s) ρ')) =
        (scrubDrv S ℓ Pt s, (ix, sq)) := rfl
  have hWPair : ∀ ρP, exprWork WK.f (Expr.v1.pair (Expr.v0.fst.pair Expr.v0.snd) :
      Expr (KO ℓ MP) (stCtx S ℓ Pt Γ') (topT S ℓ Pt)) ρP = 0 := fun ρP => eWZero WK.f _ ρP rfl
  by_cases hIx : u + 1 ≤ ix
  · suffices hZero : dynX AK WK (lowKOpC S ℓ Pt MP w hw0 stepC) (.cons (ix, sq) (.cons s ρ')) = 0 by
      rw [hZero]; exact Nat.zero_le _
    obtain ⟨aInl, hEvInl, hWkInl⟩ := hOob ix (by bound_solve)
    dsimp only [stepC]; rw [hBind, hBind, hRetQ _ rfl, hRetQ _ hqfPrep, hCsQ _ _ _ rfl, dXBindR,
      hWPair, Nat.zero_add, hEvPair1, dXBindR, hWkInl, Nat.zero_add,
      dXCaseSum0, Nat.zero_add, hEvInl, Sum.elim_inl, hRetQ _ rfl, dXRet]
    exact eWZero WK.f _ _ rfl
  · rw [Nat.min_eq_left (by bound_solve : ix ≤ u + 1)]; apply le_of_eq
    obtain ⟨hWkEq, hSum⟩ := hScrub ix
    dsimp only [stepC]
    rw [hBind, hBind, hRetQ _ rfl, hRetQ _ hqfPrep, hCsQ _ _ _ rfl, dXBindR, dXBindR, dXBindR, dXBindR,
      hWPair, hWPair, Nat.zero_add, Nat.zero_add,
      hEvPair1, hEvPair2, hWkEq, dXCaseSum0, dXCaseSum0, Nat.zero_add, Nat.zero_add]
    rcases hSum with ⟨a₁, a₂, h₁, h₂⟩ | ⟨act, h₁, h₂⟩
    · rw [h₁, h₂, Sum.elim_inl, Sum.elim_inl, hRetQ _ rfl, dXRet, dXRet,
        eWZero WK.f (Expr.v0.fst.pair _) _ rfl, eWZero WK.f (Expr.v0.fst.pair _) _ rfl]
    · rw [h₁, h₂, Sum.elim_inr, Sum.elim_inr]
      refine congrArg (exprWork WK.f prepExpr _ + ·) ?_
      exact dynX_stepLocalSm_scrub_inr S ℓ w MP hw0 hw4 nInst ρ' s ix sq act kArms0 kArms finExpr
        hqfFin hnoFin hkArms

end

section RenameArms
variable {ℓ : ℕ} {Pt : Type} {MP : MPA ℓ Pt} {ι : Type} {T : OracleSpec ι}
  (I : Iface (atomicSig ℓ Pt) T) (hsmp : I.smp = aBaseS ℓ Pt)
  {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)

omit ι T I hsmp in
private theorem appLiftE_renameM_loc {a b : Ty (e2eSig ℓ)} (f : Expr (EOps ℓ MP) [a] b)
    (argE : Expr (KO ℓ MP) Γ (liftTy (Pt := Pt) a)) :
    ((stOps ℓ MP).appLiftE f argE).renameM ξ = (stOps ℓ MP).appLiftE f (argE.renameM ξ) := by
  change Expr.letE (argE.renameM ξ) ((renExpr wk1Ren (liftE2EExpr (Pt := Pt) f)).renameM (liftRen ξ)) =
    Expr.letE (argE.renameM ξ) (renExpr wk1Ren (liftE2EExpr (Pt := Pt) f))
  rw [renExpr_eq_renameM, renExpr_eq_renameM, expr_renameM_comp]
  exact congrArg (Expr.letE _) (congrArg (Expr.renameM · _)
    (funext fun _ => funext fun | .zero => rfl | .succ w => nomatch w))

private theorem appLiftC_renameM_loc {a b : Ty (e2eSig ℓ)}
    (c : Comp (EOps ℓ MP)
      (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ
        (Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.emptyTargetE2EIface ℓ)) [a] b)
    (argE : Expr (KO ℓ MP) Γ (liftTy (Pt := Pt) a)) :
    (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux.appLiftC I hsmp c argE).renameM ξ =
      Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux.appLiftC I hsmp c (argE.renameM ξ) := by
  change Comp.bind (.ret (argE.renameM ξ)) ((renComp wk1Ren (lfCoinC (Pt := Pt) I hsmp c)).renameM (liftRen ξ)) =
    Comp.bind (.ret (argE.renameM ξ)) (renComp wk1Ren (lfCoinC (Pt := Pt) I hsmp c))
  rw [renComp_eq_renameM, renComp_eq_renameM, renameM_comp]
  exact congrArg (Comp.bind _) (congrArg (Comp.renameM · _)
    (funext fun _ => funext fun | .zero => rfl | .succ w => nomatch w))

private theorem trArmC_renameM_loc (q qep : ℕ) (gsE : Expr (KO ℓ MP) Γ (E2E.Dsl.HaltedDrSessionSimAux.gsAtomicTy ℓ Pt))
    (shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt)) (argE : Expr (KO ℓ MP) Γ _) :
    ((stOps ℓ MP).trArmC I hsmp q qep gsE shE argE).renameM ξ =
      (stOps ℓ MP).trArmC I hsmp q qep (gsE.renameM ξ) (shE.renameM ξ) (argE.renameM ξ) := by
  dsimp only [stOps, drStOps, mkDrOps,
    Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps.haltedDrTrStepC, haltedDrTrArmC, Comp.renameM, Expr.renameM]
  rw [appLiftC_renameM_loc]; rfl

private theorem chArmC_renameM_loc (q qep : ℕ) (gsE : Expr (KO ℓ MP) Γ (E2E.Dsl.HaltedDrSessionSimAux.gsAtomicTy ℓ Pt))
    (shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt)) (argE : Expr (KO ℓ MP) Γ _) :
    ((stOps ℓ MP).chArmC I hsmp q qep gsE shE argE).renameM ξ =
      (stOps ℓ MP).chArmC I hsmp q qep (gsE.renameM ξ) (shE.renameM ξ) (argE.renameM ξ) := by
  dsimp only [stOps, drStOps, mkDrOps,
    Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps.haltedDrChStepC, haltedDrChArmC, Comp.renameM, Expr.renameM]
  rw [appLiftC_renameM_loc]; rfl

private theorem recvTailC_renameM_loc (q qep : ℕ) (gsE : Expr (KO ℓ MP) Γ (E2E.Dsl.HaltedDrSessionSimAux.gsAtomicTy ℓ Pt))
    (shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt)) (tailE : Expr (KO ℓ MP) Γ (smRecvTailTy ℓ Pt)) :
    ((stOps ℓ MP).recvTailC I hsmp q qep gsE shE tailE).renameM ξ =
      (stOps ℓ MP).recvTailC I hsmp q qep (gsE.renameM ξ) (shE.renameM ξ) (tailE.renameM ξ) := by
  have h5 : ∀ {Δ₁ Δ₂ a b c d e t} (ξ' : ∀ ⦃u⦄, Var Δ₁ u → Var Δ₂ u) (k : Comp (KO ℓ MP) I [a, b, c, d, e] t),
      (renComp (wk5Ren (Γ := Δ₁)) k).renameM (liftRen (liftRen (liftRen (liftRen (liftRen ξ'))))) =
      renComp (wk5Ren (Γ := Δ₂)) k := fun ξ' k => by
    rw [renComp_eq_renameM, renComp_eq_renameM, renameM_comp]
    exact congrArg (Comp.renameM · k) (funext fun _ => funext fun v => by
      rcases v with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | v⟩⟩⟩⟩ <;> first | rfl | exact nomatch v)
  have h6 : ∀ {Δ₁ Δ₂ a b c d e f t} (ξ' : ∀ ⦃u⦄, Var Δ₁ u → Var Δ₂ u) (k : Comp (KO ℓ MP) I [a, b, c, d, e, f] t),
      (renComp (wk6Ren (Γ := Δ₁)) k).renameM (liftRen (liftRen (liftRen (liftRen (liftRen (liftRen ξ')))))) =
      renComp (wk6Ren (Γ := Δ₂)) k := fun ξ' k => by
    rw [renComp_eq_renameM, renComp_eq_renameM, renameM_comp]
    exact congrArg (Comp.renameM · k) (funext fun _ => funext fun v => by
      rcases v with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | v⟩⟩⟩⟩⟩ <;> first | rfl | exact nomatch v)
  dsimp only [stOps, drStOps, mkDrOps, haltedDrRecvTailC, haltedDrDlArmC,
    haltedDrIjArmC, haltedDrCrArmC, runLiftedDlCore, runLiftedIjCore,
    Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.runLiftedCrCore, Comp.renameM, Expr.renameM]
  rw [h5, h6, h6]; rfl

end RenameArms

private theorem qFree_finRetE_loc {Pt : Type} (S : Setup) (ℓ : ℕ) (MP : MPA ℓ Pt)
    (b_on : QueryBudget) (qStart : ℕ) (Γ' : List (Ty (atomicSig ℓ Pt))) :
    qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (finRetE (S := S) (MP := MP) Γ' b_on qStart) = true := rfl

private theorem exprNoOps_finRetE_loc {Pt : Type} (S : Setup) (ℓ : ℕ) (MP : MPA ℓ Pt)
    (b_on : QueryBudget) (qStart : ℕ) (Γ' : List (Ty (atomicSig ℓ Pt))) :
    exprNoOps (finRetE (S := S) (MP := MP) Γ' b_on qStart) = true := rfl

private theorem dynX_stepLocalSm_scrub_le {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ w : ℕ) (MP : MPA ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w)
    (b_on : QueryBudget) (qStart qInst qep u : ℕ) {Γ' : List (Ty (atomicSig ℓ Pt))} (ρ' : Env Γ')
    (s : (PfxSigT S ℓ Pt).denote) (hsLen : s.1.2.2.2.1.length ≤ u)
    (ix : ℕ) (sq : (atomicSmQT ℓ Pt).denote) :
    let A := kAnsP S ℓ Pt MP w hw0 (2 ^ 17)
    let W := rkSiteD S ℓ Pt MP w hw0 (qc17 S ℓ Pt MP w hw0 hw4)
    let c := lowerKindC S ℓ MP w hw0 (stepSmC (stOps ℓ MP) (KiIf S ℓ Pt)
      rfl b_on qStart qInst qep (Γ := stCtx S ℓ Pt Γ') .v1 (.fst .v0) (.snd .v0))
    dynX A W c (.cons (ix, sq) (.cons s ρ')) ≤
      dynX A W c (.cons (min ix (u + 1), sq) (.cons (scrubDrv S ℓ Pt s) ρ')) := by
  intro A W c; dsimp only [c]; rw [← dXLowEq, ← dXLowEq]
  let nInst := nInstOf S b_on qStart
  have hqfPrep : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP)
      ((stOps ℓ MP).appLiftE (pSmE2E (S := S) nInst b_on.q_total b_on.q_total)
        (.pair (.fst (.fst .v0)) (.snd .v0)) : Expr (KO ℓ MP) (topT S ℓ Pt :: stCtx S ℓ Pt Γ') _) = true := by
    dsimp only [stOps, drStOps, mkDrOps,
      Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux.appLiftE,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.wk1Expr, qFree]
    rw [renExpr_eq_renameM, qFree_renameM_loc]
    exact qFree_prepLocalSm (keyIndSpec S) MP nInst b_on.q_total b_on.q_total
  let kArms0 : Comp (KO ℓ MP) (KiIf S ℓ Pt) [sessHTy ℓ Pt, activeT S ℓ Pt] (stepOutT ℓ Pt) :=
    .caseSum (.fst (.snd .v1))
      ((stOps ℓ MP).trArmC (KiIf S ℓ Pt) rfl qInst (min qep (qInst + 4)) (.fst .v2) .v1 .v0)
      (.caseSum .v0
        ((stOps ℓ MP).chArmC (KiIf S ℓ Pt) rfl qInst (min qep (qInst + 4)) (.fst .v3) .v2 .v0)
        ((stOps ℓ MP).recvTailC (KiIf S ℓ Pt) rfl qInst (min qep (qInst + 4)) (.fst .v3) .v2 .v0))
  have hkArmsRen :
      (.caseSum (.fst (.snd .v1))
        ((stOps ℓ MP).trArmC (KiIf S ℓ Pt) rfl qInst (min qep (qInst + 4)) (.fst .v2) .v1 .v0)
        (.caseSum .v0
          ((stOps ℓ MP).chArmC (KiIf S ℓ Pt) rfl qInst (min qep (qInst + 4)) (.fst .v3) .v2 .v0)
          ((stOps ℓ MP).recvTailC (KiIf S ℓ Pt) rfl qInst (min qep (qInst + 4)) (.fst .v3) .v2 .v0)) :
        Comp (KO ℓ MP) (KiIf S ℓ Pt) (armCtx S ℓ Pt Γ') (stepOutT ℓ Pt)) =
      kArms0.renameM (armCtxRen S ℓ Pt Γ') := by
    dsimp only [kArms0, armCtxRen]
    simp only [Comp.renameM, Expr.renameM, trArmC_renameM_loc, chArmC_renameM_loc, recvTailC_renameM_loc]; rfl
  exact dynX_stepLocalSm_scrub_core S ℓ w MP hw0 hw4 nInst u ρ' s hsLen ix sq
    ((stOps ℓ MP).appLiftE (pSmE2E (S := S) nInst b_on.q_total b_on.q_total)
      (.pair (.fst (.fst .v0)) (.snd .v0))) kArms0 _ (finRetE (S := S) (MP := MP) Γ' b_on qStart)
    hqfPrep (qFree_finRetE_loc S ℓ MP b_on qStart Γ') (exprNoOps_finRetE_loc S ℓ MP b_on qStart Γ') hkArmsRen
    (fun ix0 hO => let ⟨a, he, hw⟩ := prepLocalSm_lift_oob MP nInst b_on.q_total b_on.q_total _ s.1 ix0 sq hO
      let ⟨he', hw'⟩ := appLiftPrep_eval_work MP nInst b_on.q_total b_on.q_total _ ρ' s ix0 sq
      ⟨a, he'.trans he, hw'.trans hw⟩)
    (fun ix0 => by
      obtain ⟨hw, hs⟩ := prepLocalSm_lift_scrub MP nInst b_on.q_total b_on.q_total _ s ix0 sq
      obtain ⟨he1, hw1⟩ := appLiftPrep_eval_work MP nInst b_on.q_total b_on.q_total _ ρ' s ix0 sq
      obtain ⟨he2, hw2⟩ := appLiftPrep_eval_work MP nInst b_on.q_total b_on.q_total _ ρ' (scrubDrv S ℓ Pt s) ix0 sq
      refine ⟨hw1.trans (hw.trans hw2.symm), ?_⟩
      rcases hs with ⟨a₁, a₂, h₁, h₂⟩ | ⟨act, h₁, h₂⟩
      · exact Or.inl ⟨a₁, a₂, he1.trans h₁, he2.trans h₂⟩
      · exact Or.inr ⟨act, he1.trans h₁, he2.trans h₂⟩)

private def stepBodyKLoc (S : Setup) (ℓ : ℕ) (Pt : Type) (MP : MPA ℓ Pt)
    (b_on : QueryBudget) (qStart qInst qep : ℕ) (Δ : List (Ty (atomicSig ℓ Pt))) :
    Comp (KO ℓ MP) (KiIf S ℓ Pt) (topT S ℓ Pt :: Δ) (outT S ℓ Pt) :=
  let nInst := nInstOf S b_on qStart
  let qepC := min qep (qInst + 4)
  .bind (.ret ((stOps ℓ MP).appLiftE (pSmE2E (S := S) nInst b_on.q_total b_on.q_total)
      (.pair (.fst (.fst .v0)) (.snd .v0))))
    (.caseSum .v0 (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd (.fst .v2)))))
      (.bind (.ret (.caseOpt ((stOps ℓ MP).listGetOptE nInst (.snd (.fst .v2)) (.fst (.snd .v2)))
          (stOps ℓ MP).initTrackZeroE .v0))
        (.bind (.caseSum (.fst (.snd .v1))
            ((stOps ℓ MP).trArmC (KiIf S ℓ Pt) rfl qInst qepC (.fst .v2) .v1 .v0)
            (.caseSum .v0
              ((stOps ℓ MP).chArmC (KiIf S ℓ Pt) rfl qInst qepC (.fst .v3) .v2 .v0)
              ((stOps ℓ MP).recvTailC (KiIf S ℓ Pt) rfl qInst qepC (.fst .v3) .v2 .v0)))
          (.ret (.pair (.fst .v0) (.pair ((stOps ℓ MP).appLiftE (finishLocalSmE2EE (S := S) nInst)
              (.pair (.fst (.fst .v4)) (.pair (.fst (.snd .v4)) (.pair (.snd (.snd .v2))
                (.pair (.fst (.snd .v2)) (.pair (.fst .v0) (.fst (.snd .v0))))))))
            ((stOps ℓ MP).listSetE nInst (.snd (.fst .v4)) (.fst (.snd .v4)) (.snd (.snd .v0)))))))))

private theorem stepBodyKLoc_renameM {Pt : Type} (S : Setup) (ℓ : ℕ) (MP : MPA ℓ Pt)
    (b_on : QueryBudget) (qStart qInst qep : ℕ) {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (stepBodyKLoc S ℓ Pt MP b_on qStart qInst qep Γ).renameM (liftRen ξ) =
      stepBodyKLoc S ℓ Pt MP b_on qStart qInst qep Δ := by
  dsimp only [stepBodyKLoc]
  simp only [Comp.renameM, Expr.renameM, appLiftE_renameM_loc, trArmC_renameM_loc,
    chArmC_renameM_loc, recvTailC_renameM_loc]; rfl

private theorem sameKeySessNoQ_bind_inv {S : Setup} {ℓ : ℕ} {Pt : Type} {MP : MPA ℓ Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {cK : Comp (KO ℓ MP) (KiIf S ℓ Pt) Γ a}
    {cP : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ a}
    {kK : Comp (KO ℓ MP) (KiIf S ℓ Pt) (a :: Γ) b}
    {kP : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) (a :: Γ) b}
    (h : SameKeySessNoQ (.bind cK kK) (.bind cP kP)) : SameKeySessNoQ kK kP := by
  cases h with | bind _ hk => exact hk

private theorem stepSmC_ki_eq {Pt : Type} (S : Setup) (ℓ : ℕ) (MP : MPA ℓ Pt)
    (b_on : QueryBudget) (qStart qInst qep : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (KO ℓ MP) Γ (PfxSigT S ℓ Pt)) (iE : Expr (KO ℓ MP) Γ .nat)
    (sqE : Expr (KO ℓ MP) Γ (smQT (ℓ := ℓ) (Pt := Pt))) :
    stepSmC (stOps ℓ MP) (KiIf S ℓ Pt) rfl b_on qStart qInst qep σHE iE sqE =
      .bind (.ret (.pair σHE (.pair iE sqE))) (stepBodyKLoc S ℓ Pt MP b_on qStart qInst qep Γ) := rfl

private theorem cspec_haltedStepLocalSmGenC_of_kind_dynX {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [Inhabited Pt] (S : Setup) (ℓ qep w n : ℕ) (MP : MPA ℓ Pt)
    (hWin : RWW w) (hLaw : LawfulBitCodec Pt)
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b_on : QueryBudget) (qStart qInst u B : ℕ)
    (s : (PfxSigT S ℓ Pt).denote) (hsLen : s.1.2.2.2.1.length ≤ u) (sq : (SessG ℓ).Domain)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (KO ℓ MP) Γ (PfxSigT S ℓ Pt)) (iE : Expr (KO ℓ MP) Γ .nat)
    (sqE : Expr (KO ℓ MP) Γ (smQT (ℓ := ℓ) (Pt := Pt))) (ρ : Env Γ)
    (hqfS : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σHE = true)
    (hqfI : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) iE = true)
    (hqfQ : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) sqE = true)
    (hwkS : exprWork (tLSite0 ℓ w MP (hwPos hWin)
      (qcsInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)).f σHE ρ = 0)
    (hwkI : exprWork (tLSite0 ℓ w MP (hwPos hWin)
      (qcsInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)).f iE ρ = 0)
    (hwkQ : exprWork (tLSite0 ℓ w MP (hwPos hWin)
      (qcsInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)).f sqE ρ = 0)
    (hσ : σHE.eval ρ = s) (hsq : sqE.eval ρ = smQenc sq)
    (hKind : dynX (kAnsP S ℓ Pt MP w (hwPos hWin) (2 ^ 17))
        (rkSiteD S ℓ Pt MP w (hwPos hWin) (qc17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)))
        (lowerKindC S ℓ MP w (hwPos hWin) (stepSmC (stOps ℓ MP)
          (KiIf S ℓ Pt) rfl b_on qStart qInst qep (Γ := stCtx S ℓ Pt [])
          .v1 (.fst .v0) (.snd .v0)))
        (.cons (min (iE.eval ρ) (u + 1), smQenc sq) (.cons (scrubDrv S ℓ Pt s) .nil)) ≤ B) :
    let qcs := qcsInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    CSpec (sIfR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tLSite0 ℓ w MP (hwPos hWin) qcs)
      (reSampC (sReSmp ℓ Pt w (hwPos hWin))
        (stepSmC (drStOps (Pt := Pt) ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (e2eSessionTargetIface ℓ Pt) rfl b_on qStart qInst qep σHE iE sqE)) ρ (fun _ => True) B := by
  intro qcs; refine ⟨fun _ _ => trivial, ?_⟩
  have hqfPair : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (.pair σHE (.pair iE sqE)) = true := by
    simp only [qFree, hqfS, hqfI, hqfQ, Bool.and_self]
  have hWkPair : exprWork (tLSite0 ℓ w MP (hwPos hWin) qcs).f (.pair σHE (.pair iE sqE)) ρ = 0 := by
    dsimp only [exprWork]; rw [hwkS, hwkI, hwkQ]
  have hEvPair : (Expr.pair σHE (.pair iE sqE)).eval ρ = (s, (iE.eval ρ, smQenc sq)) := by
    dsimp only [Expr.eval]; rw [hσ, hsq]
  have hPeel : ∀ (k0 : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) (topT S ℓ Pt :: Γ) (outT S ℓ Pt)),
      dynX (fun g x y => qcs.A (.inl g) x y) (tLSite0 ℓ w MP (hwPos hWin) qcs)
        (liftC (sIfR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
          (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
          (reSampC (sReSmp ℓ Pt w (hwPos hWin)) (.bind (.ret (.pair σHE (.pair iE sqE))) k0))) ρ =
      dynX (AnsPred.inl qcs.A) (tLSite0 ℓ w MP (hwPos hWin) qcs)
        (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) k0) (.cons (t := topT S ℓ Pt) (s, (iE.eval ρ, smQenc sq)) ρ) := by
    intro k0
    let A0 : AnsPred _ := fun g x y => qcs.A (.inl g) x y
    let W0 := tLSite0 ℓ w MP (hwPos hWin) qcs
    let k0L := lowerPrefixOpC ℓ Pt MP w (hwPos hWin) k0
    have h1 : dynX A0 W0 (.bind (liftE _ _ _ (noStbl _) (.pair σHE (.pair iE sqE))) k0L) ρ =
        dynX A0 W0 (.bind (.ret (.pair σHE (.pair iE sqE))) k0L) ρ :=
      congrArg (fun c0 => dynX A0 W0 (.bind c0 k0L) ρ) (lfERet _ _ _ _ _ hqfPair)
    exact h1.trans ((dXBindR A0 W0 _ k0L ρ).trans
      ((congrArg₂ Nat.add hWkPair (congrArg (fun v0 => dynX A0 W0 k0L (.cons (t := topT S ℓ Pt) v0 ρ)) hEvPair)).trans
        (Nat.zero_add _)))
  have hSK := sameKeySessNoQ_haltedStepLocalSmGenC (S := S) (MP := MP) b_on qStart qInst qep σHE iE sqE
  rw [stepSmC_ki_eq S ℓ MP b_on qStart qInst qep σHE iE sqE] at hSK
  unfold stepSmC at hSK ⊢
  have hBody := sameKeySessNoQ_bind_inv hSK
  refine le_of_eq_of_le (hPeel _) ((dynX_sameOpComp_le S ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    (sameOpComp_lower_of_sameKeySessNoQ hBody) (.cons (t := topT S ℓ Pt) (s, (iE.eval ρ, smQenc sq)) ρ)).trans ?_)
  rw [dXLowEq]
  let AK := kAnsP S ℓ Pt MP w (hwPos hWin) (2 ^ 17)
  let WK := rkSiteD S ℓ Pt MP w (hwPos hWin) (qc17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin))
  let v0 : (topT S ℓ Pt).denote := (s, (iE.eval ρ, smQenc sq))
  have hRen : ∀ {Δ : List (Ty (atomicSig ℓ Pt))} (ρΔ : Env Δ),
      dynX AK WK (lowerKindC S ℓ MP w (hwPos hWin) (stepBodyKLoc S ℓ Pt MP b_on qStart qInst qep Δ))
        (.cons (t := topT S ℓ Pt) v0 ρΔ) =
      dynX AK WK (lowerKindC S ℓ MP w (hwPos hWin) (stepBodyKLoc S ℓ Pt MP b_on qStart qInst qep []))
        (.cons (t := topT S ℓ Pt) v0 .nil) := by
    intro Δ ρΔ
    let ξ : ∀ ⦃u⦄, Var ([] : List (Ty (atomicSig ℓ Pt))) u → Var Δ u := fun _ v => nomatch v
    rw [← stepBodyKLoc_renameM S ℓ MP b_on qStart qInst qep ξ, lowerKindC_renameM]
    exact dynX_renameM _ _ _ (liftRen ξ) (.cons v0 .nil) (.cons v0 ρΔ)
      (fun _ v => by cases v with | zero => rfl | succ w => exact nomatch w)
  rw [hRen ρ, ← hRen (Δ := stCtx S ℓ Pt []) (.cons (iE.eval ρ, smQenc sq) (.cons s .nil))]
  have hUnpack : dynX AK WK (lowerKindC S ℓ MP w (hwPos hWin)
      (stepSmC (stOps ℓ MP) (KiIf S ℓ Pt) rfl b_on qStart qInst qep
        (Γ := stCtx S ℓ Pt []) .v1 (.fst .v0) (.snd .v0)))
      (.cons (iE.eval ρ, smQenc sq) (.cons s .nil)) =
    dynX AK WK (lowerKindC S ℓ MP w (hwPos hWin)
      (stepBodyKLoc S ℓ Pt MP b_on qStart qInst qep (stCtx S ℓ Pt [])))
      (.cons (t := topT S ℓ Pt) v0 (.cons (iE.eval ρ, smQenc sq) (.cons s .nil))) := by
    rw [stepSmC_ki_eq S ℓ MP b_on qStart qInst qep, ← dXLowEq, ← dXLowEq]
    dsimp only [lowKOpC, reSampC, liftC]
    rw [lfERet _ _ _ _ _ rfl,
      dXBindR, eWZero _ _ _ rfl, Nat.zero_add]; rfl
  rw [← hUnpack]
  exact (dynX_stepLocalSm_scrub_le S ℓ w MP (hwPos hWin) (hwFour hWin) b_on qStart qInst qep u
    .nil s hsLen (iE.eval ρ) (smQenc sq)).trans hKind

end ScrubInvariance

/-! ## §4. Shape Bridge, Query Witness, & Tight `22000 * M_min + 485 * (nIO + 1)` Budget Arithmetic -/

section ShapeAndBudget

private theorem satKUpU {S₀ : Sig}
    (enc : (b : S₀.Base) → S₀.den b → List Bool) {w₁ w₂ b₁ b₂ l₁ l₂ n₁ n₂ : ℕ}
    (hw : w₁ ≤ w₂) (hb : b₁ ≤ b₂) (hl : l₁ ≤ l₂) (hn : n₁ ≤ n₂) :
    ∀ (t : Ty S₀) (x : t.denote),
      Sat enc t (prefixUniformShp w₁ b₁ l₁ n₁ t) x → Sat enc t (kindUniformShp w₂ b₂ l₂ n₂ t) x
  | .base _, _, hx => ⟨hx.1.trans hw, hx.2.trans hb⟩
  | .unit, _, _ | .bool, _, _ => trivial
  | .nat, _, hx => hx.trans hn
  | .opt _, none, _ => trivial
  | .opt t, some v, hx => satKUpU enc hw hb hl hn t v hx
  | .prod t u, (x, y), hx =>
      ⟨satKUpU enc hw hb hl hn t x hx.1,
       satKUpU enc hw hb hl hn u y hx.2⟩
  | .sum t _, .inl x, hx => satKUpU enc hw hb hl hn t x hx
  | .sum _ u, .inr y, hy => satKUpU enc hw hb hl hn u y hy
  | .list t, _, hx => ⟨hx.1.trans hl, fun v hv => satKUpU enc hw hb hl hn t v (hx.2 v hv)⟩
  | .tbl t, m, hx => fun i => satKUpU enc hw hb hl hn t (m i) (hx i)

private theorem satNilKU {S₀ : Sig}
    (enc : (b : S₀.Base) → S₀.den b → List Bool) (t : Ty S₀) :
    Sat enc (.list t) (kindUniformShp 500 (2 ^ 17) 0 0 (.list t)) [] :=
  ⟨le_rfl, fun _ h => nomatch h⟩

private theorem sat_kindReachShp_scrub {S : Setup} {ℓ nIO u : ℕ} {Pt : Type} [BitCodec Pt]
    {s : (PfxSigT S ℓ Pt).denote}
    (hShp : Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO u) s) :
    Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (4 * u + 4)) (scrubDrv S ℓ Pt s) := by
  let K := 4 * u + 4
  have huK : u ≤ K := by bound_solve
  have h2uK : 2 * u ≤ K := by bound_solve
  have h2u32 : 2 * u + 2 ^ 32 ≤ K + 2 ^ 32 := by bound_solve
  have hsm := fun (t : Ty (atomicSig ℓ Pt)) (x : t.denote) hx =>
    satKUpU (aEnc ℓ Pt) (le_refl 500) (le_refl (2 ^ 17)) h2uK (le_refl (2 ^ 32)) t x hx
  have hgs := fun (t : Ty (atomicSig ℓ Pt)) (x : t.denote) hx =>
    satKUpU (aEnc ℓ Pt) (le_refl (2 * ℓ + 2 ^ 21)) (le_refl (18 * ℓ + 2 ^ 25)) h2uK
      (le_refl (K + 2 ^ 32)) t x hx
  have hkt := fun (t : Ty (atomicSig ℓ Pt)) (x : t.denote) hx =>
    satKUpU (aEnc ℓ Pt) (le_refl (2 * ℓ + 130000)) (le_refl (18 * ℓ + 2 ^ 21)) h2uK
      h2u32 t x hx
  obtain ⟨⟨⟨hP, hB, hO, _⟩, hC, hA, hI, hM, _, _⟩, hS⟩ := hShp
  refine ⟨⟨⟨⟨hP.1.trans h2uK, fun x hx => hsm _ x (hP.2 x hx)⟩,
            ⟨hB.1.trans h2uK, fun x hx => hsm _ x (hB.2 x hx)⟩,
            ⟨hO.1.trans h2uK, fun x hx => hsm _ x (hO.2 x hx)⟩,
            ⟨Nat.zero_le K, fun _ h => nomatch h⟩⟩,
          ⟨hC.1.trans h2uK, fun x hx => hsm _ x (hC.2 x hx)⟩,
          ⟨⟨hA.1.1.trans h2uK, fun x hx => hsm _ x (hA.1.2 x hx)⟩,
           ⟨hA.2.1.trans h2uK, fun x hx => hsm _ x (hA.2.2 x hx)⟩⟩,
          ⟨hI.1.trans huK, fun d hd => by
            have hd0 := hI.2 d hd
            exact ⟨hsm _ _ hd0.1, hsm _ _ hd0.2.1, hsm _ _ hd0.2.2.1, hsm _ _ hd0.2.2.2.1,
              hsm _ _ hd0.2.2.2.2.1, hgs _ _ hd0.2.2.2.2.2⟩⟩,
          ⟨hM.1.trans huK, fun x hx => hsm _ x (hM.2 x hx)⟩,
          ⟨trivial, satNilKU _ _, satNilKU _ _,
            satNilKU _ _, satNilKU _ _, satNilKU _ _,
            satNilKU _ _, satNilKU _ _, satNilKU _ _,
            satNilKU _ _, satNilKU _ _⟩,
          ⟨trivial, trivial⟩⟩,
        ⟨hS.1.trans huK, fun sh hsh => by
          have hsh0 := hS.2 sh hsh; exact ⟨hkt _ _ hsh0.1, hsh0.2.1.trans h2uK, hsh0.2.2⟩⟩⟩

private theorem sessArmOK_2u_of_prefix {S : Setup} {ℓ nIO u : ℕ} {b : QueryBudget} {qStart : ℕ}
    {Pt : Type} [BitCodec Pt] {s : (PfxSigT S ℓ Pt).denote}
    (hShp : Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO u) s) (hSem : PrefixStateSem S ℓ b qStart u s) :
    ∀ sh ∈ s.2, SessArmOK ℓ (2 * u) sh := fun sh hsh =>
  let hsh0 := hShp.2.2 sh hsh
  ⟨⟨satKUpU (aEnc ℓ Pt) le_rfl le_rfl le_rfl le_rfl _ _ hsh0.1,
    hsh0.2.1, hsh0.2.2⟩, hSem.2.2.2 sh hsh⟩

private theorem caps_kindReachShp_of_fits (S : Setup) (ℓ nIO w K : ℕ) (hWin : RWW w)
    (hFK : Fits w (K + 2 ^ 34)) (hFw : Fits w (16 * w * (nIO + 4 * ℓ + 2 ^ 23))) {Pt : Type} :
    Caps w (Ty.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))) (kindReachShp S ℓ nIO K) := by
  have hw64 : 64 ≤ w := hWin.1
  have h16w : 1024 ≤ 16 * w := by bound_solve
  have hBound : ∀ x, x ≤ 1024 * (nIO + 4 * ℓ + 8388608) → Fits w x := fun x hx =>
    fits_mono hFw (hx.trans (by
      have := Nat.mul_le_mul_right (nIO + 4 * ℓ + 2 ^ 23) h16w; bound_solve))
  have hfK : Fits w K := fits_mono hFK (by bound_solve)
  have hf32 : Fits w (2 ^ 32) := fits_mono hFK (by bound_solve)
  have hfK32 : Fits w (K + 2 ^ 32) := fits_mono hFK (by bound_solve)
  have hf0 : Fits w 0 := fits_mono hFK (Nat.zero_le _)
  have hf17 : Fits w (2 ^ 17) := hBound _ (by bound_solve)
  have hfn17 : Fits w (nIO + 2 ^ 17) := hBound _ (by bound_solve)
  have hf25 : Fits w (18 * ℓ + 2 ^ 25) := hBound _ (by bound_solve)
  have hf21 : Fits w (18 * ℓ + 2 ^ 21) := hBound _ (by bound_solve)
  have hfhw : Fits w (9 * (2 * ℓ + 130000) + 1) := hBound _ (by bound_solve)
  have hsm := fun (t : Ty (atomicSig ℓ Pt)) => caps_kindUniformShp (szCap := 500) hf17 hfK hf32 t
  refine ⟨⟨⟨⟨hfK, hsm _⟩, ⟨hfK, hsm _⟩, ⟨hfK, hsm _⟩,
            ⟨hfK, hsm _, caps_kindUniformShp (szCap := nIO + 500) hfn17 hfK hf32 _, hsm _⟩⟩,
          ⟨hfK, hsm _⟩, ⟨⟨hfK, hsm _⟩, ⟨hfK, hsm _⟩⟩,
          ⟨hfK, hsm _, hsm _, hsm _, hsm _, hsm _,
            caps_kindUniformShp (szCap := 2 * ℓ + 2 ^ 21) hf25 hfK hfK32 _⟩,
          ⟨hfK, hsm _⟩, caps_kindUniformShp (szCap := 500) hf17 hf0 hf0 _, ⟨trivial, trivial⟩⟩,
        ⟨hfK, caps_kindUniformShp (szCap := 2 * ℓ + 130000) hf21 hfK hfK32 _,
          hfK, hfhw, trivial⟩⟩

private theorem natToBits_length_mono : ∀ {a b : ℕ}, a ≤ b → (natToBits a).length ≤ (natToBits b).length := by
  intro a; induction a using Nat.strongRecOn with
  | ind a ih =>
      intro b hab; cases a with
      | zero => simp [natToBits]
      | succ k =>
          cases b with
          | zero => bound_solve
          | succ m =>
              unfold natToBits; simp only [List.length_cons]
              exact Nat.succ_le_succ (ih ((k + 1) / 2) (Nat.div_lt_self (Nat.succ_pos k) (by decide))
                (Nat.div_le_div_right hab))

private theorem flatMap_pair_length (xs : List Bool) :
    (xs.flatMap fun b => [true, b]).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons _ tl ih =>
      change (true :: _ :: tl.flatMap fun b => [true, b]).length = 2 * (tl.length + 1)
      list_solve

private theorem encode_nat_length_mono {a b : ℕ} (h : a ≤ b) :
    (BitCodec.encode a).length ≤ (BitCodec.encode b).length := by
  change (((natToBits a).flatMap fun x => [true, x]) ++ [false, false]).length ≤
    (((natToBits b).flatMap fun x => [true, x]) ++ [false, false]).length
  have := flatMap_pair_length (natToBits a); have := flatMap_pair_length (natToBits b)
  have := natToBits_length_mono h; list_solve

private theorem sm_query_clamped_witness {S : Setup} {ℓ nIO w i u : ℕ} {Pt : Type}
    [BitCodec Pt] [Zero Pt] (hWin : RWW w) (hFitIO : Fits w nIO) (sq : (SessG ℓ).Domain)
    (ht : (BitCodec.encode (.inr (i, sq) : (BhG S ℓ).Domain)).length ≤ nIO) :
    let i_c := min i (2 ^ (w - 2))
    let ix := min i_c (u + 1)
    (∃ t' : (BhG S ℓ).Domain, (BitCodec.encode t').length ≤ nIO ∧
        (e2eTargetGameCodecSat S ℓ Pt w).qenc t' = .inr (ix, smQenc sq)) ∧
      ValFitsW w (aEnc ℓ Pt) (.prod .nat (smQT (ℓ := ℓ) (Pt := Pt))) (ix, smQenc sq) := by
  intro i_c ix
  have hix_i : ix ≤ i := by bound_solve
  have hix_pow : ix ≤ 2 ^ (w - 2) := by bound_solve
  have henc_in : ∀ j, (BitCodec.encode (.inr (j, sq) : (BhG S ℓ).Domain)).length =
      1 + ((BitCodec.encode j).length + (BitCodec.encode sq).length) := fun j => by
    change (true :: (BitCodec.encode j ++ BitCodec.encode sq)).length = _; list_solve
  have ht0 := ht; rw [henc_in i] at ht0
  have ht' : (BitCodec.encode (.inr (ix, sq) : (BhG S ℓ).Domain)).length ≤ nIO := by
    rw [henc_in ix]; have := encode_nat_length_mono hix_i; bound_solve
  have hqenc : (e2eTargetGameCodecSat S ℓ Pt w).qenc (.inr (ix, sq)) = .inr (ix, smQenc sq) := by
    change Sum.inr (min ix (2 ^ (w - 2)), smQenc sq) = .inr (ix, smQenc sq); rw [Nat.min_eq_left hix_pow]
  have hw64 : 64 ≤ w := hWin.1
  have hFitIx : Fits w ix := lt_of_le_of_lt hix_pow (Nat.pow_lt_pow_right (by decide) (by bound_solve))
  exact ⟨⟨.inr (ix, sq), ht', hqenc⟩, hFitIx, smQenc_valFitsW sq (fits_mono hFitIO (by bound_solve))⟩

private def padQB (b : QueryBudget) (K : ℕ) : QueryBudget :=
  { q_ro := b.q_ro, q_roRoot := b.q_roRoot, q_total := b.q_total + (K + 1), q_on := min b.q_on b.q_total }

private theorem onClmp_padQ (b : QueryBudget) (K : ℕ) :
    (onClmp (padQB b K)).q_total = (onClmp b).q_total := by
  bound_solve [onClmp, padQB]

private theorem min_q_on_q_total_padQueryBudget (b : QueryBudget) (K : ℕ) :
    min (padQB b K).q_on (padQB b K).q_total = min b.q_on b.q_total := by
  bound_solve [padQB]

private theorem kQTot_padQ (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (K : ℕ) :
    kindQTot (padQB b K) qStart qs = kindQTot b qStart qs + (K + 1) := by
  bound_solve [kindQTot, padQB]

private theorem prepB_padQueryBudget_eq (b : QueryBudget) (K nIO : ℕ) :
    prepB (padQB b K) nIO = prepB b nIO := by
  unfold prepB prepOuterB; rw [onClmp_padQ]

private theorem haltedStepLocalSmGenC_congr_q_total (S : Setup) {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (ops : HaltedDrStepOps ℓ Pt P C K decT encT) {ι : Type} {T : OracleSpec ι}
    (I₀ : Iface (atomicSig ℓ Pt) T) (hsmp : I₀.smp = aBaseS ℓ Pt)
    {b₁ b₂ : QueryBudget} (hb : b₁.q_total = b₂.q_total) (qStart qInst qep : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (PfxSigT S ℓ Pt))
    (idxE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .nat)
    (sqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (smQT (ℓ := ℓ) (Pt := Pt))) :
    stepSmC ops I₀ hsmp b₁ qStart qInst qep σHE idxE sqE =
      stepSmC ops I₀ hsmp b₂ qStart qInst qep σHE idxE sqE := by
  unfold stepSmC; rw [hb]

private theorem ha_lt_of_ramWidthOK {w T m : ℕ} (h : RAMWidthOK w T m) :
    (T + m + 1) * (w + 1) < 2 ^ w :=
  lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) _) (Nat.pow_le_pow_right (by decide) h)

private theorem modelRAMTime_lb (S : Setup) (ℓ qep n : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) :
    2 ^ 16 * bhMin S b qStart (∑ i ∈ Finset.range qStart, qs i)
      ((Finset.range qStart).sup qs) qep ℓ +
      1024 * ((kindQTot b qStart qs + 1) * (sIOB ℓ qep n + 1)) ≤
    mRamT S ℓ qep b qStart qs (sIOB ℓ qep n) :=
  Nat.le_add_right _ _

private theorem modelRAMTimeByKind_lb (S : Setup) (ℓ qep n : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) :
    2 ^ 16 * bhByK S b qStart (∑ i ∈ Finset.range qStart, qs i)
      ((Finset.range qStart).sup qs) qep ℓ +
      1024 * ((kindQTot b qStart qs + 1) * (sIOB ℓ qep n + 1)) ≤
    mRamK S ℓ qep b qStart qs (sIOB ℓ qep n) :=
  Nat.le_add_right _ _

private theorem four_qTot_arith {qTot b_tot M K nIO w : ℕ}
    (hb : b_tot < 2 ^ 129)
    (hsum : 3922513102848 * qTot ≤ M + K + 1677788708864 * b_tot)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hlt : (2 * (M + K) + nIO + 1) * (w + 1) < 2 ^ w) :
    4 * qTot + 10 ≤ 2 ^ 144 := by
  have e129 : (2 : ℕ) ^ 129 = 680564733841876926926749214863536422912 := by norm_num
  have e144 : (2 : ℕ) ^ 144 = 22300745198530623141535718272648361505980416 := by norm_num
  rw [e129] at hb; rw [e144]
  by_cases hw190 : w ≤ 190
  · have hp : 2 ^ w ≤ 2 ^ 190 := Nat.pow_le_pow_right (by decide) hw190
    have e190 : (2 : ℕ) ^ 190 = 1569275433846670190958947355801916604025588861116008628224 := by norm_num
    rw [e190] at hp
    have h65 : (2 * (M + K)) * 65 ≤ (2 * (M + K) + nIO + 1) * (w + 1) :=
      Nat.mul_le_mul (by bound_solve) (by bound_solve)
    bound_solve
  · have hwCases : w = 191 ∨ w = 192 := by bound_solve
    rcases hwCases with rfl | rfl
    · have e191 : (2 : ℕ) ^ 191 = 3138550867693340381917894711603833208051177722232017256448 := by norm_num
      rw [e191] at hlt; bound_solve
    · have e192 : (2 : ℕ) ^ 192 = 6277101735386680763835789423207666416102355444464034512896 := by norm_num
      rw [e192] at hlt; bound_solve

private theorem bhInner_ge (S : Setup) (M qStart qInst qep ℓ x : ℕ)
    (hx : x ≤ M ∨ x ≤ 25001 ∨ x ≤ qInst + ℓ + 1) :
    x ≤ M + min M S.N_opk_tot + min qStart (min M S.N_send_tot) + qInst + Nat.log 2 qep +
      10 * (min M S.N_id + min M S.N_spk_tot + min M S.N_send_tot + min M S.N_recv_tot) +
      maxForwardJumps + ℓ + 1 := by
  have hmfj : maxForwardJumps = 25000 := rfl; rw [hmfj]
  generalize min M S.N_opk_tot = a; generalize min qStart (min M S.N_send_tot) = b
  generalize Nat.log 2 qep = c
  generalize 10 * (min M S.N_id + min M S.N_spk_tot + min M S.N_send_tot + min M S.N_recv_tot) = d
  rcases hx with h | h | h <;> omega

private theorem bhE2ECostBudget_lb (S : Setup) (b : QueryBudget) (qStart qDR qInst qep ℓ x : ℕ)
    (hx : x ≤ b.q_total ∨ x ≤ 25001 ∨ x ≤ qInst + ℓ + 1) :
    2 ^ 10 * (b.q_total + qStart + qDR + 1) * x ≤ bhE2ECostBudget S b qStart qDR qInst qep ℓ :=
  le_trans (Nat.mul_le_mul_left _ (bhInner_ge S b.q_total qStart qInst qep ℓ x hx)) (Nat.le_add_right _ _)

private theorem bhE2ECostBudgetSplit_lb (S : Setup) (b : QueryBudget) (qStart qDR qInst qep ℓ x : ℕ)
    (hx : x ≤ min b.q_on b.q_total ∨ x ≤ 25001 ∨ x ≤ qInst + ℓ + 1) :
    2 ^ 11 * (b.q_total + qStart + qDR + 1) * x ≤ bhE2ECostBudgetSplit S b qStart qDR qInst qep ℓ :=
  le_trans (Nat.mul_le_mul_left _ (bhInner_ge S (min b.q_on b.q_total) qStart qInst qep ℓ x hx)) (Nat.le_add_right _ _)

private theorem bhE2ECostBudgetByKindN_lb (S : Setup) (b : QueryBudget) (qStart qDR qInst qep ℓ x : ℕ)
    (hx : x ≤ min b.q_on b.q_total ∨ x ≤ 25001 ∨ x ≤ qInst + ℓ + 1) :
    2 ^ 10 * (min b.q_on b.q_total + qStart + qDR + 1) * x ≤
      bhByK S b qStart qDR qInst qep ℓ :=
  le_trans (Nat.mul_le_mul_left _ (bhInner_ge S (min b.q_on b.q_total) qStart qInst qep ℓ x hx))
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

private theorem bhE2ECostBudgetMin_lb_qInst (S : Setup) (b : QueryBudget) (qStart qDR qInst qep ℓ : ℕ) :
    2 ^ 10 * (b.q_total + qStart + qDR + 1) * (qInst + ℓ + 1) ≤
      bhMin S b qStart qDR qInst qep ℓ :=
  Nat.le_min.mpr ⟨bhE2ECostBudget_lb S b qStart qDR qInst qep ℓ _ (Or.inr (Or.inr le_rfl)),
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))).trans
      (bhE2ECostBudgetSplit_lb S b qStart qDR qInst qep ℓ _ (Or.inr (Or.inr le_rfl)))⟩

private theorem bhE2ECostBudgetMin_lb_sq (S : Setup) (b : QueryBudget) (qStart qDR qInst qep ℓ : ℕ)
    (hSup : qInst ≤ qDR) :
    2 ^ 10 * (qInst + 1) * (qInst + 1) ≤ bhMin S b qStart qDR qInst qep ℓ :=
  Nat.le_min.mpr
    ⟨(Nat.mul_le_mul (Nat.mul_le_mul_left _ (by bound_solve)) (by bound_solve)).trans
      (bhE2ECostBudget_lb S b qStart qDR qInst qep ℓ _ (Or.inr (Or.inr le_rfl))),
     (Nat.mul_le_mul (Nat.mul_le_mul (by decide) (by bound_solve)) (by bound_solve)).trans
      (bhE2ECostBudgetSplit_lb S b qStart qDR qInst qep ℓ _ (Or.inr (Or.inr le_rfl)))⟩

private theorem bhE2ECostBudgetByKindN_lb_sq (S : Setup) (b : QueryBudget) (qStart qDR qInst qep ℓ : ℕ)
    (hSup : qInst ≤ qDR) :
    2 ^ 10 * (qInst + 1) * (qInst + 1) ≤ bhByK S b qStart qDR qInst qep ℓ :=
  (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by bound_solve)) (by bound_solve)).trans
    (bhE2ECostBudgetByKindN_lb S b qStart qDR qInst qep ℓ _ (Or.inr (Or.inr le_rfl)))

private theorem contra_btot_129 {qTot b_tot M K nIO w : ℕ}
    (hbBig : 2 ^ 129 ≤ b_tot) (hGe130 : 2 ^ 130 ≤ qTot)
    (hM : 2 ^ 16 * (2 ^ 10 * (qTot + 1) * b_tot) ≤ M)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hlt : (2 * (M + K) + nIO + 1) * (w + 1) < 2 ^ w) : False := by
  have hM2 : (2 : ℕ) ^ 16 * (2 ^ 10 * (2 ^ 130 + 1) * 2 ^ 129) ≤ M :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by bound_solve)) hbBig)).trans hM
  have hwPow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have h65 : (2 * (2 ^ 16 * (2 ^ 10 * (2 ^ 130 + 1) * 2 ^ 129))) * 65 ≤ (2 * (M + K) + nIO + 1) * (w + 1) :=
    Nat.mul_le_mul (by bound_solve) (by bound_solve)
  have hBig : (2 : ℕ) ^ 192 ≤ (2 * (2 ^ 16 * (2 ^ 10 * (2 ^ 130 + 1) * 2 ^ 129))) * 65 := by norm_num
  omega

private theorem four_kindQTot_add_ten_le_144 (S : Setup) (ℓ qep w n : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (hWin : RWW w)
    (hW : RAMWidthOK w
      (2 * (mRamT S ℓ qep b qStart qs (sIOB ℓ qep n) +
        mRamK S ℓ qep b qStart qs (sIOB ℓ qep n)))
      (sIOB ℓ qep n)) :
    4 * kindQTot b qStart qs + 10 ≤ 2 ^ 144 := by
  have hn28 : 276824064 ≤ sIOB ℓ qep n := by
    have := two_pow_28_le_sessionIOBound ℓ qep n; bound_solve
  have hMlb := modelRAMTime_lb S ℓ qep n b qStart qs
  have hKlb := modelRAMTimeByKind_lb S ℓ qep n b qStart qs
  have hlt := ha_lt_of_ramWidthOK hW; clear hW
  have hqTotEq : kindQTot b qStart qs = b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i := rfl
  have hC1_0 := bhE2ECostBudget_lb S b qStart (∑ i ∈ Finset.range qStart, qs i) ((Finset.range qStart).sup qs) qep ℓ _ (Or.inl le_rfl)
  have hCM_0 := bhE2ECostBudget_lb S b qStart (∑ i ∈ Finset.range qStart, qs i) ((Finset.range qStart).sup qs) qep ℓ _ (Or.inr (Or.inl le_rfl))
  have hCS_0 := bhE2ECostBudgetSplit_lb S b qStart (∑ i ∈ Finset.range qStart, qs i) ((Finset.range qStart).sup qs) qep ℓ _ (Or.inr (Or.inl le_rfl))
  have hCK_0 := bhE2ECostBudgetByKindN_lb S b qStart (∑ i ∈ Finset.range qStart, qs i) ((Finset.range qStart).sup qs) qep ℓ _ (Or.inr (Or.inl le_rfl))
  rw [← hqTotEq] at hC1_0 hCM_0 hCS_0
  have hIO : 283467842560 * kindQTot b qStart qs ≤ 1024 * ((kindQTot b qStart qs + 1) * (sIOB ℓ qep n + 1)) := by
    have := Nat.mul_le_mul_left 1024 (Nat.mul_le_mul_left (kindQTot b qStart qs + 1) (Nat.succ_le_succ hn28))
    linarith
  generalize ∑ i ∈ Finset.range qStart, qs i = qDR at hMlb hKlb hC1_0 hCM_0 hCS_0 hCK_0 hqTotEq
  generalize (Finset.range qStart).sup qs = qInst at hMlb hKlb hC1_0 hCM_0 hCS_0 hCK_0
  generalize kindQTot b qStart qs = qTot at hMlb hKlb hlt hC1_0 hCM_0 hCS_0 hqTotEq hIO ⊢
  generalize mRamT S ℓ qep b qStart qs (sIOB ℓ qep n) = M at hMlb hlt
  generalize mRamK S ℓ qep b qStart qs (sIOB ℓ qep n) = K at hKlb hlt
  generalize sIOB ℓ qep n = nIO at hn28 hMlb hKlb hlt hIO
  rcases le_total (bhE2ECostBudget S b qStart qDR qInst qep ℓ) (bhE2ECostBudgetSplit S b qStart qDR qInst qep ℓ) with hMin | hMin
  · rw [show bhMin S b qStart qDR qInst qep ℓ = _ from Nat.min_eq_left hMin] at hMlb
    generalize bhE2ECostBudget S b qStart qDR qInst qep ℓ = CM at hMlb hC1_0 hCM_0
    generalize bhByK S b qStart qDR qInst qep ℓ = CK at hKlb hCK_0
    by_cases hbBig : 2 ^ 129 ≤ b.q_total
    · by_cases hSmall : qTot < 2 ^ 130
      · have e130 : (2 : ℕ) ^ 130 = 1361129467683753853853498429727072845824 := by norm_num
        have e144 : (2 : ℕ) ^ 144 = 22300745198530623141535718272648361505980416 := by norm_num
        rw [e130] at hSmall; rw [e144]; bound_solve
      · exact False.elim (contra_btot_129 hbBig (Nat.le_of_not_lt hSmall)
          ((Nat.mul_le_mul_left _ hC1_0).trans ((Nat.le_add_right _ _).trans hMlb)) hWin.1 hWin.2 hlt)
    · have h1 : 1677788708864 * (qTot + 1) ≤ 2 ^ 16 * CM := by
        have := Nat.mul_le_mul_left (2 ^ 16) hCM_0; linarith
      let Q_on := min b.q_on b.q_total + qStart + qDR
      have h2 : 1677788708864 * (Q_on + 1) ≤ 2 ^ 16 * CK := by
        have := Nat.mul_le_mul_left (2 ^ 16) (show 2 ^ 10 * (Q_on + 1) * 25001 ≤ CK from hCK_0); linarith
      have hQon : qTot ≤ b.q_total + Q_on := by bound_solve [Q_on]
      exact four_qTot_arith (Nat.lt_of_not_le hbBig) (by omega) hWin.1 hWin.2 hlt
  · rw [show bhMin S b qStart qDR qInst qep ℓ = _ from Nat.min_eq_right hMin] at hMlb
    generalize bhE2ECostBudgetSplit S b qStart qDR qInst qep ℓ = CM at hMlb hCS_0
    have h1 : 3355577417728 * (qTot + 1) ≤ 2 ^ 16 * CM := by
      have := Nat.mul_le_mul_left (2 ^ 16) hCS_0; linarith
    exact four_qTot_arith (b_tot := 0) (by positivity) (by omega) hWin.1 hWin.2 hlt

private theorem ha_arith_pad {w P X M K nIO Q Qpad qS qI sq ℓ : ℕ}
    (hX : X = 2 * (M + K) + nIO + 1) (hXP : X * (w + 1) < P) (hn28 : 276824064 ≤ nIO)
    (hM : 67108864 * (qI + ℓ + 1) + 1024 * ((Q + 1) * (nIO + 1)) ≤ M)
    (hqS : qS ≤ Q + 1) (hPad : Qpad ≤ 13 * (Q + 1)) (hSt : sq ≤ qI + 4) :
    qS + Qpad + 8589934592 < P ∧ 16 * w * (nIO + 4 * ℓ + 8388608) < P ∧
      ∀ k ≤ Qpad, qI + sq + k + 17179869184 < P := by
  have hQn : (Q + 1) * 276824064 ≤ (Q + 1) * (nIO + 1) := Nat.mul_le_mul_left (Q + 1) (Nat.le_succ_of_le hn28)
  have hn1 : nIO + 1 ≤ (Q + 1) * (nIO + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos Q)
  generalize (Q + 1) * (nIO + 1) = R at hM hQn hn1
  have h16 : 16 * (nIO + 4 * ℓ + 8388608) ≤ X := by clear hXP; linarith
  have hw16 : 16 * w * (nIO + 4 * ℓ + 8388608) ≤ (w + 1) * (16 * (nIO + 4 * ℓ + 8388608)) := by
    rw [Nat.mul_comm 16 w, Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_succ w)
  have hY : 16 * w * (nIO + 4 * ℓ + 8388608) ≤ X * (w + 1) :=
    le_trans hw16 (by rw [Nat.mul_comm X]; exact Nat.mul_le_mul_left _ h16)
  have hXw : X ≤ X * (w + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos w)
  generalize X * (w + 1) = Y at hXP hXw hY; generalize 16 * w * (nIO + 4 * ℓ + 8388608) = Z at hY ⊢
  clear hw16 h16; subst hX; exact ⟨by linarith, by linarith, fun k hk => by linarith⟩

private theorem stepFuelNumH_pad {Pt : Type} [BitCodec Pt] (S : Setup) (ℓ qep w n : ℕ)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (K : ℕ)
    (hK : K ≤ 8 * kindQTot b qStart qs + 12) (hℓ : ℓ < 10 ^ 6)
    (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hW : RAMWidthOK w
      (2 * (mRamT S ℓ qep b qStart qs (sIOB ℓ qep n) +
        mRamK S ℓ qep b qStart qs (sIOB ℓ qep n)))
      (sIOB ℓ qep n)) :
    GlueHyps (Pt := Pt) ℓ qep w n (padQB b K) qStart qs ∧
      ∀ k ≤ kindQTot (padQB b K) qStart qs,
        Fits w ((Finset.range qStart).sup qs + stepQepC ((Finset.range qStart).sup qs) qep + k + 2 ^ 34) := by
  have hcost : 2 ^ 10 * ((Finset.range qStart).sup qs + ℓ + 1) ≤
      bhMin S b qStart (∑ i ∈ Finset.range qStart, qs i) ((Finset.range qStart).sup qs) qep ℓ :=
    le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
      (bhE2ECostBudgetMin_lb_qInst S b qStart _ _ qep ℓ)
  have hM' : 67108864 * ((Finset.range qStart).sup qs + ℓ + 1) +
      1024 * ((kindQTot b qStart qs + 1) * (sIOB ℓ qep n + 1)) ≤
      mRamT S ℓ qep b qStart qs (sIOB ℓ qep n) := by
    refine le_trans ?_ (modelRAMTime_lb S ℓ qep n b qStart qs)
    have e : 67108864 * ((Finset.range qStart).sup qs + ℓ + 1) =
        2 ^ 16 * (2 ^ 10 * ((Finset.range qStart).sup qs + ℓ + 1)) := by nat_ring
    rw [e]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hcost) _
  have hqS : qStart ≤ kindQTot b qStart qs + 1 := by bound_solve [kindQTot]
  have hPad : kindQTot (padQB b K) qStart qs ≤ 13 * (kindQTot b qStart qs + 1) := by
    rw [kQTot_padQ]; bound_solve
  have hn28 : 276824064 ≤ sIOB ℓ qep n := by
    have := two_pow_28_le_sessionIOBound ℓ qep n; bound_solve
  obtain ⟨hA, hB, hC⟩ := ha_arith_pad rfl (ha_lt_of_ramWidthOK hW) hn28 hM' hqS hPad (Nat.min_le_right _ _)
  have e23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
  have e33 : (2 : ℕ) ^ 33 = 8589934592 := by norm_num
  have e34 : (2 : ℕ) ^ 34 = 17179869184 := by norm_num
  refine ⟨⟨fun p => by obtain ⟨kw, hkw, hp⟩ := hPtW; rw [hp p]; bound_solve, hℓ,
    by unfold Fits; rw [e33]; exact hA, by unfold Fits; rw [e23]; exact hB⟩,
    fun k hk => by unfold Fits; rw [e34]; exact hC k hk⟩

private theorem qInst_lt_46000_of_w_le_65 (S : Setup) (ℓ qep w n : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (hWin : RWW w) (hw65 : w ≤ 65)
    (hW : RAMWidthOK w
      (2 * (mRamT S ℓ qep b qStart qs (sIOB ℓ qep n) +
        mRamK S ℓ qep b qStart qs (sIOB ℓ qep n)))
      (sIOB ℓ qep n)) :
    (Finset.range qStart).sup qs < 46000 := by
  have hSupLeSum : (Finset.range qStart).sup qs ≤ ∑ i ∈ Finset.range qStart, qs i :=
    Finset.sup_le fun i hi => Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
  by_contra hNotLt
  have hGe : 46000 ≤ (Finset.range qStart).sup qs := Nat.le_of_not_lt hNotLt
  have hlt := ha_lt_of_ramWidthOK hW; clear hW
  have hMlb := modelRAMTime_lb S ℓ qep n b qStart qs
  have hKlb := modelRAMTimeByKind_lb S ℓ qep n b qStart qs
  have hSq1 := bhE2ECostBudgetMin_lb_sq S b qStart _ _ qep ℓ hSupLeSum
  have hSq2 := bhE2ECostBudgetByKindN_lb_sq S b qStart _ _ qep ℓ hSupLeSum
  clear hSupLeSum hNotLt
  generalize (Finset.range qStart).sup qs = qInst at hGe hSq1 hSq2 hMlb hKlb
  generalize ∑ i ∈ Finset.range qStart, qs i = qDR at hSq1 hSq2 hMlb hKlb
  generalize mRamT S ℓ qep b qStart qs (sIOB ℓ qep n) = M at hMlb hlt
  generalize mRamK S ℓ qep b qStart qs (sIOB ℓ qep n) = K at hKlb hlt
  generalize sIOB ℓ qep n = nIO at hMlb hKlb hlt
  generalize bhMin S b qStart qDR qInst qep ℓ = CM at hSq1 hMlb
  generalize bhByK S b qStart qDR qInst qep ℓ = CK at hSq2 hKlb
  generalize kindQTot b qStart qs = qTot at hMlb hKlb
  have hwPow : 2 ^ w ≤ 36893488147419103232 :=
    (Nat.pow_le_pow_right (by decide) hw65).trans (by norm_num)
  have hSq : 2166878209024 ≤ 2 ^ 10 * (qInst + 1) * (qInst + 1) := by
    have h0 : (2 : ℕ) ^ 10 * 46001 * 46001 = 2166878209024 := by decide
    rw [← h0]; exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ hGe)) (Nat.succ_le_succ hGe)
  have h16 : (142008530306596864 : ℕ) = 2 ^ 16 * 2166878209024 := by norm_num
  have hM : 142008530306596864 ≤ M := by
    rw [h16]; exact (Nat.mul_le_mul_left (2 ^ 16) (hSq.trans hSq1)).trans (le_trans (Nat.le_add_right _ _) hMlb)
  have hK : 142008530306596864 ≤ K := by
    rw [h16]; exact (Nat.mul_le_mul_left (2 ^ 16) (hSq.trans hSq2)).trans (le_trans (Nat.le_add_right _ _) hKlb)
  have h65 : (2 * (M + K) + nIO + 1) * 65 ≤ (2 * (M + K) + nIO + 1) * (w + 1) :=
    Nat.mul_le_mul_left _ (by have := hWin.1; bound_solve)
  linarith

private theorem dlArmBudget17_tight_le {w ℓ q Wc : ℕ} (hWin : RWW w) (hℓ : ℓ ≤ 999999)
    (hq65 : w ≤ 65 → q < 46000) :
    dlArmBudget17 w ℓ ℓ q Wc ≤ 7612000 * q + 201 * Wc + 177159176931 := by
  unfold dlArmBudget17; rw [dlArmB_eq]
  have hBdr : drReceiveBudget17 ℓ Wc ≤ 201 * Wc + 146433155060 := by bound_solve [drReceiveBudget17]
  have hBq : BqBraid17 ℓ (dlBraidW ℓ) ≤ 14974213015 := by bound_solve [BqBraid17, dlBraidW]
  have hPost : dlPostB ℓ q (BqBraid17 ℓ (dlBraidW ℓ)) ≤ 7658284800 + BqBraid17 ℓ (dlBraidW ℓ) :=
    dlPostB_le (q := q) (Bq := BqBraid17 ℓ (dlBraidW ℓ)) hℓ
  have hMono := dlCBw_mono w (show 2 * ℓ + 130000 ≤ 2 * 999999 + 130000 by bound_solve)
  by_cases hw66 : 66 ≤ w
  · have hDiv : (9 * (2 * 999999 + 130000) + 1) / w ≤ 290454 :=
      (Nat.div_le_div_left hw66 (by decide)).trans (by decide)
    have hPerQ : 2 * dlCBw w (2 * ℓ + 130000) + 100 ≤ 7612000 := by bound_solve [dlCBw]
    have hMul : q * (2 * dlCBw w (2 * ℓ + 130000) + 100) ≤ 7612000 * q := by
      rw [Nat.mul_comm 7612000 q]; exact Nat.mul_le_mul_left q hPerQ
    bound_solve
  · have hqLt : q < 46000 := hq65 (by bound_solve)
    have hDiv : (9 * (2 * 999999 + 130000) + 1) / w ≤ 299530 :=
      (Nat.div_le_div_left hWin.1 (by decide)).trans (by decide)
    have hPerQ : 2 * dlCBw w (2 * ℓ + 130000) + 100 ≤ 7787950 := by bound_solve [dlCBw]
    have hMul := Nat.mul_le_mul_left q hPerQ; bound_solve

private theorem asmB_abstract_le_22000 {Bprep Btrk BTr BCh BDl BIj BCr Cprep M_min qInst nIO : ℕ}
    (hn28 : 276824064 ≤ nIO) (hPrep : Bprep ≤ 1000 * Cprep + 24 * nIO + 3000000)
    (hTrk : Btrk = 1208388608) (hBTr : BTr ≤ 114724348818) (hBCh : BCh ≤ 114724348818)
    (hBDl : BDl ≤ 7612000 * qInst + 201 * nIO + 177159176931)
    (hBIj : BIj ≤ 4182000 * qInst + 255 * nIO + 149845507395)
    (hBCr : BCr = 2040000 * qInst + 27200000) (hMinGe : Cprep + (346 * qInst + 4870000) ≤ M_min) :
    asmB 0 Bprep 0 Btrk 0 BTr BCh (max BDl (max BIj BCr)) ≤ 22000 * M_min + 485 * (nIO + 1) := by
  bound_solve [asmB]

private theorem asmB_localSm_le_22000 (ℓ qep w n : ℕ) (hWin : RWW w) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qInst : ℕ) {Cprep M_min : ℕ}
    (hPrepLe : prepOuterB b ≤ 1000 * Cprep)
    (hMinGe : Cprep + (346 * qInst + 4870000) ≤ M_min)
    (hq65 : w ≤ 65 → qInst < 46000) :
    let sqep := stepQepC qInst qep
    let nIO := sIOB ℓ qep n
    let BRt := recvTailBudget (dlArmBudget17 w ℓ) ijArmBudget17 crArmBudget17 ℓ qInst sqep nIO
    asmB 0 (prepB b nIO) 0 (2 * negInitBudget17 + trackK) 0 114724348818 114724348818 BRt ≤
      22000 * M_min + 485 * (nIO + 1) := by
  intro sqep nIO BRt
  have hn28 : 276824064 ≤ nIO := by have := two_pow_28_le_sessionIOBound ℓ qep n; bound_solve
  have hPrep : prepB b nIO ≤ 1000 * Cprep + 24 * nIO + 3000000 := by
    unfold prepB filterB; generalize prepOuterB b = pOut at hPrepLe ⊢; linarith
  have hTrk : 2 * negInitBudget17 + trackK = 1208388608 := by decide
  have hBDl := dlArmBudget17_tight_le (Wc := nIO) hWin (by bound_solve : ℓ ≤ 999999) hq65
  have hBIj : ijArmBudget17 ℓ qInst sqep nIO ≤ 4182000 * qInst + 255 * nIO + 149845507395 := by
    rw [ijArmBudget17_eq]
    have hcb : dlCB (2 * ℓ + 130000) ≤ 4182000 := by
      unfold dlCB; have := gsTransWF_cost_regimeA ℓ hℓ; linarith
    have hq : qInst * dlCB (2 * ℓ + 130000) ≤ 4182000 * qInst := by
      rw [Nat.mul_comm 4182000 qInst]; exact Nat.mul_le_mul_left qInst hcb
    generalize qInst * dlCB (2 * ℓ + 130000) = qcb at hq ⊢; linarith
  have hBCr : crArmBudget17 ℓ qInst = 2040000 * qInst + 27200000 := by unfold crArmBudget17; nat_ring
  exact asmB_abstract_le_22000 hn28 hPrep hTrk le_rfl le_rfl hBDl hBIj hBCr hMinGe

end ShapeAndBudget

/-! ## §5. Decoupled `(epMax := u, k_sh := 2 * u, k_gs := 4 * u + 4)` Step Fuel Assembly -/

section DecoupledStepFuel

private def DecStateInv (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (K u k_sh : ℕ)
    (s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote) : Prop :=
  GsAllWF S ℓ s ∧ CompRegimeKindShp.StepShpPre3 S ℓ Pt K u k_sh s

private theorem asmB_mono_arms {a b c d e x₁ x₂ y₁ y₂ z : ℕ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    asmB a b c d e x₁ y₁ z ≤ asmB a b c d e x₂ y₂ z := by
  bound_solve [asmB]

private theorem haltedStepFuel_decoupled_xq17 {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) (MPb : ModelPrimBundle ℓ Pt)
    (qep w n : ℕ) (hWin : RWW w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (K u k_sh m_pad : ℕ)
    (huK : u ≤ K) (hk_sh_le : k_sh ≤ K)
    (hH : GlueHyps (Pt := Pt) ℓ qep w n (padQB b K) qStart qs)
    (hFqK : Fits w ((Finset.range qStart).sup qs + stepQepC ((Finset.range qStart).sup qs) qep + K + 2 ^ 34))
    (hu144 : u + 1 ≤ 2 ^ 144) (hk_sh144 : k_sh + 1 ≤ 2 ^ 144) {Cprep M_min : ℕ}
    (hPrepLe : prepOuterB b ≤ 1000 * Cprep)
    (hMinGe : Cprep + (346 * (Finset.range qStart).sup qs + 4870000) ≤ M_min)
    (hq65 : w ≤ 65 → (Finset.range qStart).sup qs < 46000) :
    KCOK S ℓ w (2 ^ 17) (mpOfB MPb) hWin
      (qc17 S ℓ Pt (mpOfB MPb) w (hwPos hWin) (hwFour hWin)) (fun _ _ => True)
      (StepPre S ℓ qep w n (padQB b K) qStart qs (DecStateInv S ℓ Pt K u k_sh) m_pad)
      (stepSmC (stOps ℓ (mpOfB MPb)) (KiIf S ℓ Pt) rfl
        (onClmp (padQB b K)) qStart ((Finset.range qStart).sup qs) qep
        (Γ := stepCtx S ℓ Pt []) .v1 (.fst .v0) (.snd .v0))
      (fun _ _ => True) (22000 * M_min + 485 * (sIOB ℓ qep n + 1)) := by
  let MP := mpOfB MPb; let qI := (Finset.range qStart).sup qs; let bP := padQB b K
  let qc := qc17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := hH.1
  have hℓ9 : ℓ ≤ 999999 := Nat.le_pred_of_lt hℓ
  have hPostLe : postKemB (321 * (18 * ℓ + 2 ^ 22) + 12000000000) ℓ qI ≤
      321 * (18 * ℓ + 4194304) + 12000000000 + (4000 * ℓ + 600000000) := by
    have := postKem17_le_postKemB17 ℓ qI; bound_solve [postKemB17, bqBraidSend17]
  have hSendBnd := (fun {nC pK : ℕ} (h1 : nC ≤ 4000 * ℓ + 35000000000)
      (h2 : pK ≤ 321 * (18 * ℓ + 4194304) + 12000000000 + (4000 * ℓ + 600000000)) =>
      (by bound_solve [drSendBds] : (6 + drSendBds ℓ) + (nC + pK) ≤ 114724348818))
    (trArm_candB_le ℓ Pt MP qI) hPostLe
  have hB : asmB 0 (prepB bP (sIOB ℓ qep n)) 0 (2 * negInitBudget17 + trackK) 0
      114724348818 114724348818 (recvTailBudget (dlArmBudget17 w ℓ) ijArmBudget17 crArmBudget17 ℓ
        qI (stepQepC qI qep) (sIOB ℓ qep n)) ≤
      22000 * M_min + 485 * (sIOB ℓ qep n + 1) := by
    dsimp only [bP]; rw [prepB_padQueryBudget_eq]
    exact asmB_localSm_le_22000 ℓ qep w n hWin hℓ b qI hPrepLe hMinGe hq65
  have hSend := drSendKCOK_17_true (S := S) (ℓ := ℓ) (w := w) (cap := 2 ^ 17) (Pt := Pt) (MP := MP) hWin hℓ (by decide) hPt768
  have hCand := trArm_nextCand17 S ℓ Pt MP w hWin (2 ^ 17) hPt768
  have hPost := postKem_keok S ℓ Pt MP w hWin (2 ^ 17) _ _ _ hPt768 (trArm_hBraid17 S ℓ w Pt MP hWin)
  refine KCOK.conseq (CompRegimeKindH7Asm.haltedStepFuel_decoupled_of_parts S ℓ MPb qep w n hWin bP
    qStart qs qc (fun _ _ => True) (DecStateInv S ℓ Pt K u k_sh) K u k_sh
    (topFuel S ℓ MPb qep w n hWin bP qStart qs _ _ _)
    (prepFuel S ℓ MPb qep w n hWin bP qStart qs _ _ _ hS)
    (inlFuel S ℓ MPb qep w n hWin bP qStart qs _ _ _)
    (trackFuel S ℓ MPb qep w n hWin bP qStart qs _ _ _ negInitBudget17 (spqrQryOK_negInit_xq17_sharp S ℓ w Pt MP hWin))
    (finFuel S ℓ MPb qep w n hWin bP qStart qs _ _ _)
    (CompRegimeKindArms.trArmKCOK3_of_slots hℓ hPt768 hSend hCand hPost)
    (CompRegimeKindV2Arms.chArmKCOK3_of_drSend hSend
      (CompRegimeKindCore.finishSend_kcok S ℓ Pt MP w hWin (2 ^ 17) qc (fun _ _ => True) hℓ hCand hPost
        CompRegimeKindCore.drSendWct) hPt768)
    (CompRegimeKindH7Asm.recvTailKCOK3_xq17 S ℓ Pt MP w hWin (2 ^ 17) hℓ9 le_rfl hPt768)
    hH (fun _ h => h.1) (recvTailCtPre_holds S ℓ MPb qep w n bP qStart qs _)
    huK hk_sh_le hu144 hk_sh144 hFqK hH.2.2.2 m_pad []
    (fun | .cons _ (.cons _ _), ⟨_, hG⟩ => hG.2))
    (fun _ h _ => h) (fun _ _ _ _ h => h) ?_
  dsimp only [qI] at hSendBnd hB
  dsimp only [CompRegimeKindArms.trArmB, finB]
  exact (asmB_mono_arms hSendBnd (by rw [Nat.add_zero]; exact hSendBnd)).trans hB

end DecoupledStepFuel

/-! ## §6. Core Kind `dynX` Step Bound & Stage-1 / Stage-2 Public Closers -/

private theorem kind_dynX_stepLocalSm_scrub_le {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : MPA ℓ Pt) (qep w n : ℕ) (hWin : RWW w)
    (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k u : ℕ)
    (hW : RAMWidthOK w
      (2 * (mRamT S ℓ qep b qStart qs (sIOB ℓ qep n) +
        mRamK S ℓ qep b qStart qs (sIOB ℓ qep n)))
      (sIOB ℓ qep n))
    (hCostLB :
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qInst := (Finset.range qStart).sup qs
      (pSmE2E (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT)
          (min qStart (min (onClmp b).q_total S.N_send_tot))
          (onClmp b).q_total (onClmp b).q_total).cost +
        (346 * qInst + 4870000) ≤
      min ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
            b qStart qDR qInst).prefixRed k).handlePre.cost
          ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
            b qStart qDR qInst).prefixRed k).handlePost.cost)
    (hu : u ≤ 2 * kindQTot b qStart qs + 2) (s : (PfxSigT S ℓ Pt).denote)
    (hShp : Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ (sIOB ℓ qep n) u) s)
    (hSem : PrefixStateSem S ℓ b qStart u s) (hGs : GsAllWF S ℓ s) (i : ℕ) (sq : (SessG ℓ).Domain)
    (ht : (BitCodec.encode (.inr (i, sq) : (BhG S ℓ).Domain)).length ≤ sIOB ℓ qep n) :
    let nIO := sIOB ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := (Finset.range qStart).sup qs
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k
    let i_c := min i (2 ^ (w - 2))
    dynX (kAnsP S ℓ Pt MP w (hwPos hWin) (2 ^ 17))
      (rkSiteD S ℓ Pt MP w (hwPos hWin) (qc17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)))
      (lowerKindC S ℓ MP w (hwPos hWin) (stepSmC (stOps ℓ MP) (kiIf S ℓ Pt) rfl
        (onClmp b) qStart qInst qep (Γ := stCtx S ℓ Pt []) .v1 (.fst .v0) (.snd .v0)))
      (.cons (min i_c (u + 1), smQenc sq) (.cons (scrubDrv S ℓ Pt s) .nil)) ≤
      22000 * min R_orig.handlePre.cost R_orig.handlePost.cost + 485 * (nIO + 1) := by
  rcases MP with ⟨P0, ⟨C0, K0, Dh0, encPt0, encT0, decT0, lam0⟩⟩
  let MP : MPA ℓ Pt := ⟨P0, ⟨C0, K0, Dh0, encPt0, encT0, decT0, lam0⟩⟩
  let MPb : ModelPrimBundle ℓ Pt := ⟨P0, ⟨C0, K0, Dh0, encPt0, encT0, decT0, lam0⟩⟩
  intro nIO qDR qInst R_orig i_c
  let K := 4 * u + 4; let k_sh := 2 * u; let b_pad := padQB b K
  have hK : K ≤ 8 * kindQTot b qStart qs + 12 := by
    dsimp only [K]; generalize kindQTot b qStart qs = qT at hu ⊢; omega
  obtain ⟨hH, hFq⟩ := stepFuelNumH_pad S ℓ qep w n b qStart qs K hK hℓ hPtW hW
  have h4q144 := four_kindQTot_add_ten_le_144 S ℓ qep w n b qStart qs hWin hW
  have huK : u ≤ K := by dsimp only [K]; omega
  have hk_sh_le : k_sh ≤ K := by dsimp only [k_sh, K]; omega
  have hu144 : u + 1 ≤ 2 ^ 144 := by generalize kindQTot b qStart qs = qT at hu h4q144; omega
  have hk_sh144 : k_sh + 1 ≤ 2 ^ 144 := by
    dsimp only [k_sh]; generalize kindQTot b qStart qs = qT at hu h4q144; omega
  let Qpad := kindQTot b_pad qStart qs
  have hQpadEq : Qpad = kindQTot b qStart qs + (K + 1) := kQTot_padQ b qStart qs K
  let m_pad := Qpad - (K + 1)
  have hmLt : m_pad < Qpad := by dsimp only [m_pad]; generalize kindQTot b qStart qs = qT at hQpadEq; omega
  have hSubEq : Qpad - (m_pad + 1) = K := by dsimp only [m_pad]; generalize kindQTot b qStart qs = qT at hQpadEq; omega
  have hFqK : Fits w (qInst + stepQepC qInst qep + K + 2 ^ 34) :=
    hFq K ((Nat.le_succ K).trans ((Nat.le_add_left (K + 1) _).trans (kQTot_padQ b qStart qs K).symm.le))
  have hStep := haltedStepFuel_decoupled_xq17 S ℓ MPb qep w n hWin hS hℓ b qStart qs K u k_sh m_pad
    huK hk_sh_le hH hFqK hu144 hk_sh144
    (prepOuterB_le_1000_prepCost (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) b (min qStart (min (onClmp b).q_total S.N_send_tot)))
    hCostLB (fun hw65 => qInst_lt_46000_of_w_le_65 S ℓ qep w n b qStart qs hWin hw65 hW)
  let ρ0 : Env (stCtx S ℓ Pt []) := .cons (min i_c (u + 1), smQenc sq) (.cons (scrubDrv S ℓ Pt s) .nil)
  have hSatScrub : Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO K) (scrubDrv S ℓ Pt s) := sat_kindReachShp_scrub hShp
  have hKR : KindReach S ℓ nIO b_pad qStart Qpad (m_pad + 1) (scrubDrv S ℓ Pt s) :=
    (kindReach_iff S ℓ nIO b_pad qStart Qpad (m_pad + 1) (scrubDrv S ℓ Pt s)).2
      ⟨by rw [hSubEq]; exact hSatScrub, ⟨Nat.succ_le_of_lt hmLt,
        fun d hd gs hgs0 => by rw [hSubEq]; exact ⟨ghostSnapWFW_mono huK (hSem.2.1 d hd gs hgs0).1,
          ghostSnapWFW_mono huK (hSem.2.1 d hd gs hgs0).2⟩,
        by dsimp only [b_pad]; rw [min_q_on_q_total_padQueryBudget]; exact hSem.2.2.1, hSem.2.2.2⟩⟩
  obtain ⟨hQwit, hFitQ⟩ := sm_query_clamped_witness (Pt := Pt) hWin (fits_of_ramWidthOK hW) (u := u) sq ht
  have hFitSt : ValFitsW w (aEnc ℓ Pt) _ (scrubDrv S ℓ Pt s) :=
    valFitsW_of_sat (aEnc ℓ Pt) w _ (kindReachShp (Pt := Pt) S ℓ nIO K) (scrubDrv S ℓ Pt s)
      (caps_kindReachShp_of_fits S ℓ nIO w K hWin (by simp only [Fits] at hFqK ⊢; omega) hH.2.2.2 (Pt := Pt)) hSatScrub
  have hDecScrub : DecStateInv S ℓ Pt K u k_sh (scrubDrv S ℓ Pt s) :=
    ⟨hGs, fun d hd gs hgs0 => by
      have hd' := (hSatScrub.1.2.2.2.1.2 d hd).2.2.2.2.2
      rw [Option.mem_def] at hgs0; rw [hgs0] at hd'; exact ⟨hd', hSem.2.1 d hd gs hgs0⟩,
     fun sh hsh => sessArmOK_2u_of_prefix hShp hSem sh hsh⟩
  have hDyn := hStep.sok.dyn ρ0 ⟨⟨hmLt, hKR, hQwit⟩, hDecScrub⟩ ⟨hFitQ, hFitSt, trivial⟩
  have hCompEq := haltedStepLocalSmGenC_congr_q_total S (stOps ℓ MP) (kiIf S ℓ Pt) rfl
    (onClmp_padQ b K) qStart qInst qep (Γ := stCtx S ℓ Pt [])
    .v1 (.fst .v0) (.snd .v0)
  exact (congrArg (fun c0 => dynX (kAnsP S ℓ Pt MP w (hwPos hWin) (2 ^ 17))
    (rkSiteD S ℓ Pt MP w (hwPos hWin) (qc17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)))
    (lowerKindC S ℓ MP w (hwPos hWin) c0) ρ0) hCompEq).symm.le.trans hDyn

private theorem dynX_haltedStepLocalSmC_le {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : MPA ℓ Pt) (qep w n : ℕ) (hWin : RWW w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k u : ℕ)
    (hW : RAMWidthOK w
      (2 * (mRamT S ℓ qep b qStart qs (sIOB ℓ qep n) +
        mRamK S ℓ qep b qStart qs (sIOB ℓ qep n)))
      (sIOB ℓ qep n))
    (hu : u ≤ 2 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) + 2)
    (s : (PfxSigT S ℓ Pt).denote)
    (hShp : Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ (sIOB ℓ qep n) u) s)
    (hSem : PrefixStateSem S ℓ b qStart u s) (hGs : GsAllWF S ℓ s) (i : ℕ) (sq : (SessG ℓ).Domain)
    (ht : (BitCodec.encode (.inr (i, sq) : (BhG S ℓ).Domain)).length ≤ sIOB ℓ qep n) :
    let hw0 := hwPos hWin
    let nIO := sIOB ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qcs := qcsInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let b_on := onClmp b
    let subs0 := pfxSubs (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k
    let i_c := min i (2 ^ (w - 2))
    let ρ_sm : Env [.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)), drvHaltedTy subs0, (e2eTargetGameCodec S ℓ Pt).Q] :=
      .cons (i_c, smQenc sq) (.cons s (.cons (.inr (i_c, smQenc sq)) .nil))
    dynX (fun g x y => qcs.A (.inl g) x y) (tLSite0 ℓ w MP hw0 qcs)
      (liftC (sIfR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (sReSmp ℓ Pt w hw0)
          (subs0.haltedStepLocalSmC b_on qStart qInst qep .v1 (.fst .v0) (.snd .v0)))) ρ_sm ≤
      22000 * max R_orig.handlePre.cost R_orig.handlePost.cost + 485 * (nIO + 1) := by
  intro hw0 nIO qDR qInst qcs b_on subs0 R_orig i_c ρ_sm
  have hKind := kind_dynX_stepLocalSm_scrub_le S ℓ MP qep w n hWin hPtW hS hℓ b qStart qs k u hW
    (redsHalted_prefixRed_min_handle_cost_ge_dl_prep (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst k) hu s hShp hSem hGs i sq ht
  have hMinMax : 22000 * min R_orig.handlePre.cost R_orig.handlePost.cost + 485 * (nIO + 1) ≤
      22000 * max R_orig.handlePre.cost R_orig.handlePost.cost + 485 * (nIO + 1) :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 22000 ((Nat.min_le_left _ _).trans (Nat.le_max_left _ _))) _
  exact (cspec_haltedStepLocalSmGenC_of_kind_dynX S ℓ qep w n MP hWin hLaw hPtW hP hSpqr b_on qStart qInst u _
    s hShp.1.2.2.2.1.1 sq .v1 (.fst .v0) (.snd .v0) ρ_sm rfl rfl rfl rfl rfl rfl rfl rfl (hKind.trans hMinMax)).2

/-- **Stage-1 `PrefixReach1Inv` local-`SM` `dynX` closer** (exact `hLocalSm` premise for
`HaltedPrefixDynXOnline.prefix_XS1_online_trackA_of_localSm`). -/
theorem dynX_haltedStepLocalSmC_reach1_le {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : MPA ℓ Pt) (qep w n : ℕ) (hWin : RWW w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (hW : RAMWidthOK w
      (2 * (mRamT S ℓ qep b qStart qs (sIOB ℓ qep n) +
        mRamK S ℓ qep b qStart qs (sIOB ℓ qep n)))
      (sIOB ℓ qep n)) :
    let hw0 := hwPos hWin
    let nIO := sIOB ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let qcs := qcsInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let b_on := onClmp b
    let subs0 := pfxSubs (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K
      MP.sp.decT MP.sp.encT qStart
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k
    ∀ m i (sq : (SessG ℓ).Domain) s,
      (BitCodec.encode (.inr (i, sq) : (BhG S ℓ).Domain)).length ≤ nIO →
      m < qTot →
      PrefixReach1Inv S ℓ nIO b qStart qTot (PrefixTrackAInv S ℓ b qStart)
        (PrefixCanonicalPreInv S ℓ b qStart k) (m + 1) s →
      let i_c := min i (2 ^ (w - 2))
      let ρ_sm : Env [.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)), drvHaltedTy subs0,
          (e2eTargetGameCodec S ℓ Pt).Q] :=
        .cons (i_c, smQenc sq) (.cons s (.cons (.inr (i_c, smQenc sq)) .nil))
      dynX (fun g x y => qcs.A (.inl g) x y) (tLSite0 ℓ w MP hw0 qcs)
        (liftC (sIfR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
          (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
          (reSampC (sReSmp ℓ Pt w hw0)
            (subs0.haltedStepLocalSmC b_on qStart qInst qep .v1 (.fst .v0) (.snd .v0)))) ρ_sm ≤
        22000 * max R_orig.handlePre.cost R_orig.handlePost.cost + 485 * (nIO + 1) := by
  intro hw0 nIO qDR qInst qTot qcs b_on subs0 R_orig m i sq s ht _ hs
  obtain ⟨hShp, _, hSem⟩ := (prefixReach1_iff S ℓ nIO b qStart qTot (m + 1) s).1 hs.1
  exact dynX_haltedStepLocalSmC_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hS hℓ b qStart qs k
    (qTot - (m + 1)) hW (by bound_solve) s hShp hSem hs.2.1.1.1 i sq ht

/-- **Stage-2 `PrefixReach2Inv` local-`SM` `dynX` closer** (exact `hLocalSm` premise for
`HaltedPrefixDynXOnline.prefix_XS2_online_trackA_of_localSm`). -/
theorem dynX_haltedStepLocalSmC_reach2_le {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : MPA ℓ Pt) (qep w n : ℕ) (hWin : RWW w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (hW : RAMWidthOK w
      (2 * (mRamT S ℓ qep b qStart qs (sIOB ℓ qep n) +
        mRamK S ℓ qep b qStart qs (sIOB ℓ qep n)))
      (sIOB ℓ qep n)) :
    let hw0 := hwPos hWin
    let nIO := sIOB ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let qcs := qcsInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let b_on := onClmp b
    let subs0 := pfxSubs (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K
      MP.sp.decT MP.sp.encT qStart
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k
    ∀ m i (sq : (SessG ℓ).Domain) s,
      (BitCodec.encode (.inr (i, sq) : (BhG S ℓ).Domain)).length ≤ nIO →
      m < qTot →
      PrefixReach2Inv S ℓ nIO b qStart qTot (PrefixTrackAInv S ℓ b qStart) (m + 1) s →
      let i_c := min i (2 ^ (w - 2))
      let ρ_sm : Env [.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)), drvHaltedTy subs0,
          (e2eTargetGameCodec S ℓ Pt).Q] :=
        .cons (i_c, smQenc sq) (.cons s (.cons (.inr (i_c, smQenc sq)) .nil))
      dynX (fun g x y => qcs.A (.inl g) x y) (tLSite0 ℓ w MP hw0 qcs)
        (liftC (sIfR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
          (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
          (reSampC (sReSmp ℓ Pt w hw0)
            (subs0.haltedStepLocalSmC b_on qStart qInst qep .v1 (.fst .v0) (.snd .v0)))) ρ_sm ≤
        22000 * max R_orig.handlePre.cost R_orig.handlePost.cost + 485 * (nIO + 1) := by
  intro hw0 nIO qDR qInst qTot qcs b_on subs0 R_orig m i sq s ht _ hs
  obtain ⟨hShp, _, hSem⟩ := (prefixReach2_iff S ℓ nIO b qStart qTot (m + 1) s).1 hs.1
  exact dynX_haltedStepLocalSmC_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hS hℓ b qStart qs k
    (qTot + 1 + (qTot - (m + 1))) hW (by bound_solve) s hShp hSem hs.2.1.1 i sq ht

end Computational.Proofs.WordRAM.Form1.Composition.CompRegimeDynXLocalSm
