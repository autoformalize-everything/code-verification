/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Composition.AbstractInSec
public import Computational.Proofs.IntermediateSpecs.Composition.HeadlineRAM
public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds -- proof-setup: allow-public-import redsHalted in public signatures
public import Computational.Proofs.E2E.Dsl.M4ReductionsIface -- proof-setup: allow-public-import BhTargetAdvPerInstanceBounded in public signatures
public import Computational.Proofs.WordRAM.Compile.CompXBExact -- proof-setup: allow-public-import exactX in public signatures
public import Computational.Proofs.WordRAM.Compile.CompileSim2 -- proof-setup: allow-public-import compileRed2B in public signatures
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC -- proof-setup: allow-public-import concreteExtCodeC in public signatures
public import Computational.Proofs.WordRAM.Compile.Interface -- proof-setup: allow-public-import AnsPred, gsupp, wireEval in public signatures
public import Computational.Proofs.WordRAM.Compile.MacroWord.Ser -- proof-setup: allow-public-import sEnc in public signatures
public import Computational.Proofs.WordRAM.Compile.ReSamp -- proof-setup: allow-public-import reSampR2 in public signatures
public import Computational.Proofs.WordRAM.Compile.Spec -- proof-setup: allow-public-import compFitsW in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import BhAnsWordWFSat, RAMPhaseMPrimWordsAt, bhAnsBudgetTight, deqOnAnsPred, isBhDlOrIj in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight -- proof-setup: allow-public-import PrefRelocLinearOK in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain -- proof-setup: allow-public-import RAMPhaseMPrimCountAt in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit -- proof-setup: allow-public-import compFullEMFInst, compTwoOpsInst in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst -- proof-setup: allow-public-import e2eTargetGameCodecSat in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt -- proof-setup: allow-public-import WCost in wCost_div
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst -- proof-setup: allow-public-import extraTblOfTwoOps in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedClose -- proof-setup: allow-public-import guardedRC2Of in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs -- proof-setup: allow-public-import haltedPurePrefixRed2Guarded in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSat -- proof-setup: allow-public-import PrefixReach1Inv, PrefixReach2Inv, PrefixReachPInv in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem -- proof-setup: allow-public-import PrefixCanonicalInv, PrefixCanonicalPreInv in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit -- proof-setup: allow-public-import PausedT in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD -- proof-setup: allow-public-import PrefixExecSigmaTy in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst -- proof-setup: allow-public-import prefixLiftQueryCodecSpecInst in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.Inst1 -- proof-setup: allow-public-import hwPos in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.Inst2 -- proof-setup: allow-public-import e2eSessionReSampFn, prefixLiftIface, prefixSampCode in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink -- proof-setup: allow-public-import MPrimSessHonest, RAMStage1ChainHaltsOrAbortByKind, RAMStage1ChainHonestRespPred, SessHonestAns, modelSessChalPreds in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps -- proof-setup: allow-public-import compFullEMF in public signatures
public import Computational.Proofs.WordRAM.Form1.KindFuel -- proof-setup: allow-public-import withKindFuels2 in public signatures
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly -- proof-setup: allow-public-import AdvGameBounded, restrictHonest in public signatures
public import Computational.Proofs.WordRAM.Session.LinkInst -- proof-setup: allow-public-import pos_of_ramWordWindow in public signatures
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSim
import Computational.Proofs.E2E.Dsl.PqxdhSimBranches
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.KindedCost
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.ReductionDsl.Soundness
import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileRed2
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSim2On
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExprCompileOn
import Computational.Proofs.WordRAM.Compile.Guard
import Computational.Proofs.WordRAM.Compile.GuardInv
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Compile.Touched.Basic
import Computational.Proofs.WordRAM.Compile.Touched.ExprComp
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.Compile.TwoStage
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Compile.WireBridge
import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPCCapsChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixCompQFit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedInit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedQb
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPreClosed
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose
import Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful
import Computational.Proofs.WordRAM.Form1.HeadlineSmallObligations
import Computational.Proofs.WordRAM.Form1.KindBudgetRAM
import Computational.Proofs.WordRAM.Form1.KindFuelSim2
import Computational.Proofs.WordRAM.Form1.KindHandle
import Computational.Proofs.WordRAM.Form1.LiftModelCaps
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.RamLib.Spec
import Computational.Proofs.WordRAM.Session.AutoSessBankedCore
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.WireBijIso
import Computational.Proofs.WordRAM.Session.WireTransport
import Mathlib.Tactic.Linarith

/-!
# Flat-Link `#67 COMP-SESS-1` Prefix Words & Counts Closer (`HaltedPrefixWordsClose`)

**Not trusted.** Unified regime module collapsing the 2-stage cumulative `MPrimG` word/count
chain predicates, `WCost`/`CompXB`/`CompQBound1` bridges, budget/slack/layout bounds, and
flat-link closer `compiledHaltedPrefixFlatForNative_of_trackATight`.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsClose

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits GameWireCodec LawfulBitCodec
  OracleRangeCodec RAMCfg RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram
  RAMSnapshot RAMTransducerMid RAMWidthOK RAMWordWindow ShortAnsAt TwoStageRAMTransducer
  ansBudgetSum evalRAMPhase nativeWire packBits ramKindIO ramLoad ramRunPhase ramRunWithin stepFuel
  supportAnsAt wordsFor)
open _root_.MainSecurity.RAMBound (RAMKindBudget2 RAMTwoStageTotalTime ramQueryIOK ramTime)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.ReductionDsl (Comp Env Expr GameCodec Iface Mid Ops Sig TwoStageCostedReduction Ty Var
  atomicE2EOps atomicPureOps atomicSig e2eSessionTargetIface keyIndQT keyIndQenc prefixCtxT
  runFuel)
open CryptoVerification.E2E (Bytes bhE2ECostBudget bhE2ECostBudgetByKindN bhE2ECostBudgetMin
  bhE2ECostBudgetSplit bhIdKeyOf bhKindCounts bhQueryKind bhTargetGameSpec e2eTargetGameCodec
  stageOneAsProbComp)
open CryptoVerification.E2E.Abstract (SessionGroupAndKemOK modelStepCostMin mprimAnsBudget
  sessionGameAnsBound sessionIOBound)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs PrefixCtx SessG bhGame modelCls
  modelRAMTime modelRAMTimeByKind modelWireMin prefixStage1 prefixStage2 prefixWire)
open Proofs.E2E.Dsl.CompositionHaltedReds (prefixSubprogramsHalted redsHalted
  redsHalted_prefixRed_totalCost_le_min)
open Proofs.E2E.Dsl.E2EStateRepr (bhE2EMirrorE bhDrvKiQueryOkE cost_bhE2EMirrorE
  drvBase drvInstMeta e2eDrvStateTy kiQueryOkE kqAcceptHdr? kqAsAcceptNoOPK? kqAsAcceptOPK?
  kqAsCorruptIK? kqAsInitiateNoOPK? kqAsInitiateOPK? kqAsRevealDhSecrets? kqAsTestSession?
  kqR1 kqR2 kqR3 kqR4 kqR5 kqR6 kqR7 kqR8 kqR9 kqR10 optSumLeft? optSumRight? sumRight?)
open Proofs.E2E.Dsl.HaltedPrefixSubprogs (kiStepBodyClampedC kiStepHaltedClampedC)
open Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (lift1Comp liftE2EExpr liftSessionComp
  liftSessionComp_cost)
open Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy)
open Proofs.E2E.Dsl.M3Interfaces (cost_drvSetStE drvSetStE)
open Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Proofs.E2E.Dsl.PqxdhSim (pqxdh1KeyRealBodyClampedG pqxdh1KeyRealStepClampedC
  pqxdh1KeyRealStepClampedG)
open Proofs.E2E.Dsl.PqxdhSimBranches (ro1KeyRealB)
open Proofs.E2E.Dsl.PqxdhSimTypes (Ext.wk bindV e2eKeyIndStateTy eCaseOpt eLet
  isNoneE isSomeE mkStepAPqxdhHooks optMapE orE rDrKeyE rsE)
open Proofs.E2E.Dsl.PrefixRedHalted (prefixHandlePostHalted prefixHandlePreHalted
  prefixKiStepHaltedC prefixRedHalted)
open Proofs.E2E.Dsl.PrefixRedHaltedByKind (bhKindCounts_one bhKindCounts_zero)
open Proofs.E2E.Dsl.StartAndExtSmAux (drvSt)
open Proofs.E2E.Dsl.TablesHonest (e2eCryptoOp)
open Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftVar pullEnv
  renComp renComp_cost renExpr renExpr_eval wk1Ren)
open Proofs.ReductionDsl.OpQuery (Comp.inlR Comp.inlR_eval OpQTbl SampQTbl TEmbed
  liftC liftE withOpQ)
open Proofs.ReductionDsl.OpQueryE2EBij (e2eRest modelRawTbl)
open Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Proofs.ReductionDsl.OpQuerySess (noStbl)
open Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables (E2ECryptoOp.cost
  e2eCryptoOps e2eOps e2ePrimOps e2eSig)
open WordRAM.Compile.CanonQueries (QueryCodeCanonOn WireQDom
  compQFit_of_queriesIn ramPhaseCanonQueriesWhere_mono
  ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso wireQDom_mono wireQDom_of_compQFit wireQDom_true)
open WordRAM.Compile.CodeSize (compNodes)
open WordRAM.Compile.CodeSizeCompHoles (mkExtCodeC)
open WordRAM.Compile.CodeSizeDepth (CompOps)
open WordRAM.Compile.CodeSizeFuel (Red2Ops)
open WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn)
open WordRAM.Compile.CompFitsVal (compFitsW_val)
open WordRAM.Compile.CompXBExact (exactX)
open WordRAM.Compile.CompileCodec (blockAt_whole)
open WordRAM.Compile.CompileCodec2 (Inv1N Inv2N InvPN desSerOKG_of_V)
open WordRAM.Compile.CompileRed (DesSerOK PhaseCode compilePhase phaseFuel
  phaseOK_of_genOKC phaseProg)
open WordRAM.Compile.CompileRed2 (RedCode2)
open WordRAM.Compile.CompileSim (AllGameQueries DesSerOKG PhaseOKG compQFit
  desSerOKG_of_desSerOK phaseOKG_of_genOKC phaseOverhead)
open WordRAM.Compile.CompileSim2 (answersInOpt_liftImpl compileRed2B
  compileRed2B_tCD compileRed2B_tFin compileRed2B_tInit compileRed2B_tRes)
open WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open WordRAM.Compile.ExprCompile (ExtCode)
open WordRAM.Compile.ExprCompileOn (ExtOKOn)
open WordRAM.Compile.ExtAssembleC (QueryCode SampCodeOK asmExtCodeC
  compReq_concreteExtCodeC_le_nodes concreteExtCodeC)
open WordRAM.Compile.GuardInv (AnswersInSInv)
open WordRAM.Compile.InlineOps (InlineTbl)
open WordRAM.Compile.Interface (AnsPred EnvFitsW FrameRepr Repr ValFitsW
  gsupp numRegs regFp regHp wireBridge wireEval wireSpec)
open WordRAM.Compile.MacroWord.Nav (navCode)
open WordRAM.Compile.MacroWord.Ser (sEnc)
open WordRAM.Compile.Phase (DesPre Hmax InOK InvN LayoutOK Repr_valFitsW
  desStore_facts loadCfg ramLoad_eq regLen regOut regSt regX stStoreCode stStoreCode_safe
  writeWords_input_ge writeWords_input_lt)
open WordRAM.Compile.PhaseSim (haltSnap)
open WordRAM.Compile.Prims (AgreeOn Repr_stable Repr_transfer SafeAll execs)
open WordRAM.Compile.ReSamp (SampFn cost_reSampC reSampC reSampI reSampR2)
open WordRAM.Compile.Simulation (Coup liftImpl)
open WordRAM.Compile.Spec (compFitsW)
open WordRAM.Compile.StatefulChal (answersIn_implA implA run_eq_of_implA)
open WordRAM.Compile.Touched.Basic (ExtOKOnT)
open WordRAM.Compile.Touched.ExprComp (compileComp_okOnHT)
open WordRAM.Compile.Touched.RunOrHalt (ExtOKCHaltOn GenOKCHT)
open WordRAM.Compile.TwoStage (simulateQ_wireEval1 simulateQ_wireEval2
  wireEval1 wireEval2)
open WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_R
  atomicSampCodeR_ok35')
open WordRAM.Compile.WireBridge (wireBridge_sound)
open AbstractBridge (BhAnsWordWFSat
  RAMPhaseMPrimWordsAt bhAnsBudgetTight deqOnAnsPred isBhDlOrIj restrictAnsPred)
open CompGameDesSer (InvPQT
  bhGame_decR_bhRespPairSer bhQueryDesCode bhQueryDesCode_length bhQueryDesLen bhQueryTD
  bhRespPairSer bhRespPairSer_bits bhRespPairSer_tS_le compCd_dsCD_touched compHandlePC
  compHandle_dsPost_touched compInit_dsInit compInit_dsInit_touched compPreSaveQPC
  compPreSaveQ_dsPre_touched compPreSumSer compPreSumSer_inl_tS_le compPreSumSer_inr_tS_le
  compResPair_dsRes_strong compResPair_dsRes_touched emptySnap_touched_lt lawful_prefixCtx
  natDesSerOK_haltVS natSerSufS nsersBranch preQLoadSaveCode preQLoadSaveCode_exec
  preQLoadSaveCode_safe)
open CompQuerySer (e2eOpGuardCap_le_rawExt
  e2eOpRawExt e2eOpSer e2eOpSer_bits encode_nat_length natToBits_length_le_iff nsersPrefixed
  one_zero_two_four_le_e2eOpGuardCap prefixLiftAnsPred prefixLiftQueryCode
  prefixLiftShortAns_of_shortAnsAt ptWidth qfree_rrGuardBlk)
open CompQuerySerCanon (
  concreteCompileComp_canonAtL_on prefixLiftExactBuf prefixLiftQueryCode_canonOn_of_qfree)
open CompRelocWeight (PrefRelocLinearOK)
open HaltedCompBounds (compCostAtL
  compCostAtL_le_cost compFullEMF_extBounds_193 concreteCompileComp_okAtL_on
  five12_le_sessionIOBound gen2_of_concreteOn_ops liftE_noExecOpLoop nine_ell_le_of_ramWidthOK
  noExecOpLoop)
open HaltedCompNativeChain (PreRelPaused
  RAMPhaseMPrimCountAt answersIn_restrictHonest_comp phaseOKG_mono_rel
  phaseOKG_support_of_answersIn phaseOK_support_of_answersIn ramPhaseHaltsAt_mono
  ramPhaseHaltsAt_of_stepAt)
open HaltedCompPureKit (compFullEMFInst
  compTwoOpsInst compXB_exactX_on prefixLiftAnsPred_active_finite
  redsHalted_prefixRed_unlifted_costs_le)
open HaltedCompiledInst (
  eval1_prefixWire_eq_eval1Kernel eval2_prefixWire_eq_eval2Kernel exists_joint_run'_of_coup_implA
  haltedPurePrefixRed2Sat_stateDflt)
open HaltedInst (e2eTargetGameCodecSat
  e2eTargetGameCodecSat_qenc_inl haltedPurePrefixRed2Sat nInst_succ_le_two_pow_of_ramWidthOK
  withCodec2Sat)
open HaltedKindEarlyHalt (QueryCodeCleanOn
  concreteCompileComp_cleanAtL_on)
open HaltedKindPhaseHalt (WCost
  decode_sum_head_false_isLeft ramMPrimCountAt_of_wCost wCost_mono wCost_simulateQ_wireIso)
open HaltedKindPhaseWords (
  packBits_length_le_wordsFor qBufWD qBufWE_imp_qBufWD ramMPrimWordsAt_of_wCost_canonD
  wordsFor_mono_w)
open HaltedNativeHolesInst (
  PrefixLiftQueryCodecSpec TwoUncoveredInlineOps eight_ell_add_1024_le_sessionIOBound
  extraTblOfTwoOps extraTblOfTwoOps_len extraTblOfTwoOps_ok extraTblOfTwoOps_req extraTblOfTwoOps_w
  nine_ell_add_23_le_sessionIOBound)
open HaltedPCCapsChain (MidRelQPausedT
  eval1Kernel_coup_phases_kind_pausedT eval2Kernel_eq_phases_kind_pausedT)
open HaltedPhaseWrappers (
  bhAnsBudgetTight_le_sessionIOBound compNatFB compNatHB compNatTDC compNatTDF compNatTDI
  compNatTDR compNatTSC compNatTSF compNatTSI compNat_inOK compNat_layoutOK_of_req_le
  compNat_sR_fits_w desSerOKG_mono_gsupp encode_bhG_range_le_of_shortAnsAt
  two_pow_28_le_sessionIOBound)
open HaltedPrefixAnsOK (
  bhAns_of_prefixHandleAnsPost prefixQTot two_qTot_add_four_lt_two_pow_sub_32_of_modelRAMWidthOK)
open HaltedPrefixCompQFit (
  haltedPrefixGuarded_stage1_compQFit haltedPrefixGuarded_stage2_compQFit)
open HaltedPrefixGuardedClose (guardedRC2Of
  guardedTDS guardedTSO guardedTSP guardedTSR guarded_XS1_XS2_roQuery_le
  guarded_handlePost_ser_time_le guarded_roQuery_compCostAtL_le
  haltedPurePrefixRed2Guarded_init_cd_res_cost_le
  haltedPurePrefixRed2Guarded_tight_size_and_nodes_le)
open HaltedPrefixGuardedDefs (guardPurePrefixRed2
  haltedPurePrefixRed2Guarded haltedPurePrefixRed2Guarded_opSize_le_cap
  haltedPurePrefixRed2Guarded_perKind_cost_le haltedPurePrefixRed2Guarded_queriesIn_active
  haltedPurePrefixRed2Guarded_totalCost_le qEncBundle32OkPureE)
open HaltedPrefixGuardedInit (
  PrefixResumeInvOKFor guarded_resume_reach2_and_ansPost_with_inv)
open HaltedPrefixGuardedQb.Internal (
  isQueryBoundP_simulateQ_of_imp isQueryBoundP_single_query)
open HaltedPrefixGuardedSat (GuardedPreAnsFor
  PrefixReach1Inv PrefixReach2Inv PrefixReachPInv)
open HaltedPrefixGuardedSim (
  haltedPrefixGuardedKernel_qb_and_joint)
open HaltedPrefixPhaseHalt (InvN_mono_Δ InvPQT_mono_Δ
  compFin2_dsFin_touched_add haltedPurePrefixRed2Sat_queriesIn_isPow8Tag isPow8Tag
  phase_clean_wCost_dom phases_halt_of_desSerOK_and_touched_gen prefixLiftQueryCode_cleanOn
  prefixNoSessQDom prefixStage2QDom wireAnsOk)
open HaltedPrefixPhaseSem (PrefixCanonicalInv
  PrefixCanonicalPreInv drvFlipPres_canonicalInv guardedPreAns_closed
  prefixAnsOKWithInv_and_ex_honest)
open HaltedPrefixPreClosed (
  qStart_le_two_pow_32_add_prefixQTot_succ)
open HaltedPrefixReachSplit (PausedT
  prefixReachP_iff)
open HaltedPrefixSOKD (PrefixExecSigmaTy
  bhQueryDes_desOK_tight bhQueryTightTD bhRespPairSer_time_tight48_sm compHandle_dsPost_tight
  haltedPurePrefixRed2Sat_sigma_eq prefixRC2_stepFuel_bounds prefix_XC_le prefix_XI_eq_zero
  prefix_XR_eq_zero)
open HaltedPrefixSmSem (
  mem_gsupp_prefixHonestAnsPred_of_support_restrictHonest mprimGuardOn_prefixLiftAnsPred
  prefixHonestAnsPred two_prefixQTot_add_two_le_144)
open HaltedQueryCodecInst (hwFour
  prefixLiftQueryCodecSpecInst ptWidth_eq_and_le)
open HaltedTouchedClose (
  compFullEMF_twoOps_extOKOnT_cap_aEnc extraTblOfTwoOps_twoUncoveredInlineOps97_OKT
  prefixLiftExtCodeC_extOKCHaltOn prefixLiftShortAns_of_wireShortAns prefixLiftWireShortAns)
open Inst1 (hwPos modelTblOK_modelRawTbl)
open Inst2 (ExtraPureMFTblOK
  bridgeCompatJ_prefixLift₁ bridgeCompatJ_prefixLift₂ e2eActiveTag e2eSessionReSampFn
  e2eSessionTargetIfaceR isNonHmacE2EOp liftPureRed2 prefixLiftIface prefixSampCode prefixWireBij)
open ModelSessLeafLink (MPrimSessHonest
  RAMStage1ChainHaltsOrAbortByKind RAMStage1ChainHonestRespPred RAMStage1LoopHaltsOrAbortByKind
  RAMStage1LoopHonestRespPred RAMStage2PostLoopHaltsOrAbortByKind RAMStage2PostLoopHonestRespPred
  SessHonestAns modelSessChalPreds)
open PureifyOps (compFullEMF
  compFullEMF_extOKOn_cap compOpSizeCap compUnInl compUnInl_eval)
open Form1.CompositionCodecsLawful (lawful_prefixWire_domain)
open Form1.HeadlineSmallObligations (handlerFuels_le_of_totalTime)
open Form1.KindBudgetRAM (hio_of_scaled)
open Form1.KindFuel (phaseOKG_mono ramKindBudget2_two withKindFuels2)
open Form1.KindFuelSim2 (ramTwoStageTotalTime_withKindFuels2)
open Form1.KindHandle (phaseOKG_of_genOKCF)
open Form1.LiftModelCaps (fwdU_withOpQ_isQueryBoundP_zero
  liftC_queries_wOp_le_cost wOp)
open Form1.Pqxdh.PhaseQueriesLe (shortAnsAt_wireIso_iff)
open Form1.Pqxdh.PqCanonExecBridge (supportAnsAt_eq_supportWhere)
open Form1.Pqxdh.UnboundedAssembly (AdvGameBounded isGameKind
  isQueryBoundP_min restrictHonest)
open Form1.RestrictSupport (mem_supportWhere_bind supportWhere
  supportWhere_pure)
open WordRAM.Native.PqLay (aEnc)
open WordRAM.Native.PqPhaseCodec (NatWidthOK)
open WordRAM.Native.PqPhaseLaySer (nativeWire_decodeOut_encode)
open WordRAM.Native.SessQuerySer (sEnc_eq_aEnc)
open WordRAM.RamLib.Spec (BlockAt)
open WordRAM.Session.AutoSessBankedCore (wCost_of_compXB_div)
open WordRAM.Session.LiftCompile (wireBridgeT wireBridgeT_toQueryImpl)
open WordRAM.Session.LiftCompileJ (compileRed2B_totalTime_le)
open WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open WordRAM.Session.WireBijIso (WireIso.ofBij)
open WordRAM.Session.WireTransport (WireIso eval1_transport eval2_transport
  ramRunWithin_transport)

public section

local notation "bEnc" => BitCodec.encode
local notation "mN" => RAMMacros.none
local notation "WCh(" ℓ ", " Pt ")" => MPrimG ℓ Pt + SessG ℓ
local notation "ACh(" ℓ ", " nAns ", " Pt ")" => ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
local notation "PfxIf" => prefixLiftIface
local notation "PfxS" => PrefixExecSigmaTy
local notation "PfxCd(" S ", " ℓ ", " Pt ", " w ")" => e2eTargetGameCodecSat S ℓ Pt w
local notation "PfxC(" ℓ ", " Pt ", " MP ", " w ", " hw0 ")" => Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
local notation "aPO(" ℓ ", " Pt ")" => atomicPureOps ℓ Pt
local notation "sE(" ℓ ", " Pt ")" => @sEnc (atomicSig ℓ Pt) _
local notation "PfxQDR(" qStart ", " qs ")" => ∑ i ∈ Finset.range qStart, qs i
local notation "PfxQInst(" qStart ", " qs ")" => Finset.sup (Finset.range qStart) qs
local notation "PfxQTot(" b ", " qStart ", " qs ")" => QueryBudget.q_total b + qStart + PfxQDR(qStart, qs)
local notation "PfxNIO(" ℓ ", " qep ", " n ")" => sessionIOBound ℓ qep n
local notation "PfxQCS(" ℓ ", " qep ", " w ", " n ", " MP ", " hWin ", " hLaw ", " hPtW ", " hP ", " hSpqr ")" =>
  prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
local notation "PfxRpG(" S ", " ℓ ", " MP ", " qep ", " w ", " hWin ", " b ", " qStart ", " qs ", " k ")" =>
  haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart (PfxQDR(qStart, qs)) (PfxQInst(qStart, qs)) k
local notation "PfxEC(" ℓ ", " Pt ", " MP ", " w ", " hWin ", " qc ")" =>
  concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qc
local notation "PfxWOK(" S ", " ℓ ", " qep ", " b ", " qStart ", " qs ", " w ", " n ")" =>
  RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs (PfxNIO(ℓ, qep, n)) +
    modelRAMTimeByKind S ℓ qep b qStart qs (PfxNIO(ℓ, qep, n)))) (PfxNIO(ℓ, qep, n))
local notation "PfxPack4(" W ", " w ", " p ", " t ", " qM ", " wM ", " S_R ", " ansW ", " memOK ", " qBuf ", " post ", " snap ", " bs ")" =>
  (∃ Q ≤ t, RAMPhaseHaltsStepAt W w p t Q S_R ansW memOK post snap bs) ∧
  RAMPhaseMPrimCountAt W w p t qM ansW snap bs ∧
  RAMPhaseMPrimWordsAt W w p t wM ansW snap bs ∧
  RAMPhaseCanonQueriesWhere W w qBuf p t ansW snap bs

local instance instBitCodecBhRangeLocal {S : Setup} {ℓ : ℕ} (t : (BhG S ℓ).Domain) :
    BitCodec ((BhG S ℓ).Range t) :=
  OracleRangeCodec.codec t

/-! ## §1. Public API: `WCost` Division, Query-Buffer Predicates, Unified 2-Stage Chain, & Closer Types -/

theorem div_sub_le_sub_div {B W k : ℕ} (h : W ≤ B) :
    (B - W) / k ≤ B / k - W / k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · refine Nat.le_sub_of_add_le ?_
    rw [Nat.le_div_iff_mul_le hk, Nat.add_mul]
    calc (B - W) / k * k + W / k * k
        ≤ (B - W) + W := Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
      _ = B := Nat.sub_add_cancel h

/-- Scaling query weights and total budget by `/ k` preserves `WCost` along every execution tree. -/
theorem wCost_div {ι : Type} {spec : OracleSpec ι}
    (Ok : ∀ q : spec.Domain, spec.Range q → Prop)
    (wt : spec.Domain → ℕ) (k : ℕ) {α : Type} (oa : OracleComp (unifSpec + spec) α) :
    ∀ B, WCost Ok wt oa B → WCost Ok (fun q => wt q / k) oa (B / k) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _; simp [WCost]
  | query_bind t mx ih =>
    intro B h
    simp only [WCost, construct_query_bind] at h ⊢
    rcases t with u | q
    · exact fun v => ih v B (h v)
    · exact ⟨Nat.div_le_div_right h.1, fun y hy =>
        wCost_mono (ih y (B - wt q) (h.2 y hy)) (div_sub_le_sub_div h.1)⟩

/-- Exact Stage-1 query-buffer predicate matching `flatR2QBufOK Pt ℓ nIO (fun _ => True) false`. -/
@[expose] def flatPrefixQBufOK1 (Pt : Type) [BitCodec Pt] (ℓ : ℕ)
    (_rawLen : ℕ) (bs : List Bool) : Prop :=
  ∃ pq : (MPrimG ℓ Pt).Domain, bs = bEnc (.inl pq : (WCh(ℓ, Pt)).Domain)

/-- Exact Stage-2 query-buffer predicate matching `flatR2QBufOK Pt ℓ nIO (fun _ => True) true`. -/
@[expose] def flatPrefixQBufOK2 (Pt : Type) [BitCodec Pt] (ℓ nIO : ℕ)
    (rawLen : ℕ) (bs : List Bool) : Prop :=
  (∃ pq : (MPrimG ℓ Pt).Domain, bs = bEnc (.inl pq : (WCh(ℓ, Pt)).Domain)) ∨
  (∃ sq : (SessG ℓ).Domain, (bEnc sq).length ≤ nIO ∧
    rawLen = (bEnc sq).length + 1 ∧ bs = bEnc (.inr sq : (WCh(ℓ, Pt)).Domain))

/-- Parameterized Stage-2 post-loop cumulative resource certificate unifying word & count chains. -/
@[expose] def PrefixStage2PostAccWithin {Pt : Type} [BitCodec Pt]
    (PhaseAt : ∀ {r : ℕ}, RAMProgram r → ℕ → ℕ → RAMSnapshot r → List Bool → Prop)
    (S : Setup) (ℓ w nIO nAns : ℕ) (x₂ : Bool) (R : TwoStageRAMTransducer) :
    ℕ → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop
  | 0, _, _, B_rem, snap =>
      ∀ b_out : Bool, ∃ bF : ℕ, bF ≤ B_rem ∧
        PhaseAt R.finishP R.tFin bF snap (bEnc b_out ++ bEnc x₂)
  | fuel + 1, c0, c1, B_rem, snap =>
      (∀ b_out : Bool, ∃ bF : ℕ, bF ≤ B_rem ∧
        PhaseAt R.finishP R.tFin bF snap (bEnc b_out ++ bEnc x₂)) ∧
      (∀ gq : (BhG S ℓ).Domain, (bEnc gq).length ≤ nIO →
        (if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0) →
        let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
        let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
        let tO := stepFuel w R.tPost R.tPostK (prefixWire S ℓ Pt).game gq
        ∃ bO : ℕ, bO ≤ B_rem ∧ PhaseAt R.handlePostP tO bO snap (bEnc gq) ∧
          ∀ p ∈ supportAnsAt (spec := WCh(ℓ, Pt)) (ACh(ℓ, nAns, Pt))
              (evalRAMPhase (spec := WCh(ℓ, Pt)) w mN R.handlePostP tO snap (bEnc gq)),
            p.1 ≠ [] →
              PrefixStage2PostAccWithin (Pt := Pt) PhaseAt S ℓ w nIO nAns x₂ R fuel c0' c1' (B_rem - bO) p.2)

/-- Parameterized Stage-2 paused `R.resumeP` + `PrefixStage2PostAccWithin` certificate. -/
@[expose] def PrefixStage2PausedAccWithin {Pt : Type} [BitCodec Pt]
    (PhaseAt : ∀ {r : ℕ}, RAMProgram r → ℕ → ℕ → RAMSnapshot r → List Bool → Prop)
    (S : Setup) (ℓ w nIO nAns qFuel₂ c0 c1 B_rem : ℕ)
    (R : TwoStageRAMTransducer) (snap : RAMSnapshot R.r) : Prop :=
  ∀ x₂ : Bool, ∃ bRes : ℕ, bRes ≤ B_rem ∧ PhaseAt R.resumeP R.tRes bRes snap (bEnc x₂) ∧
    ∀ p₁ ∈ supportAnsAt (spec := WCh(ℓ, Pt)) (ACh(ℓ, nAns, Pt))
        (evalRAMPhase (spec := WCh(ℓ, Pt)) w mN R.resumeP R.tRes snap (bEnc x₂)),
      p₁.1 ≠ [] →
        PrefixStage2PostAccWithin (Pt := Pt) PhaseAt S ℓ w nIO nAns x₂ R qFuel₂ c0 c1 (B_rem - bRes) p₁.2

/-- Parameterized Stage-1 + Stage-2 cumulative resource loop certificate. -/
@[expose] def PrefixStage1LoopAccWithin {Pt : Type} [BitCodec Pt]
    (PhaseAt : ∀ {r : ℕ}, RAMProgram r → ℕ → ℕ → RAMSnapshot r → List Bool → Prop)
    (S : Setup) (ℓ w nIO nAns qFuel₂ : ℕ) (R : TwoStageRAMTransducer) :
    ℕ → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop
  | 0, _, _, B_rem, snap =>
      ∀ b_out : Bool, ∃ bCD : ℕ, bCD ≤ B_rem ∧ PhaseAt R.chDoneP R.tCD bCD snap (bEnc b_out) ∧
        ∀ p ∈ supportAnsAt (spec := WCh(ℓ, Pt)) (ACh(ℓ, nAns, Pt))
            (evalRAMPhase (spec := WCh(ℓ, Pt)) w mN R.chDoneP R.tCD snap (bEnc b_out)),
          ∀ x₂ : Bool, ∃ bF : ℕ, bF ≤ B_rem - bCD ∧
            PhaseAt R.finishP R.tFin bF p.2 (bEnc b_out ++ bEnc x₂)
  | fuel + 1, c0, c1, B_rem, snap =>
      (∀ b_out : Bool, ∃ bCD : ℕ, bCD ≤ B_rem ∧ PhaseAt R.chDoneP R.tCD bCD snap (bEnc b_out) ∧
        ∀ p ∈ supportAnsAt (spec := WCh(ℓ, Pt)) (ACh(ℓ, nAns, Pt))
            (evalRAMPhase (spec := WCh(ℓ, Pt)) w mN R.chDoneP R.tCD snap (bEnc b_out)),
          ∀ x₂ : Bool, ∃ bF : ℕ, bF ≤ B_rem - bCD ∧
            PhaseAt R.finishP R.tFin bF p.2 (bEnc b_out ++ bEnc x₂)) ∧
      (∀ gq : (BhG S ℓ).Domain, (bEnc gq).length ≤ nIO →
        (if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0) →
        let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
        let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
        let tPre := stepFuel w R.tPre R.tPreK (prefixWire S ℓ Pt).game gq
        ∃ bPre : ℕ, bPre ≤ B_rem ∧ PhaseAt R.handlePreP tPre bPre snap (bEnc gq) ∧
          ∀ p ∈ supportAnsAt (spec := WCh(ℓ, Pt)) (ACh(ℓ, nAns, Pt))
              (evalRAMPhase (spec := WCh(ℓ, Pt)) w mN R.handlePreP tPre snap (bEnc gq)),
            match p.1 with
            | true :: _ => PrefixStage2PausedAccWithin (Pt := Pt) PhaseAt S ℓ w nIO nAns qFuel₂ c0' c1'
                (B_rem - bPre) R p.2
            | false :: _ => PrefixStage1LoopAccWithin (Pt := Pt) PhaseAt S ℓ w nIO nAns qFuel₂ R fuel c0' c1' (B_rem - bPre) p.2
            | [] => True)

/-- Parameterized full 2-stage cumulative resource chain certificate. -/
@[expose] def PrefixAccChainWithin {Pt : Type} [BitCodec Pt]
    (PhaseAt : ∀ {r : ℕ}, RAMProgram r → ℕ → ℕ → RAMSnapshot r → List Bool → Prop)
    (S : Setup) (ℓ w nIO nAns qFuel₁ qFuel₂ cnt0 cnt1 B_R : ℕ) (R : TwoStageRAMTransducer) : Prop :=
  ∃ bI : ℕ, bI ≤ B_R ∧ PhaseAt R.initP R.tInit bI (RAMSnapshot.empty R.r) (bEnc ()) ∧
    ∀ p ∈ supportAnsAt (spec := WCh(ℓ, Pt)) (ACh(ℓ, nAns, Pt))
        (evalRAMPhase (spec := WCh(ℓ, Pt)) w mN R.initP R.tInit (RAMSnapshot.empty R.r) (bEnc ())),
      PrefixStage1LoopAccWithin (Pt := Pt) PhaseAt S ℓ w nIO nAns qFuel₂ R qFuel₁ cnt0 cnt1 (B_R - bI) p.2

/-- Word-chain instance of `PrefixAccChainWithin`. -/
@[expose] def PrefixChainWithin {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO nAns qFuel₁ qFuel₂ cnt0 cnt1 W_R : ℕ) (R : TwoStageRAMTransducer) : Prop :=
  PrefixAccChainWithin (Pt := Pt)
    (fun p t b snap bs => RAMPhaseMPrimWordsAt (WCh(ℓ, Pt)) w p t b (ACh(ℓ, nAns, Pt)) snap bs)
    S ℓ w nIO nAns qFuel₁ qFuel₂ cnt0 cnt1 W_R R

/-- Count-chain instance of `PrefixAccChainWithin`. -/
@[expose] def PrefixCountChainWithin {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO nAns qFuel₁ qFuel₂ cnt0 cnt1 Q_R : ℕ) (R : TwoStageRAMTransducer) : Prop :=
  PrefixAccChainWithin (Pt := Pt)
    (fun p t b snap bs => RAMPhaseMPrimCountAt (WCh(ℓ, Pt)) w p t b (ACh(ℓ, nAns, Pt)) snap bs)
    S ℓ w nIO nAns qFuel₁ qFuel₂ cnt0 cnt1 Q_R R

/-- Honest Stage-1 pause output-length & `bhAnsBudgetTight` (`2 ^ 17`) certificate along `MPrimSessHonest ℓ`. -/
@[expose] def PrefixStage1LoopHonestPauseOK {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO : ℕ) (R : TwoStageRAMTransducer) : ℕ → RAMSnapshot R.r → Prop
  | 0, _ => True
  | fuel + 1, snap =>
      ∀ t : (BhG S ℓ).Domain, (bEnc t).length ≤ nIO →
        ∀ p ∈ support (simulateQ (restrictHonest (MPrimSessHonest ℓ))
            (evalRAMPhase (spec := WCh(ℓ, Pt)) w mN R.handlePreP
              (stepFuel w R.tPre R.tPreK (prefixWire S ℓ Pt).game t) snap (bEnc t))),
          match p.1 with
          | true :: chBits => bhAnsBudgetTight S ℓ t = 2 ^ 17 ∧ chBits.length = 768
          | false :: _ => PrefixStage1LoopHonestPauseOK (Pt := Pt) S ℓ w nIO R fuel p.2
          | [] => False

/-- Entry-to-Stage-1 honest pause certificate (`PrefixChainHonestPauseOK`). -/
@[expose] def PrefixChainHonestPauseOK {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO qFuel₁ : ℕ) (R : TwoStageRAMTransducer) : Prop :=
  ∀ p₀ ∈ support (simulateQ (restrictHonest (MPrimSessHonest ℓ))
      (evalRAMPhase (spec := WCh(ℓ, Pt)) w mN R.initP R.tInit (RAMSnapshot.empty R.r) (bEnc ()))),
    PrefixStage1LoopHonestPauseOK (Pt := Pt) S ℓ w nIO R qFuel₁ p₀.2

/-- Direct 6-phase `RAMPhaseHaltsStepAt` + `RAMPhaseMPrimCountAt` + `RAMPhaseMPrimWordsAt` +
`RAMPhaseCanonQueriesWhere` pack for `R : TwoStageRAMTransducer`. -/
structure PrefixFlatPhasePack {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO nAns qTot S_R Q_R W_R : ℕ) (counts : Fin 2 → ℕ)
    (R : TwoStageRAMTransducer) : Type where
  Inv1 : ℕ → RAMSnapshot R.r → Prop
  InvPau : (BhG S ℓ).Domain → RAMSnapshot R.r → Prop
  Inv2 : ℕ → RAMSnapshot R.r → Prop
  qI : ℕ
  qC : ℕ
  qR : ℕ
  qF : ℕ
  qPreM : Fin 2 → ℕ
  qPostM : Fin 2 → ℕ
  wI : ℕ
  wC : ℕ
  wR : ℕ
  wF : ℕ
  wPreM : Fin 2 → ℕ
  wPostM : Fin 2 → ℕ
  hQSum :
    (qI + qTot * max (qPreM 0) (qPreM 1) + max qC (qR + qTot * max (qPostM 0) (qPostM 1)) + qF ≤ Q_R) ∨
    (qI + counts 0 * max (qPreM 0) (qPostM 0) + counts 1 * max (qPreM 1) (qPostM 1) + max qC qR + qF ≤ Q_R)
  hWSum :
    wI + counts 0 * max (wPreM 0) (wPostM 0) + counts 1 * max (wPreM 1) (wPostM 1) + max wC wR + wF ≤ W_R
  hInit :
    PfxPack4(WCh(ℓ, Pt), w, R.initP, R.tInit, qI, wI, S_R, ACh(ℓ, nAns, Pt), (fun s => ∀ a ∈ s, a < S_R),
      flatPrefixQBufOK1 Pt ℓ, (fun _ snap₀ => Inv1 qTot snap₀), RAMSnapshot.empty R.r, [])
  hPre : ∀ (m : ℕ) (snap : RAMSnapshot R.r) (gq : (BhG S ℓ).Domain),
    Inv1 (m + 1) snap → (bEnc gq).length ≤ nIO →
    let ki := bhQueryKind gq
    let tPre := stepFuel w R.tPre R.tPreK (prefixWire S ℓ Pt).game gq
    PfxPack4(WCh(ℓ, Pt), w, R.handlePreP, tPre, qPreM ki, wPreM ki, S_R, ACh(ℓ, nAns, Pt),
      (fun s => ∀ a ∈ s, a < S_R), flatPrefixQBufOK1 Pt ℓ,
      (fun outBits snap' => match outBits with
        | true :: chBits => (∃ ctx remC, BitCodec.decode (α := PrefixCtx) chBits = some (ctx, remC)) ∧ InvPau gq snap'
        | false :: respBits => respBits = bEnc ((prefixWire S ℓ Pt).game.decR gq respBits) ∧
            Inv1 m snap' ∧ respBits.length ≤ bhAnsBudgetTight S ℓ gq
        | [] => True), snap, bEnc gq)
  hCD : ∀ (m : ℕ) (snap : RAMSnapshot R.r) (bOut : Bool), Inv1 m snap →
    PfxPack4(WCh(ℓ, Pt), w, R.chDoneP, R.tCD, qC, wC, S_R, ACh(ℓ, nAns, Pt),
      (fun s => ∀ a ∈ s, a < S_R), flatPrefixQBufOK1 Pt ℓ,
      (fun chBits snap' => (∃ ctx remC, BitCodec.decode (α := PrefixCtx) chBits = some (ctx, remC)) ∧ Inv2 qTot snap'),
      snap, [bOut])
  hRes : ∀ (gq : (BhG S ℓ).Domain) (snap : RAMSnapshot R.r) (x₂ : Bool), InvPau gq snap →
    PfxPack4(WCh(ℓ, Pt), w, R.resumeP, R.tRes, qR, wR, S_R, ACh(ℓ, nAns, Pt),
      (fun s => ∀ a ∈ s, a < S_R), flatPrefixQBufOK2 Pt ℓ nIO,
      (fun respBits snap₁ => respBits = [] ∨
        (respBits = bEnc ((prefixWire S ℓ Pt).game.decR gq respBits) ∧
          Inv2 qTot snap₁ ∧ respBits.length ≤ bhAnsBudgetTight S ℓ gq)), snap, [x₂])
  hPost : ∀ (m : ℕ) (snap : RAMSnapshot R.r) (gq : (BhG S ℓ).Domain),
    Inv2 (m + 1) snap → (bEnc gq).length ≤ nIO →
    let ki := bhQueryKind gq
    let tPost := stepFuel w R.tPost R.tPostK (prefixWire S ℓ Pt).game gq
    PfxPack4(WCh(ℓ, Pt), w, R.handlePostP, tPost, qPostM ki, wPostM ki, S_R, ACh(ℓ, nAns, Pt),
      (fun s => ∀ a ∈ s, a < S_R), flatPrefixQBufOK2 Pt ℓ nIO,
      (fun respBits snap' => respBits = [] ∨
        (respBits = bEnc ((prefixWire S ℓ Pt).game.decR gq respBits) ∧
          Inv2 m snap' ∧ (isBhDlOrIj gq → respBits.length ≤ 8 * ℓ + 1024))), snap, bEnc gq)
  hFin : ∀ (m : ℕ) (snap : RAMSnapshot R.r) (bOut x₂ : Bool), Inv2 m snap →
    PfxPack4(WCh(ℓ, Pt), w, R.finishP, R.tFin, qF, wF, S_R, ACh(ℓ, nAns, Pt),
      (fun s => ∀ a ∈ s, a < S_R), flatPrefixQBufOK2 Pt ℓ nIO, (fun _ _ => True), snap, [bOut, x₂])

@[expose] def PrefixReachTightGenFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (PfxIf ℓ Pt MP w hw0)) (qTot : ℕ)
    (Reach1 : ℕ → (PfxS S ℓ Pt).denote → Prop)
    (ReachP : (BhG S ℓ).Domain → Option ℕ → (PfxS S ℓ Pt).denote → Prop)
    (Reach2 : ℕ → (PfxS S ℓ Pt).denote → Prop)
    (cInit : PfxC(ℓ, Pt, MP, w, hw0) [.unit] (.prod .unit (PfxS S ℓ Pt)))
    (cPre : PfxC(ℓ, Pt, MP, w, hw0) [PfxS S ℓ Pt, PfxCd(S, ℓ, Pt, w).Q]
      (.sum (.prod PfxCd(S, ℓ, Pt, w).R (PfxS S ℓ Pt))
        (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt .nat) (PfxS S ℓ Pt)))))
    (cRes : PfxC(ℓ, Pt, MP, w, hw0) [PfxS S ℓ Pt, .opt .nat, .bool] (.prod PfxCd(S, ℓ, Pt, w).R (PfxS S ℓ Pt)))
    (cPost : PfxC(ℓ, Pt, MP, w, hw0) [PfxS S ℓ Pt, PfxCd(S, ℓ, Pt, w).Q] (.prod PfxCd(S, ℓ, Pt, w).R (PfxS S ℓ Pt))) : Prop :=
  let J := PfxIf ℓ Pt MP w hw0; let Cd := PfxCd(S, ℓ, Pt, w)
  (∀ v ∈ gsupp J A (wireEval cInit (.cons () .nil)), Reach1 qTot v.2) ∧
  (∀ m s, m < qTot → Reach1 (m + 1) s → ∀ t, (bEnc t).length ≤ nIO →
    ∀ v ∈ gsupp J A (wireEval cPre (.cons s (.cons (Cd.qenc t) .nil))),
      Sum.elim (fun u => Reach1 m u.2) (fun u => ReachP t u.2.1 u.2.2) v) ∧
  (∀ m s, m ≤ qTot → Reach1 m s → Reach2 qTot s) ∧
  (∀ t pv s, PausedT t → (bEnc t).length ≤ nIO → ReachP t pv s → ∀ y : Bool,
    ∀ v ∈ gsupp J A (wireEval cRes (.cons s (.cons pv (.cons y .nil)))), Reach2 qTot v.2) ∧
  (∀ m s, m < qTot → Reach2 (m + 1) s → ∀ t, (bEnc t).length ≤ nIO →
    ∀ v ∈ gsupp J A (wireEval cPost (.cons s (.cons (Cd.qenc t) .nil))), Reach2 m v.2)

@[expose] def PrefixFits6TightFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (PfxIf ℓ Pt MP w hw0)) (qTot : ℕ)
    (Reach1 : ℕ → (PfxS S ℓ Pt).denote → Prop)
    (ReachP : (BhG S ℓ).Domain → Option ℕ → (PfxS S ℓ Pt).denote → Prop)
    (Reach2 : ℕ → (PfxS S ℓ Pt).denote → Prop)
    (cInit : PfxC(ℓ, Pt, MP, w, hw0) [.unit] (.prod .unit (PfxS S ℓ Pt)))
    (cPre : PfxC(ℓ, Pt, MP, w, hw0) [PfxS S ℓ Pt, PfxCd(S, ℓ, Pt, w).Q]
      (.sum (.prod PfxCd(S, ℓ, Pt, w).R (PfxS S ℓ Pt))
        (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt .nat) (PfxS S ℓ Pt)))))
    (cCd : PfxC(ℓ, Pt, MP, w, hw0) [PfxS S ℓ Pt, .bool] (prefixCtxT (ℓ := ℓ) (Pt := Pt)))
    (cRes : PfxC(ℓ, Pt, MP, w, hw0) [PfxS S ℓ Pt, .opt .nat, .bool] (.prod PfxCd(S, ℓ, Pt, w).R (PfxS S ℓ Pt)))
    (cPost : PfxC(ℓ, Pt, MP, w, hw0) [PfxS S ℓ Pt, PfxCd(S, ℓ, Pt, w).Q] (.prod PfxCd(S, ℓ, Pt, w).R (PfxS S ℓ Pt)))
    (cFin : PfxC(ℓ, Pt, MP, w, hw0) [PfxS S ℓ Pt, .bool, .bool] .bool) : Prop :=
  let Cd := PfxCd(S, ℓ, Pt, w)
  compFitsW w (sE(ℓ, Pt)) A cInit (.cons () .nil) ∧
  (∀ m t s, (bEnc t).length ≤ nIO → m < qTot → Reach1 (m + 1) s →
    compFitsW w (sE(ℓ, Pt)) A cPre (.cons s (.cons (Cd.qenc t) .nil))) ∧
  (∀ m s (bOut : Bool), m ≤ qTot → Reach1 m s →
    compFitsW w (sE(ℓ, Pt)) A cCd (.cons s (.cons bOut .nil))) ∧
  (∀ t pv s (y : Bool), PausedT t → (bEnc t).length ≤ nIO → ReachP t pv s →
    compFitsW w (sE(ℓ, Pt)) A cRes (.cons s (.cons pv (.cons y .nil)))) ∧
  (∀ m t s, (bEnc t).length ≤ nIO → m < qTot → Reach2 (m + 1) s →
    compFitsW w (sE(ℓ, Pt)) A cPost (.cons s (.cons (Cd.qenc t) .nil))) ∧
  (∀ m s (bOut y : Bool), m ≤ qTot → Reach2 m s →
    compFitsW w (sE(ℓ, Pt)) A cFin (.cons s (.cons bOut (.cons y .nil))))

structure PrefixTrackATightProps {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (bEnc p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (Reach1 : ℕ → (PfxS S ℓ Pt).denote → Prop)
    (ReachP : (BhG S ℓ).Domain → Option ℕ → (PfxS S ℓ Pt).denote → Prop)
    (Reach2 : ℕ → (PfxS S ℓ Pt).denote → Prop) (B_orig cXF : ℕ) : Prop where
  hR1_canon :
    ∀ m s, Reach1 m s →
      PrefixReach1Inv S ℓ (PfxNIO(ℓ, qep, n)) b qStart (PfxQTot(b, qStart, qs))
        (PrefixCanonicalInv S ℓ b qStart) (PrefixCanonicalPreInv S ℓ b qStart k) m s
  hRP_canon :
    ∀ t pv s, ReachP t pv s →
      PrefixReachPInv S ℓ (PfxNIO(ℓ, qep, n)) b qStart (PfxQTot(b, qStart, qs))
        (PrefixCanonicalInv S ℓ b qStart) t pv s
  hR2_canon :
    ∀ m s, Reach2 m s →
      PrefixReach2Inv S ℓ (PfxNIO(ℓ, qep, n)) b qStart (PfxQTot(b, qStart, qs))
        (PrefixCanonicalInv S ℓ b qStart) m s
  hBudget : 2 * 35 * 123 + 2 * B_orig + cXF ≤ 65536
  reach_ok :
    let qcs := PfxQCS(ℓ, qep, w, n, MP, hWin, hLaw, hPtW, hP, hSpqr)
    let Rp' := PfxRpG(S, ℓ, MP, qep, w, hWin, b, qStart, qs, k)
    PrefixReachTightGenFor S ℓ MP w (PfxNIO(ℓ, qep, n)) (hwPos hWin) qcs.A
      (PfxQTot(b, qStart, qs)) Reach1 ReachP Reach2
      Rp'.init Rp'.handlePre Rp'.resume Rp'.handlePost
  fits :
    let qcs := PfxQCS(ℓ, qep, w, n, MP, hWin, hLaw, hPtW, hP, hSpqr)
    let Rp' := PfxRpG(S, ℓ, MP, qep, w, hWin, b, qStart, qs, k)
    PrefixFits6TightFor S ℓ MP w (PfxNIO(ℓ, qep, n)) (hwPos hWin) qcs.A
      (PfxQTot(b, qStart, qs)) Reach1 ReachP Reach2
      Rp'.init Rp'.handlePre Rp'.chDone Rp'.resume Rp'.handlePost Rp'.finish
  exactX_fin_le :
    let qcs := PfxQCS(ℓ, qep, w, n, MP, hWin, hLaw, hPtW, hP, hSpqr)
    let Rp' := PfxRpG(S, ℓ, MP, qep, w, hWin, b, qStart, qs, k)
    ∀ m s bOut (y : Bool), m ≤ PfxQTot(b, qStart, qs) → Reach2 m s →
      exactX qcs.A (compFullEMFInst ℓ Pt w hWin) (PfxEC(ℓ, Pt, MP, w, hWin, qcs.qc))
        Rp'.finish (.cons s (.cons bOut (.cons y .nil))) ≤
        cXF * min (bhE2ECostBudgetByKindN S b qStart (PfxQDR(qStart, qs)) (PfxQInst(qStart, qs)) qep ℓ)
          (bhE2ECostBudgetMin S b qStart (PfxQDR(qStart, qs)) (PfxQInst(qStart, qs)) qep ℓ)
  exactX_pre_online_le :
    let nIO := PfxNIO(ℓ, qep, n); let qcs := PfxQCS(ℓ, qep, w, n, MP, hWin, hLaw, hPtW, hP, hSpqr)
    let Rp' := PfxRpG(S, ℓ, MP, qep, w, hWin, b, qStart, qs, k)
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b
      qStart (PfxQDR(qStart, qs)) (PfxQInst(qStart, qs))).prefixRed k
    ∀ m t s, (bEnc t).length ≤ nIO → bhQueryKind t = 0 → m < PfxQTot(b, qStart, qs) → Reach1 (m + 1) s →
      exactX qcs.A (compFullEMFInst ℓ Pt w hWin) (PfxEC(ℓ, Pt, MP, w, hWin, qcs.qc))
        Rp'.handlePre (.cons s (.cons (PfxCd(S, ℓ, Pt, w).qenc t) .nil)) ≤
        B_orig * max R_orig.handlePre.cost R_orig.handlePost.cost + 486 * (nIO + 1)
  exactX_post_online_le :
    let nIO := PfxNIO(ℓ, qep, n); let qcs := PfxQCS(ℓ, qep, w, n, MP, hWin, hLaw, hPtW, hP, hSpqr)
    let Rp' := PfxRpG(S, ℓ, MP, qep, w, hWin, b, qStart, qs, k)
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b
      qStart (PfxQDR(qStart, qs)) (PfxQInst(qStart, qs))).prefixRed k
    ∀ m t s, (bEnc t).length ≤ nIO → bhQueryKind t = 0 → m < PfxQTot(b, qStart, qs) → Reach2 (m + 1) s →
      exactX qcs.A (compFullEMFInst ℓ Pt w hWin) (PfxEC(ℓ, Pt, MP, w, hWin, qcs.qc))
        Rp'.handlePost (.cons s (.cons (PfxCd(S, ℓ, Pt, w).qenc t) .nil)) ≤
        B_orig * max R_orig.handlePre.cost R_orig.handlePost.cost + 486 * (nIO + 1)

structure PrefixTrackATightObligations {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (bEnc p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) : Type where
  Reach1 : ℕ → (PfxS S ℓ Pt).denote → Prop
  ReachP : (BhG S ℓ).Domain → Option ℕ → (PfxS S ℓ Pt).denote → Prop
  Reach2 : ℕ → (PfxS S ℓ Pt).denote → Prop
  B_orig : ℕ
  cXF : ℕ
  props : PrefixTrackATightProps S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k Reach1 ReachP Reach2 B_orig cXF

abbrev PrefixTrackATightFam (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) : Type _ :=
  ∀ (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (bEnc p).length = k),
    SetupFits32 S →
    ∀ (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
      (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞)
      (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P),
      SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
    ∀ (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ),
      (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
    ∀ (w n : ℕ) (hWin : RAMWordWindow w), modelWireMin ≤ n → PfxWOK(S, ℓ, qep, b, qStart, qs, w, n) →
      ∀ k < qStart,
        PrefixTrackATightObligations S ℓ ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ qep w n hWin hLaw hPtW hP hSpqr b qStart qs k

abbrev PrefixTrackABTight {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {S : Setup} {ℓ : ℕ} (hTrackA : PrefixTrackATightFam Pt S ℓ) : Prop :=
  ∀ (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (bEnc p).length = k) (hS : SetupFits32 S)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞)
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    (hSess : SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (hqs : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (w n : ℕ) (hWin : RAMWordWindow w) (hnMin : modelWireMin ≤ n) (hW : PfxWOK(S, ℓ, qep, b, qStart, qs, w, n))
    (k : ℕ) (hk : k < qStart),
    let tr := hTrackA hLaw hPtW hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSess b qStart qs hqs w n hWin hnMin hW k hk
    tr.B_orig ≤ 22000 ∧ tr.cXF ≤ 2000

abbrev PrefixTrackADescTight (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) (P_desc : TwoStageRAMTransducer → Prop) : Prop :=
  ∀ (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (bEnc p).length = k) (_hS : SetupFits32 S)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞)
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    (_hSess : SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hWin : RAMWordWindow w)
    (_hW : PfxWOK(S, ℓ, qep, b, qStart, qs, w, n)) (k : ℕ) (_hk : k < qStart) (xP xO xF a₁ b₁ a₂ b₂ : ℕ),
    let MP_args : ModelPrimArgs ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let twoOps := compTwoOpsInst ℓ Pt w hWin
    let qcs := PfxQCS(ℓ, qep, w, n, MP_args, hWin, hLaw, hPtW, hP, hSpqr)
    let Rp' := PfxRpG(S, ℓ, MP_args, qep, w, hWin, b, qStart, qs, k)
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (O := aPO(ℓ, Pt)) (prefixSampCode ℓ Pt MP_args w (hwPos hWin)) qcs.qc
    let rc := guardedRC2Of S ℓ MP_args qep w n hWin Rp' twoOps qcs xP xO xF
    let R := withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂]
    R.descBits ≤ 2 ^ 50 ∧ P_desc R

/-- Flat-link-ready compiled `#67` (`prefixRedG`) transducer certificate. -/
@[expose] def CompiledHaltedPrefixFlatForNative {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) : Prop :=
  LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (bEnc p).length = k) → SetupFits32 S →
  ∀ (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞),
    CryptoWellFormedPrimitivesδ P → SpqrOutBounded P → SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
  ∀ (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ), (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
  ∀ (w n : ℕ) (hWin : RAMWordWindow w), modelWireMin ≤ n →
    let nAns := sessionGameAnsBound ℓ qep n; let nIO := sessionIOBound ℓ qep n
    RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs nIO + modelRAMTimeByKind S ℓ qep b qStart qs nIO)) nIO →
    let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR; let counts := bhKindCounts b qStart qDR
    let c := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ; let c_min := modelStepCostMin S ℓ qep b qStart qs
    let MP_args : ModelPrimArgs ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)
    let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
    letI : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec;
    ∀ k < qStart,
      ∃ (R : TwoStageRAMTransducer) (c_R1 c_R2 W_R_exec : ℕ),
        R.descBits ≤ 229691774 ∧ PrefRelocLinearOK R (2 ^ 28) ∧ R.r ≤ 252 ∧
        c_R1 ≤ 2 * c_min ∧ c_R2 ≤ 2 * c_min ∧
        PrefixChainWithin (Pt := Pt) S ℓ w nIO nAns qTot qTot (counts 0) (counts 1) W_R_exec R ∧
        PrefixCountChainWithin (Pt := Pt) S ℓ w nIO nAns qTot qTot (counts 0) (counts 1) (2 * c_min) R ∧
        (∃ (S_R T_unif T_split qInit qCD qRes qFin : ℕ) (qPreK qPostK : Fin 2 → ℕ),
          S_R ≤ 2 * (modelRAMTime S ℓ qep b qStart qs nIO + modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2 ∧
          2 * T_unif + 16 * (qInit + qTot * max (qPreK 0) (qPreK 1) + qCD + qRes + qTot * max (qPostK 0) (qPostK 1) + qFin) + 64 ≤
            3 * modelRAMTime S ℓ qep b qStart qs nIO + 2 ^ 17 * bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ ∧
          2 * T_split + 16 * (qInit + counts 0 * max (qPreK 0) (qPostK 0) + counts 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) + 64 ≤
            3 * modelRAMTimeByKind S ℓ qep b qStart qs nIO + 2 ^ 17 * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ ∧
          2 * min T_unif T_split + 16 * min
              (qInit + qTot * max (qPreK 0) (qPreK 1) + qCD + qRes + qTot * max (qPostK 0) (qPostK 1) + qFin)
              (qInit + counts 0 * max (qPreK 0) (qPostK 0) + counts 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) +
            600 * (2 * c_min + 2 * c_min) + 12 * W_R_exec + 64 ≤ 4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min ∧
          2 * T_split + 600 * (2 * c_min + 2 * c_min) + 12 * W_R_exec + 64 ≤ 4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min ∧
          R.tPre ≤ T_unif ∧ R.tPost ≤ T_unif ∧
          RAMTwoStageTotalTime R qTot T_unif ∧ RAMKindBudget2 R w nIO 2 counts T_split ∧
          RAMStage1ChainHaltsOrAbortByKind (prefixWire S ℓ Pt) R w mN 2 qTot qTot counts
            qInit qCD qRes qFin qPreK qPostK nIO nIO S_R ansChal ansChal (fun _ => True)
            (flatPrefixQBufOK1 Pt ℓ) (flatPrefixQBufOK2 Pt ℓ nIO) ∧
          Nonempty (PrefixFlatPhasePack (Pt := Pt) S ℓ w nIO nAns qTot S_R (2 * c_min) W_R_exec counts R)) ∧
        RAMStage1ChainHonestRespPred (prefixWire S ℓ Pt) R w mN 2 qTot qTot counts nIO
          (fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a)
          (fun _ => True) (fun _ _ => True) (MPrimSessHonest ℓ) (MPrimSessHonest ℓ) (fun _ => True) ∧
        PrefixChainHonestPauseOK (Pt := Pt) S ℓ w nIO qTot R ∧
        (∀ (oa : OracleComp (unifSpec + BhG S ℓ) Bool),
          BhTargetAdvPerInstanceBounded S oa b qStart qs →
            AdvGameBounded (prefixWire S ℓ Pt).game qTot counts nIO oa →
          (∀ j : Fin 2, IsQueryBoundP (simulateQ (restrictAnsPred (spec := WCh(ℓ, Pt)) (MPrimSessHonest ℓ))
              (R.eval1Kernel w mN (prefixWire S ℓ Pt) (fun _ => oa) () qTot))
            (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
              (![0, min c_R1 c] j)) ∧
          (∀ p ∈ support (simulateQ (restrictAnsPred (spec := WCh(ℓ, Pt)) (MPrimSessHonest ℓ))
                (R.eval1Kernel w mN (prefixWire S ℓ Pt) (fun _ => oa) () qTot)),
            ∀ (flip : Bool) (j : Fin 2), IsQueryBoundP (simulateQ (restrictAnsPred (spec := WCh(ℓ, Pt)) (MPrimSessHonest ℓ))
                (R.eval2Kernel w mN (prefixWire S ℓ Pt) p.2 flip qTot))
              (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
                (![qs k, min c_R2 c] j))) ∧
        (∀ (B_A : OracleComp (unifSpec + BhG S ℓ) Bool),
          BhTargetAdvPerInstanceBounded S B_A b qStart qs → AllGameQueriesFit nIO B_A →
          ∀ flip : Bool,
            let hw0 := pos_of_ramWordWindow hWin
            let oa_raw := stageOneAsProbComp (prefixStage1 MP_args w qTot c R B_A)
            let oa_rs := stageOneAsProbComp ((reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) (Re.prefixRed k)).eval1 (fun _ => B_A) () qTot false)
            ∃ J : ProbComp ((PrefixCtx × _) × (PrefixCtx × _)),
              Prod.fst <$> J =ᵈ oa_rs ∧ Prod.snd <$> J =ᵈ oa_raw ∧
              ∀ p ∈ support J, p.1.1 = p.2.1 ∧
                deqOnAnsPred (spec := SessG ℓ) (SessHonestAns ℓ)
                  ((reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) (Re.prefixRed k)).eval2 p.1.2 flip qTot false)
                  (prefixStage2 (S := S) MP_args w qTot c R p.2.2 flip))

end

local notation "bEnc" => BitCodec.encode
local notation "mN" => RAMMacros.none
local notation "Snap" => RAMSnapshot numRegs
local notation "eSnap" => RAMSnapshot.empty numRegs
local notation "CdSat(" S ", " ℓ ", " Pt ", " w ")" => e2eTargetGameCodecSat S ℓ Pt w
local notation "aPO(" ℓ ", " Pt ")" => atomicPureOps ℓ Pt
local notation "sE(" ℓ ", " Pt ")" => @sEnc (atomicSig ℓ Pt) _
local notation "PfxQDR(" qStart ", " qs ")" => ∑ i ∈ Finset.range qStart, qs i
local notation "PfxQInst(" qStart ", " qs ")" => Finset.sup (Finset.range qStart) qs
local notation "PfxQCS(" ℓ ", " qep ", " w ", " n ", " MP ", " hWin ", " hLaw ", " hPtW ", " hP ", " hSpqr ")" =>
  prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
local notation "PfxRpG(" S ", " ℓ ", " MP ", " qep ", " w ", " hWin ", " b ", " qStart ", " qs ", " k ")" =>
  haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart (PfxQDR(qStart, qs)) (PfxQInst(qStart, qs)) k

@[reducible] local instance instPrefixLiftDomCodecLocal {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {MP : ModelPrimArgs ℓ Pt}
    {hw0 : 0 < w} :
    BitCodec (Σ g : (prefixLiftIface ℓ Pt MP w hw0).Tag,
      ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote) :=
  (prefixWireBij ℓ Pt MP w hw0).domCodec

@[reducible] local instance instPrefixLiftPairCodecLocal {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {MP : ModelPrimArgs ℓ Pt}
    {hw0 : 0 < w} :
    BitCodec (Σ q : (Σ g : (prefixLiftIface ℓ Pt MP w hw0).Tag,
      ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote),
      (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Range q) :=
  (prefixWireBij ℓ Pt MP w hw0).pairCodec

private local instance instBitCodecBhRangePriv {S : Setup} {ℓ : ℕ} (t : (BhG S ℓ).Domain) :
    BitCodec ((BhG S ℓ).Range t) :=
  OracleRangeCodec.codec t

/-! ## §2. Private Shorthands, `WCost` Bridges, & Unified 1-Shot Phase Closers -/

private abbrev WChal (ℓ : ℕ) (Pt : Type) := MPrimG ℓ Pt + SessG ℓ

private abbrev AnsChal (ℓ nAns : ℕ) (Pt : Type) [BitCodec Pt] :=
  ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)

private abbrev PIf (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw0 : 0 < w) := prefixLiftIface ℓ Pt MP w hw0

private abbrev PA (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w nIO : ℕ) (hw0 : 0 < w) := prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO

private abbrev PQC (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ)
    (hw0 : 0 < w) (hw4 : 4 ≤ w) :=
  prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO

private abbrev BhAnsOK (w : ℕ) (S : Setup) (ℓ : ℕ) (t : (BhG S ℓ).Domain)
    (a : (BhG S ℓ).Range t) : Prop :=
  ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a

private abbrev QEnv {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {σ : Ty (atomicSig ℓ Pt)}
    (s : σ.denote) (t : (BhG S ℓ).Domain) : Env [σ, (CdSat(S, ℓ, Pt, w)).Q] :=
  .cons s (.cons ((CdSat(S, ℓ, Pt, w)).qenc t) .nil)

private abbrev RoQ {S : Setup} {ℓ : ℕ} (sec : _root_.SignalPqxdh.Bytes) : (BhG S ℓ).Domain :=
  .inl (.inl (.roQuery sec))

private abbrev PRed2 (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw0 : 0 < w) :=
  TwoStageCostedReduction (aPO(ℓ, Pt)) (PIf ℓ Pt MP w hw0)
    (BhG S ℓ) (CdSat(S, ℓ, Pt, w))
    .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool

private abbrev OpCap (ℓ : ℕ) (Pt : Type) :=
  fun o => (aPO(ℓ, Pt)).opSize o ≤ compOpSizeCap

private abbrev PRam (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (hw0 : 0 < w) (extraTbl : InlineTbl (aPO(ℓ, Pt)))
    (qc : QueryCode (PIf ℓ Pt MP w hw0)) {S : Setup} (Rp : PRed2 S ℓ Pt MP w hw0)
    (rc : RedCode2) (a₁ b₁ a₂ b₂ : ℕ) :=
  withKindFuels2
    (compileRed2B 35 w (compFullEMF ℓ Pt w extraTbl)
      (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) Rp rc)
    [a₁, b₁] [a₂, b₂]

private def prefixXQWt (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) (hw4 : 4 ≤ w) (capM capS : ℕ)
    (q : (WChal ℓ Pt).Domain) : ℕ :=
  let gx := (prefixWireBij ℓ Pt MP w hw0).ofQ q
  (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS).XQ gx.1 gx.2 / 64

private theorem prefixXQWt_toQ {ℓ w capM capS : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w)
    (g : (PIf ℓ Pt MP w hw0).Tag) (x : ((PIf ℓ Pt MP w hw0).dom g).denote) :
    prefixXQWt ℓ Pt MP w hw0 hw4 capM capS ((prefixWireBij ℓ Pt MP w hw0).toQ g x) =
      (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS).XQ g x / 64 := by
  dsimp only [prefixXQWt]; rw [(prefixWireBij ℓ Pt MP w hw0).ofQ_toQ g x]

private theorem wordsFor_le_div64 {w m : ℕ} (hw64 : 64 ≤ w) :
    wordsFor w m ≤ (m + 63) / 64 := by
  unfold wordsFor; rw [ite_eq_right_iff.2 fun h => absurd h (by omega)]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.zero_add, Nat.div_eq_of_lt (by omega)]
  · rw [show m + w - 1 = (m - 1) + w by omega, show m + 63 = (m - 1) + 64 by omega,
      Nat.add_div_right _ (by omega), Nat.add_div_right _ (by decide)]
    exact Nat.add_le_add_right (Nat.div_le_div_left hw64 (by decide)) 1

private theorem prefixLiftExactBuf_true_imp_qBufWD {ℓ w nAns nIO : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (hLaw : LawfulBitCodec Pt) (MP : ModelPrimArgs ℓ Pt)
    (hw0 : 0 < w) (hw4 : 4 ≤ w) (hw64 : 64 ≤ w) (hnAns : nAns ≤ nIO)
    (rawLen : ℕ) (bs : List Bool)
    (h : prefixLiftExactBuf MP hw0 (fun _ _ => True) rawLen bs) :
    qBufWD (WChal ℓ Pt) w (AnsChal ℓ nAns Pt)
      (prefixXQWt ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO) rawLen bs := by
  refine qBufWE_imp_qBufWD (lawful_prefixWire_domain ℓ Pt hLaw) w _ _ rawLen bs fun hh => ?_
  obtain ⟨g, x, hg, -, hlen, hbs⟩ := h
  let Bij := prefixWireBij ℓ Pt MP w hw0
  refine ⟨Bij.toQ g x, hbs, fun a ha => ?_⟩
  rw [prefixXQWt_toQ]
  rcases g with (⟨o, ho⟩ | (s | gS)) | r
  · have hnh : isNonHmacE2EOp o = true := hg
    let g0 : (PIf ℓ Pt MP w hw0).Tag := .inl (.inl ⟨o, ho⟩)
    let S0 := e2eOpSer MP (e2eSessionTargetIfaceR ℓ Pt w hw0) w o ho hnh
    let qlen := (bEnc (Bij.toQ g0 x)).length
    let rExt := e2eOpRawExt ℓ o qlen
    have hqlen_le_tS : qlen ≤ S0.2.time x := by
      have hbt := S0.2.bits_le_time x
      rwa [e2eOpSer_bits MP _ (Inst2.e2eSessionWireBijR ℓ Pt w hw0) w o ho hnh x] at hbt
    have hrExt_ge : 1024 ≤ rExt :=
      (one_zero_two_four_le_e2eOpGuardCap ℓ o).trans (e2eOpGuardCap_le_rawExt ℓ o qlen)
    have hSh := prefixLiftShortAns_of_shortAnsAt MP hw0 le_rfl hnAns g0 x (Bij.ansBack g0 x a)
      (by rwa [Bij.fwd_back g0 x a])
    have hAnsLe : (bEnc (⟨Bij.toQ g0 x, a⟩ :
        Σ q', (WChal ℓ Pt).Range q')).length ≤ qlen + rExt := by
      have h1 := hSh hnh; rwa [Bij.fwd_back g0 x a] at h1
    have hw1 : wordsFor w rawLen ≤ (qlen + 63) / 64 := hlen ▸ wordsFor_le_div64 hw64
    have hw2 : (packBits w (bEnc (⟨Bij.toQ g0 x, a⟩ :
        Σ q', (WChal ℓ Pt).Range q'))).length ≤ (qlen + rExt + 63) / 64 :=
      (packBits_length_le_wordsFor w _).trans
        ((wordsFor_mono_w w hAnsLe).trans (wordsFor_le_div64 hw64))
    have hXQ_ge : 2 * qlen + rExt + 126 ≤ (PQC ℓ Pt MP w nIO hw0 hw4).XQ g0 x := by
      dsimp only [PQC, prefixLiftQueryCode, g0]; simp only [hnh, ↓reduceDIte]
      split_ifs <;> dsimp only [qlen, rExt, S0, Bij, g0] at hqlen_le_tS hrExt_ge ⊢ <;> omega
    have hdiv_sum : (qlen + 63) / 64 + (qlen + rExt + 63) / 64 ≤ (2 * qlen + rExt + 126) / 64 := by
      refine (Nat.le_div_iff_mul_le (by decide : 0 < 64)).2 ?_
      rw [Nat.add_mul]
      calc _ ≤ (qlen + 63) + (qlen + rExt + 63) :=
            Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
        _ = _ := by omega
    exact (Nat.add_le_add hw1 hw2).trans (hdiv_sum.trans (Nat.div_le_div_right hXQ_ge))
  · nomatch s
  · exfalso
    have htrue : (bEnc (Bij.toQ (.inl (.inr (.inr gS))) x)).head? = some true := rfl
    rw [hbs] at hh
    exact Bool.noConfusion (Option.some.inj (hh.symm.trans htrue))
  · exact hg.elim

private theorem wCost_of_isQueryBoundP_wireBridge {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    (A : AnsPred (PIf ℓ Pt MP w hw0))
    {α : Type} (oa : OracleComp (unifSpec + wireSpec (PIf ℓ Pt MP w hw0)) α) (rem : ℕ)
    (hQB : IsQueryBoundP (simulateQ (wireBridge (PIf ℓ Pt MP w hw0)) oa)
      (fun i => modelCls ℓ Pt (SessG ℓ).Domain 1 i = true) rem) :
    WCost (wireAnsOk A)
      (fun q => if ((prefixWireBij ℓ Pt MP w hw0).toQ q.1 q.2).isLeft then 1 else 0) oa rem := by
  let I := PIf ℓ Pt MP w hw0; let B := prefixWireBij ℓ Pt MP w hw0
  let P1 : (unifSpec + WChal ℓ Pt).Domain → Prop :=
    fun i => modelCls ℓ Pt (SessG ℓ).Domain 1 i = true
  induction oa using OracleComp.inductionOn generalizing rem with
  | pure _ => simp [WCost]
  | query_bind q mx ih =>
    simp only [WCost, construct_query_bind]
    rcases q with u | ⟨g, x⟩
    · intro v
      have hEq : simulateQ (wireBridge I) (liftM ((unifSpec + wireSpec I).query (.inl u)) >>= mx) =
          (liftM ((unifSpec + WChal ℓ Pt).query (.inl u)) >>=
            fun r => simulateQ (wireBridge I) (mx r)) := by rw [simulateQ_bind]; rfl
      rw [hEq, isQueryBoundP_query_bind_iff] at hQB
      have hF : modelCls ℓ Pt (SessG ℓ).Domain 1 (.inl u) = false := rfl
      have h2 := hQB.2 v; simp only [hF, Bool.false_eq_true, ↓reduceIte] at h2
      exact ih v rem h2
    · have hEq : simulateQ (wireBridge I)
          (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩)) >>= mx) =
          (liftM ((unifSpec + WChal ℓ Pt).query (I.enc g x)) >>=
            fun r => simulateQ (wireBridge I) (mx (I.dec g x r))) := by
        rw [simulateQ_bind]
        change ((I.dec g x <$> liftM ((unifSpec + WChal ℓ Pt).query (I.enc g x))) >>=
          fun y => simulateQ (wireBridge I) (mx y)) = _
        simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
      rw [hEq] at hQB
      have hStep : ∀ (q0 : (unifSpec + WChal ℓ Pt).Domain) (_ : q0 = .inr (B.toQ g x))
          (dec0 : (unifSpec + WChal ℓ Pt).Range q0 → (I.cod g).denote)
          (_ : HEq dec0 (B.ansBack g x)),
          IsQueryBoundP (liftM ((unifSpec + WChal ℓ Pt).query q0) >>=
            fun r => simulateQ (wireBridge I) (mx (dec0 r))) P1 rem →
          (if (B.toQ g x).isLeft then 1 else 0) ≤ rem ∧
          ∀ a, wireAnsOk A ⟨g, x⟩ a →
            WCost (wireAnsOk A) (fun q => if (B.toQ q.1 q.2).isLeft then 1 else 0) (mx a)
              (rem - if (B.toQ g x).isLeft then 1 else 0) := by
        rintro _ rfl dec0 hdec hQ; cases eq_of_heq hdec
        rw [isQueryBoundP_query_bind_iff] at hQ
        cases hL : B.toQ g x with
        | inl mp =>
          have hT : P1 (.inr (B.toQ g x)) := by rw [hL]; rfl
          have hPos : 0 < rem := hQ.1.resolve_left (not_not.mpr hT)
          refine ⟨by simp; omega, fun a _ => ?_⟩
          have ha' := hQ.2 (B.ansFwd g x a); rw [B.back_fwd g x a] at ha'
          simp only [hT, ↓reduceIte] at ha'; simpa using ih a (rem - 1) ha'
        | inr sq =>
          have hF : ¬ P1 (.inr (B.toQ g x)) := by rw [hL]; simp [P1, modelCls]
          refine ⟨by simp, fun a _ => ?_⟩
          have ha' := hQ.2 (B.ansFwd g x a); rw [B.back_fwd g x a] at ha'
          simp only [hF, ↓reduceIte] at ha'; simpa using ih a rem ha'
      exact hStep (I.enc g x) (B.enc_eq g x) (I.dec g x) (B.dec_heq g x) hQB

private theorem prefixLiftExactBuf_imp_flat1 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w} {rawLen : ℕ} {bs : List Bool}
    (h : prefixLiftExactBuf MP hw0 (prefixNoSessQDom ℓ Pt MP w hw0) rawLen bs) :
    flatPrefixQBufOK1 Pt ℓ rawLen bs := by
  obtain ⟨g, x, -, hQ, -, hbs⟩ := h
  cases hq : (prefixWireBij ℓ Pt MP w hw0).toQ g x with
  | inl pq => exact ⟨pq, by rw [hbs, hq]⟩
  | inr sq => exact (hQ sq hq).elim

private theorem prefixLiftExactBuf_imp_flat2 {ℓ w nIO : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w} {rawLen : ℕ} {bs : List Bool}
    (h : prefixLiftExactBuf MP hw0 (prefixStage2QDom ℓ Pt MP w nIO hw0) rawLen bs) :
    flatPrefixQBufOK2 Pt ℓ nIO rawLen bs := by
  obtain ⟨g, x, -, hQ, hlen, hbs⟩ := h
  cases hq : (prefixWireBij ℓ Pt MP w hw0).toQ g x with
  | inl pq => exact Or.inl ⟨pq, by rw [hbs, hq]⟩
  | inr sq => exact Or.inr ⟨sq, hQ sq hq, by rw [hlen, hq]; rfl, by rw [hbs, hq]⟩

private theorem isPow8Tag_imp_noSess {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    (g : (PIf ℓ Pt MP w hw0).Tag) (x : ((PIf ℓ Pt MP w hw0).dom g).denote)
    (h : isPow8Tag g) : prefixNoSessQDom ℓ Pt MP w hw0 g x := by
  rcases g with (⟨o, ho⟩ | _) | _
  · intro sq hq; cases (hq : (Sum.inl _ : (WChal ℓ Pt).Domain) = Sum.inr sq)
  · exact h.elim
  · exact h.elim

/-! ## §3. `CompQBound1`, Per-Phase `modelCls 1` Bounds, & `kernel_qb_min_of_coup` -/

private theorem get_liftRen_asb_local {S₀ : Sig} {Γ₁ Γ₂ : List (Ty S₀)} {a : Ty S₀}
    {f : ∀ {u}, Var Γ₁ u → Var Γ₂ u} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hf : ∀ {u} (v : Var Γ₁ u), ρ₂.get (f v) = ρ₁.get v) (x : a.denote) :
    ∀ {u} (v : Var (a :: Γ₁) u),
      (Env.cons x ρ₂).get
        (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen f v) =
        (Env.cons x ρ₁).get v
  | _, .zero => rfl
  | _, .succ v => hf v

private theorem pullEnv_eq {S₀ : Sig} :
    ∀ {Γ₁ Γ₂ : List (Ty S₀)} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂},
      (∀ {u} (v : Var Γ₁ u), ρ₂.get (f v) = ρ₁.get v) → pullEnv f ρ₂ = ρ₁
  | [], _, _, .nil, _, _ => rfl
  | _ :: _, _, f, .cons _ _, ρ₂, hf => by
    change Env.cons (ρ₂.get (f .zero)) (pullEnv (fun v => f (.succ v)) ρ₂) = _
    rw [hf .zero, pullEnv_eq (fun v => f (.succ v)) (fun v => hf (.succ v))]; rfl

private theorem renExpr_eval_env {S₀ : Sig} {O : Ops S₀} {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    {f : ∀ {u}, Var Γ₁ u → Var Γ₂ u} (e : Expr O Γ₁ t) {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hf : ∀ {u} (v : Var Γ₁ u), ρ₂.get (f v) = ρ₁.get v) :
    (renExpr f e).eval ρ₂ = e.eval ρ₁ :=
  (renExpr_eval f e ρ₂).trans (congrArg e.eval (pullEnv_eq f hf))

private theorem renExpr_noExecOpLoop_local {S₀ : Sig} {O : Ops S₀} {Γ₁ Γ₂ : List (Ty S₀)}
    {t : Ty S₀} {f : ∀ {u}, Var Γ₁ u → Var Γ₂ u} (e : Expr O Γ₁ t) {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hf : ∀ {u} (v : Var Γ₁ u), ρ₂.get (f v) = ρ₁.get v) :
    noExecOpLoop (renExpr f e) ρ₂ = noExecOpLoop e ρ₁ := by
  induction e generalizing Γ₂ with
  | var _ | unit | bool _ | nat _ | none | nil | op _ _
  | findB _ _ _ | anyB _ _ _ | mapB _ _ _ | foldrB _ _ _ _ => rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => simp [renExpr, noExecOpLoop, ih hf]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb => simp [renExpr, noExecOpLoop, iha hf, ihb hf]
  | tset _ _ _ ihm ihi iha => simp [renExpr, noExecOpLoop, ihm hf, ihi hf, iha hf]
  | letE x _ ihx ihb =>
    simp [renExpr, noExecOpLoop, renExpr_eval_env x hf, ihx hf,
      ihb (get_liftRen_asb_local hf (x.eval ρ₁))]
  | ite c _ _ ihc iha ihb =>
    simp [renExpr, noExecOpLoop, renExpr_eval_env c hf, ihc hf, iha hf, ihb hf]
  | caseOpt e _ _ ihe ihn ihs =>
    simp only [renExpr, noExecOpLoop, renExpr_eval_env e hf, ihe hf]
    cases e.eval ρ₁ with
    | none => simp [ihn hf]
    | some v => simp [ihs (get_liftRen_asb_local hf v)]
  | caseSum e _ _ ihe ihl ihr =>
    simp only [renExpr, noExecOpLoop, renExpr_eval_env e hf, ihe hf]
    cases e.eval ρ₁ with
    | inl x => simp [ihl (get_liftRen_asb_local hf x)]
    | inr y => simp [ihr (get_liftRen_asb_local hf y)]

private inductive CompQBound1 {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} : ∀ {Γ : List (Ty S₀)} {u : Ty S₀}, Comp O I Γ u → Env Γ → Nat → Prop where
  | static {Γ u} (c : Comp O I Γ u) (ρ : Env Γ) {D} (h : c.cost ≤ D) : CompQBound1 c ρ D
  | bind_ret {Γ t u} {e : Expr O Γ t} {k : Comp O I (t :: Γ) u} {ρ : Env Γ} {D}
      (hno : noExecOpLoop e ρ = true) (hk : CompQBound1 k (.cons (e.eval ρ) ρ) D) :
      CompQBound1 (.bind (.ret e) k) ρ D
  | bind_cost {Γ t u} {c : Comp O I Γ t} {k : Comp O I (t :: Γ) u} {ρ : Env Γ} {Dc D}
      (hc : CompQBound1 c ρ Dc) (hD : Dc + k.cost ≤ D) : CompQBound1 (.bind c k) ρ D
  | ite {Γ u} {b : Expr O Γ .bool} {c₁ c₂ : Comp O I Γ u} {ρ : Env Γ} {D₁ D₂ D}
      (hno : noExecOpLoop b ρ = true)
      (h₁ : b.eval ρ = true → CompQBound1 c₁ ρ D₁) (h₂ : b.eval ρ = false → CompQBound1 c₂ ρ D₂)
      (hD : (if b.eval ρ then D₁ else D₂) ≤ D) : CompQBound1 (.ite b c₁ c₂) ρ D
  | caseSum_inl {Γ t₁ t₂ u} {e : Expr O Γ (.sum t₁ t₂)}
      {l : Comp O I (t₁ :: Γ) u} {r : Comp O I (t₂ :: Γ) u} {ρ : Env Γ} {x : t₁.denote} {D}
      (hno : noExecOpLoop e ρ = true) (he : e.eval ρ = .inl x)
      (hl : CompQBound1 l (.cons x ρ) D) : CompQBound1 (.caseSum e l r) ρ D
  | caseSum_inr {Γ t₁ t₂ u} {e : Expr O Γ (.sum t₁ t₂)}
      {l : Comp O I (t₁ :: Γ) u} {r : Comp O I (t₂ :: Γ) u} {ρ : Env Γ} {y : t₂.denote} {D}
      (hno : noExecOpLoop e ρ = true) (he : e.eval ρ = .inr y)
      (hr : CompQBound1 r (.cons y ρ) D) : CompQBound1 (.caseSum e l r) ρ D

private theorem CompQBound1.renComp {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ₁ Γ₂ : List (Ty S₀)} {u : Ty S₀} {c : Comp O I Γ₁ u} {ρ₁ : Env Γ₁} {D : Nat}
    (h : CompQBound1 c ρ₁ D) (f : ∀ {v}, Var Γ₁ v → Var Γ₂ v) {ρ₂ : Env Γ₂}
    (hf : ∀ {v} (x : Var Γ₁ v), ρ₂.get (f x) = ρ₁.get x) :
    CompQBound1 (renComp f c) ρ₂ D := by
  induction h generalizing Γ₂ with
  | static c _ hD => exact .static _ ρ₂ (by rw [renComp_cost]; exact hD)
  | bind_ret hno _ ihk =>
    refine .bind_ret (by rw [renExpr_noExecOpLoop_local _ hf]; exact hno) ?_
    rw [renExpr_eval_env _ hf]; exact ihk _ (get_liftRen_asb_local hf _)
  | bind_cost _ hD ihc => exact .bind_cost (ihc f hf) (by rw [renComp_cost]; exact hD)
  | ite hno _ _ hD ih₁ ih₂ =>
    refine .ite (by rw [renExpr_noExecOpLoop_local _ hf]; exact hno)
      (fun hb => ih₁ (by rwa [renExpr_eval_env _ hf] at hb) f hf)
      (fun hb => ih₂ (by rwa [renExpr_eval_env _ hf] at hb) f hf) ?_
    rwa [renExpr_eval_env _ hf]
  | caseSum_inl hno he _ ihl =>
    exact .caseSum_inl (by rw [renExpr_noExecOpLoop_local _ hf]; exact hno)
      (by rw [renExpr_eval_env _ hf]; exact he) (ihl _ (get_liftRen_asb_local hf _))
  | caseSum_inr hno he _ ihr =>
    exact .caseSum_inr (by rw [renExpr_noExecOpLoop_local _ hf]; exact hno)
      (by rw [renExpr_eval_env _ hf]; exact he) (ihr _ (get_liftRen_asb_local hf _))

private theorem isQueryBoundP_liftC_reSampC_of_compQBound1 {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S₀ T} (fn : SampFn I)
    (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl (reSampI I fn) T')
    (P_q : T'.Domain → Prop) [DecidablePred P_q]
    (hcost : ∀ o io, tbl o = some io → 1 ≤ O.cost o)
    (hwTag : ∀ g z, P_q ((withOpQ (reSampI I fn) Emb tbl stbl).enc g z) →
      1 ≤ wOp (reSampI I fn) Emb tbl stbl g)
    (hU : ∀ m', ((withOpQ (reSampI I fn) Emb tbl stbl).fwdU m').IsQueryBoundP P_q 0)
    {Γ : List (Ty S₀)} {u : Ty S₀} {c : Comp O I Γ u} {ρ : Env Γ} {D : Nat}
    (h : CompQBound1 c ρ D) :
    IsQueryBoundP ((liftC (reSampI I fn) Emb tbl stbl (reSampC fn c)).eval ρ) P_q D := by
  let Lc := fun {Γ' u'} (c0 : Comp O I Γ' u') => liftC (reSampI I fn) Emb tbl stbl (reSampC fn c0)
  have hStatic : ∀ {Γ' u'} (c0 : Comp O I Γ' u') (ρ0 : Env Γ'), IsQueryBoundP ((Lc c0).eval ρ0) P_q c0.cost :=
    fun c0 ρ0 => (Comp.queryBound_eval P_q (wOp (reSampI I fn) Emb tbl stbl) (fun _ => 0) hwTag hU
      (Lc c0) ρ0).mono ((liftC_queries_wOp_le_cost hcost (reSampC fn c0)).trans (cost_reSampC fn c0).le)
  have hEv : ∀ {Γ' u'} (e : Expr O Γ' u') (ρ0 : Env Γ'), noExecOpLoop e ρ0 = true →
      (liftE (reSampI I fn) Emb tbl stbl e).eval ρ0 = pure (e.eval ρ0) := fun e ρ0 hno =>
    Comp.eval_eq_pure_of_pureEval? _ ρ0 (liftE_noExecOpLoop (reSampI I fn) Emb tbl stbl e ρ0 hno).1
  induction h with
  | static c ρ hD => exact (hStatic c ρ).mono hD
  | @bind_ret _ _ _ e k ρ0 _ hno _ ihk =>
    dsimp only [reSampC, liftC, Comp.eval]; rw [hEv e ρ0 hno, pure_bind]; exact ihk
  | @bind_cost _ _ _ c0 k0 ρ0 _ _ _ hD ihc =>
    dsimp only [reSampC, liftC, Comp.eval]
    exact (isQueryBoundP_bind ihc (fun x _ => hStatic k0 (.cons x ρ0))).mono hD
  | @ite _ _ b0 _ _ ρ0 _ _ _ hno _ _ hD ih₁ ih₂ =>
    dsimp only [reSampC, liftC]; split_ifs
    · dsimp only [Comp.eval]
      cases hbv : b0.eval ρ0 <;> simp only [hbv, Bool.false_eq_true, ↓reduceIte] at hD ⊢
      · exact (ih₂ hbv).mono hD
      · exact (ih₁ hbv).mono hD
    · dsimp only [Comp.eval]; rw [hEv b0 ρ0 hno, pure_bind]
      cases hbv : b0.eval ρ0 <;>
        simp only [hbv, Expr.eval, Env.get, Bool.false_eq_true, ↓reduceIte] at hD ⊢ <;>
        (dsimp only [Comp.wk1]; rw [Comp.renameM_eval (ξ := fun ⦃_⦄ v => v.succ) (ρ₁ := ρ0) _ (fun _ _ => rfl)])
      · exact (ih₂ hbv).mono hD
      · exact (ih₁ hbv).mono hD
  | @caseSum_inl _ _ _ _ e0 _ _ ρ0 x0 _ hno he _ ihl =>
    dsimp only [reSampC, liftC]; split_ifs
    · dsimp only [Comp.eval]; rw [he]; exact ihl
    · dsimp only [Comp.eval]; rw [hEv e0 ρ0 hno, pure_bind, he]; simp only [Expr.eval, Env.get]
      rw [Comp.renameM_eval (ρ₁ := .cons x0 ρ0) _ (by intro _ v; cases v <;> rfl)]; exact ihl
  | @caseSum_inr _ _ _ _ e0 _ _ ρ0 y0 _ hno he _ ihr =>
    dsimp only [reSampC, liftC]; split_ifs
    · dsimp only [Comp.eval]; rw [he]; exact ihr
    · dsimp only [Comp.eval]; rw [hEv e0 ρ0 hno, pure_bind, he]; simp only [Expr.eval, Env.get]
      rw [Comp.renameM_eval (ρ₁ := .cons y0 ρ0) _ (by intro _ v; cases v <;> rfl)]; exact ihr

private abbrev cKiQT {ℓ : ℕ} :=
  Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndQT (ℓ := ℓ)
private abbrev cKiRT {ℓ : ℕ} :=
  Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndRT (ℓ := ℓ)
private abbrev cSessI := Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSessionTargetIface

private theorem redsHalted_prefixRed_roQuery_compQBound1 (S : Setup) (ℓ : ℕ) (Pt : Type)
    (P : Primitives) (C : Crypto) (K : MlKem) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (qep : ℕ) (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (s : ((redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k).σ.denote)
    (sec : _root_.SignalPqxdh.Bytes) :
    let R0 := (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k
    let ρ0 := .cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (RoQ sec)) .nil)
    CompQBound1 R0.handlePre ρ0 1689 ∧ CompQBound1 R0.handlePost ρ0 1689 := by
  have hStep : ∀ (b' : QueryBudget) {Γ : List (Ty (atomicSig ℓ Pt))}
      (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (drvTy S ℓ Pt))
      (kqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S))
      (ρ : Env Γ), noExecOpLoop σE ρ = true → noExecOpLoop kqE ρ = true →
      kqE.eval ρ = keyIndQenc (.roQuery sec) →
      CompQBound1 (kiStepHaltedClampedC (S := S) (Pt := Pt) (ℓ := ℓ) (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT) qStart b' σE kqE) ρ 1550 := by
    intro b' Γ σE kqE ρ hσ hkq0 hkq
    let nInst := min qStart (min b'.q_total S.N_send_tot)
    let τ0 : Ty (e2eSig ℓ) := .prod (e2eDrvStateTy S ℓ) (cKiQT S)
    let τr : Ty (e2eSig ℓ) := .prod cKiRT (e2eKeyIndStateTy ℓ S)
    let ρ_b : Env (liftCtx (Pt := Pt) [τ0]) :=
      .cons (σE.eval ρ, keyIndQenc (S := S) (ℓ := ℓ) (Pt := Pt) (.roQuery sec)) .nil
    have hOkNo : noExecOpLoop (liftE2EExpr (Pt := Pt) (Γ := [τ0])
        (kiQueryOkE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          b'.q_total nInst (Γ := [τ0]) (.fst (.var .zero)) (.snd (.var .zero)))) ρ_b = true := by
      dsimp only [ρ_b]; unfold kiQueryOkE bhDrvKiQueryOkE
      simp only [kqAcceptHdr?, kqAsTestSession?, kqAsRevealDhSecrets?, kqAsInitiateOPK?,
        kqAsInitiateNoOPK?, kqAsAcceptOPK?, kqAsAcceptNoOPK?, kqAsCorruptIK?,
        kqR1, kqR2, kqR3, kqR4, kqR5, kqR6, kqR7, kqR8, kqR9, kqR10, drvBase, drvInstMeta,
        sumRight?, optSumLeft?, optSumRight?, orE, isSomeE, isNoneE, optMapE, eLet, eCaseOpt,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk, liftE2EExpr, liftVar, keyIndQenc,
        Expr.v0, Expr.eval, Env.get, noExecOpLoop, Bool.not_false, Bool.not_true, Bool.and_self,
        Bool.false_eq_true, ↓reduceIte]
    have hRo : CompQBound1 (liftSessionComp (Pt := Pt) (pqxdh1KeyRealStepClampedC (Pt := Pt) ℓ S P C K decT encT
        (cSessI ℓ) b'.q_total (Γ := [τ0]) (drvSt (.fst .v0)) (.snd .v0))) ρ_b 200 := by
      unfold pqxdh1KeyRealStepClampedC pqxdh1KeyRealStepClampedG pqxdh1KeyRealBodyClampedG
      simp only [liftSessionComp, liftE2EExpr, drvSt, Expr.v0, liftVar]
      refine .bind_ret rfl (.bind_ret rfl ?_)
      iterate 9 refine .caseSum_inr rfl rfl ?_
      refine .caseSum_inl rfl rfl (.static _ _ ?_)
      dsimp only [ro1KeyRealB, mkStepAPqxdhHooks, bindV, rsE, rDrKeyE,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk, e2eCryptoOp]
      rw [liftSessionComp_cost]
      dsimp only [e2eOps, e2ePrimOps, e2eCryptoOps, E2ECryptoOp.cost, Ops.sum, Sum.elim, Comp.cost, Expr.cost]; omega
    let kMir : Comp (e2eOps ℓ P C K decT encT) (cSessI ℓ) [τr, τ0] (.prod cKiRT (e2eDrvStateTy S ℓ)) :=
      .ret (.pair (.fst .v0) (bhE2EMirrorE (drvSetStE (.fst (.var (.succ .zero))) (.snd .v0)) (.snd (.var (.succ .zero))) (.fst .v0)))
    have hset := cost_drvSetStE (O := e2eOps ℓ P C K decT encT) (S := S) (ℓ := ℓ) (Γ := [τr, τ0])
      (.fst (.var (.succ .zero))) (.snd .v0)
    have hmir := cost_bhE2EMirrorE (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (Γ := [τr, τ0]) (drvSetStE (.fst (.var (.succ .zero))) (.snd .v0)) (.snd (.var (.succ .zero))) (.fst .v0)
    have hkMir : (liftSessionComp (Pt := Pt) kMir).cost ≤ 1250 := by
      rw [liftSessionComp_cost]; dsimp only [kMir, Comp.cost, Expr.cost, Expr.v0] at hset hmir ⊢; omega
    have hBody : CompQBound1 (liftSessionComp (Pt := Pt)
        (kiStepBodyClampedC (P := P) (C := C) (K := K) (decT := decT) (encT := encT) qStart b')) ρ_b 1500 := by
      change CompQBound1 (Comp.ite _ (Comp.bind _ (liftSessionComp (Pt := Pt) kMir))
        (liftSessionComp (Pt := Pt) (Comp.ret (.pair (.inl .unit) (.fst .v0))))) ρ_b 1500
      refine .ite hOkNo (fun _ => .bind_cost hRo (D := 1460) (by omega))
        (fun _ => .static _ _ (D := 20) (by rw [liftSessionComp_cost]; simp only [Comp.cost, Expr.cost, Expr.v0]; omega))
        (by split_ifs <;> omega)
    dsimp only [kiStepHaltedClampedC, lift1Comp]
    refine .bind_cost (Dc := 1500) (.bind_ret (by simp [noExecOpLoop, hσ, hkq0]) ?_) (by simp only [Comp.cost, Expr.cost, Expr.v0]; omega)
    dsimp only [Expr.eval]; rw [hkq]
    exact hBody.renComp wk1Ren (fun {v} x => by cases x with | zero => rfl | succ w => nomatch w)
  let b_on : QueryBudget := { b with q_total := min b.q_on b.q_total }
  dsimp only [redsHalted, prefixRedHalted]
  constructor
  · dsimp only [prefixHandlePreHalted, prefixKiStepHaltedC, prefixSubprogramsHalted]
    exact .caseSum_inl rfl rfl (.caseSum_inl rfl rfl (.bind_cost (Dc := 1600)
      (.bind_ret rfl (.bind_cost (hStep b_on (.fst (.fst .v0)) (.snd .v0) _ rfl rfl rfl)
        (by simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1]; omega)))
      (by simp only [Comp.cost, Expr.cost, Expr.v0]; omega)))
  · dsimp only [prefixHandlePostHalted, prefixKiStepHaltedC, prefixSubprogramsHalted]
    exact .caseSum_inl rfl rfl (.caseSum_inl rfl rfl (.bind_ret rfl
      (.bind_cost (hStep b_on (.fst (.fst .v0)) (.snd .v0) _ rfl rfl rfl)
        (by simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1]; omega))))

private theorem bhQueryKind_eq_zero_or_roQuery {S : Setup} {ℓ : ℕ} (t : (BhG S ℓ).Domain) :
    bhQueryKind t = 0 ∨ ∃ sec, t = RoQ sec := by
  rcases t with ((kq | _) | _)
  · cases kq with | roQuery sec => exact Or.inr ⟨sec, rfl⟩ | _ => exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- Shared per-phase `modelCls 1` (`MPrimG`) query bounds for `guardPurePrefixRed2`. -/
private theorem haltedPurePrefixRed2Guarded_phase_mprimQB_w {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ}
    (R0 : TwoStageCostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hR0 : R0 = (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).prefixRed k)
    (Rp' : PRed2 S ℓ Pt MP w hw0)
    (hRp' : Rp' = guardPurePrefixRed2 S ℓ w
      (liftPureRed2 MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R0)))) :
    let P1 := fun i => modelCls ℓ Pt (SessG ℓ).Domain 1 i = true
    (∀ m', ((PIf ℓ Pt MP w hw0).fwdU m').IsQueryBoundP P1 0) ∧
    (∀ ρ, IsQueryBoundP (Rp'.init.eval ρ) P1 R0.init.cost) ∧
    (∀ ρ, IsQueryBoundP (Rp'.chDone.eval ρ) P1 R0.chDone.cost) ∧
    (∀ ρ, IsQueryBoundP (Rp'.resume.eval ρ) P1 R0.resume.cost) ∧
    (∀ ρ, IsQueryBoundP (Rp'.finish.eval ρ) P1 R0.finish.cost) ∧
    (∀ (t : (BhG S ℓ).Domain) (s : Rp'.σ.denote),
      IsQueryBoundP (Rp'.handlePre.eval (QEnv s t)) P1 (if bhQueryKind t = 1 then min R0.handlePre.cost 1689 else R0.handlePre.cost)) ∧
    (∀ (t : (BhG S ℓ).Domain) (s : Rp'.σ.denote),
      IsQueryBoundP (Rp'.handlePost.eval (QEnv s t)) P1
        (if bhQueryKind t = 1 then min R0.handlePost.cost 1689 else R0.handlePost.cost)) := by
  subst hRp'; intro P1
  let fn := e2eSessionReSampFn ℓ Pt w hw0; let I := e2eSessionTargetIfaceR ℓ Pt w hw0
  let mE := modelE ℓ Pt (SessG ℓ); let mT := modelRawTbl ℓ Pt (SessG ℓ) MP
  let liftOp := fun {Γ u} (c0 : Comp _ (e2eSessionTargetIface ℓ Pt) Γ u) =>
    Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ)) (liftC I mE mT (noStbl I) (reSampC fn c0))
  have hUnl : ∀ {Γ u} (c0 : Comp _ (e2eSessionTargetIface ℓ Pt) Γ u) (h1) (h2) (ρ : Env Γ),
      (compUnInl (compUnInl (liftOp c0) h1) h2).eval ρ = (liftOp c0).eval ρ :=
    fun _ h1 h2 ρ => (compUnInl_eval _ h2 ρ).trans (compUnInl_eval _ h1 ρ)
  have hcost : ∀ o io, mT o = some io →
      1 ≤ (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).cost o :=
    fun o io hio => (modelTblOK_modelRawTbl ℓ Pt (SessG ℓ) MP o io hio).1
  have hEmbF : ∀ i : ℕ ⊕ (SessG ℓ).Domain, modelCls ℓ Pt (SessG ℓ).Domain 1 (mE.emb i) = false :=
    fun i => by cases i <;> rfl
  have hwTag_op : ∀ g z, P1 ((withOpQ I mE mT (noStbl I)).enc g z) →
      1 ≤ wOp I mE mT (noStbl I) g := by
    rintro (⟨o, ho⟩ | (⟨s, hs⟩ | g)) z hp
    · exact le_rfl
    · cases hs
    · exact absurd hp (by dsimp only [withOpQ, P1]; rw [hEmbF]; exact Bool.false_ne_true)
  have hU_op : ∀ m', ((withOpQ I mE mT (noStbl I)).fwdU m').IsQueryBoundP P1 0 :=
    fwdU_withOpQ_isQueryBoundP_zero P1 fun _ => by
      dsimp only [P1]; simp only [hEmbF, Bool.false_eq_true]; exact isQueryBoundP_false _ 0
  have hLifted : ∀ {Γ u} (c0 : Comp _ (e2eSessionTargetIface ℓ Pt) Γ u) (ρ : Env Γ) {D : ℕ},
      CompQBound1 c0 ρ D → IsQueryBoundP ((liftOp c0).eval ρ) P1 D := fun {_ _} c0 ρ {_} hB => by
    dsimp only [liftOp]; rw [Comp.inlR_eval]
    exact isQueryBoundP_liftC_reSampC_of_compQBound1 fn mE mT (noStbl I) P1 hcost hwTag_op hU_op hB
  have hRoAll : ∀ (s : R0.σ.denote) (sec : _root_.SignalPqxdh.Bytes),
      CompQBound1 R0.handlePre (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (RoQ sec)) .nil)) 1689 ∧
      CompQBound1 R0.handlePost (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (RoQ sec)) .nil)) 1689 := by
    subst hR0
    exact redsHalted_prefixRed_roQuery_compQBound1 S ℓ Pt MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qep b qStart _ _ k
  have hArm : ∀ {u : Ty (atomicSig ℓ Pt)} (c0 : Comp _ (e2eSessionTargetIface ℓ Pt) [R0.σ, (e2eTargetGameCodec S ℓ Pt).Q] u)
      (h1) (h2) (dflt : Expr (aPO(ℓ, Pt)) [R0.σ, CdSat(S, ℓ, Pt, w).Q] u)
      (hRo : ∀ s (sec : _root_.SignalPqxdh.Bytes), CompQBound1 c0 (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (RoQ sec)) .nil)) 1689)
      (t : (BhG S ℓ).Domain) (s : R0.σ.denote),
      IsQueryBoundP ((Comp.ite (qEncBundle32OkPureE S ℓ Pt) (compUnInl (compUnInl (liftOp c0) h1) h2) (.ret dflt)).eval (QEnv (w := w) s t))
        P1 (if bhQueryKind t = 1 then min c0.cost 1689 else c0.cost) := by
    intro u c0 h1 h2 dflt hRo t s; dsimp only [Comp.eval]
    by_cases hgd : (qEncBundle32OkPureE S ℓ Pt).eval (QEnv (w := w) s t) = true
    · simp only [hgd, ↓reduceIte]; rw [hUnl c0 h1 h2 (QEnv (w := w) s t)]
      rcases bhQueryKind_eq_zero_or_roQuery t with hk0 | ⟨sec, rfl⟩
      · simp only [show ¬ bhQueryKind t = 1 by rw [hk0]; decide, ↓reduceIte]
        exact hLifted c0 _ (.static c0 _ le_rfl)
      · simp only [show bhQueryKind (RoQ (S := S) (ℓ := ℓ) sec) = 1 from rfl, ↓reduceIte]
        refine isQueryBoundP_min _ (hLifted c0 _ (.static c0 _ le_rfl)) ?_
        dsimp only [QEnv]; rw [e2eTargetGameCodecSat_qenc_inl]; exact hLifted c0 _ (hRo s sec)
    · simp only [hgd, Bool.false_eq_true, ↓reduceIte]; exact (isQueryBoundP_pure P1 _ 0).mono (Nat.zero_le _)
  exact ⟨hU_op,
    fun ρ => hUnl R0.init _ _ ρ ▸ hLifted R0.init ρ (.static _ _ le_rfl),
    fun ρ => hUnl R0.chDone _ _ ρ ▸ hLifted R0.chDone ρ (.static _ _ le_rfl),
    fun ρ => hUnl R0.resume _ _ ρ ▸ hLifted R0.resume ρ (.static _ _ le_rfl),
    fun ρ => hUnl R0.finish _ _ ρ ▸ hLifted R0.finish ρ (.static _ _ le_rfl),
    hArm R0.handlePre _ _ _ (fun s sec => (hRoAll s sec).1),
    hArm R0.handlePost _ _ _ (fun s sec => (hRoAll s sec).2)⟩

private theorem paused_qb_of_mem_support_run1_local {S₀ : Sig} {O : Ops S₀} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut ch rIn2 out : Ty S₀}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    {P_src : (unifSpec + G).Domain → Prop} [DecidablePred P_src] {α : Type} (dflt : α) :
    ∀ {oa : OracleComp (unifSpec + G) α} {q : ℕ}, oa.IsQueryBoundP P_src q →
      ∀ (fuel : ℕ) (s : R.σ.denote) (t : κ) (c : ch.denote) (p : R.π.denote)
        (s' : R.σ.denote) (cont : G t → OracleComp (unifSpec + G) α),
        Mid.paused t c p s' cont ∈ support (R.run1 dflt oa fuel s) →
        ∀ v, (cont v).IsQueryBoundP P_src q := by
  intro oa; induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _ _ _ _ _ _ hmem; simp [TwoStageCostedReduction.run1] at hmem
  | query_bind q_oa mx ih =>
    intro q hq fuel s t c p s' cont hmem
    rw [isQueryBoundP_query_bind_iff] at hq
    have hmx : ∀ u, (mx u).IsQueryBoundP P_src q := fun u => by
      by_cases hp : P_src q_oa <;> simp only [hp, ↓reduceIte] at hq
      · exact (hq.2 u).mono (by omega)
      · exact hq.2 u
    rcases q_oa with _ | g
    · simp only [TwoStageCostedReduction.run1, construct_query_bind, mem_support_bind_iff] at hmem
      obtain ⟨u, -, hmem⟩ := hmem; exact ih u (hmx u) fuel s t c p s' cont hmem
    · cases fuel with
      | zero => simp [TwoStageCostedReduction.run1] at hmem
      | succ f =>
        simp only [TwoStageCostedReduction.run1, construct_query_bind, mem_support_bind_iff] at hmem
        obtain ⟨res, -, hmem⟩ := hmem
        rcases res with ⟨v, s₁⟩ | ⟨_, _, _⟩
        · exact ih (Cd.rdec g v) (hmx _) f s₁ t c p s' cont hmem
        · simp only [support_pure, Set.mem_singleton_iff, Mid.paused.injEq] at hmem
          obtain ⟨rfl, -, -, -, hcont⟩ := hmem; cases hcont; exact hmx

private theorem twoKind_sub_le {c0 c1 M0 M1 : ℕ} (k : Fin 2)
    (hpos : if k = 0 then 0 < c0 else 0 < c1) :
    (if k = 0 then M0 else M1) +
      ((if k = 0 then c0 - 1 else c0) * M0 + (if k = 0 then c1 else c1 - 1) * M1) ≤
      c0 * M0 + c1 * M1 := by
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte,
    show (1 : Fin 2) ≠ 0 by decide] at hpos ⊢
  · cases c0 with | zero => omega | succ c0 => simp [Nat.succ_mul]; omega
  · cases c1 with | zero => omega | succ c1 => simp [Nat.succ_mul]; omega

section TwoKindQB
variable {κ ι : Type} {G : OracleSpec κ} {T : OracleSpec ι}
  (game : GameWireCodec G) (P_tgt : T.Domain → Prop) [DecidablePred P_tgt] {M₀ M₁ : ℕ}

private theorem twoKind_qb_step (t : G.Domain) (hKind01 : game.kind t = 0 ∨ game.kind t = 1)
    {α β γ : Type} {mx : G.Range t → OracleComp (unifSpec + G) α} {c₀ c₁ : ℕ}
    (h0 : (liftM ((unifSpec + G).query (.inr t)) >>= mx).IsQueryBoundP (fun q => isGameKind game 0 q = true) c₀)
    (h1 : (liftM ((unifSpec + G).query (.inr t)) >>= mx).IsQueryBoundP (fun q => isGameKind game 1 q = true) c₁)
    {step : OracleComp T β} {cont : β → OracleComp T γ}
    (hStep : IsQueryBoundP step P_tgt (if game.kind t = 0 then M₀ else M₁))
    (hCont : ∀ {c₀' c₁'},
      (∀ u, (mx u).IsQueryBoundP (fun q => isGameKind game 0 q = true) c₀') →
      (∀ u, (mx u).IsQueryBoundP (fun q => isGameKind game 1 q = true) c₁') →
      ∀ res ∈ support step, IsQueryBoundP (cont res) P_tgt (c₀' * M₀ + c₁' * M₁)) :
    IsQueryBoundP (step >>= cont) P_tgt (c₀ * M₀ + c₁ * M₁) := by
  rw [isQueryBoundP_query_bind_iff] at h0 h1
  rcases hKind01 with hk | hk
  · have hg0 : isGameKind game 0 (.inr t) = true := by simp [isGameKind, hk]
    have hg1 : isGameKind game 1 (.inr t) = false := by simp [isGameKind, hk]
    have hp := h0.1.resolve_left (not_not.mpr hg0)
    simp only [hg0, ↓reduceIte] at h0; simp only [hg1, Bool.false_eq_true, ↓reduceIte] at h1
    simp only [hk, ↓reduceIte] at hStep
    exact (isQueryBoundP_bind hStep (hCont h0.2 h1.2)).mono (twoKind_sub_le (M0 := M₀) (M1 := M₁) 0 hp)
  · have hg0 : isGameKind game 0 (.inr t) = false := by simp [isGameKind, hk]
    have hg1 : isGameKind game 1 (.inr t) = true := by simp [isGameKind, hk]
    have hp := h1.1.resolve_left (not_not.mpr hg1)
    simp only [hg0, Bool.false_eq_true, ↓reduceIte] at h0; simp only [hg1, ↓reduceIte] at h1
    simp only [hk, Nat.one_ne_zero, ↓reduceIte] at hStep
    exact (isQueryBoundP_bind hStep (hCont h0.2 h1.2)).mono (twoKind_sub_le (M0 := M₀) (M1 := M₁) 1 hp)

private theorem run1_twoKind_qb {S₀ : Sig} {O : Ops S₀} {I : Iface S₀ T}
    {Cd : GameCodec S₀ G} {rIn aIn aOut ch rIn2 out : Ty S₀}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (hKind01 : ∀ t : G.Domain, game.kind t = 0 ∨ game.kind t = 1)
    (hU : ∀ m', (I.fwdU m').IsQueryBoundP P_tgt 0)
    (hStep : ∀ (t : G.Domain) (s : R.σ.denote),
      IsQueryBoundP (R.handlePre.eval (.cons s (.cons (Cd.qenc t) .nil))) P_tgt
        (if game.kind t = 0 then M₀ else M₁))
    (dflt : aOut.denote) (oa : OracleComp (unifSpec + G) aOut.denote) :
    ∀ {c₀ c₁ : ℕ}, oa.IsQueryBoundP (fun q => isGameKind game 0 q = true) c₀ →
      oa.IsQueryBoundP (fun q => isGameKind game 1 q = true) c₁ →
      ∀ (fuel : ℕ) (s : R.σ.denote),
        IsQueryBoundP (R.run1 dflt oa fuel s) P_tgt (c₀ * M₀ + c₁ * M₁) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _ _ _; exact (isQueryBoundP_pure P_tgt _ 0).mono (Nat.zero_le _)
  | query_bind q mx ih =>
    intro c₀ c₁ h0 h1 fuel s
    rcases q with u | t
    · rw [isQueryBoundP_query_bind_iff] at h0 h1
      simp only [TwoStageCostedReduction.run1, construct_query_bind, isGameKind, Bool.false_eq_true, ↓reduceIte] at h0 h1 ⊢
      exact (isQueryBoundP_bind (hU u) fun v _ => ih v (h0.2 v) (h1.2 v) fuel s).mono (by omega)
    · cases fuel with
      | zero => exact (isQueryBoundP_pure P_tgt _ 0).mono (Nat.zero_le _)
      | succ f =>
        simp only [TwoStageCostedReduction.run1, construct_query_bind]
        refine twoKind_qb_step game P_tgt t (hKind01 t) h0 h1 (hStep t s) ?_
        rintro _ _ h0' h1' (⟨v, s₁⟩ | ⟨_, _, _⟩) _
        · exact ih (Cd.rdec t v) (h0' _) (h1' _) f s₁
        · exact (isQueryBoundP_pure P_tgt _ 0).mono (Nat.zero_le _)

private theorem runFuel_twoKind_qb {S₀ : Sig} {O : Ops S₀} {I : Iface S₀ T}
    {Cd : GameCodec S₀ G} {aOut σ : Ty S₀} (cPost : Comp O I [σ, Cd.Q] (.prod Cd.R σ))
    (hKind01 : ∀ t : G.Domain, game.kind t = 0 ∨ game.kind t = 1)
    (hU : ∀ m', (I.fwdU m').IsQueryBoundP P_tgt 0)
    (hStep : ∀ (t : G.Domain) (s : σ.denote),
      IsQueryBoundP (cPost.eval (.cons s (.cons (Cd.qenc t) .nil))) P_tgt
        (if game.kind t = 0 then M₀ else M₁))
    (dflt : aOut.denote) (oa : OracleComp (unifSpec + G) aOut.denote) :
    ∀ {c₀ c₁ : ℕ}, oa.IsQueryBoundP (fun q => isGameKind game 0 q = true) c₀ →
      oa.IsQueryBoundP (fun q => isGameKind game 1 q = true) c₁ →
      ∀ (fuel : ℕ) (s : σ.denote),
        IsQueryBoundP (runFuel (C := Cd) cPost dflt oa fuel s) P_tgt (c₀ * M₀ + c₁ * M₁) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _ fuel _; cases fuel <;> exact (isQueryBoundP_pure P_tgt _ 0).mono (Nat.zero_le _)
  | query_bind q mx ih =>
    intro c₀ c₁ h0 h1 fuel s
    rcases q with u | t
    · rw [isQueryBoundP_query_bind_iff] at h0 h1
      simp only [runFuel, construct_query_bind, isGameKind, Bool.false_eq_true, ↓reduceIte] at h0 h1 ⊢
      exact (isQueryBoundP_bind (hU u) fun v _ => ih v (h0.2 v) (h1.2 v) fuel s).mono (by omega)
    · cases fuel with
      | zero => exact (isQueryBoundP_pure P_tgt _ 0).mono (Nat.zero_le _)
      | succ f =>
        simp only [runFuel, construct_query_bind]
        exact twoKind_qb_step game P_tgt t (hKind01 t) h0 h1 (hStep t s)
          fun h0' h1' pr _ => ih (Cd.rdec t pr.1) (h0' _) (h1' _) f pr.2

end TwoKindQB

private structure MasterBase (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] : Type 1 where
  S : Setup
  ℓ : ℕ
  MP : ModelPrimArgs ℓ Pt
  qep : ℕ
  w : ℕ
  n : ℕ
  hWin : RAMWordWindow w
  hLaw : LawfulBitCodec Pt
  hPtW : ∃ kw ≤ 512, ∀ p : Pt, (bEnc p).length = kw
  hP : CryptoWellFormedPrimitivesδ MP.P
  hSpqr : SpqrOutBounded MP.P
  b : QueryBudget
  qStart : ℕ
  qs : ℕ → ℕ

namespace MasterBase
variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (mb : MasterBase Pt)

abbrev hw0 := hwPos mb.hWin
abbrev hw4 := hwFour mb.hWin
abbrev nIO := sessionIOBound mb.ℓ mb.qep mb.n
abbrev nAns := sessionGameAnsBound mb.ℓ mb.qep mb.n
abbrev qDR := ∑ i ∈ Finset.range mb.qStart, mb.qs i
abbrev qInst := Finset.sup (Finset.range mb.qStart) mb.qs
abbrev qTot := mb.b.q_total + mb.qStart + mb.qDR
abbrev counts := bhKindCounts mb.b mb.qStart mb.qDR
abbrev cU := bhE2ECostBudgetMin mb.S mb.b mb.qStart mb.qDR mb.qInst mb.qep mb.ℓ
abbrev cK := bhE2ECostBudgetByKindN mb.S mb.b mb.qStart mb.qDR mb.qInst mb.qep mb.ℓ
abbrev cMin := modelStepCostMin mb.S mb.ℓ mb.qep mb.b mb.qStart mb.qs
abbrev S_R :=
  2 * (modelRAMTime mb.S mb.ℓ mb.qep mb.b mb.qStart mb.qs mb.nIO +
    modelRAMTimeByKind mb.S mb.ℓ mb.qep mb.b mb.qStart mb.qs mb.nIO) + mb.nIO + 2
abbrev ws := prefixWire mb.S mb.ℓ Pt
abbrev Cd := CdSat(mb.S, mb.ℓ, Pt, mb.w)
abbrev P_wire := prefixLiftWireShortAns mb.ℓ Pt mb.MP mb.w mb.hw0 mb.nAns
abbrev J := PIf mb.ℓ Pt mb.MP mb.w mb.hw0
abbrev HB := compNatHB mb.nIO
abbrev FB := compNatFB mb.nIO
abbrev BhD := (BhG mb.S mb.ℓ).Domain
abbrev RpTy := PRed2 mb.S mb.ℓ Pt mb.MP mb.w mb.hw0
abbrev SigTy := PrefixExecSigmaTy mb.S mb.ℓ Pt
abbrev CanInv := PrefixCanonicalInv (Pt := Pt) mb.S mb.ℓ mb.b mb.qStart
abbrev CanPreInv (k : ℕ) := PrefixCanonicalPreInv (Pt := Pt) mb.S mb.ℓ mb.b mb.qStart k
abbrev ROrig (k : ℕ) :=
  (redsHalted (Pt := Pt) mb.S mb.ℓ mb.MP.P mb.MP.sp.C mb.MP.sp.K mb.qep
    mb.MP.sp.decT mb.MP.sp.encT mb.b mb.qStart mb.qDR mb.qInst).prefixRed k
abbrev RpSat (k : ℕ) :=
  haltedPurePrefixRed2Sat mb.S mb.ℓ mb.MP mb.qep mb.w mb.hw0 mb.b mb.qStart mb.qDR mb.qInst k
abbrev QcsTy := PrefixLiftQueryCodecSpec mb.ℓ mb.MP mb.w mb.hw0 mb.nIO
abbrev TwoTy := TwoUncoveredInlineOps mb.ℓ Pt mb.w
abbrev E (twoOps : mb.TwoTy) :=
  compFullEMF mb.ℓ Pt mb.w (extraTblOfTwoOps twoOps)
abbrev EC (qcs : mb.QcsTy) :=
  concreteExtCodeC (O := aPO(mb.ℓ, Pt)) (prefixSampCode mb.ℓ Pt mb.MP mb.w mb.hw0) qcs.qc
abbrev xPO (B_orig MO : ℕ) := B_orig * MO + 486 * (mb.nIO + 1)
abbrev xF (cXF : ℕ) := cXF * min mb.cK mb.cU
abbrev roXCap := 98 * mb.nIO + 10 * mb.w + 1600000
abbrev roB := 35 * (122 * 1690) + mb.roXCap
abbrev Δ (Rp' : mb.RpTy) (B_orig MO : ℕ) :=
  bhQueryTightTD mb.w mb.nIO + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost + mb.xPO B_orig MO + 1000000
abbrev Δt (Rp' : mb.RpTy) (B_orig MO : ℕ) :=
  bhQueryTD mb.w mb.nIO + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost + mb.xPO B_orig MO + 1000000
abbrev Inv1 (Rp' : mb.RpTy) (B_orig MO : ℕ) :=
  Inv1N mb.w (aEnc mb.ℓ Pt) mb.HB (mb.Δ Rp' B_orig MO) mb.qTot mb.qTot Rp'.σ
abbrev Inv2 (Rp' : mb.RpTy) (B_orig MO : ℕ) :=
  Inv2N mb.w (aEnc mb.ℓ Pt) mb.HB (mb.Δ Rp' B_orig MO) mb.qTot mb.qTot Rp'.σ
abbrev InvP (Rp' : mb.RpTy) (B_orig MO : ℕ) :=
  fun t => InvPQT mb.S mb.ℓ mb.w mb.FB mb.HB (mb.Δ Rp' B_orig MO) mb.qTot mb.qTot Pt Rp'.π Rp'.σ t
abbrev rc0 (Rp' : mb.RpTy)
    (twoOps : mb.TwoTy)
    (qcs : mb.QcsTy) (B_orig cXF MO : ℕ) :=
  guardedRC2Of mb.S mb.ℓ mb.MP mb.qep mb.w mb.n mb.hWin Rp' twoOps qcs
    (mb.xPO B_orig MO) (mb.xPO B_orig MO) (mb.xF cXF)
abbrev WOK : Prop :=
  RAMWidthOK mb.w (2 * (modelRAMTime mb.S mb.ℓ mb.qep mb.b mb.qStart mb.qs mb.nIO +
    modelRAMTimeByKind mb.S mb.ℓ mb.qep mb.b mb.qStart mb.qs mb.nIO)) mb.nIO
abbrev RpG (k : ℕ) :=
  haltedPurePrefixRed2Guarded mb.S mb.ℓ mb.MP mb.qep mb.w mb.hw0 mb.b mb.qStart mb.qDR mb.qInst k
abbrev qcs0 :=
  prefixLiftQueryCodecSpecInst mb.ℓ mb.qep mb.w mb.n mb.MP mb.hWin mb.hLaw mb.hPtW mb.hP mb.hSpqr
abbrev R1Inv (k : ℕ) := PrefixReach1Inv mb.S mb.ℓ mb.nIO mb.b mb.qStart mb.qTot mb.CanInv (mb.CanPreInv k)
abbrev RPInv := PrefixReachPInv mb.S mb.ℓ mb.nIO mb.b mb.qStart mb.qTot mb.CanInv
abbrev R2Inv := PrefixReach2Inv mb.S mb.ℓ mb.nIO mb.b mb.qStart mb.qTot mb.CanInv
abbrev p8 := @isPow8Tag mb.ℓ Pt _ mb.MP mb.w mb.hw0
abbrev qf1 := prefixNoSessQDom mb.ℓ Pt mb.MP mb.w mb.hw0
abbrev qf2 := prefixStage2QDom mb.ℓ Pt mb.MP mb.w mb.nIO mb.hw0

end MasterBase

private theorem haltedPurePrefixRed2Guarded_modelCls1_byKind {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (mb : MasterBase Pt) {k : ℕ} (hk : k < mb.qStart)
    (Rp' : mb.RpTy) (hRp' : Rp' = mb.RpG k)
    (oa : OracleComp (unifSpec + BhG mb.S mb.ℓ) Bool)
    (hAGB : AdvGameBounded mb.ws.game mb.qTot mb.counts mb.nIO oa) :
    let P1 := fun i => modelCls mb.ℓ Pt (SessG mb.ℓ).Domain 1 i = true
    IsQueryBoundP (Rp'.eval1 (fun _ => oa) () mb.qTot false) P1 (2 * mb.cK) ∧
      ∀ p ∈ support (Rp'.eval1 (fun _ => oa) () mb.qTot false),
        ∀ flip : Bool, IsQueryBoundP (Rp'.eval2 p.2 flip mb.qTot false) P1 (2 * mb.cK) := by
  subst hRp'; intro P1
  obtain ⟨R0, hR0⟩ : ∃ R0, R0 = (redsHalted (Pt := Pt) mb.S mb.ℓ mb.MP.P mb.MP.sp.C mb.MP.sp.K
      mb.qep mb.MP.sp.decT mb.MP.sp.encT mb.b mb.qStart mb.qDR mb.qInst).prefixRed k := ⟨_, rfl⟩
  let RpG := guardPurePrefixRed2 mb.S mb.ℓ mb.w
    (liftPureRed2 mb.MP (withCodec2Sat mb.w (reSampR2 (e2eSessionReSampFn mb.ℓ Pt mb.w mb.hw0) R0)))
  rw [show mb.RpG k = RpG by subst hR0; rfl]
  obtain ⟨hU, hInit_qb, hCd_qb, hRes_qb, hFin_qb, hPre0, hPost0⟩ :=
    haltedPurePrefixRed2Guarded_phase_mprimQB_w mb.S mb.ℓ mb.MP mb.qep mb.w mb.hw0
      mb.b mb.qStart mb.qs R0 hR0 RpG rfl
  let MO := max R0.handlePre.cost R0.handlePost.cost
  have hKind01 : ∀ t : mb.BhD, mb.ws.game.kind t = 0 ∨ mb.ws.game.kind t = 1 := by
    intro t; rcases bhQueryKind_eq_zero_or_roQuery t with hk0 | ⟨_, rfl⟩
    · exact Or.inl (by change (bhQueryKind t).val = 0; rw [hk0]; rfl)
    · exact Or.inr rfl
  have mkKindQB : ∀ {u : Ty (atomicSig mb.ℓ Pt)} {c : ℕ}
      (f : mb.BhD → RpG.σ.denote → OracleComp (unifSpec + WChal mb.ℓ Pt) u.denote),
      c ≤ MO →
      (∀ t s, IsQueryBoundP (f t s) P1 (if bhQueryKind t = 1 then min c 1689 else c)) →
      ∀ t s, IsQueryBoundP (f t s) P1 (if mb.ws.game.kind t = 0 then MO else 1689) := by
    intro _ _ f hc hf t s
    rcases bhQueryKind_eq_zero_or_roQuery t with hk0 | ⟨sec, rfl⟩
    · have h0 := hf t s; simp only [show ¬ bhQueryKind t = 1 by rw [hk0]; decide, ↓reduceIte] at h0
      simp only [show mb.ws.game.kind t = 0 by change (bhQueryKind t).val = 0; rw [hk0]; rfl,
        ↓reduceIte]
      exact h0.mono hc
    · have h0 := hf (.inl (.inl (.roQuery sec))) s
      simp only [show bhQueryKind (.inl (.inl (.roQuery sec)) : (BhG mb.S mb.ℓ).Domain) = 1 from rfl,
        ↓reduceIte] at h0
      simp only [show mb.ws.game.kind (.inl (.inl (.roQuery sec))) = 1 from rfl,
        Nat.one_ne_zero, ↓reduceIte]
      exact h0.mono (Nat.min_le_right _ _)
  have hPre_qb := mkKindQB _ (le_max_left _ _) hPre0
  have hPost_qb := mkKindQB _ (le_max_right _ _) hPost0
  have hUnl : (R0.init.cost + R0.chDone.cost + R0.resume.cost + R0.finish.cost) +
      mb.counts 0 * MO + mb.counts 1 * 1689 ≤ 2 * mb.cK := by
    subst hR0
    exact redsHalted_prefixRed_unlifted_costs_le (Pt := Pt) mb.S mb.ℓ mb.MP.P mb.MP.sp.C mb.MP.sp.K
      mb.qep mb.MP.sp.decT mb.MP.sp.encT mb.b mb.qStart mb.qs hk
  refine ⟨?_, fun ⟨c0, m⟩ hp flip => ?_⟩
  · dsimp only [TwoStageCostedReduction.eval1]
    refine (isQueryBoundP_bind (hInit_qb (.cons () .nil)) fun initOut _ =>
      isQueryBoundP_bind (m := R0.chDone.cost)
        (run1_twoKind_qb mb.ws.game P1 (M₀ := MO) (M₁ := 1689) RpG hKind01 hU
          hPre_qb false oa (hAGB.2.1 0) (hAGB.2.1 1) mb.qTot initOut.2) fun m0 _ => ?_).mono
      (by omega)
    cases m0 with
    | done b_out s_out =>
      exact (isQueryBoundP_bind (hCd_qb (.cons s_out (.cons b_out .nil)))
        fun _ _ => isQueryBoundP_pure P1 _ 0).mono (Nat.add_zero _).le
    | paused _ _ _ _ _ => exact (isQueryBoundP_pure P1 _ 0).mono (Nat.zero_le R0.chDone.cost)
  · cases m with
    | done b_out s_out =>
      dsimp only [TwoStageCostedReduction.eval2]; rw [pure_bind]
      exact (hFin_qb (.cons s_out (.cons b_out (.cons flip .nil)))).mono (by omega)
    | paused t c_ctx pv s_p cont =>
      have hEval1P : ∀ {P_s : (unifSpec + BhG mb.S mb.ℓ).Domain → Prop} [DecidablePred P_s] {q : ℕ},
          oa.IsQueryBoundP P_s q → ∀ v, (cont v).IsQueryBoundP P_s q := fun {P_s _ q} hq => by
        dsimp only [TwoStageCostedReduction.eval1] at hp
        rw [mem_support_bind_iff] at hp; obtain ⟨⟨_, s0⟩, -, hp⟩ := hp
        rw [mem_support_bind_iff] at hp; obtain ⟨m0, hm0, hp⟩ := hp
        cases m0 with
        | done _ _ =>
          dsimp only at hp; rw [mem_support_bind_iff] at hp; obtain ⟨_, -, hp⟩ := hp
          rw [support_pure, Set.mem_singleton_iff] at hp; cases (Prod.mk.inj hp).2
        | paused _ _ _ _ _ =>
          dsimp only at hp; rw [support_pure, Set.mem_singleton_iff] at hp
          rw [← (Prod.mk.inj hp).2] at hm0
          exact paused_qb_of_mem_support_run1_local RpG false hq mb.qTot s0 t c_ctx pv s_p cont hm0
      dsimp only [TwoStageCostedReduction.eval2]
      exact (isQueryBoundP_bind (hRes_qb (.cons s_p (.cons pv (.cons flip .nil)))) fun rs _ =>
        isQueryBoundP_bind (runFuel_twoKind_qb mb.ws.game P1 (M₀ := MO) (M₁ := 1689) RpG.handlePost
          hKind01 hU hPost_qb false (cont (mb.Cd.rdec t rs.1))
          (hEval1P (hAGB.2.1 0) _) (hEval1P (hAGB.2.1 1) _) mb.qTot rs.2)
          fun pOut _ => hFin_qb (.cons pOut.2 (.cons pOut.1 (.cons flip .nil)))).mono (by omega)

private abbrev KernelQB2 {Pt : Type} [BitCodec Pt] (S : Setup) (ℓ w nIO qTot qsk bnd : ℕ)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (counts : Fin 2 → ℕ)
    (R : TwoStageRAMTransducer) : Prop :=
  let implH := restrictAnsPred (spec := WChal ℓ Pt) (MPrimSessHonest ℓ)
  let pred : Fin 2 → (unifSpec + WChal ℓ Pt).Domain → Prop :=
    fun j q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true
  ∀ (oa : OracleComp (unifSpec + BhG S ℓ) Bool),
    BhTargetAdvPerInstanceBounded S oa b qStart qs →
    AdvGameBounded (prefixWire S ℓ Pt).game qTot counts nIO oa →
    (∀ j : Fin 2, IsQueryBoundP (simulateQ implH
        (R.eval1Kernel w mN (prefixWire S ℓ Pt) (fun _ => oa) () qTot))
      (pred j) (![0, bnd] j)) ∧
    (∀ p ∈ support (simulateQ implH
          (R.eval1Kernel w mN (prefixWire S ℓ Pt) (fun _ => oa) () qTot)),
      ∀ (flip : Bool) (j : Fin 2), IsQueryBoundP (simulateQ implH
          (R.eval2Kernel w mN (prefixWire S ℓ Pt) p.2 flip qTot))
        (pred j) (![qsk, bnd] j))

private theorem kernel_qb_min_of_coup {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (mb : MasterBase Pt) {k : ℕ} (hk : k < mb.qStart)
    (R : TwoStageRAMTransducer) (Rp' : mb.RpTy)
    (hRp' : Rp' = mb.RpG k) (s_dflt : Rp'.σ.denote)
    (A : AnsPred mb.J)
    (RelM : RAMTransducerMid (BhG mb.S mb.ℓ) Bool R.r →
      Mid (BhG mb.S mb.ℓ) Bool Rp'.π.denote Rp'.σ.denote PrefixCtx → Prop)
    (hHonest : ∀ g z u,
      u ∈ support (restrictAnsPred (spec := WChal mb.ℓ Pt) (MPrimSessHonest mb.ℓ)
        (mb.J.enc g z)) →
        A g z (mb.J.dec g z u))
    (hK1 : let J := mb.J
      ∀ oa : OracleComp (unifSpec + BhG mb.S mb.ℓ) Bool, AllGameQueriesFit mb.nIO oa →
        Coup (fun p q => p.1 = q.1 ∧ RelM p.2 q.2)
          (simulateQ (liftImpl (implA J A)) (R.eval1Kernel mb.w mN
            (mb.ws.withBridges (wireBridgeT J) (wireBridgeT J)) (fun _ => oa) () mb.qTot))
          (simulateQ (liftImpl (implA J A)) (wireEval1 Rp' (fun _ => oa) () mb.qTot false)))
    (hK2 : let J := mb.J
      ∀ mid m, RelM mid m → ∀ flip : Bool,
        simulateQ (implA J A) (R.eval2Kernel mb.w mN
            (mb.ws.withBridges (wireBridgeT J) (wireBridgeT J)) mid flip mb.qTot) =
          simulateQ (implA J A) (wireEval2 Rp' m flip mb.qTot false))
    (hQB : KernelQB2 (Pt := Pt) mb.S mb.ℓ mb.w mb.nIO mb.qTot (mb.qs k) mb.cU
      mb.b mb.qStart mb.qs mb.counts R) :
    KernelQB2 (Pt := Pt) mb.S mb.ℓ mb.w mb.nIO mb.qTot (mb.qs k)
      (min (2 * mb.cMin) mb.cU) mb.b mb.qStart mb.qs mb.counts R := by
  intro oa hBh hAGB
  let J := mb.J
  let ws' := mb.ws.withBridges (wireBridgeT J) (wireBridgeT J)
  let eW := WireIso.ofBij (prefixWireBij mb.ℓ Pt mb.MP mb.w mb.hw0)
  have hMinEq : min (2 * mb.cMin) mb.cU = min (2 * mb.cK) mb.cU := by
    dsimp only [MasterBase.cMin, modelStepCostMin, MasterBase.cU, MasterBase.cK,
      MasterBase.qDR, MasterBase.qInst]; omega
  obtain ⟨hQB1, hQB2⟩ := hQB oa hBh hAGB
  obtain ⟨hByK1, hByK2⟩ := haltedPurePrefixRed2Guarded_modelCls1_byKind mb hk Rp' hRp' oa hAGB
  have hTr1 : R.eval1Kernel mb.w mN mb.ws (fun _ => oa) () mb.qTot =
      simulateQ ws'.bridge₁.toQueryImpl (R.eval1Kernel mb.w mN ws' (fun _ => oa) () mb.qTot) := by
    rw [← eval1_prefixWire_eq_eval1Kernel mb.S mb.ℓ R,
      eval1_transport eW (b₁ := wireBridgeT J) (b₂ := wireBridgeT J) (R := R) (wd := mb.w)
        (M := mN) (w := mb.ws)
        (fun q => by rw [bridgeCompatJ_prefixLift₁ mb.ℓ Pt mb.S mb.MP mb.w mb.hw0 q, wireBridgeT_toQueryImpl])]
    rfl
  have hTr2 : ∀ mid flip, R.eval2Kernel mb.w mN mb.ws mid flip mb.qTot =
      simulateQ ws'.bridge₂.toQueryImpl (R.eval2Kernel mb.w mN ws' mid flip mb.qTot) := fun _ _ => by
    rw [← eval2_prefixWire_eq_eval2Kernel mb.S mb.ℓ R,
      eval2_transport eW (b₁ := wireBridgeT J) (b₂ := wireBridgeT J) (R := R) (wd := mb.w)
        (M := mN) (w := mb.ws)
        (fun q => by rw [bridgeCompatJ_prefixLift₂ mb.ℓ Pt mb.S mb.MP mb.w mb.hw0 q, wireBridgeT_toQueryImpl])]
    rfl
  let implH := restrictAnsPred (spec := WChal mb.ℓ Pt) (MPrimSessHonest mb.ℓ)
  let chalH : QueryImpl _ (StateT Unit _) := fun q => StateT.lift (implH q)
  have hRunLift : ∀ {α : Type} (X : OracleComp (unifSpec + WChal mb.ℓ Pt) α),
      (simulateQ chalH X).run' () = simulateQ implH X := fun X => by
    have hr : (simulateQ chalH X).run () = (fun a => (a, ())) <$> simulateQ implH X := by
      induction X using OracleComp.inductionOn with
      | pure _ => simp
      | query_bind _ _ ih =>
        simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, chalH, StateT.run_lift,
          bind_assoc, pure_bind, ih, map_bind]
    rw [StateT.run'_eq, hr, Functor.map_map]; exact id_map _
  have hAnsInv : AnswersInSInv (chalH ∘ₛ wireBridge J) A (fun _ => True) := by
    refine ⟨fun _ _ _ _ _ => trivial, fun g z _ _ p hp => ⟨?_, trivial⟩⟩
    change p ∈ support ((simulateQ chalH
      (J.dec g z <$> liftM ((unifSpec + WChal mb.ℓ Pt).query (J.enc g z)))).run ()) at hp
    rw [simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map] at hp
    obtain ⟨⟨u, ⟨⟩⟩, hu, rfl⟩ := hp
    rw [show (chalH (J.enc g z)).run () = (implH (J.enc g z)) >>= fun a => pure (a, ()) from rfl,
      mem_support_bind_iff] at hu
    obtain ⟨_, hu', hP⟩ := hu
    simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hP
    exact hHonest g z u (hP.1 ▸ hu')
  let dfltCtx : PrefixCtx := (bhIdKeyOf [], bhIdKeyOf [], 0)
  obtain ⟨Jp, hJp1, hJp2, hJpRel⟩ := exists_joint_run'_of_coup_implA A (chalH ∘ₛ wireBridge J)
    (fun _ => True) hAnsInv (dfltCtx, .done false (RAMSnapshot.empty R.r))
    (dfltCtx, .done false s_dflt) (hK1 oa hAGB.2.2) () trivial
  rw [QueryImpl.simulateQ_compose, hRunLift,
    show wireBridge J = ws'.bridge₁.toQueryImpl from (wireBridgeT_toQueryImpl J).symm, ← hTr1] at hJp1
  rw [QueryImpl.simulateQ_compose, hRunLift, simulateQ_wireEval1] at hJp2
  have hImplH_pres1 : ∀ {α : Type} (X : OracleComp (unifSpec + WChal mb.ℓ Pt) α) {m : ℕ},
      IsQueryBoundP X (fun q => modelCls mb.ℓ Pt (SessG mb.ℓ).Domain 1 q = true) m →
      IsQueryBoundP (simulateQ implH X)
        (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds mb.ℓ Pt 1 t) = true) m :=
    fun X _ hX =>
      isQueryBoundP_simulateQ_of_imp implH _ _
        (fun q hqf => by
          rcases q with u | (pq | sq)
          · exact isQueryBoundP_single_query _ (Sum.inl u) 0 (by simp)
          · exact (isQueryBoundP_map_iff ..).2 (isQueryBoundP_single_query _ (Sum.inr (Sum.inl pq)) 0 (by simp [modelCls] at hqf))
          · exact (isQueryBoundP_map_iff ..).2 (isQueryBoundP_single_query _ (Sum.inr (Sum.inr sq)) 0 (by simp [modelSessChalPreds])))
        (fun q hqt => by
          rcases q with _ | (pq | sq)
          · simp [modelCls] at hqt
          · exact (isQueryBoundP_map_iff ..).2 (isQueryBoundP_single_query _ (Sum.inr (Sum.inl pq)) 1 (fun _ => Nat.zero_lt_one))
          · exact (isQueryBoundP_map_iff ..).2 (isQueryBoundP_single_query _ (Sum.inr (Sum.inr sq)) 1 (fun _ => Nat.zero_lt_one)))
        X hX
  refine ⟨fun j => ?_, fun p hp flip j => ?_⟩
  · fin_cases j
    · simpa only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero] using hQB1 0
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hMinEq]; refine isQueryBoundP_min _ ?_ (by simpa using hQB1 1)
      have hUnitEq : Prod.fst <$> simulateQ implH (R.eval1Kernel mb.w mN mb.ws (fun _ => oa) () mb.qTot) =
          Prod.fst <$> simulateQ implH (Rp'.eval1 (fun _ => oa) () mb.qTot false) := by
        have h1 := congrArg (Prod.fst <$> ·) hJp1; have h2 := congrArg (Prod.fst <$> ·) hJp2
        simp only [Functor.map_map] at h1 h2
        rw [← h1, ← h2, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
        exact OracleComp.bind_congr_of_forall_mem_support Jp fun pair hp => congrArg pure (hJpRel pair hp).1
      have hBnd := hImplH_pres1 _ hByK1
      rw [← isQueryBoundP_map_iff (f := Prod.fst), ← hUnitEq, isQueryBoundP_map_iff] at hBnd
      convert hBnd using 1; funext q; rcases q with _ | _ <;> rfl
  · fin_cases j
    · simpa only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero] using hQB2 p hp flip 0
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hMinEq]; refine isQueryBoundP_min _ ?_ (by simpa using hQB2 p hp flip 1)
      rw [← hJp1, support_map, Set.mem_image] at hp; obtain ⟨pair, hpair, rfl⟩ := hp
      have hSupSim : ∀ {α : Type} (mx : OracleComp (unifSpec + WChal mb.ℓ Pt) α) {a},
          a ∈ support (simulateQ implH mx) → a ∈ support mx := fun mx => by
        induction mx using OracleComp.inductionOn with
        | pure _ => intro _ ha; rw [simulateQ_pure, support_pure, Set.mem_singleton_iff] at ha; subst ha; simp
        | query_bind _ _ ih =>
          intro _ ha; rw [simulateQ_query_bind, mem_support_bind_iff] at ha
          obtain ⟨u, -, hau⟩ := ha; rw [mem_support_bind_iff]; exact ⟨u, by simp; trivial, ih u hau⟩
      have hPair2Mem := hSupSim _ (by rw [← hJp2, support_map, Set.mem_image]; exact ⟨pair, hpair, rfl⟩)
      have hRun2 := congrArg (Prod.fst <$> ·) (run_eq_of_implA A (chalH ∘ₛ wireBridge J)
        (fun _ => True) hAnsInv false (hK2 pair.1.2 pair.2.2 (hJpRel pair hpair).2 flip) () trivial)
      change (simulateQ (chalH ∘ₛ wireBridge J) _).run' () = (simulateQ (chalH ∘ₛ wireBridge J) _).run' () at hRun2
      rw [QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose, hRunLift, hRunLift, simulateQ_wireEval2,
        show wireBridge J = ws'.bridge₂.toQueryImpl from
          (wireBridgeT_toQueryImpl J).symm, ← hTr2 pair.1.2 flip] at hRun2
      rw [hRun2]; convert hImplH_pres1 _ (hByK2 pair.2 hPair2Mem flip) using 1
      funext q; rcases q with _ | _ <;> rfl

/-! ## §4. Unified Arithmetic, Budget, Word-Slack, `sR`, & Layout Bounds -/

private theorem wExec_tight_bound {B_orig cXF MO w nIO qTot cnt0 cnt1 c c_K c_min xPO xF W_exec : ℕ}
    (hB_orig : B_orig ≤ 22000) (hcXF : cXF ≤ 2000) (hw192 : w ≤ 192) (hn268 : 268435456 ≤ nIO)
    (hcnt0_q : cnt0 ≤ qTot) (hcnt1_q : cnt1 ≤ qTot) (hqMO : qTot * MO ≤ c)
    (hkMO : cnt0 * MO ≤ 2 * c_K) (hc_min : c_min = min c c_K)
    (hxPO : xPO = B_orig * MO + 486 * (nIO + 1)) (hxF : xF = cXF * min c_K c)
    (hW : W_exec = cnt0 * (xPO / 64) + cnt1 * ((98 * nIO + 10 * w + 1600000) / 64) + 3906 + xF / 64) :
    W_exec ≤ 720 * c_min + 10 * ((qTot + 1) * (nIO + 1)) := by
  have hxPO_div : xPO / 64 ≤ 344 * MO + 8 * (nIO + 1) := by
    subst hxPO; have := Nat.mul_le_mul_right MO hB_orig
    exact (Nat.div_le_div_right (by linarith : _ ≤ (344 * MO + 8 * (nIO + 1)) * 64)).trans
      (by rw [Nat.mul_div_cancel _ (by decide)])
  have hcnt0_MO : cnt0 * MO ≤ 2 * c_min := by
    rw [hc_min]; rcases Nat.le_total c c_K with hle | hle
    · rw [Nat.min_eq_left hle]; exact (Nat.mul_le_mul_right MO hcnt0_q).trans (hqMO.trans (by omega))
    · rw [Nat.min_eq_right hle]; exact hkMO
  have hcnt0_xPO : cnt0 * (xPO / 64) ≤ 688 * c_min + 8 * (qTot * (nIO + 1)) := by
    have hstep : cnt0 * (xPO / 64) ≤ 344 * (cnt0 * MO) + 8 * (cnt0 * (nIO + 1)) :=
      (Nat.mul_le_mul_left cnt0 hxPO_div).trans (by ring_nf; exact le_rfl)
    have := Nat.mul_le_mul_right (nIO + 1) hcnt0_q; linarith
  have hro_div : (98 * nIO + 10 * w + 1600000) / 64 ≤ 2 * (nIO + 1) :=
    (Nat.div_le_div_right (by linarith : _ ≤ (2 * (nIO + 1)) * 64)).trans
      (by rw [Nat.mul_div_cancel _ (by decide)])
  have hcnt1_ro : cnt1 * ((98 * nIO + 10 * w + 1600000) / 64) ≤ 2 * (qTot * (nIO + 1)) :=
    ((Nat.mul_le_mul_left cnt1 hro_div).trans (Nat.mul_le_mul_right _ hcnt1_q)).trans
      (by ring_nf; exact le_rfl)
  have hxF_div : xF / 64 ≤ 32 * c_min := by
    subst hxF; rw [show min c_K c = c_min by rw [hc_min, Nat.min_comm]]
    have := Nat.mul_le_mul_right c_min hcXF
    exact (Nat.div_le_div_right (by linarith : _ ≤ (32 * c_min) * 64)).trans
      (by rw [Nat.mul_div_cancel _ (by decide)])
  have hio10 : 8 * (qTot * (nIO + 1)) + 2 * (qTot * (nIO + 1)) + 1 * (nIO + 1) ≤
      10 * ((qTot + 1) * (nIO + 1)) := by
    have := Nat.mul_le_mul_right (nIO + 1) (by omega : 10 * qTot + 1 ≤ 10 * (qTot + 1)); linarith
  rw [hW]; linarith

private theorem bhE2ECostBudgetByKindN_le_two_mul_bhE2ECostBudgetMin
    (S : Setup) (b : QueryBudget) (qStart qDR qInst qep ℓ w : ℕ)
    (hw192 : w ≤ 192) (h3q : 3 * (b.q_total + qStart + qDR) + 1 < 2 ^ w) :
    bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ ≤
      2 * bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ := by
  let qOn := min b.q_on b.q_total; let qRo := min b.q_ro b.q_total
  let Q := b.q_total + qStart + qDR; let Qon := qOn + qStart + qDR
  have hM_on : qOn ≤ b.q_total := Nat.min_le_right _ _
  have hM_ro : qRo ≤ b.q_total := Nat.min_le_right _ _
  have hLogLe : Nat.log 2 (qRo + 2 * Qon + 1) ≤ 191 := by
    have hLt := Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _)
      (lt_of_le_of_lt (by omega : qRo + 2 * Qon + 1 ≤ 3 * Q + 1)
        (lt_of_lt_of_le h3q (Nat.pow_le_pow_right (by decide) hw192)))
    rw [Nat.succ_eq_add_one] at hLt; omega
  clear h3q hw192
  have hMFJ : 25000 ≤ _root_.CryptoGames.LibsignalSession.maxForwardJumps := by
    unfold _root_.CryptoGames.LibsignalSession.maxForwardJumps; norm_num
  have hRoTerm : ∀ k : ℕ, 2 ^ 10 ≤ k →
      2 ^ 13 * (qRo + Qon) * (Nat.log 2 (qRo + 2 * Qon + 1) + 1 + 4) ≤ k * (Q + 1) * 25000 := fun k hk => by
    have hL := Nat.mul_le_mul
      (Nat.mul_le_mul_left (2 ^ 13) (by omega : qRo + Qon ≤ 2 * (Q + 1)))
      (by omega : Nat.log 2 (qRo + 2 * Qon + 1) + 1 + 4 ≤ 196)
    have hC : (2 : ℕ) ^ 13 * 2 * 196 ≤ k * 25000 :=
      (by norm_num : (2 : ℕ) ^ 13 * 2 * 196 ≤ 2 ^ 10 * 25000).trans (Nat.mul_le_mul_right 25000 hk)
    calc _ ≤ 2 ^ 13 * (2 * (Q + 1)) * 196 := hL
      _ = (2 ^ 13 * 2 * 196) * (Q + 1) := by ring
      _ ≤ (k * 25000) * (Q + 1) := Nat.mul_le_mul_right _ hC
      _ = k * (Q + 1) * 25000 := by ring
  have h2 : ∀ x y : ℕ, x + x + y ≤ 2 * (x + y) := fun _ _ => by omega
  let stepOf := fun q : ℕ =>
    q + min q S.N_opk_tot + min qStart (min q S.N_send_tot) + qInst + Nat.log 2 qep +
      10 * (min q S.N_id + min q S.N_spk_tot + min q S.N_send_tot + min q S.N_recv_tot) +
      _root_.CryptoGames.LibsignalSession.maxForwardJumps + ℓ + 1
  have hRHS : ∀ q, 25000 ≤ stepOf q := fun q =>
    hMFJ.trans (Nat.le_trans (Nat.le_add_left _ _)
      (Nat.le_trans (Nat.le_add_right _ ℓ) (Nat.le_add_right _ 1)))
  unfold bhE2ECostBudgetMin
  rcases le_total (bhE2ECostBudget S b qStart qDR qInst qep ℓ)
      (bhE2ECostBudgetSplit S b qStart qDR qInst qep ℓ) with hle | hle
  · rw [Nat.min_eq_left hle]; unfold bhE2ECostBudgetByKindN bhE2ECostBudget; dsimp only
    have hMin : ∀ n : ℕ, min qOn n ≤ min b.q_total n := fun n =>
      Nat.le_min.mpr ⟨(Nat.min_le_left _ _).trans hM_on, Nat.min_le_right _ _⟩
    have hInst : min qStart (min qOn S.N_send_tot) ≤ min qStart (min b.q_total S.N_send_tot) :=
      Nat.le_min.mpr ⟨Nat.min_le_left _ _, (Nat.min_le_right _ _).trans (hMin _)⟩
    have hId := hMin S.N_id; have hSpk := hMin S.N_spk_tot
    have hOpk := hMin S.N_opk_tot; have hSend := hMin S.N_send_tot; have hRecv := hMin S.N_recv_tot
    have hT1 : 2 ^ 10 * (Qon + 1) * stepOf qOn ≤ 2 ^ 10 * (Q + 1) * stepOf b.q_total :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by dsimp only [stepOf]; omega)
    have hT2 := (hRoTerm (2 ^ 10) le_rfl).trans (Nat.mul_le_mul_left _ (hRHS b.q_total))
    have hF := Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ 13) hInst)
      (by omega : min qOn S.N_id + min qOn S.N_spk_tot + min qOn S.N_recv_tot + 1 ≤
        min b.q_total S.N_id + min b.q_total S.N_spk_tot + min b.q_total S.N_recv_tot + 1)
    exact (Nat.add_le_add (Nat.add_le_add hT1 hT2) hF).trans (h2 _ _)
  · rw [Nat.min_eq_right hle]; unfold bhE2ECostBudgetByKindN bhE2ECostBudgetSplit; dsimp only
    have hT1 := Nat.mul_le_mul_right (stepOf qOn)
      (Nat.mul_le_mul (by decide : (2 : ℕ) ^ 10 ≤ 2 ^ 11) (by omega : Qon + 1 ≤ Q + 1))
    have hT2 := (hRoTerm (2 ^ 11) (by decide)).trans (Nat.mul_le_mul_left _ (hRHS qOn))
    exact (Nat.add_le_add (Nat.add_le_add hT1 hT2) le_rfl).trans (h2 _ _)

private theorem red2_totalCost_bounds_w {S₀ : Sig} {O : Ops S₀} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut ch rIn2 out : Ty S₀}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (qTot : ℕ) :
    qTot * max R.handlePre.cost R.handlePost.cost + R.finish.cost ≤ R.totalCost qTot ∧
      R.init.cost + R.chDone.cost + R.resume.cost + R.finish.cost +
        2 * (qTot * max R.handlePre.cost R.handlePost.cost) ≤ 2 * R.totalCost qTot := by
  have hmul := Nat.mul_le_mul_left qTot
    ((Nat.le_add_right _ _).trans (Nat.le_max_right I.uCost (max R.handlePre.cost R.handlePost.cost + Cd.codecCost)))
  have hcd1 := le_max_left R.chDone.cost R.resume.cost
  have hcd2 := le_max_right R.chDone.cost R.resume.cost
  unfold TwoStageCostedReduction.totalCost; exact ⟨by linarith, by linarith⟩

private theorem guardedRC2Of_phaseOverhead_bounds_w {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [Inhabited Pt] (mb : MasterBase Pt)
    (Rp' : mb.RpTy) (twoOps : mb.TwoTy)
    (qcs : mb.QcsTy) (xP xO xF : ℕ)
    (rc : RedCode2)
    (hrc : rc = guardedRC2Of mb.S mb.ℓ mb.MP mb.qep mb.w mb.n mb.hWin Rp' twoOps qcs xP xO xF) :
    phaseOverhead rc.init + phaseOverhead rc.cd + phaseOverhead rc.res + phaseOverhead rc.fin ≤
        xF + (mb.nIO + 1) ∧
      phaseOverhead rc.pre ≤ xP + 165 * (mb.nIO + 1) ∧
      phaseOverhead rc.post ≤ xO + 165 * (mb.nIO + 1) ∧
      max (phaseOverhead rc.pre) (phaseOverhead rc.post) ≤ max xP xO + 165 * (mb.nIO + 1) := by
  subst hrc
  let nIO := mb.nIO
  let rc := guardedRC2Of mb.S mb.ℓ mb.MP mb.qep mb.w mb.n mb.hWin Rp' twoOps qcs xP xO xF
  have hn268 : 268435456 ≤ nIO :=
    (by norm_num : 268435456 ≤ 2 ^ 28 + 2 ^ 23).trans (two_pow_28_le_sessionIOBound mb.ℓ mb.qep mb.n)
  have hw192 : mb.w ≤ 192 := mb.hWin.2
  have hPreLe : phaseOverhead rc.pre ≤ xP + 165 * (nIO + 1) := by
    change (guardedTDS mb.w nIO + 5) + (25 + (3 + 2 * guardedTSP nIO)) + xP + 1 ≤ _
    clear_value nIO rc; dsimp only [guardedTDS, bhQueryTightTD, guardedTSP]; omega
  have hPostLe : phaseOverhead rc.post ≤ xO + 165 * (nIO + 1) := by
    change (guardedTDS mb.w nIO + 5) + (14 + (3 + 2 * guardedTSO nIO)) + xO + 1 ≤ _
    clear_value nIO rc; dsimp only [guardedTDS, bhQueryTightTD, guardedTSO]; omega
  have hEndLe : phaseOverhead rc.init + phaseOverhead rc.cd + phaseOverhead rc.res +
      phaseOverhead rc.fin ≤ xF + (nIO + 1) := by
    change ((1 + (compNatTDI mb.w + 5)) + (7 + (2 + 2 * compNatTSI)) + 0 + 1) +
      ((compNatTDC mb.w + 5) + (4 + (2 + 2 * compNatTSC)) + 250000 + 1) +
      ((compNatTDR mb.w + 18) + (14 + (3 + 2 * guardedTSR)) + 0 + 1) +
      ((compNatTDF mb.w + 11) + (3 + (2 + 2 * compNatTSF)) + xF + 1) ≤ _
    clear_value nIO rc
    dsimp only [compNatTDI, compNatTSI, compNatTDC, compNatTSC, compNatTDR, guardedTSR,
      compNatTDF, compNatTSF]; omega
  exact ⟨hEndLe, hPreLe, hPostLe,
    max_le (hPreLe.trans (Nat.add_le_add_right (le_max_left _ _) _))
      (hPostLe.trans (Nat.add_le_add_right (le_max_right _ _) _))⟩

private theorem prefixWords_budgets_only_at_w {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (mb : MasterBase Pt)
    (B_orig cXF : ℕ) (hB_orig_22k : B_orig ≤ 22000) (hcXF_2k : cXF ≤ 2000)
    {k : ℕ} (hk : k < mb.qStart) (h3q : 3 * mb.qTot + 1 < 2 ^ mb.w)
    (twoOps : mb.TwoTy)
    (qcs : mb.QcsTy)
    (Rp' : mb.RpTy) (hRpEq : Rp' = mb.RpG k)
    (MO : ℕ) (hMO : MO = max (mb.ROrig k).handlePre.cost (mb.ROrig k).handlePost.cost)
    (E : ExtCode (aPO(mb.ℓ, Pt))) (EC : ExtCodeC (aPO(mb.ℓ, Pt)) mb.J)
    (rc : RedCode2) (hrc : rc = mb.rc0 Rp' twoOps qcs B_orig cXF MO)
    (a₁ b₁ a₂ b₂ : ℕ)
    (ha₁ : a₁ = phaseFuel 35 rc.pre Rp'.handlePre) (ha₂ : a₂ = phaseFuel 35 rc.post Rp'.handlePost)
    (hb₁ : b₁ = rc.pre.tPre + mb.roB + rc.pre.tSuf + 1) (hb₂ : b₂ = rc.post.tPre + mb.roB + rc.post.tSuf + 1) :
    let R := withKindFuels2 (compileRed2B 35 mb.w E EC Rp' rc) [a₁, b₁] [a₂, b₂]
    let T_unif_tight := 54610 * mb.cU + 1024 * ((mb.qTot + 1) * (mb.nIO + 1)) + 1024
    let T_split_tight := 54610 * mb.cK + 1024 * ((mb.qTot + 1) * (mb.nIO + 1)) + 1024
    let W_R_exec := mb.counts 0 * (mb.xPO B_orig MO / 64) + mb.counts 1 * (mb.roXCap / 64) + 3906 + mb.xF cXF / 64
    let qPreK : Fin 2 → ℕ := fun i => if i.val = 0 then Rp'.handlePre.cost else min Rp'.handlePre.cost (122 * 1690)
    let qPostK : Fin 2 → ℕ := fun i =>
      if i.val = 0 then Rp'.handlePost.cost else min Rp'.handlePost.cost (122 * 1690)
    let qU := Rp'.init.cost + mb.qTot * max (qPreK 0) (qPreK 1) + Rp'.chDone.cost +
      Rp'.resume.cost + mb.qTot * max (qPostK 0) (qPostK 1) + Rp'.finish.cost
    let qS := Rp'.init.cost + mb.counts 0 * max (qPreK 0) (qPostK 0) +
      mb.counts 1 * max (qPreK 1) (qPostK 1) + Rp'.chDone.cost + Rp'.resume.cost + Rp'.finish.cost
    (35 * 245 + 2 * B_orig + cXF ≤ 65536 ∧ Rp'.totalCost mb.qTot ≤ 123 * mb.cU ∧
      mb.qTot * MO ≤ mb.cU ∧ mb.counts 0 * MO + mb.counts 1 * 1689 ≤ 2 * mb.cK ∧
      rc.pre.xMax = mb.xPO B_orig MO ∧ rc.post.xMax = mb.xPO B_orig MO) ∧
    R.tPre ≤ T_unif_tight ∧ R.tPost ≤ T_unif_tight ∧
    RAMTwoStageTotalTime R mb.qTot T_unif_tight ∧
    RAMKindBudget2 R mb.w mb.nIO 2 mb.counts T_split_tight ∧
    (2 * T_unif_tight + 16 * qU + 64 ≤ 3 * modelRAMTime mb.S mb.ℓ mb.qep mb.b mb.qStart mb.qs mb.nIO + 2 ^ 17 * mb.cU) ∧
    (2 * T_split_tight + 16 * qS + 64 ≤ 3 * modelRAMTimeByKind mb.S mb.ℓ mb.qep mb.b mb.qStart mb.qs mb.nIO + 2 ^ 17 * mb.cK) ∧
    (2 * min T_unif_tight T_split_tight + 16 * min qU qS + 600 * (2 * mb.cMin + 2 * mb.cMin) + 12 * W_R_exec + 64 ≤
      4 * ramTime mb.cMin mb.qTot mb.nIO + 2 ^ 17 * mb.cMin) ∧
    (2 * T_split_tight + 600 * (2 * mb.cMin + 2 * mb.cMin) + 12 * W_R_exec + 64 ≤
      4 * ramTime mb.cMin mb.qTot mb.nIO + 2 ^ 17 * mb.cMin) := by
  intro R T_unif_tight T_split_tight W_R_exec qPreK qPostK qU qS
  have hw0 : 0 < mb.w := mb.hw0; have hw192 : mb.w ≤ 192 := mb.hWin.2
  have hn268 : 268435456 ≤ mb.nIO :=
    (by norm_num : 268435456 ≤ 2 ^ 28 + 2 ^ 23).trans (two_pow_28_le_sessionIOBound mb.ℓ mb.qep mb.n)
  obtain ⟨hovEnd, hovPre, hovPost, hovMax⟩ :=
    guardedRC2Of_phaseOverhead_bounds_w mb Rp' twoOps qcs
      (mb.xPO B_orig MO) (mb.xPO B_orig MO) (mb.xF cXF) rc hrc
  have hCostL_U : Rp'.totalCost mb.qTot ≤ 123 * mb.cU := by
    rw [hRpEq]
    exact haltedPurePrefixRed2Guarded_totalCost_le mb.S mb.ℓ mb.MP mb.qep mb.w hw0
      mb.b mb.qStart mb.qs hk
  have hqMO : mb.qTot * MO ≤ mb.cU := by
    rw [hMO]
    exact (Nat.le_add_right _ _).trans ((red2_totalCost_bounds_w _ mb.qTot).1.trans
      (redsHalted_prefixRed_totalCost_le_min (Pt := Pt) mb.S mb.ℓ mb.MP.P mb.MP.sp.C mb.MP.sp.K mb.qep
        mb.MP.sp.decT mb.MP.sp.encT mb.b mb.qStart mb.qs k))
  have hTotTime : RAMTwoStageTotalTime R mb.qTot T_unif_tight := by
    rw [ramTwoStageTotalTime_withKindFuels2]
    have hover_u : phaseOverhead rc.init + phaseOverhead rc.cd + phaseOverhead rc.res +
        phaseOverhead rc.fin + mb.qTot * max (phaseOverhead rc.pre) (phaseOverhead rc.post) ≤
        (B_orig + cXF) * mb.cU + 652 * ((mb.qTot + 1) * (mb.nIO + 1)) := by
      have hm1 : max (phaseOverhead rc.pre) (phaseOverhead rc.post) ≤ B_orig * MO + 651 * (mb.nIO + 1) := by
        rw [max_self] at hovMax; dsimp only [MasterBase.xPO] at hovMax; linarith only [hovMax]
      have hqMax : mb.qTot * max (phaseOverhead rc.pre) (phaseOverhead rc.post) ≤
          B_orig * mb.cU + 651 * (mb.qTot * (mb.nIO + 1)) :=
        (Nat.mul_le_mul_left mb.qTot hm1).trans
          (by rw [show mb.qTot * (B_orig * MO + 651 * (mb.nIO + 1)) =
                B_orig * (mb.qTot * MO) + 651 * (mb.qTot * (mb.nIO + 1)) by ring]
              exact Nat.add_le_add_right (Nat.mul_le_mul_left B_orig hqMO) _)
      have hxFc : mb.xF cXF ≤ cXF * mb.cU := Nat.mul_le_mul_left cXF (Nat.min_le_right _ _)
      have h652 := Nat.mul_le_mul_right (mb.nIO + 1) (by omega : 651 * mb.qTot + 1 ≤ 652 * (mb.qTot + 1))
      have hcx : B_orig * mb.cU + cXF * mb.cU = (B_orig + cXF) * mb.cU := by ring
      linarith only [hovEnd, hqMax, hxFc, h652, hcx]
    refine compileRed2B_totalTime_le 35 mb.w E EC Rp' rc hCostL_U hover_u ?_
    have hBc := Nat.mul_le_mul_right mb.cU (by omega : 2 * 35 * 123 + (B_orig + cXF) ≤ 54610)
    have hio := Nat.mul_le_mul_right ((mb.qTot + 1) * (mb.nIO + 1)) (by decide : 652 ≤ 1024)
    have hring : 2 * 35 * (123 * mb.cU) + (B_orig + cXF) * mb.cU =
        (2 * 35 * 123 + (B_orig + cXF)) * mb.cU := by ring
    dsimp only [T_unif_tight]; linarith only [hBc, hio, hring]
  obtain ⟨hPreLe, hPostLe⟩ :=
    handlerFuels_le_of_totalTime hTotTime (by dsimp only [MasterBase.qTot]; omega)
  have hCostO_K : mb.counts 0 * MO + mb.counts 1 * 1689 ≤ 2 * mb.cK := by
    rw [hMO]
    exact (Nat.add_le_add_right (Nat.le_add_left _ _) _).trans
      (redsHalted_prefixRed_unlifted_costs_le (Pt := Pt) mb.S mb.ℓ mb.MP.P mb.MP.sp.C mb.MP.sp.K mb.qep
        mb.MP.sp.decT mb.MP.sp.encT mb.b mb.qStart mb.qs hk)
  have hCostK_L : (Rp'.init.cost + Rp'.chDone.cost + Rp'.resume.cost + Rp'.finish.cost) +
      mb.counts 0 * max Rp'.handlePre.cost Rp'.handlePost.cost + mb.counts 1 * (122 * 1690) ≤
      245 * mb.cK := by
    have h := haltedPurePrefixRed2Guarded_perKind_cost_le mb.S mb.ℓ mb.MP mb.qep mb.w hw0
      mb.b mb.qStart mb.qs hk
    have hRp' : Rp' = haltedPurePrefixRed2Guarded mb.S mb.ℓ mb.MP mb.qep mb.w hw0 mb.b mb.qStart
        (∑ i ∈ Finset.range mb.qStart, mb.qs i) (Finset.sup (Finset.range mb.qStart) mb.qs) k := hRpEq
    dsimp only at h; rwa [← hRp'] at h
  have hcnt0_q : mb.counts 0 ≤ mb.qTot := by
    dsimp only [MasterBase.counts, MasterBase.qTot]; rw [bhKindCounts_zero]; omega
  have hcnt1_q : mb.counts 1 ≤ mb.qTot := by
    dsimp only [MasterBase.counts, MasterBase.qTot]; rw [bhKindCounts_one]; omega
  have hKB2 : RAMKindBudget2 R mb.w mb.nIO 2 mb.counts T_split_tight := by
    have hrcEq : rc.pre.tPre = guardedTDS mb.w mb.nIO + 5 ∧
        rc.pre.tSuf = 25 + (3 + 2 * guardedTSP mb.nIO) ∧
        rc.post.tPre = guardedTDS mb.w mb.nIO + 5 ∧
        rc.post.tSuf = 14 + (3 + 2 * guardedTSO mb.nIO) := by
      subst hrc; exact ⟨rfl, rfl, rfl, rfl⟩
    have hb_ro : max b₁ b₂ ≤ 35 * (122 * 1690) + B_orig * 1689 + 267 * (mb.nIO + 1) := by
      rw [hb₁, hb₂, hrcEq.1, hrcEq.2.1, hrcEq.2.2.1, hrcEq.2.2.2]
      dsimp only [MasterBase.roB, MasterBase.roXCap, guardedTDS, bhQueryTightTD, guardedTSP, guardedTSO]
      have hB0 : 0 ≤ B_orig * 1689 := Nat.zero_le _
      exact max_le (by linarith only [hw192, hn268, hB0]) (by linarith only [hw192, hn268, hB0])
    have ha_on : max a₁ a₂ ≤
        35 * max Rp'.handlePre.cost Rp'.handlePost.cost + B_orig * MO + 651 * (mb.nIO + 1) := by
      have ha1' : a₁ = 35 * Rp'.handlePre.cost + phaseOverhead rc.pre := by
        rw [ha₁]; unfold phaseFuel phaseOverhead; omega
      have ha2' : a₂ = 35 * Rp'.handlePost.cost + phaseOverhead rc.post := by
        rw [ha₂]; unfold phaseFuel phaseOverhead; omega
      have hmL := le_max_left Rp'.handlePre.cost Rp'.handlePost.cost
      have hmR := le_max_right Rp'.handlePre.cost Rp'.handlePost.cost
      dsimp only [MasterBase.xPO] at hovPre hovPost
      exact max_le (by linarith only [ha1', hovPre, hmL]) (by linarith only [ha2', hovPost, hmR])
    have hXF' := hovEnd.trans (Nat.add_le_add_right (Nat.mul_le_mul_left cXF (Nat.min_le_left _ _)) _)
    have hfix : (compileRed2B 35 mb.w E EC Rp' rc).tInit + (compileRed2B 35 mb.w E EC Rp' rc).tCD +
        (compileRed2B 35 mb.w E EC Rp' rc).tRes + (compileRed2B 35 mb.w E EC Rp' rc).tFin ≤
        35 * Rp'.init.cost + 35 * Rp'.chDone.cost + 35 * Rp'.resume.cost + 35 * Rp'.finish.cost +
          (cXF * mb.cK + (mb.nIO + 1)) := by
      simp only [compileRed2B_tInit, compileRed2B_tCD, compileRed2B_tRes, compileRed2B_tFin]
      unfold phaseOverhead at hXF'; omega
    have hXF_sc : mb.nIO + 1 ≤ 1 * ((mb.qTot + 1) * (mb.nIO + 1)) + 0 := by
      have := Nat.mul_le_mul_right (mb.nIO + 1) (Nat.succ_le_succ (Nat.zero_le mb.qTot))
      linarith only [this]
    have hio := hio_of_scaled mb.w mb.nIO mb.qTot mb.counts mb.hWin.1
      (five12_le_sessionIOBound mb.ℓ mb.qep mb.n) hcnt0_q hcnt1_q hXF_sc
      (le_refl (651 * (mb.nIO + 1))) (le_refl (267 * (mb.nIO + 1))) (by decide) (by decide)
    refine ramKindBudget2_two (compileRed2B 35 mb.w E EC Rp' rc) a₁ b₁ a₂ b₂ mb.w mb.nIO
      mb.counts T_split_tight ?_
    have hL35 := Nat.mul_le_mul_left 35 hCostK_L
    have hO_B := Nat.mul_le_mul_left B_orig hCostO_K
    have hsum : 35 * Rp'.init.cost + 35 * Rp'.chDone.cost + 35 * Rp'.resume.cost + 35 * Rp'.finish.cost +
        mb.counts 0 * (35 * max Rp'.handlePre.cost Rp'.handlePost.cost + B_orig * MO) +
        mb.counts 1 * (35 * (122 * 1690) + B_orig * 1689) + cXF * mb.cK ≤ 54610 * mb.cK := by
      have h54 := Nat.mul_le_mul_right mb.cK (by omega : 35 * 245 + 2 * B_orig + cXF ≤ 54610)
      linarith only [hL35, hO_B, h54]
    have h0 : mb.counts 0 * (max a₁ a₂ + ramKindIO mb.w mb.nIO) ≤
        mb.counts 0 * (35 * max Rp'.handlePre.cost Rp'.handlePost.cost + B_orig * MO) +
          mb.counts 0 * (651 * (mb.nIO + 1) + ramKindIO mb.w mb.nIO) :=
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right ha_on _)).trans (by ring_nf; exact le_rfl)
    have h1 : mb.counts 1 * (max b₁ b₂ + ramKindIO mb.w mb.nIO) ≤
        mb.counts 1 * (35 * (122 * 1690) + B_orig * 1689) +
          mb.counts 1 * (267 * (mb.nIO + 1) + ramKindIO mb.w mb.nIO) :=
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right hb_ro _)).trans (by ring_nf; exact le_rfl)
    have hm0 := Nat.mul_le_mul_left (mb.counts 0)
      (Nat.add_le_add_right (le_max_left a₁ a₂) (ramKindIO mb.w mb.nIO))
    have hn0 := Nat.mul_le_mul_left (mb.counts 0)
      (Nat.add_le_add_right (le_max_right a₁ a₂) (ramKindIO mb.w mb.nIO))
    have hm1 := Nat.mul_le_mul_left (mb.counts 1)
      (Nat.add_le_add_right (le_max_left b₁ b₂) (ramKindIO mb.w mb.nIO))
    have hn1 := Nat.mul_le_mul_left (mb.counts 1)
      (Nat.add_le_add_right (le_max_right b₁ b₂) (ramKindIO mb.w mb.nIO))
    dsimp only [T_split_tight]; omega
  have hQu : qU ≤ 246 * mb.cU := by
    have h2 := (red2_totalCost_bounds_w Rp' mb.qTot).2
    have h1 := Nat.mul_le_mul_left mb.qTot (max_le (le_max_left Rp'.handlePre.cost Rp'.handlePost.cost)
      ((Nat.min_le_left Rp'.handlePre.cost (122 * 1690)).trans (le_max_left _ _)))
    have h3 := Nat.mul_le_mul_left mb.qTot (max_le (le_max_right Rp'.handlePre.cost Rp'.handlePost.cost)
      ((Nat.min_le_left Rp'.handlePost.cost (122 * 1690)).trans (le_max_right _ _)))
    dsimp only [qU, qPreK, qPostK]; simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero]
    linarith only [hCostL_U, h2, h1, h3]
  have hQs : qS ≤ 245 * mb.cK := by
    have h0 := Nat.mul_le_mul_left (mb.counts 0)
      (max_le (le_max_left Rp'.handlePre.cost Rp'.handlePost.cost) (le_max_right _ _))
    have h1 := Nat.mul_le_mul_left (mb.counts 1)
      (max_le (Nat.min_le_right Rp'.handlePre.cost (122 * 1690))
        (Nat.min_le_right Rp'.handlePost.cost (122 * 1690)))
    dsimp only [qS, qPreK, qPostK]; simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero]
    linarith only [hCostK_L, h0, h1]
  have hW_le := wExec_tight_bound (c_min := mb.cMin) (W_exec := W_R_exec)
    hB_orig_22k hcXF_2k hw192 hn268 hcnt0_q hcnt1_q hqMO
    ((Nat.le_add_right _ _).trans hCostO_K) rfl rfl rfl rfl
  have hMinT : min T_unif_tight T_split_tight ≤
      54610 * mb.cMin + 1024 * ((mb.qTot + 1) * (mb.nIO + 1)) + 1024 := by
    dsimp only [T_unif_tight, T_split_tight, MasterBase.cMin, modelStepCostMin,
      MasterBase.cU, MasterBase.cK, MasterBase.qDR, MasterBase.qInst]
    rcases Nat.le_total (bhE2ECostBudgetMin mb.S mb.b mb.qStart _ _ mb.qep mb.ℓ)
        (bhE2ECostBudgetByKindN mb.S mb.b mb.qStart _ _ mb.qep mb.ℓ) with hle | hle
    · rw [Nat.min_eq_left hle]; exact Nat.min_le_left _ _
    · rw [Nat.min_eq_right hle]; exact Nat.min_le_right _ _
  have hMinQ : min qU qS ≤ 246 * mb.cMin := by
    have hcm : mb.cMin = min mb.cU mb.cK := rfl
    rw [hcm]
    rcases Nat.le_total mb.cU mb.cK with hle | hle
    · rw [Nat.min_eq_left hle]; exact (Nat.min_le_left _ _).trans hQu
    · rw [Nat.min_eq_right hle]; exact (Nat.min_le_right _ _).trans (hQs.trans (by omega))
  have hcK_min : mb.cK ≤ 2 * mb.cMin := by
    have hcK_le := bhE2ECostBudgetByKindN_le_two_mul_bhE2ECostBudgetMin mb.S mb.b mb.qStart
      mb.qDR mb.qInst mb.qep mb.ℓ mb.w hw192 h3q
    have hcm : mb.cMin = min mb.cU mb.cK := rfl
    rw [hcm]
    rcases Nat.le_total mb.cU mb.cK with hle | hle
    · rw [Nat.min_eq_left hle]; exact hcK_le
    · rw [Nat.min_eq_right hle]; omega
  have hRT : ∀ x, ramTime x mb.qTot mb.nIO = 65536 * x + 1024 * ((mb.qTot + 1) * (mb.nIO + 1)) + 1024 :=
    fun _ => rfl
  have hpow17 : (2 : ℕ) ^ 17 = 131072 := by norm_num
  have h0 : 0 ≤ (mb.qTot + 1) * (mb.nIO + 1) := Nat.zero_le _
  refine ⟨⟨by omega, hCostL_U, hqMO, hCostO_K, by subst hrc; rfl, by subst hrc; rfl⟩,
    hPreLe, hPostLe, hTotTime, hKB2, ?_, ?_, ?_, ?_⟩
  · change _ ≤ 3 * ramTime mb.cU mb.qTot mb.nIO + 2 ^ 17 * mb.cU
    rw [hRT, hpow17]; dsimp only [T_unif_tight]; linarith only [hQu, h0]
  · change _ ≤ 3 * ramTime mb.cK mb.qTot mb.nIO + 2 ^ 17 * mb.cK
    rw [hRT, hpow17]; dsimp only [T_split_tight]; linarith only [hQs, h0]
  · rw [hRT, hpow17]; linarith only [hMinT, hMinQ, hW_le, h0]
  · rw [hRT, hpow17]; dsimp only [T_split_tight]; linarith only [hW_le, hcK_min, h0]

private theorem guardedRC2_sR_bounds_scalar_w
    (B_orig cXF w nIO qTot cnt0 cU cK ML finL MO : ℕ)
    (hw192 : w ≤ 192) (hn268 : 268435456 ≤ nIO) (hqTot1 : 1 ≤ qTot) (hcnt0_pos : 1 ≤ cnt0)
    (hB : 35 * 245 + 2 * B_orig + cXF ≤ 65536) (hML_tot : qTot * ML + finL ≤ 123 * cU)
    (hMO_q : qTot * MO ≤ cU) (hMO_k : cnt0 * MO ≤ 2 * cK)
    {xPO xF Δ Δ_tch S_R : ℕ} (hxPO : xPO = B_orig * MO + 486 * (nIO + 1)) (hxF : xF ≤ cXF * cK)
    (hDeltaEq : Δ = bhQueryTightTD w nIO + 35 * ML + xPO + 1000000)
    (hDeltaTchEq : Δ_tch = bhQueryTD w nIO + 35 * ML + xPO + 1000000)
    (hSR : 2 * ((65536 * cU + 1024 * ((qTot + 1) * (nIO + 1)) + 1024) +
      (65536 * cK + 1024 * ((qTot + 1) * (nIO + 1)) + 1024)) + nIO + 2 ≤ S_R) :
    Δ ≤ Δ_tch ∧
      Hmax (compNatHB nIO) Δ_tch (2 * qTot + 1) +
        max compNatTSI (max compNatTSC (max guardedTSR (max (guardedTSP nIO) (guardedTSO nIO)))) ≤ S_R ∧
      compNatHB nIO + (qTot + qTot + 2) * Δ + (compNatTDF w + (35 * finL + xF)) +
        compNatTSF ≤ S_R := by
  subst hxPO hDeltaEq hDeltaTchEq
  have hML_q : qTot * ML ≤ 123 * cU := (Nat.le_add_right _ _).trans hML_tot
  have hFinL : finL ≤ 123 * cU := (Nat.le_add_left _ _).trans hML_tot
  have hMO_1 : MO ≤ 2 * cK := by have := Nat.mul_le_mul_right MO hcnt0_pos; linarith
  have h35ML : (2 * qTot + 3) * (35 * ML) ≤ 21525 * cU := by
    have := Nat.mul_le_mul_right ML hqTot1
    have := Nat.mul_le_mul_left 35 ((by nlinarith : (2 * qTot + 3) * ML ≤ 5 * (qTot * ML)).trans
      (Nat.mul_le_mul_left 5 hML_q))
    linarith
  have hBMO : (2 * qTot + 3) * (B_orig * MO) ≤ 3 * B_orig * cU + 4 * B_orig * cK := by
    have := Nat.mul_le_mul_right MO hqTot1
    have hA := Nat.mul_le_mul_left B_orig (by nlinarith : (2 * qTot + 1) * MO ≤ 3 * cU)
    have hC := Nat.mul_le_mul_left (2 * B_orig) hMO_1; nlinarith
  have hCombU : 21525 * cU + 3 * B_orig * cU + 35 * (123 * cU) ≤ 131072 * cU := by
    have := Nat.mul_le_mul_right cU (by linarith : 21525 + 3 * B_orig + 35 * 123 ≤ 131072); linarith
  have hCombK : 4 * B_orig * cK + cXF * cK ≤ 131072 * cK := by
    have := Nat.mul_le_mul_right cK (by linarith : 4 * B_orig + cXF ≤ 131072); linarith
  have hMaxTS : max compNatTSI (max compNatTSC (max guardedTSR (max (guardedTSP nIO) (guardedTSO nIO)))) =
      48 * nIO + 9000000 := by
    dsimp only [compNatTSI, compNatTSC, guardedTSR, guardedTSP, guardedTSO]
    rw [max_self, max_eq_right (Nat.le_add_left _ _),
      max_eq_right ((by decide : 37210 ≤ 9000000).trans (Nat.le_add_left _ _)),
      max_eq_right ((by decide : 10 ≤ 9000000).trans (Nat.le_add_left _ _))]
  have hDeltaLe : bhQueryTightTD w nIO + 35 * ML + (B_orig * MO + 486 * (nIO + 1)) + 1000000 ≤
      bhQueryTD w nIO + 35 * ML + (B_orig * MO + 486 * (nIO + 1)) + 1000000 := by
    dsimp only [bhQueryTightTD, bhQueryTD]; linarith
  let Dt := bhQueryTD w nIO + 35 * ML + (B_orig * MO + 486 * (nIO + 1)) + 1000000
  have hexp : (2 * qTot + 3) * Dt = (2 * qTot + 3) * (bhQueryTD w nIO + 486 * (nIO + 1) + 1000000) +
      (2 * qTot + 3) * (35 * ML) + (2 * qTot + 3) * (B_orig * MO) := by dsimp only [Dt]; ring
  have hmul1 : (2 * qTot + 3) * (bhQueryTD w nIO + 486 * (nIO + 1) + 1000000) ≤
      (1404 * qTot + 2106) * (nIO + 1) :=
    (Nat.mul_le_mul_left _ (by dsimp only [bhQueryTD]; linarith : _ ≤ 702 * (nIO + 1))).trans
      (by ring_nf; exact le_rfl)
  have hioPack : ∀ c0, c0 ≤ 55 * (nIO + 1) →
      (2 * qTot + 3) * (bhQueryTD w nIO + 486 * (nIO + 1) + 1000000) + c0 ≤
        2048 * ((qTot + 1) * (nIO + 1)) := fun c0 hc0 => by
    have := Nat.mul_le_mul_right (nIO + 1) (by linarith : 1404 * qTot + 2161 ≤ 2048 * (qTot + 1))
    linarith
  have h0 := Nat.zero_le ((qTot + 1) * (nIO + 1))
  refine ⟨hDeltaLe, ?_, ?_⟩
  · rw [hMaxTS]; change compNatHB nIO + (2 * qTot + 3) * Dt + (48 * nIO + 9000000) ≤ S_R
    rw [hexp]
    have := hioPack (compNatHB nIO + (48 * nIO + 9000000)) (by dsimp only [compNatHB]; linarith)
    linarith
  · have hMulD := Nat.mul_le_mul (by linarith : qTot + qTot + 2 ≤ 2 * qTot + 3) hDeltaLe
    have := hioPack (compNatHB nIO + compNatTDF w + compNatTSF)
      (by dsimp only [compNatHB, compNatTDF, compNatTSF]; linarith)
    have := Nat.mul_le_mul_left 35 hFinL; rw [hexp] at hMulD; linarith

private theorem preSum_inl_time_le_guardedTSP_w {S : Setup} {ℓ qep w n : ℕ} {Pt : Type}
    [BitCodec Pt] (t : (BhG S ℓ).Domain) (r : (CdSat(S, ℓ, Pt, w)).R.denote)
    (hSh : ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t
      ((CdSat(S, ℓ, Pt, w)).rdec t r)) :
    4 + 3 + (5 + (compPreSumSer S ℓ w Pt).time
      (.inl ((CdSat(S, ℓ, Pt, w)).qenc t, r)) + 5) ≤
      guardedTSP (sessionIOBound ℓ qep n) := by
  have hEnc := encode_bhG_range_le_of_shortAnsAt t _ hSh
  have hq : (CompGameDesSer.e2eTargetGameCodecSat S ℓ Pt w).qenc =
      (CdSat(S, ℓ, Pt, w)).qenc := rfl
  rcases t with x | ⟨i, sq⟩
  · have h17 : bhAnsBudgetTight S ℓ (.inl x) = 2 ^ 17 := by cases x <;> rfl
    rw [h17] at hEnc
    have ht := compPreSumSer_inl_tS_le S ℓ w Pt (.inl x) r hEnc
    rw [hq] at ht
    have hpow : (2 : ℕ) ^ 17 = 131072 := by norm_num
    rw [hpow] at ht; dsimp only [guardedTSP]; omega
  · have hIO := hEnc.trans (bhAnsBudgetTight_le_sessionIOBound S ℓ qep n (.inr ⟨i, sq⟩))
    have ht := bhRespPairSer_time_tight48_sm S ℓ w Pt (π := [true]) (by decide) i sq r
    have hrdec : (CompGameDesSer.e2eTargetGameCodecSat S ℓ Pt w).rdec =
        (CdSat(S, ℓ, Pt, w)).rdec := rfl
    rw [hq, hrdec] at ht
    have hmul := Nat.mul_le_mul_left 48 hIO
    generalize (CdSat(S, ℓ, Pt, w)).qenc (.inr ⟨i, sq⟩) = qt at ht ⊢
    dsimp only [compPreSumSer, nsersBranch, nsersPrefixed, List.length_singleton, guardedTSP]
    rw [show (navCode ([] : List Bool)).length = 1 from rfl]; omega

private theorem respPair_time_le_of_shortAnsAt_inl_w {S : Setup} {ℓ w : ℕ} {Pt : Type}
    [BitCodec Pt] (t : (BhG S ℓ).Domain) (ht : ∃ x, t = .inl x)
    (r : (CdSat(S, ℓ, Pt, w)).R.denote)
    (hSh : ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t
      ((CdSat(S, ℓ, Pt, w)).rdec t r)) :
    2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
      ((CdSat(S, ℓ, Pt, w)).qenc t, r) + 5) ≤ 9000000 := by
  obtain ⟨x, rfl⟩ := ht
  have hEnc := encode_bhG_range_le_of_shortAnsAt (.inl x) _ hSh
  rw [show bhAnsBudgetTight S ℓ (.inl x) = 2 ^ 17 by cases x <;> rfl] at hEnc
  have ht1 := bhRespPairSer_tS_le S ℓ w Pt (.inl x) r hEnc
  have hq : (CompGameDesSer.e2eTargetGameCodecSat S ℓ Pt w).qenc =
      (CdSat(S, ℓ, Pt, w)).qenc := rfl
  rw [hq] at ht1
  have hpow : (2 : ℕ) ^ 17 = 131072 := by norm_num
  rw [hpow] at ht1; omega

private theorem guardedRC2_room_and_layout_w {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (mb : MasterBase Pt)
    {k : ℕ} (hk : k < mb.qStart) (hW : mb.WOK)
    (twoOps : mb.TwoTy)
    (qcs : mb.QcsTy)
    (Rp' : mb.RpTy) (hRpEq : Rp' = mb.RpG k) (xP xO xF : ℕ) :
    let E := mb.E twoOps; let EC := mb.EC qcs
    let rc := guardedRC2Of mb.S mb.ℓ mb.MP mb.qep mb.w mb.n mb.hWin Rp' twoOps qcs xP xO xF
    let FB := mb.FB; let HB := mb.HB
    (compReq E EC Rp'.init ≤ rc.init.room ∧ compReq E EC Rp'.handlePre ≤ rc.pre.room ∧
      compReq E EC Rp'.chDone ≤ rc.cd.room ∧ compReq E EC Rp'.resume ≤ rc.res.room ∧
      compReq E EC Rp'.handlePost ≤ rc.post.room ∧ compReq E EC Rp'.finish ≤ rc.fin.room) ∧
    (LayoutOK FB HB 3 (compReq E EC Rp'.init) ∧ LayoutOK FB HB 3 (compReq E EC Rp'.handlePre) ∧
      LayoutOK FB HB 3 (compReq E EC Rp'.chDone) ∧ LayoutOK FB HB 4 (compReq E EC Rp'.resume) ∧
      LayoutOK FB HB 3 (compReq E EC Rp'.handlePost) ∧ LayoutOK FB HB 3 (compReq E EC Rp'.finish)) := by
  intro E EC rc FB HB
  obtain ⟨hER, -, -⟩ := compFullEMF_extBounds_193 mb.ℓ Pt mb.w mb.hWin.1 mb.hWin.2
    (nine_ell_le_of_ramWidthOK mb.hWin.2 hW) (extraTblOfTwoOps twoOps)
    (extraTblOfTwoOps_req twoOps) (extraTblOfTwoOps_len twoOps) (extraTblOfTwoOps_w twoOps)
  have hReq : ∀ {Γ u} (c : Comp _ _ Γ u), compReq E EC c ≤ 7 * compNodes c := fun c =>
    compReq_concreteExtCodeC_le_nodes E _ qcs.qc (le_refl 7) hER
      (atomicSampCodeR_R mb.hw0 (by decide) rfl) qcs.qc_r c
  have hSum' : compNodes Rp'.init + compNodes Rp'.handlePre + compNodes Rp'.chDone +
      compNodes Rp'.resume + compNodes Rp'.handlePost + compNodes Rp'.finish ≤ 108000000 := by
    have hSum := (haltedPurePrefixRed2Guarded_tight_size_and_nodes_le mb.S mb.ℓ mb.MP mb.qep mb.w
      mb.nIO mb.hWin mb.b mb.qStart mb.qs hk hW).2
    have hRp' : Rp' = haltedPurePrefixRed2Guarded mb.S mb.ℓ mb.MP mb.qep mb.w mb.hw0 mb.b mb.qStart
        (∑ i ∈ Finset.range mb.qStart, mb.qs i) (Finset.sup (Finset.range mb.qStart) mb.qs) k := hRpEq
    rwa [← hRp'] at hSum
  have mkLay : ∀ {Γ u} (d : ℕ), 1 < d → d ≤ 4 → (c : Comp _ _ Γ u) →
      compNodes c ≤ 108000000 → LayoutOK FB HB d (compReq E EC c) := fun d hd1 hd4 c hc =>
    compNat_layoutOK_of_req_le mb.nIO d _ hd1 hd4 ((hReq c).trans (Nat.mul_le_mul_left 7 hc))
  exact ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩,
    mkLay 3 (by decide) (by decide) Rp'.init (by omega),
    mkLay 3 (by decide) (by decide) Rp'.handlePre (by omega),
    mkLay 3 (by decide) (by decide) Rp'.chDone (by omega),
    mkLay 4 (by decide) (by decide) Rp'.resume (by omega),
    mkLay 3 (by decide) (by decide) Rp'.handlePost (by omega),
    mkLay 3 (by decide) (by decide) Rp'.finish (by omega)⟩


/-! ## §5. `compPreSaveQ_dsPre_tight_strong_w`, 6-Phase `Sim`/`Halt` Records, & Drivers -/

private theorem post_of_stepAt_evalRAMPhase {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansW : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hSt : RAMPhaseHaltsStepAt spec w p T Q S ansW memOK post snap bs)
    {pr : List Bool × RAMSnapshot r}
    (hpr : pr ∈ supportAnsAt (spec := spec) ansW
      (evalRAMPhase (spec := spec) w mN p T snap bs)) :
    memOK pr.2.touched ∧ post pr.1 pr.2 := by
  have hAt := ramPhaseHaltsAt_of_stepAt hSt
  rw [supportAnsAt_eq_supportWhere] at hpr; unfold evalRAMPhase at hpr
  obtain ⟨o, ho, hpr_o⟩ := (mem_supportWhere_bind _).1 hpr
  rw [← supportAnsAt_eq_supportWhere] at ho
  obtain ⟨out, c, rfl, -, -, -, hpost⟩ := hAt o ho
  simp only [supportWhere_pure, Set.mem_singleton_iff] at hpr_o
  subst hpr_o
  exact hpost

/-- Direct derivation of `PrefixAccChainWithin` from any `PrefixFlatPhasePack` + 6 per-phase bounds. -/
private theorem PrefixFlatPhasePack.toAccChain {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ w nIO nAns qTot S_R Q_R W_R : ℕ} {counts : Fin 2 → ℕ}
    {R : TwoStageRAMTransducer}
    (pack : PrefixFlatPhasePack (Pt := Pt) S ℓ w nIO nAns qTot S_R Q_R W_R counts R)
    {PhaseAt : ∀ {r : ℕ}, RAMProgram r → ℕ → ℕ → RAMSnapshot r → List Bool → Prop}
    {bI bC bR bF B_R : ℕ} {bPre bPost : Fin 2 → ℕ}
    (hBI : PhaseAt R.initP R.tInit bI (RAMSnapshot.empty R.r) [])
    (hBP : ∀ m snap gq, pack.Inv1 (m + 1) snap → (bEnc gq).length ≤ nIO →
      PhaseAt R.handlePreP (stepFuel w R.tPre R.tPreK (prefixWire S ℓ Pt).game gq)
        (bPre (bhQueryKind gq)) snap (bEnc gq))
    (hBC : ∀ m snap (bOut : Bool), pack.Inv1 m snap → PhaseAt R.chDoneP R.tCD bC snap [bOut])
    (hBR : ∀ gq snap (x₂ : Bool), pack.InvPau gq snap → PhaseAt R.resumeP R.tRes bR snap [x₂])
    (hBO : ∀ m snap gq, pack.Inv2 (m + 1) snap → (bEnc gq).length ≤ nIO →
      PhaseAt R.handlePostP (stepFuel w R.tPost R.tPostK (prefixWire S ℓ Pt).game gq)
        (bPost (bhQueryKind gq)) snap (bEnc gq))
    (hBF : ∀ m snap (bOut x₂ : Bool), pack.Inv2 m snap →
      PhaseAt R.finishP R.tFin bF snap [bOut, x₂])
    (hSum :
      (bI + qTot * max (bPre 0) (bPre 1) + max bC (bR + qTot * max (bPost 0) (bPost 1)) + bF ≤ B_R) ∨
      (bI + counts 0 * max (bPre 0) (bPost 0) + counts 1 * max (bPre 1) (bPost 1) + max bC bR + bF ≤ B_R)) :
    PrefixAccChainWithin (Pt := Pt) PhaseAt S ℓ w nIO nAns qTot qTot (counts 0) (counts 1) B_R R := by
  have mkChain : ∀ (nPost nPre : ℕ → ℕ → ℕ → ℕ),
      (∀ f c0 c1 (k : Fin 2), (if k = 1 then 1 ≤ c1 else 1 ≤ c0) →
        bPost k + nPost f (if k = 1 then c0 else c0 - 1) (if k = 1 then c1 - 1 else c1) ≤ nPost (f + 1) c0 c1) →
      (∀ f c0 c1, bC ≤ nPre f c0 c1) →
      (∀ f c0 c1 (k : Fin 2), (if k = 1 then 1 ≤ c1 else 1 ≤ c0) →
        bPre k + bR + nPost qTot (if k = 1 then c0 else c0 - 1) (if k = 1 then c1 - 1 else c1) ≤ nPre (f + 1) c0 c1) →
      (∀ f c0 c1 (k : Fin 2), (if k = 1 then 1 ≤ c1 else 1 ≤ c0) →
        bPre k + nPre f (if k = 1 then c0 else c0 - 1) (if k = 1 then c1 - 1 else c1) ≤ nPre (f + 1) c0 c1) →
      bI + nPre qTot (counts 0) (counts 1) + bF ≤ B_R →
      PrefixAccChainWithin (Pt := Pt) PhaseAt S ℓ w nIO nAns qTot qTot (counts 0) (counts 1) B_R R := by
    intro nPost nPre hOStep hCD0 hPPau hPStep hInitB
    have hPost : ∀ x₂ f c0 c1 B snap, pack.Inv2 f snap → nPost f c0 c1 + bF ≤ B →
        PrefixStage2PostAccWithin (Pt := Pt) PhaseAt S ℓ w nIO nAns x₂ R f c0 c1 B snap := by
      intro x₂ f; induction f with
      | zero => intro _ _ B snap hI hB bOut; exact ⟨bF, by omega, hBF 0 snap bOut x₂ hI⟩
      | succ m ih =>
        intro c0 c1 B snap hI hB
        refine ⟨fun bOut => ⟨bF, by omega, hBF (m + 1) snap bOut x₂ hI⟩, fun gq hLen hC => ?_⟩
        have hSt := hOStep m c0 c1 (bhQueryKind gq) hC
        refine ⟨bPost (bhQueryKind gq), by omega, hBO m snap gq hI hLen, fun p hp hNe => ?_⟩
        obtain ⟨⟨_, _, hH⟩, -, -, -⟩ := pack.hPost m snap gq hI hLen
        rcases (post_of_stepAt_evalRAMPhase hH hp).2 with hNil | ⟨_, hI', _⟩
        · exact absurd hNil hNe
        · exact ih _ _ _ _ hI' (by omega)
    have hPre : ∀ f c0 c1 B snap, pack.Inv1 f snap → nPre f c0 c1 + bF ≤ B →
        PrefixStage1LoopAccWithin (Pt := Pt) PhaseAt S ℓ w nIO nAns qTot R f c0 c1 B snap := by
      intro f; induction f with
      | zero =>
        intro c0 c1 B snap hI hB bOut
        have hC := hCD0 0 c0 c1
        refine ⟨bC, by omega, hBC 0 snap bOut hI, fun p hp x₂ => ?_⟩
        obtain ⟨⟨_, _, hH⟩, -, -, -⟩ := pack.hCD 0 snap bOut hI
        exact ⟨bF, by omega, hBF qTot p.2 bOut x₂ (post_of_stepAt_evalRAMPhase hH hp).2.2⟩
      | succ m ih =>
        intro c0 c1 B snap hI hB
        have hC := hCD0 (m + 1) c0 c1
        refine ⟨fun bOut => ⟨bC, by omega, hBC (m + 1) snap bOut hI, fun p hp x₂ => ?_⟩,
          fun gq hLen hC' => ?_⟩
        · obtain ⟨⟨_, _, hH⟩, -, -, -⟩ := pack.hCD (m + 1) snap bOut hI
          exact ⟨bF, by omega, hBF qTot p.2 bOut x₂ (post_of_stepAt_evalRAMPhase hH hp).2.2⟩
        · have hPP := hPPau m c0 c1 (bhQueryKind gq) hC'
          have hPS := hPStep m c0 c1 (bhQueryKind gq) hC'
          refine ⟨bPre (bhQueryKind gq), by omega, hBP m snap gq hI hLen, fun p hp => ?_⟩
          obtain ⟨⟨_, _, hH⟩, -, -, -⟩ := pack.hPre m snap gq hI hLen
          have hp2 := (post_of_stepAt_evalRAMPhase hH hp).2
          rcases hp1 : p.1 with _ | ⟨_ | _, _⟩
          · trivial
          · rw [hp1] at hp2; exact ih _ _ _ _ hp2.2.1 (by omega)
          · rw [hp1] at hp2; intro x₂
            refine ⟨bR, by omega, hBR gq p.2 x₂ hp2.2, fun p₁ hp₁ hNe => ?_⟩
            obtain ⟨⟨_, _, hHR⟩, -, -, -⟩ := pack.hRes gq p.2 x₂ hp2.2
            rcases (post_of_stepAt_evalRAMPhase hHR hp₁).2 with hNil | ⟨_, hI2, _⟩
            · exact absurd hNil hNe
            · exact hPost x₂ qTot _ _ _ p₁.2 hI2 (by omega)
    refine ⟨bI, by omega, hBI, fun p hp => ?_⟩
    obtain ⟨⟨_, _, hHI⟩, -, -, -⟩ := pack.hInit
    exact hPre qTot (counts 0) (counts 1) (B_R - bI) p.2 (post_of_stepAt_evalRAMPhase hHI hp).2 (by omega)
  rcases hSum with hU | hK
  · have hP0 := le_max_left (bPre 0) (bPre 1); have hP1 := le_max_right (bPre 0) (bPre 1)
    have hO0 := le_max_left (bPost 0) (bPost 1); have hO1 := le_max_right (bPost 0) (bPost 1)
    refine mkChain (fun f _ _ => f * max (bPost 0) (bPost 1))
      (fun f _ _ => f * max (bPre 0) (bPre 1) + max bC (bR + qTot * max (bPost 0) (bPost 1)))
      (fun f _ _ k _ => by fin_cases k <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Nat.succ_mul] <;> omega)
      (fun _ _ _ => by omega)
      (fun f _ _ k _ => by fin_cases k <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Nat.succ_mul] <;> omega)
      (fun f _ _ k _ => by fin_cases k <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Nat.succ_mul] <;> omega) (by omega)
  · have hM0a := le_max_left (bPre 0) (bPost 0); have hM0b := le_max_right (bPre 0) (bPost 0)
    have hM1a := le_max_left (bPre 1) (bPost 1); have hM1b := le_max_right (bPre 1) (bPost 1)
    have hKStep : ∀ (a : Fin 2 → ℕ) (ha0 : a 0 ≤ max (bPre 0) (bPost 0)) (ha1 : a 1 ≤ max (bPre 1) (bPost 1))
        (c0 c1 : ℕ) (k : Fin 2), (if k = 1 then 1 ≤ c1 else 1 ≤ c0) →
        a k + ((if k = 1 then c0 else c0 - 1) * max (bPre 0) (bPost 0) +
          (if k = 1 then c1 - 1 else c1) * max (bPre 1) (bPost 1)) ≤
        c0 * max (bPre 0) (bPost 0) + c1 * max (bPre 1) (bPost 1) := by
      intro a ha0 ha1 c0 c1 k hC
      fin_cases k <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte,
        show (0 : Fin 2) ≠ 1 by decide] at hC ⊢
      · cases c0 with | zero => omega | succ c0 => simp only [Nat.succ_mul, Nat.add_sub_cancel]; omega
      · cases c1 with | zero => omega | succ c1 => simp only [Nat.succ_mul, Nat.add_sub_cancel]; omega
    refine mkChain (fun _ c0 c1 => c0 * max (bPre 0) (bPost 0) + c1 * max (bPre 1) (bPost 1))
      (fun _ c0 c1 => c0 * max (bPre 0) (bPost 0) + c1 * max (bPre 1) (bPost 1) + max bC bR)
      (fun _ c0 c1 k hC => hKStep bPost hM0b hM1b c0 c1 k hC) (fun _ _ _ => by omega)
      (fun _ c0 c1 k hC => by have := hKStep bPre hM0a hM1a c0 c1 k hC; omega)
      (fun _ c0 c1 k hC => by have := hKStep bPre hM0a hM1a c0 c1 k hC; omega) (by omega)

/-- Single-check wrapper so the kernel checks `pack` once rather than projecting 15× inline. -/
private theorem PrefixFlatPhasePack.toWordsAndCountChains {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ w nIO nAns qTot S_R Q_R W_R : ℕ} {counts : Fin 2 → ℕ}
    {R : TwoStageRAMTransducer}
    (pack : PrefixFlatPhasePack (Pt := Pt) S ℓ w nIO nAns qTot S_R Q_R W_R counts R) :
    PrefixChainWithin (Pt := Pt) S ℓ w nIO nAns qTot qTot (counts 0) (counts 1) W_R R ∧
      PrefixCountChainWithin (Pt := Pt) S ℓ w nIO nAns qTot qTot (counts 0) (counts 1) Q_R R :=
  ⟨pack.toAccChain
      (PhaseAt := fun {_} p t b snap bs => RAMPhaseMPrimWordsAt (WChal ℓ Pt) w p t b (AnsChal ℓ nAns Pt) snap bs)
      pack.hInit.2.2.1 (fun m s g h1 hL => (pack.hPre m s g h1 hL).2.2.1)
      (fun m s b h1 => (pack.hCD m s b h1).2.2.1) (fun g s x hP => (pack.hRes g s x hP).2.2.1)
      (fun m s g h2 hL => (pack.hPost m s g h2 hL).2.2.1) (fun m s b x h2 => (pack.hFin m s b x h2).2.2.1)
      (Or.inr pack.hWSum),
   pack.toAccChain
      (PhaseAt := fun {_} p t b snap bs => RAMPhaseMPrimCountAt (WChal ℓ Pt) w p t b (AnsChal ℓ nAns Pt) snap bs)
      pack.hInit.2.1 (fun m s g h1 hL => (pack.hPre m s g h1 hL).2.1)
      (fun m s b h1 => (pack.hCD m s b h1).2.1) (fun g s x hP => (pack.hRes g s x hP).2.1)
      (fun m s g h2 hL => (pack.hPost m s g h2 hL).2.1) (fun m s b x h2 => (pack.hFin m s b x h2).2.1)
      pack.hQSum⟩

private theorem ramRunHaltsAt_mono_post_mem_w {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post₁ post₂ : List Bool → RAMSnapshot r → Prop}
    (hImp : ∀ out snap, memOK snap.touched → post₁ out snap → post₂ out snap) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      _root_.MainSecurity.ramRunHaltsAt spec w p maxTime Q S ansBudget memOK post₁ fuel c →
      _root_.MainSecurity.ramRunHaltsAt spec w p maxTime Q S ansBudget memOK post₂ fuel c
  | 0, _, h => False.elim h
  | _ + 1, _, h =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun st hst => by
      have hst' := h.2.2.2.2.2 st hst
      cases st with
      | fault => exact hst'
      | next _ => exact ramRunHaltsAt_mono_post_mem_w hImp hst'
      | halt out c' => exact ⟨hst'.1, hst'.2.1, hst'.2.2.1, hst'.2.2.2.1,
          hImp out ⟨c'.data, c'.touched⟩ hst'.2.2.2.1 hst'.2.2.2.2⟩⟩

private theorem ramPhaseHaltsStepAt_mono_post_mem_w {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post₁ post₂ : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hImp : ∀ out snap', memOK snap'.touched → post₁ out snap' → post₂ out snap')
    (h : RAMPhaseHaltsStepAt spec w p T Q S ansBudget memOK post₁ snap bs) :
    RAMPhaseHaltsStepAt spec w p T Q S ansBudget memOK post₂ snap bs :=
  let ⟨c₀, hL, hR⟩ := h; ⟨c₀, hL, ramRunHaltsAt_mono_post_mem_w hImp hR⟩

private theorem encode_bv8_flatMap_len : ∀ xs : List (BitVec 8),
    (xs.flatMap bEnc).length = 8 * xs.length
  | [] => rfl
  | x :: xs => by
    rw [List.flatMap_cons, List.length_append, encode_bv8_flatMap_len xs, List.length_cons]
    have hx : (bEnc x).length = 8 := List.length_ofFn; omega

private abbrev PreDesSerPost {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {σ π : Ty (atomicSig ℓ Pt)} (PausedT₀ : (BhG S ℓ).Domain → Prop)
    (respOK : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop)
    (Inv1Next : Snap → σ.denote → Prop)
    (InvPAt : Snap → π.denote → σ.denote → Prop)
    (t : (BhG S ℓ).Domain) (p : List Bool × Snap) :
    ((CdSat(S, ℓ, Pt, w)).R.denote × σ.denote) ⊕
      (PrefixCtx × π.denote × σ.denote) → Prop :=
  Sum.elim
    (fun vs =>
      ∃ resp, p.1 = false :: resp ∧
        resp = @BitCodec.encode ((BhG S ℓ).Range t) (OracleRangeCodec.codec t)
          ((bhGame S ℓ).decR t resp) ∧
        (bhGame S ℓ).decR t resp = (CdSat(S, ℓ, Pt, w)).rdec t vs.1 ∧
        respOK t ((CdSat(S, ℓ, Pt, w)).rdec t vs.1) ∧
        Inv1Next p.2 vs.2)
    (fun cp =>
      PausedT₀ t ∧ ∃ chBits, p.1 = true :: chBits ∧ chBits.length = 768 ∧
        (prefixWire S ℓ Pt).cCh.decode chBits = some (cp.1, []) ∧
        (prefixWire S ℓ Pt).cCh.decodeOut chBits = cp.1 ∧
        InvPAt p.2 cp.2.1 cp.2.2)

private theorem compPreSaveQ_dsPre_tight_strong_w {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw4 : 4 ≤ w) (M : RAMMacros) (A : AnsPred I)
    (R : TwoStageCostedReduction O I (BhG S ℓ) (CdSat(S, ℓ, Pt, w))
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (PausedT₀ : (BhG S ℓ).Domain → Prop) (respOK : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop)
    (FB HB dst room Δ q₁ q₂ xMax lB tB tD tS : ℕ) (body : RAMProgram numRegs) (hlB : body.length = lB)
    {t : (BhG S ℓ).Domain} {m : ℕ} (hm : m < q₁) {snap : Snap} {s : R.σ.denote}
    (hInl : ∀ r s', .inl (r, s') ∈ gsupp I A (wireEval R.handlePre (QEnv s t)) →
      4 + 3 + (5 + (compPreSumSer S ℓ w Pt).time (.inl (CdSat(S, ℓ, Pt, w).qenc t, r)) + 5) ≤ tS ∧
        respOK t (CdSat(S, ℓ, Pt, w).rdec t r))
    (hInr : ∀ ctx pv s', .inr (ctx, pv, s') ∈ gsupp I A (wireEval R.handlePre (QEnv s t)) → PausedT₀ t)
    (htSR : 37250 ≤ tS) (hW : NatWidthOK w HB Δ (q₁ + q₂ + 1) tS) (hL : LayoutOK FB HB dst room)
    (hdst3 : 3 ≤ dst) (hΔ : tD + tB ≤ Δ) (hinv : Inv1N w (aEnc ℓ Pt) HB Δ q₁ q₂ R.σ (m + 1) snap s)
    (hin : InOK w HB ((bhGame S ℓ).encQ t)) (htD : bhQueryTightTD w ((bhGame S ℓ).encQ t).length ≤ tD) :
    DesSerOKG I w M (sE(ℓ, Pt)) A (compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD tS dst)
      (phaseProg (compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body) lB tB snap ((bhGame S ℓ).encQ t)
      R.handlePre (QEnv s t) id
      (PreDesSerPost (w := w) (σ := R.σ) (π := R.π) PausedT₀ respOK
        (Inv1N w (aEnc ℓ Pt) HB Δ q₁ q₂ R.σ m) (InvPQT S ℓ w FB HB Δ q₁ q₂ Pt R.π R.σ t) t) := by
  rw [sEnc_eq_aEnc ℓ Pt]
  have hw0 : 0 < w := by omega
  let aE := aEnc ℓ Pt; let Cd := CdSat(S, ℓ, Pt, w)
  set pc := compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD tS dst with hpcDef
  set P := phaseProg pc body with hPdef; set bs := (bhGame S ℓ).encQ t
  obtain ⟨-, hWH⟩ := hW; obtain ⟨-, hHB0, hFB⟩ := hL; obtain ⟨hinv1, hinv2, hinv3⟩ := hinv
  set Hm := Hmax HB Δ (q₁ + q₂ + 1)
  have hk1 : (q₁ + q₂ + 1 - (m + 1 + q₂ + 1) + 1) * Δ + Δ ≤ (q₁ + q₂ + 1 - (m + q₂ + 1) + 1) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hk2 : (q₁ + q₂ + 1 - (m + q₂ + 1) + 1) * Δ ≤ (q₁ + q₂ + 1 + 2) * Δ := Nat.mul_le_mul_right _ (by omega)
  have hkP : (q₁ + q₂ + 1 - (m + q₂ + 1) + 1) * Δ ≤ (q₁ + q₂ + 1 - (q₂ + 1) + 1) * Δ :=
    Nat.mul_le_mul_right _ (by omega)
  have hHm' : Hm = HB + (q₁ + q₂ + 1 + 2) * Δ := rfl
  have hFm : Fits w Hm := lt_of_le_of_lt (by omega) hWH
  have fFm : ∀ {x : ℕ}, x ≤ Hm → Fits w x := fun h => lt_of_le_of_lt h hFm
  have hload := ramLoad_eq w HB snap bs hin (fFm (by omega))
  have hhp0 : (loadCfg w snap bs).data.regs regHp = snap.data.regs regHp := rfl
  have hst0 : (loadCfg w snap bs).data.regs regSt = snap.data.regs regSt := rfl
  have hDpre : DesPre w HB tD bs (loadCfg w snap bs) :=
    ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, by omega, hhp0 ▸ lt_of_le_of_lt (by omega) hWH⟩
  let ser := compPreSumSer S ℓ w Pt
  have h0 : BlockAt P 0 (bhQueryDesCode S ℓ w Pt hw4 0 ++
      (stStoreCode FB ++ (body ++ (preQLoadSaveCode dst ++
        (natSerSufS 4 ser (bhQueryDesLen + 5 + lB + 25) ++ [.halt regOut regLen]))))) := by
    rw [hPdef, hpcDef]; simp only [phaseProg, compPreSaveQPC, List.append_assoc]; exact blockAt_whole _
  have hDes := bhQueryDes_desOK_tight (S := S) (ℓ := ℓ) (Pt := Pt) hw4 (spec := wireSpec I) M P 0 HB tD
    (fun bs' q' => bs' = bs ∧ q' = Cd.qenc t) (fun _ _ ⟨hb, hq⟩ => ⟨t, hb, hq, hb ▸ hin.1, hb ▸ htD⟩) h0.left
  let PserS : (Ty.sum (.prod Cd.Q Cd.R) (.prod Cd.Q (prefixCtxT (ℓ := ℓ) (Pt := Pt)))).denote → Prop :=
    fun u => match u with
      | .inl (q, r) => q = Cd.qenc t ∧ 4 + 3 + (5 + ser.time (.inl (q, r)) + 5) ≤ tS
      | .inr _ => True
  refine desSerOKG_of_V (natDesSerOK_haltVS hw0 M aE pc body lB tB bhQueryDesLen 4 3 HB Hm tD tS
    (bhQueryDesCode S ℓ w Pt hw4 0) ser (stStoreCode FB) (preQLoadSaveCode dst) HB
    (bhQueryDesCode_length S ℓ w Pt hw4 0) hlB rfl rfl rfl rfl (by simp [hpcDef, compPreSaveQPC, stStoreCode])
    (by simp [hpcDef, compPreSaveQPC, preQLoadSaveCode]) _ hDes PserS (fun bs' u => bs' = ser.bits u)
    (by rintro (⟨_, _⟩ | ⟨q, ctx⟩) hu; exact hu.2; exact (compPreSumSer_inr_tS_le S ℓ w Pt q ctx).trans htSR)
    (fun _ _ => rfl) snap bs _ hload _ ⟨rfl, rfl⟩ hDpre _
    (t := .sum (.prod Cd.R R.σ) (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod R.π R.σ))) id _ _ ?_)
  intro cD hD
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := desStore_facts w aE FB HB tD Cd.Q (Cd.qenc t)
    (loadCfg w snap bs) hD (by omega)
  rw [hhp0] at f3 f4 f8; rw [hst0] at f5 f6; set c1 := execs (stStoreCode FB) cD
  have hagree : AgreeOn HB (snap.data.regs regHp) snap.data.mem c1.data.mem := fun a ha1 ha2 => by
    rw [f8 a (by omega) (by omega) (by omega)]; exact writeWords_input_ge _ bs w a (by have := hin.2; omega)
  have hs : Repr w aE HB (cD.data.regs regHp) c1.data.mem R.σ s (c1.data.mem FB) :=
    f6.symm ▸ Repr_transfer w aE hagree (by omega) R.σ s _ hinv3
  refine ⟨stStoreCode_safe w FB cD (fFm (by omega)), ?_, ?_⟩
  · show FrameRepr w aE HB (c1.data.regs regHp) c1.data.mem (c1.data.regs regFp) (QEnv s t) [0, 1] ∧
      (∀ o ∈ [0, 1], o < dst) ∧ 0 < HB ∧ c1.data.regs regFp + dst + room ≤ HB ∧
      HB ≤ c1.data.regs regHp ∧ Fits w (c1.data.regs regHp + tB) ∧ EnvFitsW w aE (QEnv s t)
    rw [f1, f2]
    exact ⟨⟨hs, f7, trivial⟩, fun o ho => by simp at ho; omega, hHB0, by omega, by omega, fFm (by omega),
      ⟨Repr_valFitsW w aE _ _ _ R.σ s _ hs, Repr_valFitsW w aE _ _ _ _ _ _ f7, trivial⟩⟩
  · intro v c' hv hG
    obtain ⟨d1, d2, d3, d4, d5⟩ := hv
    simp only [f1, f2, hpcDef, compPreSaveQPC] at d1 d2 d3 d4 d5
    obtain ⟨g1, g2, g3, -, g5⟩ := preQLoadSaveCode_exec dst c'; rw [d1] at g2 g5
    set mp := c'.data.mem with hmp; set hp' := c'.data.regs regHp
    set m1 := Function.update mp (FB + 2) (mp (FB + 1)) with hm1Def
    have hm1_ge : ∀ a, HB ≤ a → m1 a = mp a := fun a _ => Function.update_of_ne (by omega) ..
    have hm1_dst : m1 (FB + dst) = mp (FB + dst) := Function.update_of_ne (by omega) ..
    have hm1_1 : m1 (FB + 1) = mp (FB + 1) := Function.update_of_ne (by omega) ..
    have hm1_2 : m1 (FB + 2) = mp (FB + 1) := Function.update_self ..
    set cL := execs (preQLoadSaveCode dst) c'
    have hUpd : ∀ (m : ℕ → ℕ) (a b c d hp : ℕ),
        let m' := Function.update (Function.update (Function.update (Function.update m hp a) (hp + 1) b) (hp + 2) c) (hp + 3) d
        m' hp = a ∧ m' (hp + 1) = b ∧ m' (hp + 2) = c ∧ m' (hp + 3) = d ∧ ∀ z, z < hp → m' z = m z :=
      fun _ _ _ _ _ hp => ⟨by simp [Function.update_of_ne], by simp [Function.update_of_ne],
        by simp [Function.update_of_ne], Function.update_self ..,
        fun z hz => by simp [Function.update_of_ne, show z ≠ hp by omega, show z ≠ hp + 1 by omega,
          show z ≠ hp + 2 by omega, show z ≠ hp + 3 by omega]⟩
    obtain ⟨u0, u1, u2, u3, u4⟩ := hUpd m1 (m1 (FB + 1)) (m1 (m1 (m1 (FB + dst) + 1))) (m1 (m1 (FB + dst))) hp' hp'
    have hagBody : AgreeOn HB (cD.data.regs regHp) c1.data.mem mp := fun a _ ha2 => d5 a ha2 (Or.inr (by omega))
    have hqR' : Repr w aE HB hp' mp Cd.Q (Cd.qenc t) (mp (FB + 1)) := by
      rw [d5 (FB + 1) (by omega) (Or.inl (by omega))]; exact Repr_transfer w aE hagBody d2 _ _ _ f7
    have hagL : AgreeOn HB hp' mp cL.data.mem := fun a ha1 ha2 => by rw [g5, u4 a ha2, hm1_ge a ha1]
    have hmL2_slot : cL.data.mem (FB + 2) = mp (FB + 1) := by rw [g5, u4 (FB + 2) (by omega), hm1_2]
    have hmL0 : cL.data.mem hp' = mp (FB + 1) := by rw [g5, u0, hm1_1]
    have hmL1 : cL.data.mem (hp' + 1) = m1 (m1 (m1 (FB + dst) + 1)) := by rw [g5, u1]
    have hmL2 : cL.data.mem (hp' + 2) = m1 (m1 (FB + dst)) := by rw [g5, u2]
    have hmL3 : cL.data.mem (hp' + 3) = hp' := by rw [g5, u3]
    have hArm : ∀ {α : Ty (atomicSig ℓ Pt)} {x : α.denote} {tag : ℕ}
        (p1 : HB ≤ mp (FB + dst)) (p2 : mp (FB + dst) + 2 ≤ hp') (ptag : mp (mp (FB + dst)) = tag)
        (q1 : HB ≤ mp (mp (FB + dst) + 1)) (q2 : mp (mp (FB + dst) + 1) + 2 ≤ hp')
        (hxR : Repr w aE HB hp' mp α x (mp (mp (mp (FB + dst) + 1)))),
        SafeAll w (preQLoadSaveCode dst) c' ∧ m1 (m1 (m1 (FB + dst) + 1) + 1) = mp (mp (mp (FB + dst) + 1) + 1) ∧
        (0 < cL.data.regs regX ∧ HB ≤ cL.data.regs regX ∧ cL.data.regs regX + 2 ≤ cL.data.regs regHp + 4 ∧
          cL.data.mem (cL.data.regs regX) = tag ∧
          Repr w aE HB (cL.data.regs regHp + 4) cL.data.mem (.prod Cd.Q α) (Cd.qenc t, x)
            (cL.data.mem (cL.data.regs regX + 1))) := by
      intro α x tag p1 p2 ptag q1 q2 hxR
      have hq_m1 : m1 (m1 (FB + dst) + 1) = mp (mp (FB + dst) + 1) := by rw [hm1_dst, hm1_ge _ (by omega)]
      refine ⟨preQLoadSaveCode_safe w dst c' (fFm (by omega)) hdst3
        (by rw [d1]; exact fFm (by omega)) (by rw [d1]; exact fFm (by omega))
        (by rw [d1, ← hmp]; omega) (by rw [d1, ← hmp]; exact fFm (by omega))
        (by rw [d1, ← hmp]; exact fFm (by omega)) (lt_of_le_of_lt (by omega) hWH),
        by rw [hq_m1, hm1_ge _ (by omega)], ?_⟩
      rw [g1, g3]; refine ⟨by omega, by omega, le_rfl, by rw [hmL2, hm1_dst, hm1_ge _ (by omega), ptag], ?_⟩
      rw [show hp' + 2 + 1 = hp' + 3 by omega, hmL3]
      exact ⟨by omega, by omega, by omega, by rw [hmL0]; exact Repr_transfer w aE hagL (by omega) _ _ _ hqR',
        by rw [hmL1, hq_m1, hm1_ge _ (by omega)]; exact Repr_transfer w aE hagL (by omega) _ _ _ hxR⟩
    rcases v with ⟨r, s'⟩ | ⟨ctx, pv, s'⟩
    · obtain ⟨_, p1, p2, ptag, _, q1, q2, hrR, hsR⟩ := d4
      obtain ⟨hPr, hROK⟩ := hInl r s' hG; obtain ⟨hSafe, hst_m1, hRepr⟩ := hArm p1 p2 ptag q1 q2 hrR
      refine ⟨hSafe, .inl (Cd.qenc t, r), ⟨rfl, hPr⟩, ⟨hRepr, by rw [g3]; omega, by rw [g3]; omega, hWH⟩, fun c'' o1 o3 _ o5 o6 => ?_⟩
      have hDec := bhGame_decR_bhRespPairSer S ℓ w Pt [true] t r
      refine ⟨(bhRespPairSer S ℓ w Pt [true]).bits (Cd.qenc t, r), o1,
        (bhRespPairSer_bits S ℓ w Pt [true] t r).trans (congrArg bEnc hDec.symm), hDec, hDec ▸ hROK, ?_⟩
      simp only [Inv1N, InvN, haltSnap]; rw [o3, g3, o5, g2, hst_m1]
      exact ⟨by omega, by omega, Repr_stable w aE (fun a _ ha => by rw [o6 a (by rw [g3]; exact ha)]; exact hagL a (by omega) ha) R.σ s' _ hsR⟩
    · obtain ⟨_, p1, p2, ptag, _, q1, q2, hcR, hpsR⟩ := d4
      obtain ⟨hSafe, hst_m1, hRepr⟩ := hArm p1 p2 ptag q1 q2 hcR
      refine ⟨hSafe, .inr (Cd.qenc t, ctx), trivial, ⟨hRepr, by rw [g3]; omega, by rw [g3]; omega, hWH⟩, fun c'' o1 o3 _ o5 o6 => ?_⟩
      have hLenCtx : (bEnc ctx).length = 768 := by
        have hIK : ∀ ik : _root_.CryptoGames.LibsignalSession.IdentityKey, (bEnc ik).length = 256 := fun ik => by
          change (ik.1.1.toList.flatMap bEnc).length = 256
          rw [encode_bv8_flatMap_len]; exact congrArg (8 * ·) ik.1.1.2
        rcases ctx with ⟨idA, idB, s0⟩
        change (bEnc idA ++ (bEnc idB ++ bEnc s0)).length = 768
        rw [List.length_append, List.length_append, hIK idA, hIK idB, show (bEnc s0).length = 256 from List.length_ofFn]
      have hStab : ∀ a, HB ≤ a → a < c'.data.regs regHp → c''.data.mem a = c'.data.mem a :=
        fun a _ ha => by rw [o6 a (by rw [g3]; exact ha)]; exact hagL a (by omega) ha
      refine ⟨hInr ctx pv s' hG, bEnc ctx, o1, hLenCtx, by simpa [prefixWire, nativeWire] using lawful_prefixCtx ctx [],
        nativeWire_decodeOut_encode lawful_prefixCtx _ ctx, ?_, ?_⟩
      · simp only [InvPN, InvN, haltSnap]; rw [o3, g3, o5, g2, hst_m1]
        exact ⟨by omega, by omega, Repr_stable w aE hStab (.prod R.π R.σ) (pv, s') _ hpsR⟩
      · simp only [haltSnap]
        rw [o3, g3, o6 (FB + 2) (by rw [g3]; omega), hmL2_slot]; exact Repr_stable w aE hStab _ _ _ hqR'

/-! ## §6. Shared Query-Code Helpers, `GuardedRpPkg`, & 6-Phase Drivers -/

private theorem prefixLiftQC_cleanOn {ℓ w nAns nIO : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {MP : ModelPrimArgs ℓ Pt}
    {hw0 : 0 < w} (hw4 : 4 ≤ w) (hnAns : nAns ≤ nIO) (hLaw : LawfulBitCodec Pt)
    (hPtEq : ∀ p : Pt, (bEnc p).length = ptWidth Pt) :
    QueryCodeCleanOn (O := aPO(ℓ, Pt)) (prefixLiftWireShortAns ℓ Pt MP w hw0 nAns) w
      mN (aEnc ℓ Pt) (PA ℓ Pt MP w nIO hw0) 35 e2eActiveTag
      (PQC ℓ Pt MP w nIO hw0 hw4) :=
  prefixLiftQueryCode_cleanOn (O := aPO(ℓ, Pt)) (M := mN) (B := 35)
    (prefixLiftWireShortAns ℓ Pt MP w hw0 nAns) hLaw hPtEq hw4
    (fun g x y _ hSh => prefixLiftShortAns_of_wireShortAns MP hw0 hnAns g x y hSh)

private theorem prefixLiftQC_canonOn {ℓ w nAns nIO : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {MP : ModelPrimArgs ℓ Pt}
    {hw0 : 0 < w} (hw4 : 4 ≤ w) (hLaw : LawfulBitCodec Pt)
    (hPtEq : ∀ p : Pt, (bEnc p).length = ptWidth Pt)
    (Q : ∀ g : (PIf ℓ Pt MP w hw0).Tag, ((PIf ℓ Pt MP w hw0).dom g).denote → Prop) :
    QueryCodeCanonOn (O := aPO(ℓ, Pt)) (prefixLiftWireShortAns ℓ Pt MP w hw0 nAns) Q
      (prefixLiftExactBuf MP hw0 Q) w (aEnc ℓ Pt) (PA ℓ Pt MP w nIO hw0) 35 e2eActiveTag
      (PQC ℓ Pt MP w nIO hw0 hw4) :=
  prefixLiftQueryCode_canonOn_of_qfree (O := aPO(ℓ, Pt)) (capM := 9 * ℓ + 2 ^ 23)
    (capS := nIO) (B := 35) (prefixLiftWireShortAns ℓ Pt MP w hw0 nAns) Q
    (prefixLiftExactBuf MP hw0 Q) hLaw hPtEq hw4
    (fun g x hg hQx => ⟨g, x, hg, hQx, rfl, rfl⟩) (fun o => qfree_rrGuardBlk w nIO o)

private theorem heq_of_eq_proj {α : Type _} {β : α → Type _} {a b : α} (h : a = b) (f : ∀ x, β x) :
    HEq (f a) (f b) := by subst h; rfl

private theorem guarded_eq_of_sat_proj {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + WChal ℓ Pt)}
    (P : ∀ (σ π : Ty (atomicSig ℓ Pt)), Comp (aPO(ℓ, Pt)) I [.unit] (.prod .unit σ) →
      Comp (aPO(ℓ, Pt)) I [σ, .bool] (prefixCtxT (ℓ := ℓ) (Pt := Pt)) →
      Comp (aPO(ℓ, Pt)) I [σ, π, .bool] (.prod (CdSat(S, ℓ, Pt, w)).R σ) →
      Comp (aPO(ℓ, Pt)) I [σ, .bool, .bool] .bool → Prop)
    (Rs Rp : TwoStageCostedReduction (aPO(ℓ, Pt)) I (BhG S ℓ) (CdSat(S, ℓ, Pt, w))
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (h : Rp = guardPurePrefixRed2 S ℓ w Rs)
    (hP : P Rs.σ Rs.π Rs.init Rs.chDone Rs.resume Rs.finish) :
    P Rp.σ Rp.π Rp.init Rp.chDone Rp.resume Rp.finish := by
  subst h; exact hP

/-- Opaque-parameter bundle of semantic, `exactX`, cost, `compQFit`, and `pow8` properties of `Rp'`. -/
private structure GuardedRpSemPkg {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w qTot nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (PIf ℓ Pt MP w hw0))
    (Rp' : PRed2 S ℓ Pt MP w hw0)
    (Reach1 : ℕ → Rp'.σ.denote → Prop)
    (ReachP : (BhG S ℓ).Domain → Rp'.π.denote → Rp'.σ.denote → Prop)
    (Reach2 : ℕ → Rp'.σ.denote → Prop) : Prop where
  reach :
    (∀ v ∈ gsupp (PIf ℓ Pt MP w hw0) A (wireEval Rp'.init (.cons () .nil)), Reach1 qTot v.2) ∧
    (∀ m s, m < qTot → Reach1 (m + 1) s → ∀ t, (bEnc t).length ≤ nIO →
      ∀ v ∈ gsupp (PIf ℓ Pt MP w hw0) A (wireEval Rp'.handlePre (QEnv s t)),
        Sum.elim (fun u => Reach1 m u.2) (fun u => ReachP t u.2.1 u.2.2) v) ∧
    (∀ m s, m ≤ qTot → Reach1 m s → Reach2 qTot s) ∧
    (∀ t pv s, PausedT t → (bEnc t).length ≤ nIO → ReachP t pv s → ∀ y : Bool,
      ∀ v ∈ gsupp (PIf ℓ Pt MP w hw0) A (wireEval Rp'.resume (.cons s (.cons pv (.cons y .nil)))),
        Reach2 qTot v.2) ∧
    (∀ m s, m < qTot → Reach2 (m + 1) s → ∀ t, (bEnc t).length ≤ nIO →
      ∀ v ∈ gsupp (PIf ℓ Pt MP w hw0) A (wireEval Rp'.handlePost (QEnv s t)), Reach2 m v.2)
  fits :
    compFitsW w sE(ℓ, Pt) A Rp'.init (.cons () .nil) ∧
    (∀ m t s, (bEnc t).length ≤ nIO → m < qTot → Reach1 (m + 1) s →
      compFitsW w sE(ℓ, Pt) A Rp'.handlePre (QEnv s t)) ∧
    (∀ m s bOut, m ≤ qTot → Reach1 m s →
      compFitsW w sE(ℓ, Pt) A Rp'.chDone (.cons s (.cons bOut .nil))) ∧
    (∀ t pv s (y : Bool), PausedT t → (bEnc t).length ≤ nIO → ReachP t pv s →
      compFitsW w sE(ℓ, Pt) A Rp'.resume (.cons s (.cons pv (.cons y .nil)))) ∧
    (∀ m t s, (bEnc t).length ≤ nIO → m < qTot → Reach2 (m + 1) s →
      compFitsW w sE(ℓ, Pt) A Rp'.handlePost (QEnv s t)) ∧
    (∀ m s bOut (y : Bool), m ≤ qTot → Reach2 m s →
      compFitsW w sE(ℓ, Pt) A Rp'.finish (.cons s (.cons bOut (.cons y .nil))))
  prePause : ∀ m t s, (bEnc t).length ≤ nIO → m < qTot → Reach1 (m + 1) s →
    ∀ ctx pv s', .inr (ctx, pv, s') ∈ gsupp (PIf ℓ Pt MP w hw0) A (wireEval Rp'.handlePre (QEnv s t)) →
      PausedT t
  preAns : ∀ m t s, (bEnc t).length ≤ nIO → m < qTot → Reach1 (m + 1) s →
    ∀ r s', .inl (r, s') ∈ gsupp (PIf ℓ Pt MP w hw0) A (wireEval Rp'.handlePre (QEnv s t)) →
      BhAnsOK w S ℓ t ((CdSat(S, ℓ, Pt, w)).rdec t r)
  resAns : ∀ t pv s (y : Bool), PausedT t → ReachP t pv s →
    ∀ v ∈ gsupp (PIf ℓ Pt MP w hw0) A (wireEval Rp'.resume (.cons s (.cons pv (.cons y .nil)))),
      BhAnsOK w S ℓ t ((CdSat(S, ℓ, Pt, w)).rdec t v.1)
  postSer : ∀ m t s, (bEnc t).length ≤ nIO → m < qTot → Reach2 (m + 1) s →
    ∀ v ∈ gsupp (PIf ℓ Pt MP w hw0) A (wireEval Rp'.handlePost (QEnv s t)),
      2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time ((CdSat(S, ℓ, Pt, w)).qenc t, v.1) + 5) ≤
        guardedTSO nIO
  postResp : let eW := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
    ∀ m t s, (bEnc t).length ≤ nIO → m < qTot → Reach2 (m + 1) s →
      ∀ v ∈ support (simulateQ (restrictHonest (spec := WChal ℓ Pt) (MPrimSessHonest ℓ) ∘ₛ eW.impl)
          (wireEval Rp'.handlePost (QEnv s t))),
        BhAnsOK w S ℓ t ((CdSat(S, ℓ, Pt, w)).rdec t v.1)

private structure GuardedRpPkg {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w qTot nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (PIf ℓ Pt MP w hw0)) (E : ExtCode (aPO(ℓ, Pt)))
    (EC : ExtCodeC (aPO(ℓ, Pt)) (PIf ℓ Pt MP w hw0)) (xPO xF : ℕ)
    (Rp' : PRed2 S ℓ Pt MP w hw0)
    (Reach1 : ℕ → Rp'.σ.denote → Prop)
    (ReachP : (BhG S ℓ).Domain → Rp'.π.denote → Rp'.σ.denote → Prop)
    (Reach2 : ℕ → Rp'.σ.denote → Prop) : Prop extends
    GuardedRpSemPkg S ℓ MP w qTot nIO hw0 A Rp' Reach1 ReachP Reach2 where
  finX : ∀ m s bOut (y : Bool), m ≤ qTot → Reach2 m s →
    exactX A E EC Rp'.finish (.cons s (.cons bOut (.cons y .nil))) ≤ xF
  preX : ∀ m t s, (bEnc t).length ≤ nIO → bhQueryKind t = 0 → m < qTot → Reach1 (m + 1) s →
    exactX A E EC Rp'.handlePre (QEnv s t) ≤ xPO
  postX : ∀ m t s, (bEnc t).length ≤ nIO → bhQueryKind t = 0 → m < qTot → Reach2 (m + 1) s →
    exactX A E EC Rp'.handlePost (QEnv s t) ≤ xPO
  initCdResX :
    exactX A E EC Rp'.init (.cons () .nil) ≤ 0 ∧
    (∀ s bOut, exactX A E EC Rp'.chDone (.cons s (.cons bOut .nil)) ≤ 250000) ∧
    (∀ s pv y, exactX A E EC Rp'.resume (.cons s (.cons pv (.cons y .nil))) ≤ 0)
  initCdResCost : Rp'.init.cost ≤ 7500 ∧ Rp'.chDone.cost ≤ 20000 ∧ Rp'.resume.cost ≤ 13000
  roCost : ∀ (s : Rp'.σ.denote) (sec : _root_.SignalPqxdh.Bytes),
    compCostAtL Rp'.handlePre (QEnv s (RoQ sec)) ≤ 122 * 1690 ∧
    compCostAtL Rp'.handlePost (QEnv s (RoQ sec)) ≤ 122 * 1690
  roX : ∀ (s : Rp'.σ.denote) (sec : _root_.SignalPqxdh.Bytes),
    exactX A E EC Rp'.handlePre (QEnv s (RoQ sec)) ≤
      98 * (bEnc (RoQ (S := S) (ℓ := ℓ) sec)).length + 10 * w + 1600000 ∧
    exactX A E EC Rp'.handlePost (QEnv s (RoQ sec)) ≤
      98 * (bEnc (RoQ (S := S) (ℓ := ℓ) sec)).length + 10 * w + 1600000
  qfit12 :
    (∀ t s, compQFit A (prefixNoSessQDom ℓ Pt MP w hw0) Rp'.handlePre (QEnv s t)) ∧
    (∀ t s, (bEnc t).length ≤ nIO →
      compQFit A (prefixStage2QDom ℓ Pt MP w nIO hw0) Rp'.handlePost (QEnv s t))
  pow8 :
    QueriesIn (@isPow8Tag ℓ Pt _ MP w hw0) Rp'.init ∧
    QueriesIn (@isPow8Tag ℓ Pt _ MP w hw0) Rp'.chDone ∧
    QueriesIn (@isPow8Tag ℓ Pt _ MP w hw0) Rp'.resume ∧
    QueriesIn (@isPow8Tag ℓ Pt _ MP w hw0) Rp'.finish

/-- Bundled parameters shared across the 6-phase simulation, halting, word, count, and flat-pack drivers. -/
private structure PrefixDriverCtx (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] : Type 1 where
  S : Setup
  ℓ : ℕ
  MP : ModelPrimArgs ℓ Pt
  w : ℕ
  nAns : ℕ
  nIO : ℕ
  qTot : ℕ
  hw0 : 0 < w
  hw4 : 4 ≤ w
  Rp : PRed2 S ℓ Pt MP w hw0
  extraTbl : InlineTbl (aPO(ℓ, Pt))
  qc : QueryCode (PIf ℓ Pt MP w hw0)
  A : AnsPred (PIf ℓ Pt MP w hw0)
  rc : RedCode2
  a₁ : ℕ
  b₁ : ℕ
  a₂ : ℕ
  b₂ : ℕ
  S_R : ℕ
  Inv1 : ℕ → Snap → Rp.σ.denote → Prop
  Inv2 : ℕ → Snap → Rp.σ.denote → Prop
  InvP : (BhG S ℓ).Domain → Snap → Rp.π.denote → Rp.σ.denote → Prop
  Reach1 : ℕ → Rp.σ.denote → Prop
  Reach2 : ℕ → Rp.σ.denote → Prop
  ReachP : (BhG S ℓ).Domain → Rp.π.denote → Rp.σ.denote → Prop

section PrefixDrivers

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]

local notation "hM" => ramPhaseHaltsAt_mono le_rfl le_rfl
local notation "hOfS" => ramPhaseHaltsAt_of_stepAt
local notation "hStepM" => ramPhaseHaltsStepAt_mono_post_mem_w

private abbrev PrefixDriverCtx.J (c : PrefixDriverCtx Pt) := PIf c.ℓ Pt c.MP c.w c.hw0
private abbrev PrefixDriverCtx.BhD (c : PrefixDriverCtx Pt) := (BhG c.S c.ℓ).Domain
private abbrev PrefixDriverCtx.P_wire (c : PrefixDriverCtx Pt) :=
  prefixLiftWireShortAns c.ℓ Pt c.MP c.w c.hw0 c.nAns
private abbrev PrefixDriverCtx.WSB (c : PrefixDriverCtx Pt) :=
  (prefixWire c.S c.ℓ Pt).withBridges (wireBridgeT c.J) (wireBridgeT c.J)
private abbrev PrefixDriverCtx.E (c : PrefixDriverCtx Pt) := compFullEMF c.ℓ Pt c.w c.extraTbl
private abbrev PrefixDriverCtx.EC (c : PrefixDriverCtx Pt) :=
  concreteExtCodeC (O := aPO(c.ℓ, Pt)) (prefixSampCode c.ℓ Pt c.MP c.w c.hw0) c.qc
private abbrev PrefixDriverCtx.R (c : PrefixDriverCtx Pt) :=
  PRam c.ℓ c.w Pt c.MP c.hw0 c.extraTbl c.qc c.Rp c.rc c.a₁ c.b₁ c.a₂ c.b₂
private abbrev PrefixDriverCtx.ws (c : PrefixDriverCtx Pt) := prefixWire c.S c.ℓ Pt
private abbrev PrefixDriverCtx.Cd (c : PrefixDriverCtx Pt) := CdSat(c.S, c.ℓ, Pt, c.w)
private abbrev PrefixDriverCtx.ansChal (c : PrefixDriverCtx Pt) := AnsChal c.ℓ c.nAns Pt
private abbrev PrefixDriverCtx.qPreK (c : PrefixDriverCtx Pt) : Fin 2 → ℕ :=
  fun i => if i.val = 0 then c.Rp.handlePre.cost else min c.Rp.handlePre.cost (122 * 1690)
private abbrev PrefixDriverCtx.qPostK (c : PrefixDriverCtx Pt) : Fin 2 → ℕ :=
  fun i => if i.val = 0 then c.Rp.handlePost.cost else min c.Rp.handlePost.cost (122 * 1690)
private noncomputable abbrev PrefixDriverCtx.XS₁ (c : PrefixDriverCtx Pt) := exactX c.A c.E c.EC c.Rp.handlePre
private noncomputable abbrev PrefixDriverCtx.XS₂ (c : PrefixDriverCtx Pt) := exactX c.A c.E c.EC c.Rp.handlePost
private abbrev PrefixDriverCtx.fP (c : PrefixDriverCtx Pt) (t : (BhG c.S c.ℓ).Domain) : ℕ :=
  min c.a₁ (if c.ws.game.kind t = 0 then c.a₁ else c.b₁)
private abbrev PrefixDriverCtx.fO (c : PrefixDriverCtx Pt) (t : (BhG c.S c.ℓ).Domain) : ℕ :=
  min c.a₂ (if c.ws.game.kind t = 0 then c.a₂ else c.b₂)
private abbrev PrefixDriverCtx.tPreF (c : PrefixDriverCtx Pt) (t : c.BhD) : ℕ :=
  stepFuel c.w c.R.tPre c.R.tPreK c.ws.game t
private abbrev PrefixDriverCtx.tPostF (c : PrefixDriverCtx Pt) (t : c.BhD) : ℕ :=
  stepFuel c.w c.R.tPost c.R.tPostK c.ws.game t
private abbrev PrefixDriverCtx.eQ (c : PrefixDriverCtx Pt) (t : c.BhD) := c.ws.game.encQ t
private abbrev PrefixDriverCtx.eAO (c : PrefixDriverCtx Pt) (b : Bool) := c.ws.cAOut.encode b
private abbrev PrefixDriverCtx.eI2 (c : PrefixDriverCtx Pt) (y : Bool) := c.ws.cIn₂.encode y

private abbrev PrefixDriverCtx.DesSer (c : PrefixDriverCtx Pt) {Γ u β} (pc : PhaseCode)
    (cm : Comp (aPO(c.ℓ, Pt)) c.J Γ u) (tB : ℕ) (snap : Snap) (bs : List Bool)
    (ρ : Env Γ) (f : u.denote → β) (Post : List Bool × Snap → β → Prop) : Prop :=
  DesSerOKG c.J c.w mN (sE(c.ℓ, Pt)) c.A pc (compilePhase c.w c.E c.EC pc cm)
    (compLen c.E c.EC cm) tB snap bs cm ρ f Post

private abbrev PrefixDriverCtx.HaltStep (c : PrefixDriverCtx Pt) (p : RAMProgram numRegs)
    (T Q : ℕ) (post : List Bool → Snap → Prop) (snap : Snap) (bs : List Bool) : Prop :=
  RAMPhaseHaltsStepAt (WChal c.ℓ Pt) c.w p T Q c.S_R c.ansChal (fun s => ∀ a ∈ s, a < c.S_R) post snap bs

private abbrev PrefixDriverCtx.CanonQ (c : PrefixDriverCtx Pt) (qBufOK : ℕ → List Bool → Prop)
    (p : RAMProgram numRegs) (T : ℕ) (snap : Snap) (bs : List Bool) : Prop :=
  RAMPhaseCanonQueriesWhere (WChal c.ℓ Pt) c.w qBufOK p T c.ansChal snap bs

/-- Named-field 6-phase simulation bundle over `PrefixDriverCtx` (`fits` comes from `GuardedRpPkg`). -/
private structure PrefixRed2SimHyp (c : PrefixDriverCtx Pt) : Prop where
  xb6 :
    CompXB c.A c.E c.EC c.Rp.init (exactX c.A c.E c.EC c.Rp.init) ∧
    CompXB c.A c.E c.EC c.Rp.handlePre c.XS₁ ∧
    CompXB c.A c.E c.EC c.Rp.chDone (exactX c.A c.E c.EC c.Rp.chDone) ∧
    CompXB c.A c.E c.EC c.Rp.resume (exactX c.A c.E c.EC c.Rp.resume) ∧
    CompXB c.A c.E c.EC c.Rp.handlePost c.XS₂ ∧
    CompXB c.A c.E c.EC c.Rp.finish (exactX c.A c.E c.EC c.Rp.finish)
  room :
    compReq c.E c.EC c.Rp.init ≤ c.rc.init.room ∧ compReq c.E c.EC c.Rp.handlePre ≤ c.rc.pre.room ∧
    compReq c.E c.EC c.Rp.chDone ≤ c.rc.cd.room ∧ compReq c.E c.EC c.Rp.resume ≤ c.rc.res.room ∧
    compReq c.E c.EC c.Rp.handlePost ≤ c.rc.post.room ∧ compReq c.E c.EC c.Rp.finish ≤ c.rc.fin.room
  hfP : ∀ t, (bEnc t).length ≤ c.nIO →
    c.fP t ≤ stepFuel c.w (phaseFuel 35 c.rc.pre c.Rp.handlePre) [c.a₁, c.b₁] c.ws.game t
  hfO : ∀ t, (bEnc t).length ≤ c.nIO →
    c.fO t ≤ stepFuel c.w (phaseFuel 35 c.rc.post c.Rp.handlePost) [c.a₂, c.b₂] c.ws.game t
  dsInit :
    DesSerOK c.J c.w mN (sE(c.ℓ, Pt)) c.rc.init (compilePhase c.w c.E c.EC c.rc.init c.Rp.init)
      (compLen c.E c.EC c.Rp.init) (35 * c.Rp.init.cost + c.rc.init.xMax) eSnap
      (c.ws.cIn₁.encode ()) (.prod .unit c.Rp.σ) (.cons () .nil : Env [.unit]) id
      (fun p q => c.ws.cAIn.decodeOut p.1 = q.1 ∧ c.Inv1 c.qTot p.2 q.2)
  dsPre : ∀ m t snap s, (bEnc t).length ≤ c.nIO → m < c.qTot → c.Inv1 (m + 1) snap s → c.Reach1 (m + 1) s →
      c.rc.pre.tPre + (35 * compCostAtL c.Rp.handlePre (QEnv s t) + c.XS₁ (QEnv s t)) + c.rc.pre.tSuf + 1 ≤ c.fP t ∧
      c.DesSer c.rc.pre c.Rp.handlePre (35 * compCostAtL c.Rp.handlePre (QEnv s t) + c.XS₁ (QEnv s t))
        snap (c.eQ t) (QEnv s t) id
        (PreDesSerPost (w := c.w) (σ := c.Rp.σ) (π := c.Rp.π) PausedT (BhAnsOK c.w c.S c.ℓ) (c.Inv1 m) (c.InvP t) t)
  dsCD : ∀ m snap s bOut, m ≤ c.qTot → c.Inv1 m snap s → c.Reach1 m s →
      c.DesSer c.rc.cd c.Rp.chDone (35 * c.Rp.chDone.cost + c.rc.cd.xMax) snap (c.eAO bOut)
        (.cons s (.cons bOut .nil)) id
        (fun p ch => (∃ rest, c.ws.cCh.decode p.1 = some (ch, rest)) ∧ c.ws.cCh.decodeOut p.1 = ch ∧ c.Inv2 c.qTot p.2 s)
  dsRes : ∀ snap pv s t (y : Bool), PausedT t → (bEnc t).length ≤ c.nIO → c.InvP t snap pv s → c.ReachP t pv s →
      c.DesSer c.rc.res c.Rp.resume (35 * c.Rp.resume.cost + c.rc.res.xMax) snap (c.eI2 y)
        (.cons s (.cons pv (.cons y .nil))) (fun p => (c.Cd.rdec t p.1, p.2))
        (fun p q => p.1 = bEnc (c.ws.game.decR t p.1) ∧ c.ws.game.decR t p.1 = q.1 ∧ BhAnsOK c.w c.S c.ℓ t q.1 ∧ c.Inv2 c.qTot p.2 q.2)
  dsPost : ∀ m t snap s, (bEnc t).length ≤ c.nIO → m < c.qTot → c.Inv2 (m + 1) snap s → c.Reach2 (m + 1) s →
      c.rc.post.tPre + (35 * compCostAtL c.Rp.handlePost (QEnv s t) + c.XS₂ (QEnv s t)) + c.rc.post.tSuf + 1 ≤ c.fO t ∧
      c.DesSer c.rc.post c.Rp.handlePost (35 * compCostAtL c.Rp.handlePost (QEnv s t) + c.XS₂ (QEnv s t))
        snap (c.eQ t) (QEnv s t) (fun p => (c.Cd.rdec t p.1, p.2))
        (fun p q => p.1 = bEnc (c.ws.game.decR t p.1) ∧ c.ws.game.decR t p.1 = q.1 ∧ c.Inv2 m p.2 q.2)
  dsFin : ∀ m snap s bOut (y : Bool), m ≤ c.qTot → c.Inv2 m snap s → c.Reach2 m s →
      c.DesSer c.rc.fin c.Rp.finish (35 * c.Rp.finish.cost + c.rc.fin.xMax) snap
        (c.eAO bOut ++ c.eI2 y) (.cons s (.cons bOut (.cons y .nil))) id
        (fun p o => (∃ rest, c.ws.cOut.decode p.1 = some (o, rest)) ∧ c.ws.cOut.decodeOut p.1 = o)

private abbrev PrefixRed2HaltHyp (c : PrefixDriverCtx Pt) : Prop :=
  let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < c.S_R
  let qBufOK₁ : ℕ → List Bool → Prop := fun _ bs => bs.head? = some false
  let qBufOK₂ : ℕ → List Bool → Prop := fun rawLen bs =>
    match bs with | false :: _ => True | _ => rawLen ≤ c.nIO + 1 ∧
    ∃ sq : (SessG c.ℓ).Domain, bs = true :: bEnc sq
  (∀ x₁ : Unit, (c.ws.cIn₁.encode x₁).length ≤ c.nIO →
    c.HaltStep c.R.initP c.R.tInit c.Rp.init.cost
      (fun outBits snap₀ => (∃ a tail, c.ws.cAIn.decode outBits = some (a, tail)) ∧ ∃ s₀, c.Inv1 c.qTot snap₀ s₀ ∧ c.Reach1 c.qTot s₀)
      eSnap (c.ws.cIn₁.encode x₁) ∧
    c.CanonQ qBufOK₁ c.R.initP c.R.tInit eSnap (c.ws.cIn₁.encode x₁)) ∧
  (∀ m snap s (t : c.BhD) (ki : Fin 2), m < c.qTot → c.Inv1 (m + 1) snap s → c.Reach1 (m + 1) s →
    c.ws.game.kind t = ki.val → (c.eQ t).length ≤ c.nIO → memOK snap.touched →
    c.HaltStep c.R.handlePreP (c.tPreF t) (c.qPreK ki)
      (fun outBits snap' => match outBits with
        | true :: chBits => PausedT t ∧ (∃ ch tail, c.ws.cCh.decode chBits = some (ch, tail)) ∧ ∃ pv s', c.InvP t snap' pv s' ∧ c.ReachP t pv s'
        | false :: respBits => respBits = bEnc (c.ws.game.decR t respBits) ∧ respBits.length ≤ bhAnsBudgetTight c.S c.ℓ t ∧
            ∃ s', c.Inv1 m snap' s' ∧ c.Reach1 m s'
        | [] => True) snap (c.eQ t) ∧
    c.CanonQ qBufOK₁ c.R.handlePreP (c.tPreF t) snap (c.eQ t)) ∧
  (∀ m snap s (bOut : Bool), m ≤ c.qTot → c.Inv1 m snap s → c.Reach1 m s →
    (c.eAO bOut).length ≤ c.nIO → memOK snap.touched →
    c.HaltStep c.R.chDoneP c.R.tCD c.Rp.chDone.cost
      (fun chBits snap' => (∃ ch tail, c.ws.cCh.decode chBits = some (ch, tail)) ∧ ∃ s₂, c.Inv2 c.qTot snap' s₂ ∧ c.Reach2 c.qTot s₂)
      snap (c.eAO bOut) ∧ c.CanonQ qBufOK₁ c.R.chDoneP c.R.tCD snap (c.eAO bOut)) ∧
  (∀ snap pv s (t : c.BhD) (x₂ : Bool), PausedT t → (c.eQ t).length ≤ c.nIO →
    c.InvP t snap pv s → c.ReachP t pv s → (c.eI2 x₂).length ≤ c.nIO → memOK snap.touched →
    c.HaltStep c.R.resumeP c.R.tRes c.Rp.resume.cost
      (fun respBits snap₁ => respBits = [] ∨
        (respBits = bEnc (c.ws.game.decR t respBits) ∧ respBits.length ≤ bhAnsBudgetTight c.S c.ℓ t ∧ ∃ s₁, c.Inv2 c.qTot snap₁ s₁ ∧ c.Reach2 c.qTot s₁))
      snap (c.eI2 x₂) ∧ c.CanonQ qBufOK₂ c.R.resumeP c.R.tRes snap (c.eI2 x₂)) ∧
  (∀ m snap s (t : c.BhD) (ki : Fin 2), m < c.qTot → c.Inv2 (m + 1) snap s → c.Reach2 (m + 1) s →
    c.ws.game.kind t = ki.val → (c.eQ t).length ≤ c.nIO → memOK snap.touched →
    c.HaltStep c.R.handlePostP (c.tPostF t) (c.qPostK ki)
      (fun outBits snap' => outBits = [] ∨
        (outBits = bEnc (c.ws.game.decR t outBits) ∧ (isBhDlOrIj t → outBits.length ≤ 8 * c.ℓ + 1024) ∧ ∃ s', c.Inv2 m snap' s' ∧ c.Reach2 m s'))
      snap (c.eQ t) ∧ c.CanonQ qBufOK₂ c.R.handlePostP (c.tPostF t) snap (c.eQ t)) ∧
  (∀ m snap s (bOut x₂ : Bool), m ≤ c.qTot → c.Inv2 m snap s → c.Reach2 m s →
    (c.eAO bOut).length ≤ c.nIO → (c.eI2 x₂).length ≤ c.nIO → memOK snap.touched →
    c.HaltStep c.R.finishP c.R.tFin c.Rp.finish.cost (fun outBits _ => ∃ out tail, c.ws.cOut.decode outBits = some (out, tail))
      snap (c.eAO bOut ++ c.eI2 x₂) ∧
    c.CanonQ qBufOK₂ c.R.finishP c.R.tFin snap (c.eAO bOut ++ c.eI2 x₂))

private theorem ramStage1ChainHalts_of_haltHyp_and_canon (c : PrefixDriverCtx Pt)
    {counts : Fin 2 → ℕ} {qBufOK₁ qBufOK₂ : ℕ → List Bool → Prop} (hHalt : PrefixRed2HaltHyp c)
    (hCan :
      c.CanonQ qBufOK₁ c.R.initP c.R.tInit eSnap (c.ws.cIn₁.encode ()) ∧
      (∀ m snap s (t : c.BhD), m < c.qTot → c.Inv1 (m + 1) snap s → c.Reach1 (m + 1) s →
        (c.eQ t).length ≤ c.nIO → c.CanonQ qBufOK₁ c.R.handlePreP (c.tPreF t) snap (c.eQ t)) ∧
      (∀ m snap s (bOut : Bool), m ≤ c.qTot → c.Inv1 m snap s → c.Reach1 m s →
        c.CanonQ qBufOK₁ c.R.chDoneP c.R.tCD snap (c.eAO bOut)) ∧
      (∀ snap pv s (t : c.BhD) (x₂ : Bool), PausedT t → (c.eQ t).length ≤ c.nIO →
        c.InvP t snap pv s → c.ReachP t pv s → c.CanonQ qBufOK₂ c.R.resumeP c.R.tRes snap (c.eI2 x₂)) ∧
      (∀ m snap s (t : c.BhD), m < c.qTot → c.Inv2 (m + 1) snap s → c.Reach2 (m + 1) s →
        (c.eQ t).length ≤ c.nIO → c.CanonQ qBufOK₂ c.R.handlePostP (c.tPostF t) snap (c.eQ t)) ∧
      (∀ m snap s (bOut x₂ : Bool), m ≤ c.qTot → c.Inv2 m snap s → c.Reach2 m s →
        c.CanonQ qBufOK₂ c.R.finishP c.R.tFin snap (c.eAO bOut ++ c.eI2 x₂))) :
    RAMStage1ChainHaltsOrAbortByKind c.ws c.R c.w mN 2 c.qTot c.qTot counts
      c.Rp.init.cost c.Rp.chDone.cost c.Rp.resume.cost c.Rp.finish.cost c.qPreK c.qPostK c.nIO c.nIO
      c.S_R c.ansChal c.ansChal (fun _ => True) qBufOK₁ qBufOK₂ := by
  have ⟨hHInit, hHPre, hHCD, hHRes, hHPost, hHFin⟩ := hHalt
  obtain ⟨hCanInit, hCanPre, hCanCD, hCanRes, hCanPost, hCanFin⟩ := hCan
  have hPostLoop : ∀ (x₂ : Bool), (c.eI2 x₂).length ≤ c.nIO →
      ∀ (fuel₂ : ℕ) (rem : Fin 2 → ℕ) (snap : Snap) (s : c.Rp.σ.denote),
        fuel₂ ≤ c.qTot → (∀ a ∈ snap.touched, a < c.S_R) → c.Inv2 fuel₂ snap s → c.Reach2 fuel₂ s →
        RAMStage2PostLoopHaltsOrAbortByKind c.ws c.R c.w mN 2 c.qPostK c.Rp.finish.cost c.nIO c.S_R c.ansChal x₂ qBufOK₂ fuel₂ rem snap := by
    intro x₂ hx₂ fuel₂; induction fuel₂ with
    | zero =>
      intro _ snap s hle hm hI hR bOut hbOut
      exact ⟨hOfS (hHFin 0 snap s bOut x₂ hle hI hR hbOut hx₂ hm).1,
        fun _ => hCanFin 0 snap s bOut x₂ hle hI hR⟩
    | succ m ih =>
      intro _ snap s hle hm hI hR
      refine ⟨fun bOut hbOut =>
        ⟨hOfS (hHFin (m + 1) snap s bOut x₂ hle hI hR hbOut hx₂ hm).1,
          fun _ => hCanFin (m + 1) snap s bOut x₂ hle hI hR⟩,
        fun t ki hki _ ht => ?_⟩
      obtain ⟨hSt, _⟩ := hHPost m snap s t ki (by omega) hI hR hki ht hm
      refine ⟨hM (fun _ _ ⟨hm', hp⟩ =>
        ⟨hm', hp.imp_right fun ⟨hEnc, _, s', hI', hR'⟩ =>
          ⟨hEnc, ih _ _ s' (by omega) hm' hI' hR'⟩⟩) (hOfS hSt),
        fun _ => hCanPost m snap s t (by omega) hI hR ht⟩
  have mkCD : ∀ (m : ℕ) (snap : Snap) (s : c.Rp.σ.denote), m ≤ c.qTot →
    (∀ a ∈ snap.touched, a < c.S_R) → c.Inv1 m snap s → c.Reach1 m s →
      RAMStage1LoopHaltsOrAbortByKind c.ws c.R c.w mN 2 c.qTot c.Rp.chDone.cost c.Rp.resume.cost c.Rp.finish.cost
        c.qPreK c.qPostK c.nIO c.nIO c.S_R c.ansChal c.ansChal (fun _ => True) qBufOK₁ qBufOK₂ 0
          (fun _ => 0) snap :=
    fun m snap s hle hm hI hR bOut hbOut =>
    ⟨hM (fun _ snap' ⟨hm', ⟨ch, tl, hdec⟩, s₂, hI₂, hR₂⟩ =>
        ⟨hm', ⟨ch, tl, hdec, trivial⟩, fun x₂ hx₂ => hOfS (hHFin c.qTot snap' s₂ bOut x₂ le_rfl hI₂ hR₂ hbOut hx₂ hm').1,
          fun _ x₂ _ => hCanFin c.qTot snap' s₂ bOut x₂ le_rfl hI₂ hR₂⟩)
            (hOfS (hHCD m snap s bOut hle hI hR hbOut hm).1),
      fun _ => hCanCD m snap s bOut hle hI hR⟩
  have hPreLoop : ∀ (fuel₁ : ℕ) (rem : Fin 2 → ℕ) (snap : Snap) (s : c.Rp.σ.denote),
      fuel₁ ≤ c.qTot → (∀ a ∈ snap.touched, a < c.S_R) → c.Inv1 fuel₁ snap s → c.Reach1 fuel₁ s →
      RAMStage1LoopHaltsOrAbortByKind c.ws c.R c.w mN 2 c.qTot c.Rp.chDone.cost c.Rp.resume.cost c.Rp.finish.cost
        c.qPreK c.qPostK c.nIO c.nIO c.S_R c.ansChal c.ansChal (fun _ => True) qBufOK₁ qBufOK₂ fuel₁ rem snap := by
    intro fuel₁; induction fuel₁ with
    | zero => intro _ snap s hle hm hI hR; exact mkCD 0 snap s hle hm hI hR
    | succ m ih =>
      intro _ snap s hle hm hI hR
      refine ⟨mkCD (m + 1) snap s hle hm hI hR, fun t ki hki _ ht => ?_⟩
      obtain ⟨hSt, _⟩ := hHPre m snap s t ki (by omega) hI hR hki ht hm
      refine ⟨hM (fun outBits snap' ⟨hm', hp⟩ => ⟨hm', ?_⟩) (hOfS hSt), fun _ => hCanPre m snap s t (by omega) hI hR ht⟩
      rcases outBits with _ | ⟨_ | _, _⟩
      · trivial
      · obtain ⟨hEnc, _, s', hI', hR'⟩ := hp; exact ⟨hEnc, ih _ snap' s' (by omega) hm' hI' hR'⟩
      · obtain ⟨hPau, ⟨ch, tail, hdec⟩, pv, s', hIP, hRP⟩ := hp
        refine ⟨⟨ch, tail, hdec, trivial⟩, fun x₂ hx₂ => ?_⟩
        obtain ⟨hStR, _⟩ := hHRes snap' pv s' t x₂ hPau ht hIP hRP hx₂ hm'
        exact ⟨hM (fun _ _ ⟨hm₁, hp₁⟩ => ⟨hm₁, hp₁.imp_right fun ⟨hEncR, _, s₁, hI₁, hR₁⟩ =>
            ⟨hEncR, hPostLoop x₂ hx₂ c.qTot _ _ s₁ le_rfl hm₁ hI₁ hR₁⟩⟩) (hOfS hStR),
          fun _ => hCanRes snap' pv s' t x₂ hPau ht hIP hRP⟩
  intro x₁ hx₁; cases x₁
  exact ⟨hM (fun _ snap₀ ⟨hm₀, hdec₀, s₀, hI₀, hR₀⟩ => ⟨hm₀, hdec₀, hPreLoop c.qTot counts snap₀ s₀ le_rfl hm₀ hI₀ hR₀⟩)
    (hOfS (hHInit () hx₁).1), fun _ => hCanInit⟩

private theorem packBits_len_add_one_le_sR_w {w nIO S_R : ℕ} (hw0 : 0 < w)
    (hHB_le : compNatHB nIO ≤ S_R) {bs : List Bool} (hlen : bs.length ≤ nIO) :
    (packBits w bs).length + 1 ≤ S_R := by
  have h1 := (packBits_length_le_wordsFor w bs).trans (wordsFor_mono_w w hlen)
  have h2 : wordsFor w nIO ≤ nIO := by
    unfold wordsFor; split_ifs with h0
    · exact Nat.zero_le _
    · cases nIO with
      | zero => rw [Nat.div_eq_of_lt (by omega)]
      | succ n => refine Nat.div_le_of_le_mul ?_; have := Nat.le_mul_of_pos_left n hw0; rw [Nat.mul_succ]; omega
  dsimp only [compNatHB] at hHB_le; omega

private theorem guarded_honest_kernels_and_pause_of_simHalt (c : PrefixDriverCtx Pt)
    {counts : Fin 2 → ℕ} {xPO xF : ℕ} (hw64 : 64 ≤ c.w) (hw192 : c.w ≤ 192)
    (hOps : Red2Ops (OpCap c.ℓ Pt) c.Rp) (hU : RedQueriesIn2 e2eActiveTag c.Rp)
    (extraTbl_ok : ExtraPureMFTblOK c.ℓ c.w c.extraTbl)
    (qc_ok : QueryCodeOKOn (O := aPO(c.ℓ, Pt)) c.w mN (sE(c.ℓ, Pt)) c.A 35 e2eActiveTag c.qc)
    (honest_to_A : let e := WireIso.ofBij (prefixWireBij c.ℓ Pt c.MP c.w c.hw0)
      ∀ g z a, MPrimSessHonest c.ℓ (e.toQ ⟨g, z⟩) a → c.A g z (e.ansBack ⟨g, z⟩ a))
    (hrc_x : c.rc.init.xMax = 0 ∧ c.rc.cd.xMax = 250000 ∧ c.rc.res.xMax = 0 ∧ c.rc.fin.xMax = xF)
    (hPkg : GuardedRpPkg c.S c.ℓ c.MP c.w c.qTot c.nIO c.hw0 c.A c.E c.EC xPO xF c.Rp c.Reach1 c.ReachP c.Reach2)
    (hSim : PrefixRed2SimHyp c) :
    let Q_in : c.BhD → Prop := fun t => (bEnc t).length ≤ c.nIO
    let RelM := MidRelQPausedT c.Rp Q_in PausedT
      (fun snap s => c.Inv2 c.qTot snap s ∧ c.Reach2 c.qTot s)
      (fun t snap pv s => c.InvP t snap pv s ∧ c.ReachP t pv s)
    RAMStage1ChainHonestRespPred c.ws c.R c.w mN 2 c.qTot c.qTot counts c.nIO
      (BhAnsOK c.w c.S c.ℓ) (fun _ => True) (fun _ _ => True) (MPrimSessHonest c.ℓ) (MPrimSessHonest c.ℓ) (fun _ => True) ∧
    PrefixChainHonestPauseOK (Pt := Pt) c.S c.ℓ c.w c.nIO c.qTot c.R ∧
    (∀ (Adv : Unit → OracleComp (unifSpec + BhG c.S c.ℓ) Bool), (∀ a, AllGameQueries Q_in (Adv a)) →
      Coup (fun p q => p.1 = q.1 ∧ RelM p.2 q.2)
        (simulateQ (liftImpl (implA c.J c.A)) (c.R.eval1Kernel c.w mN c.WSB Adv () c.qTot))
        (simulateQ (liftImpl (implA c.J c.A)) (wireEval1 c.Rp Adv () c.qTot false))) ∧
    (∀ mid m, RelM mid m → ∀ y : Bool,
      simulateQ (implA c.J c.A) (c.R.eval2Kernel c.w mN c.WSB mid y c.qTot) =
        simulateQ (implA c.J c.A) (wireEval2 c.Rp m y c.qTot false)) := by
  intro Q_in RelM; have hwB : 23 * c.w + 30 ≤ 128 * 35 := by omega
  let sc := prefixSampCode c.ℓ Pt c.MP c.w c.hw0; let eW := WireIso.ofBij (prefixWireBij c.ℓ Pt c.MP c.w c.hw0)
  have hExtOn := compFullEMF_extOKOn_cap c.ℓ Pt c.w 35 hw64 (by decide) mN c.extraTbl extraTbl_ok.1 extraTbl_ok.2
  have hSampOK := atomicSampCodeR_ok35' (O := aPO(c.ℓ, Pt)) (I := c.J) (qc := inferInstance)
    (ac := inferInstance) (M := mN) c.A hw64 rfl
  have hGen := gen2_of_concreteOn_ops c.E sc c.qc e2eActiveTag c.Rp hExtOn hSampOK qc_ok hOps hU (le_refl 35) hwB
  obtain ⟨hXI, hXP, hXC, hXR, hXO, hXF0⟩ := hSim.xb6; obtain ⟨hfI, hfP, hfC, hfR, hfO, hfF⟩ := hPkg.fits
  have genPreL := concreteCompileComp_okAtL_on c.E sc c.qc e2eActiveTag hExtOn hSampOK qc_ok
    (le_refl 35) hwB hXP hOps.2.1 hU.handlePre
  have genPostL := concreteCompileComp_okAtL_on c.E sc c.qc e2eActiveTag hExtOn hSampOK qc_ok
    (le_refl 35) hwB hXO hOps.2.2.2.2.1 hU.handlePost
  obtain ⟨hRinit, hRpre, hRcd, hRres, hRpost⟩ := hPkg.reach
  have hAnsH := answersIn_restrictHonest_comp eW (MPrimSessHonest c.ℓ) c.A honest_to_A
  have hSupp := fun {Γ u β} p {fuel} {snap bs} (cm : Comp (aPO(c.ℓ, Pt)) c.J Γ u) {ρ} {f : u.denote → β} {Rel}
      (hOK : PhaseOKG c.w mN (sE(c.ℓ, Pt)) c.A p fuel snap bs cm ρ f Rel) pair hpair =>
    phaseOKG_support_of_answersIn eW c.w mN (sE(c.ℓ, Pt)) c.A p fuel snap bs cm ρ f Rel hOK
      (restrictHonest (MPrimSessHonest c.ℓ)) hAnsH pair hpair
  have hInitOK := phaseOK_of_genOKC (hGen.init hXI) c.rc.init hSim.room.1 _ _ _
    (hrc_x.1.symm ▸ hPkg.initCdResX.1) _ _ hSim.dsInit hfI
  obtain ⟨hRmI, hRmP, hRmC, hRmR, hRmO, hRmF⟩ := hSim.room
  obtain ⟨hRcI, hRcC, hRcR, hRcF⟩ := hrc_x
  have pMono := fun {Γ u β} p {f₁ f₂ : ℕ} (h : f₁ ≤ f₂) {s b}
    (cm : Comp (aPO(c.ℓ, Pt)) c.J Γ u) {ρ} {fn : u.denote → β} {Rel} =>
    phaseOKG_mono c.w mN (sE(c.ℓ, Pt)) c.A p h s b cm ρ fn Rel
  have hPreOK_str := fun m t snap s ht hm hI hR =>
    let ⟨hfle, hds⟩ := hSim.dsPre m t snap s ht hm hI hR
    pMono _ hfle _ (phaseOKG_of_genOKCF genPreL c.rc.pre hRmP snap (c.eQ t) _ _ le_rfl id _ hds (hfP m t s ht hm hR))
  have hPreOK : ∀ m t snap s, Q_in t → m < c.qTot → c.Inv1 (m + 1) snap s → c.Reach1 (m + 1) s →
      PhaseOKG c.w mN (sE(c.ℓ, Pt)) c.A c.R.handlePreP (c.fP t) snap (c.eQ t) c.Rp.handlePre (QEnv s t) id
        (PreRelPaused c.Rp t c.ws.game c.ws.cCh PausedT (c.Inv1 m) (c.InvP t)) :=
    fun m t snap s ht hm hI hR => phaseOKG_mono_rel (fun _ v h => by
      rcases v with ⟨r, s'⟩ | ⟨ch, pv, s'⟩
      · obtain ⟨resp, hp1, _, hDec, _, hI'⟩ := h; exact ⟨resp, hp1, hDec, hI'⟩
      · obtain ⟨hPau, chBits, hp1, _, _, hDec, hIP⟩ := h; exact ⟨hPau, chBits, hp1, hDec, hIP⟩)
      (hPreOK_str m t snap s ht hm hI hR)
  have hCDOK := fun m snap s bOut hm hI hR =>
    phaseOKG_mono_rel (fun _ _ h => h.2)
      (phaseOKG_of_genOKC (hGen.chDone hXC) c.rc.cd hRmC _ _ _ (hRcC.symm ▸ hPkg.initCdResX.2.1 s bOut) _ _
        (hSim.dsCD m snap s bOut hm hI hR) (hfC m s bOut hm hR))
  have hResOK_canon := fun snap pv s t y hPau ht hI hR =>
    phaseOKG_of_genOKC (hGen.resume hXR) c.rc.res hRmR _ _ _ (hRcR.symm ▸ hPkg.initCdResX.2.2 s pv y) _ _
      (hSim.dsRes snap pv s t y hPau ht hI hR) (hfR t pv s y hPau ht hR)
  have hPostOK_enc := fun m t snap s ht hm hI hR =>
    let ⟨hfle, hds⟩ := hSim.dsPost m t snap s ht hm hI hR
    pMono _ hfle _ (phaseOKG_of_genOKCF genPostL c.rc.post hRmO snap (c.eQ t) _ _ le_rfl _ _ hds (hfO m t s ht hm hR))
  have hPostLoopH : ∀ (fuel₂ : ℕ) (rem : Fin 2 → ℕ) (snap : Snap) (s : c.Rp.σ.denote),
      fuel₂ ≤ c.qTot → c.Inv2 fuel₂ snap s → c.Reach2 fuel₂ s →
      RAMStage2PostLoopHonestRespPred c.ws c.R c.w mN 2 c.nIO (BhAnsOK c.w c.S c.ℓ)
        (MPrimSessHonest c.ℓ) fuel₂ rem snap := by
    intro fuel₂; induction fuel₂ with
    | zero => intro _ _ _ _ _ _; trivial
    | succ m ih =>
      intro _ snap s hle hI hR t _ _ _ ht pair hpair
      obtain ⟨v, hv, hvH, hEnc, hDec, hI'⟩ := hSupp c.R.handlePostP c.Rp.handlePost
        (pMono c.R.handlePostP (hSim.hfO t ht) _ (hPostOK_enc m t snap s ht (by omega) hI hR)) pair hpair
      exact ⟨hEnc, hDec.symm ▸ hPkg.postResp m t s ht (by omega) hR v hvH, ih _ pair.2 v.2 (by omega) hI' (hRpost m s (by omega) hR t ht v hv)⟩
  have hPreLoopBoth : ∀ (fuel₁ : ℕ) (rem : Fin 2 → ℕ) (snap : Snap) (s : c.Rp.σ.denote),
      fuel₁ ≤ c.qTot → c.Inv1 fuel₁ snap s → c.Reach1 fuel₁ s →
      RAMStage1LoopHonestRespPred c.ws c.R c.w mN 2 c.qTot c.nIO (BhAnsOK c.w c.S c.ℓ) (fun _ _ => True)
        (MPrimSessHonest c.ℓ) (MPrimSessHonest c.ℓ) (fun _ => True) fuel₁ rem snap ∧
      PrefixStage1LoopHonestPauseOK (Pt := Pt) c.S c.ℓ c.w c.nIO c.R fuel₁ snap := by
    intro fuel₁; induction fuel₁ with
    | zero => intro _ _ _ _ _ _; exact ⟨fun _ _ _ _ => trivial, trivial⟩
    | succ m ih =>
      intro _ snap s hle hI hR
      have hStep := fun t (ht : (bEnc t).length ≤ c.nIO) pair
          (hpair : pair ∈ support (simulateQ (restrictHonest (MPrimSessHonest c.ℓ))
            (evalRAMPhase (spec := WChal c.ℓ Pt) c.w mN c.R.handlePreP (c.tPreF t) snap (c.eQ t)))) =>
        hSupp c.R.handlePreP c.Rp.handlePre
          (pMono c.R.handlePreP (hSim.hfP t ht) _ (hPreOK_str m t snap s ht (by omega) hI hR)) pair hpair
      refine ⟨⟨fun _ _ _ _ => trivial, fun t _ _ _ ht pair hpair => ?_⟩, fun t ht pair hpair => ?_⟩
      · obtain ⟨v, hv, -, hRel⟩ := hStep t ht pair hpair
        have hRv := hRpre m s (by omega) hR t ht v hv
        rcases v with ⟨_, s'⟩ | ⟨_, pv, s'⟩
        · obtain ⟨resp, hp1, hEnc, hDec, hResp, hI'⟩ := hRel
          rw [hp1]; exact ⟨hEnc, hDec.symm ▸ hResp, (ih _ pair.2 s' (by omega) hI' hRv).1⟩
        · obtain ⟨hPau, chBits, hp1, _, _, _, hIP⟩ := hRel; rw [hp1]; refine ⟨trivial, fun x₂ _ p₁ hp₁ => ?_⟩
          obtain ⟨vr2, hv2, -, hEnc2, hDec2, hResp2, hI2⟩ := hSupp c.R.resumeP c.Rp.resume
            (hResOK_canon pair.2 pv s' t x₂ hPau ht hIP hRv) p₁ hp₁
          exact ⟨hEnc2, hDec2.symm ▸ hResp2, hPostLoopH c.qTot _ p₁.2 vr2.2 le_rfl hI2 (hRres t pv s' hPau ht hRv x₂ vr2 hv2)⟩
      · obtain ⟨v, hv, -, hRel⟩ := hStep t ht pair hpair
        rcases v with ⟨_, s'⟩ | ⟨_, _, _⟩
        · obtain ⟨_, hp1, _, _, _, hI'⟩ := hRel
          rw [hp1]; exact (ih counts pair.2 s' (by omega) hI' (hRpre m s (by omega) hR t ht (.inl (_, s')) hv)).2
        · obtain ⟨⟨_, hEq⟩, _, hp1, h768, _, _, _⟩ := hRel; rw [hp1]; exact ⟨hEq ▸ rfl, h768⟩
  have hInitStep : ∀ p₀ ∈ support (simulateQ (restrictHonest (MPrimSessHonest c.ℓ))
      (evalRAMPhase (spec := WChal c.ℓ Pt) c.w mN c.R.initP c.R.tInit eSnap (c.ws.cIn₁.encode ()))),
      ∃ s₀, c.Inv1 c.qTot p₀.2 s₀ ∧ c.Reach1 c.qTot s₀ := fun p₀ hp₀ => by
    obtain ⟨v₀, hv₀, -, _, hI₀⟩ := phaseOK_support_of_answersIn eW c.w mN (sE(c.ℓ, Pt)) c.A c.R.initP c.R.tInit
      eSnap (c.ws.cIn₁.encode ()) c.Rp.init (.cons () .nil) id _ hInitOK
        (restrictHonest (MPrimSessHonest c.ℓ)) hAnsH p₀ hp₀
    exact ⟨v₀.2, hI₀, hRinit v₀ hv₀⟩
  refine ⟨fun x₁ _ p₀ hp₀ => by cases x₁; obtain ⟨s₀, hI₀, hR₀⟩ := hInitStep p₀ hp₀; exact (hPreLoopBoth c.qTot counts p₀.2 s₀ le_rfl hI₀ hR₀).1,
    fun p₀ hp₀ => by obtain ⟨s₀, hI₀, hR₀⟩ := hInitStep p₀ hp₀; exact
      (hPreLoopBoth c.qTot counts p₀.2 s₀ le_rfl hI₀ hR₀).2,
    fun Adv hAdv => eval1Kernel_coup_phases_kind_pausedT c.Rp _ _ _ _ _ _ _ _ _ _ _ _ [c.a₁, c.b₁] [c.a₂, c.b₂]
      c.WSB c.Inv1 c.Inv2 c.InvP c.Reach1 c.Reach2 c.ReachP c.qTot c.qTot ()
      c.fP hSim.hfP hRinit hRpre hRcd hInitOK hPreOK hCDOK (liftImpl (implA c.J c.A))
        (answersInOpt_liftImpl _ c.A (answersIn_implA c.A)) Adv hAdv,
    fun mid m hm y => eval2Kernel_eq_phases_kind_pausedT
      (YOK := fun _ => True) c.Rp _ _ _ _ _ _ _ _ _ _ _ _ [c.a₁, c.b₁] [c.a₂, c.b₂]
      c.WSB c.Inv2 c.InvP c.Reach2 c.ReachP c.qTot c.fO hSim.hfO
      (fun t pv s hpau ht hr y' _ => hRres t pv s hpau ht hr y') hRpost
      (fun snap pv s t y hPau ht _ hI hR => phaseOKG_mono_rel (Rel₂ := fun p q => c.ws.game.decR t p.1 = q.1 ∧ c.Inv2 c.qTot p.2 q.2)
        (fun _ _ h => ⟨h.2.1, h.2.2.2⟩) (hResOK_canon snap pv s t y hPau ht hI hR))
      (fun m t snap s ht hm hI hR => phaseOKG_mono_rel (Rel₂ := fun p q => c.ws.game.decR t p.1 = q.1 ∧ c.Inv2 m p.2 q.2)
        (fun _ _ h => ⟨h.2.1, h.2.2⟩) (hPostOK_enc m t snap s ht hm hI hR))
      (fun m snap s bOut y _ hm hI hR => phaseOKG_mono_rel (fun _ _ h => h.2)
        (phaseOKG_of_genOKC (hGen.finish hXF0) c.rc.fin hRmF _ _ _ (hRcF.symm ▸ hPkg.finX m s bOut y hm hR) _ _
          (hSim.dsFin m snap s bOut y hm hI hR) (hfF m s bOut y hm hR))) mid m hm y trivial⟩

/-- Unified 1-shot per-phase words + count + canonical query-buffer bound over `PrefixDriverCtx`. -/
private theorem PrefixDriverCtx.phase_wqc_at (c : PrefixDriverCtx Pt)
    (hw64 : 64 ≤ c.w) (hw192 : c.w ≤ 192) (hnAns : c.nAns ≤ c.nIO) (hLaw : LawfulBitCodec Pt)
    (hE_ok : ExtOKOn (OpCap c.ℓ Pt) c.w mN (aEnc c.ℓ Pt) 35 c.E)
    (hsc_ok : SampCodeOK (O := aPO(c.ℓ, Pt)) c.w mN (aEnc c.ℓ Pt) c.A 35 (prefixSampCode c.ℓ Pt c.MP c.w c.hw0))
    (hqc_eq : c.qc = PQC c.ℓ Pt c.MP c.w c.nIO c.hw0 c.hw4)
    (hqc_clean : QueryCodeCleanOn (O := aPO(c.ℓ, Pt)) c.P_wire c.w mN (aEnc c.ℓ Pt) c.A 35 e2eActiveTag c.qc)
    (hqc_canon_true : QueryCodeCanonOn (O := aPO(c.ℓ, Pt)) c.P_wire (fun _ _ => True)
      (prefixLiftExactBuf c.MP c.hw0 (fun _ _ => True)) c.w (aEnc c.ℓ Pt) c.A 35 e2eActiveTag c.qc)
    {Q : ∀ g : c.J.Tag, (c.J.dom g).denote → Prop} {qBufOK : ℕ → List Bool → Prop}
    (hqc_canon : QueryCodeCanonOn (O := aPO(c.ℓ, Pt)) c.P_wire Q
      (prefixLiftExactBuf c.MP c.hw0 Q) c.w (aEnc c.ℓ Pt) c.A 35 e2eActiveTag c.qc)
    (hImp : ∀ rawLen bs, prefixLiftExactBuf c.MP c.hw0 Q rawLen bs → qBufOK rawLen bs)
    {Γ u} (pc : PhaseCode) (cm : Comp (aPO(c.ℓ, Pt)) c.J Γ u) (ρ : Env Γ) {X : Env Γ → ℕ} {tB fuel xCap qCap : ℕ}
    (hX : CompXB c.A c.E c.EC cm X) (hxCap : X ρ ≤ xCap)
    (hQB : IsQueryBoundP (cm.eval ρ) (fun i => modelCls c.ℓ Pt (SessG c.ℓ).Domain 1 i = true) qCap)
    (hOps : CompOps (OpCap c.ℓ Pt) cm) (hAct : QueriesIn e2eActiveTag cm) (hreq : compReq c.E c.EC cm ≤ pc.room)
    (htB : 35 * compCostAtL cm ρ + X ρ ≤ tB) (hfuel : pc.tPre + tB + pc.tSuf + 1 ≤ fuel)
    (snap : Snap) (bs : List Bool) {β : Type} {m : u.denote → β} {Rel : List Bool × Snap → β → Prop}
    (hds : c.DesSer pc cm tB snap bs ρ m Rel) (hfits : compFitsW c.w (sE(c.ℓ, Pt)) c.A cm ρ)
    (hQDom : WireQDom c.J c.A Q (wireEval cm ρ)) :
    let p := compilePhase c.w c.E c.EC pc cm
    RAMPhaseMPrimWordsAt (WChal c.ℓ Pt) c.w p fuel (xCap / 64) c.ansChal snap bs ∧
    RAMPhaseMPrimCountAt (WChal c.ℓ Pt) c.w p fuel qCap c.ansChal snap bs ∧
    c.CanonQ qBufOK p fuel snap bs := by
  dsimp only [PrefixDriverCtx.DesSer] at hds; rw [sEnc_eq_aEnc c.ℓ Pt] at hds hfits
  let e_iso := WireIso.ofBij (prefixWireBij c.ℓ Pt c.MP c.w c.hw0)
  have hGenCl := concreteCompileComp_cleanAtL_on c.P_wire c.E
    (prefixSampCode c.ℓ Pt c.MP c.w c.hw0) c.qc hE_ok hsc_ok hqc_clean (by decide) (by omega) hX hOps hAct
  have trW : ∀ {B_cap : ℕ} {wt : (wireSpec c.J).Domain → ℕ} {wt' : (WChal c.ℓ Pt).Domain → ℕ},
      (∀ q, wt' (e_iso.toQ q) ≤ wt q) → WCost (wireAnsOk c.A) wt (wireEval cm ρ) B_cap →
      ∀ c₀, ramLoad (r := numRegs) c.w snap bs = some c₀ →
        WCost (ShortAnsAt (WChal c.ℓ Pt) c.ansChal) wt'
          (ramRunWithin (spec := WChal c.ℓ Pt) c.w mN (compilePhase c.w c.E c.EC pc cm) fuel fuel c₀) B_cap := fun {B_cap wt wt'} hwt hWE c₀ hload => by
    have hWp := phase_clean_wCost_dom (I := c.J) _ hGenCl pc hreq fuel snap bs ρ htB hfuel hds hfits hWE
    have hWr : WCost (ShortAnsAt (wireSpec c.J) (c.ansChal ∘ e_iso.toQ)) wt
        (ramRunWithin (spec := wireSpec c.J) c.w mN (compilePhase c.w c.E c.EC pc cm) fuel fuel c₀) B_cap := by
      dsimp only [prefixLiftWireShortAns, PrefixDriverCtx.ansChal, AnsChal, e_iso, ramRunPhase] at hWp
      rwa [hload] at hWp
    have hWt := wCost_simulateQ_wireIso e_iso (fun q a ha => (shortAnsAt_wireIso_iff e_iso c.ansChal q a).1 ha) hwt _ _ hWr
    rwa [← ramRunWithin_transport e_iso] at hWt
  have mkCan : ∀ {Q' qBuf'},
      QueryCodeCanonOn (O := aPO(c.ℓ, Pt)) c.P_wire Q'
        (prefixLiftExactBuf c.MP c.hw0 Q') c.w (aEnc c.ℓ Pt) c.A 35 e2eActiveTag c.qc →
      (∀ rawLen bs', prefixLiftExactBuf c.MP c.hw0 Q' rawLen bs' → qBuf' rawLen bs') →
      WireQDom c.J c.A Q' (wireEval cm ρ) →
        c.CanonQ qBuf' (compilePhase c.w c.E c.EC pc cm) fuel snap bs := fun hqcC hI hQD =>
    ramPhaseCanonQueriesWhere_mono (WChal c.ℓ Pt) hI
      (ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e_iso c.ansChal c.w (aEnc c.ℓ Pt) _ _
        (prefixLiftExactBuf c.MP c.hw0 _) pc cm
        (concreteCompileComp_canonAtL_on c.E _ _ hE_ok hsc_ok hqcC (by decide) (by omega) hX hOps hAct)
        hreq tB fuel snap bs ρ htB m Rel hfits hQD hds)
  have hCanBuf := mkCan hqc_canon_true (prefixLiftExactBuf_true_imp_qBufWD hLaw c.MP c.hw0 c.hw4 hw64 hnAns) (wireQDom_true c.J _)
  refine ⟨fun c₀ hload => ramMPrimWordsAt_of_wCost_canonD c.ansChal (prefixXQWt c.ℓ Pt c.MP c.w c.hw0 c.hw4 (9 * c.ℓ + 2 ^ 23) c.nIO)
      c.w _ fuel fuel (xCap / 64) c₀ (hCanBuf c₀ hload)
      (trW (fun ⟨g, x⟩ => by dsimp only [e_iso, WireIso.ofBij]; rw [prefixXQWt_toQ, hqc_eq])
        (wCost_mono (wCost_of_compXB_div (D := 64) (wt := fun q => c.qc.XQ q.1 q.2 / 64) (by decide)
          (fun g _ x => by dsimp only [PrefixDriverCtx.EC, concreteExtCodeC, asmExtCodeC, mkExtCodeC]
                           exact (Nat.mul_div_le (c.qc.XQ g x) 64).trans (Nat.le_add_right _ 6)) hX hAct ρ)
          (Nat.div_le_div_right hxCap)) c₀ hload),
    fun c₀ hload => ramMPrimCountAt_of_wCost c.ansChal (fun q => if q.isLeft then 1 else 0)
      (fun bs' q rest hd hh => by simp [decode_sum_head_false_isLeft bs' q rest hd hh]) c.w _ fuel fuel qCap c₀
      (trW (fun _ => le_rfl) (wCost_of_isQueryBoundP_wireBridge _ (wireEval cm ρ) qCap (by rwa [wireBridge_sound cm ρ])) c₀ hload),
    mkCan hqc_canon hImp hQDom⟩

/-- Unified `PrefixChainWithin` + `PrefixCountChainWithin` + `RAMStage1ChainHaltsOrAbortByKind` +
`PrefixFlatPhasePack` closer from `PrefixRed2SimHyp` + `PrefixRed2HaltHyp`. -/
private theorem prefixWords_hQSum_aux {ci cpre cpost ccd cres cfin tc qTot cnt0 cnt1 c_u c_k : ℕ}
    (hTotB : ci + ccd + cres + cfin + 2 * (qTot * max cpre cpost) ≤ 2 * tc)
    (hCostU : tc ≤ c_u)
    (hCostK : (ci + ccd + cres + cfin) + cnt0 * max cpre cpost + cnt1 * 1689 ≤ 2 * c_k) :
    let qPreM : Fin 2 → ℕ := fun ki => if ki.val = 0 then cpre else min cpre 1689
    let qPostM : Fin 2 → ℕ := fun ki => if ki.val = 0 then cpost else min cpost 1689
    let c_min := min c_u c_k
    (ci + qTot * max (qPreM 0) (qPreM 1) +
      max ccd (cres + qTot * max (qPostM 0) (qPostM 1)) + cfin ≤ 2 * c_min) ∨
    (ci + cnt0 * max (qPreM 0) (qPostM 0) + cnt1 * max (qPreM 1) (qPostM 1) +
      max ccd cres + cfin ≤ 2 * c_min) := by
  intro qPreM qPostM c_min
  by_cases hck : c_u ≤ c_k
  · left; rw [show c_min = c_u from min_eq_left hck]
    have h1 : max (qPreM 0) (qPreM 1) = cpre := max_eq_left (Nat.min_le_left _ _)
    have h2 : max (qPostM 0) (qPostM 1) = cpost := max_eq_left (Nat.min_le_left _ _)
    rw [h1, h2]
    have hM1 := Nat.mul_le_mul_left qTot (le_max_left cpre cpost)
    have hM2 := Nat.mul_le_mul_left qTot (le_max_right cpre cpost)
    clear * - hTotB hCostU hM1 hM2; omega
  · right; rw [show c_min = c_k from min_eq_right (Nat.le_of_not_ge hck)]
    have h0 : max (qPreM 0) (qPostM 0) = max cpre cpost := rfl
    have h1 : max (qPreM 1) (qPostM 1) = max (min cpre 1689) (min cpost 1689) := rfl
    rw [h0, h1]
    have hM1 := Nat.mul_le_mul_left cnt1
      (max_le (Nat.min_le_right cpre 1689) (Nat.min_le_right cpost 1689))
    clear * - hCostK hM1; omega

private theorem prefixWords_counts_flatPack_of_simHalt (c : PrefixDriverCtx Pt)
    (qep : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart)
    (hqTot : c.qTot = b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
    (hw64 : 64 ≤ c.w) (hw192 : c.w ≤ 192) (hnAns_le : c.nAns ≤ c.nIO)
    (hLaw : LawfulBitCodec Pt) (hPtEq : ∀ p : Pt, (bEnc p).length = ptWidth Pt)
    (hA_eq : c.A = PA c.ℓ Pt c.MP c.w c.nIO c.hw0) (hqc_eq : c.qc = PQC c.ℓ Pt c.MP c.w c.nIO c.hw0 c.hw4)
    (hRpEq : c.Rp = haltedPurePrefixRed2Guarded c.S c.ℓ c.MP qep c.w c.hw0 b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k)
    (hOps : Red2Ops (OpCap c.ℓ Pt) c.Rp) (hU : RedQueriesIn2 e2eActiveTag c.Rp)
    (extraTbl_ok : ExtraPureMFTblOK c.ℓ c.w c.extraTbl) (xPO xF : ℕ)
    (hrc_x : c.rc.init.xMax = 0 ∧ c.rc.cd.xMax = 250000 ∧ c.rc.res.xMax = 0 ∧ c.rc.fin.xMax = xF)
    (hXS1_le : ∀ m t s, (bEnc t).length ≤ c.nIO → m < c.qTot → c.Reach1 (m + 1) s → c.XS₁ (QEnv s t) ≤ xPO)
    (hXS2_le : ∀ m t s, (bEnc t).length ≤ c.nIO → m < c.qTot → c.Reach2 (m + 1) s → c.XS₂ (QEnv s t) ≤ xPO)
    (hb_len_fn : ∀ bOut : Bool, (c.eAO bOut).length ≤ c.nIO)
    (hy_len_fn : ∀ y : Bool, (c.eI2 y).length ≤ c.nIO)
    (hPkg : GuardedRpPkg c.S c.ℓ c.MP c.w c.qTot c.nIO c.hw0 c.A c.E c.EC xPO xF c.Rp c.Reach1 c.ReachP c.Reach2)
    (hSim : PrefixRed2SimHyp c) (hHalt : PrefixRed2HaltHyp c)
    (hQLe6 : c.Rp.init.cost ≤ c.R.tInit ∧
      (∀ gq : c.BhD, c.qPreK (bhQueryKind gq) ≤ c.tPreF gq) ∧
      c.Rp.chDone.cost ≤ c.R.tCD ∧ c.Rp.resume.cost ≤ c.R.tRes ∧
      (∀ gq : c.BhD, c.qPostK (bhQueryKind gq) ≤ c.tPostF gq) ∧
      c.Rp.finish.cost ≤ c.R.tFin) :
    let counts := bhKindCounts b qStart (∑ i ∈ Finset.range qStart, qs i)
    let c_min := modelStepCostMin c.S c.ℓ qep b qStart qs
    let W_R_exec := counts 0 * (xPO / 64) + counts 1 * ((98 * c.nIO + 10 * c.w + 1600000) / 64) + 3906 + xF / 64
    PrefixChainWithin (Pt := Pt) c.S c.ℓ c.w c.nIO c.nAns c.qTot c.qTot (counts 0) (counts 1) W_R_exec c.R ∧
    PrefixCountChainWithin (Pt := Pt) c.S c.ℓ c.w c.nIO c.nAns c.qTot c.qTot (counts 0) (counts 1) (2 * c_min) c.R ∧
    RAMStage1ChainHaltsOrAbortByKind c.ws c.R c.w mN 2 c.qTot c.qTot counts
      c.Rp.init.cost c.Rp.chDone.cost c.Rp.resume.cost c.Rp.finish.cost c.qPreK c.qPostK c.nIO c.nIO
      c.S_R c.ansChal c.ansChal (fun _ => True) (flatPrefixQBufOK1 Pt c.ℓ) (flatPrefixQBufOK2 Pt c.ℓ c.nIO) ∧
    Nonempty (PrefixFlatPhasePack (Pt := Pt) c.S c.ℓ c.w c.nIO c.nAns c.qTot c.S_R (2 * c_min) W_R_exec counts c.R) := by
  intro counts c_min W_R_exec
  let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
  let roX := 98 * c.nIO + 10 * c.w + 1600000
  let wPreK : Fin 2 → ℕ := fun ki => if ki.val = 0 then xPO / 64 else roX / 64
  obtain ⟨R0, hR0⟩ : ∃ R0, R0 = (redsHalted (Pt := Pt) c.S c.ℓ c.MP.P c.MP.sp.C c.MP.sp.K qep c.MP.sp.decT c.MP.sp.encT b qStart qDR qInst).prefixRed k := ⟨_, rfl⟩
  obtain ⟨hXBI, hXBP, hXBC, hXBR, hXBO, hXBF⟩ := hSim.xb6; obtain ⟨hfI, hfP, hfC, hfR, hfO, hfF⟩ := hPkg.fits
  obtain ⟨hRmI, hRmP, hRmC, hRmR, hRmO, hRmF⟩ := hSim.room; obtain ⟨hOpI, hOpP, hOpC, hOpR, hOpO, hOpF⟩ := hOps
  obtain ⟨hRcI, hRcC, hRcR, hRcF⟩ := hrc_x; obtain ⟨hPwI, hPwC, hPwR, hPwF⟩ := hPkg.pow8
  have ⟨hHInit, hHPre, hHCD, hHRes, hHPost, hHFin⟩ := hHalt
  obtain ⟨_, hQB_I, hQB_C, hQB_R, hQB_F, hQB_P, hQB_O⟩ :=
    haltedPurePrefixRed2Guarded_phase_mprimQB_w c.S c.ℓ c.MP qep c.w c.hw0 b qStart qs R0 hR0 c.Rp
      (by rw [hRpEq]; unfold haltedPurePrefixRed2Guarded haltedPurePrefixRed2Sat; rw [← hR0]; rfl)
  have hE_ok := compFullEMF_extOKOn_cap c.ℓ Pt c.w 35 hw64 (by decide) mN c.extraTbl extraTbl_ok.1 extraTbl_ok.2
  have hsc_ok := atomicSampCodeR_ok35' (O := aPO(c.ℓ, Pt)) (I := c.J) (qc := inferInstance)
    (ac := inferInstance) (M := mN) c.A hw64 rfl
  have hqc_cl : QueryCodeCleanOn (O := aPO(c.ℓ, Pt)) c.P_wire c.w mN (aEnc c.ℓ Pt) c.A 35 e2eActiveTag c.qc := by
    rw [hA_eq, hqc_eq]; exact prefixLiftQC_cleanOn c.hw4 hnAns_le hLaw hPtEq
  have hqc_can : ∀ Q, QueryCodeCanonOn (O := aPO(c.ℓ, Pt)) c.P_wire
      Q (prefixLiftExactBuf c.MP c.hw0 Q) c.w (aEnc c.ℓ Pt) c.A 35 e2eActiveTag c.qc := fun Q => by
    rw [hA_eq, hqc_eq]; exact prefixLiftQC_canonOn c.hw4 hLaw hPtEq Q
  let qPreM : Fin 2 → ℕ := fun ki => if ki.val = 0 then R0.handlePre.cost else min R0.handlePre.cost 1689
  let qPostM : Fin 2 → ℕ := fun ki => if ki.val = 0 then R0.handlePost.cost else min R0.handlePost.cost 1689
  let mkP := fun {Q_dom qBufOK} hImp {Γ u} (pc : PhaseCode) (cm : Comp (aPO(c.ℓ, Pt)) c.J Γ u)
      (ρ : Env Γ) {X : Env Γ → ℕ} {tB fuel xCap qCap : ℕ} =>
    c.phase_wqc_at hw64 hw192 hnAns_le hLaw hE_ok hsc_ok hqc_eq hqc_cl (hqc_can (fun _ _ => True))
      (Q := Q_dom) (qBufOK := qBufOK) (hqc_can Q_dom) hImp pc cm ρ (X := X) (tB := tB) (fuel := fuel)
        (xCap := xCap) (qCap := qCap)
  have mkPH : ∀ {Q_dom qBufOK} (hImp : ∀ rawLen bs, prefixLiftExactBuf c.MP c.hw0 Q_dom rawLen bs → qBufOK rawLen bs)
      {u β} (pc : PhaseCode) (cm : Comp (aPO(c.ℓ, Pt)) c.J [c.Rp.σ, c.Cd.Q] u) {X : Env [c.Rp.σ, c.Cd.Q] → ℕ} {qM : Fin 2 → ℕ},
      CompXB c.A c.E c.EC cm X → CompOps (OpCap c.ℓ Pt) cm →
        QueriesIn e2eActiveTag cm → compReq c.E c.EC cm ≤ pc.room →
      ∀ (gq : c.BhD) (s : c.Rp.σ.denote) (snap : Snap) (tRun : ℕ),
      (bhQueryKind gq = 0 → X (QEnv s gq) ≤ xPO) → (∀ sec, gq = RoQ sec → X (QEnv s (RoQ sec)) ≤ roX) →
      IsQueryBoundP (cm.eval (QEnv s gq)) (fun i => modelCls c.ℓ Pt (SessG c.ℓ).Domain 1 i = true)
        (qM (bhQueryKind gq)) →
      pc.tPre + (35 * compCostAtL cm (QEnv s gq) + X (QEnv s gq)) + pc.tSuf + 1 ≤ tRun →
      ∀ {f : u.denote → β} {Post}, c.DesSer pc cm (35 * compCostAtL cm (QEnv s gq) + X (QEnv s gq)) snap
        (c.eQ gq) (QEnv s gq) f Post →
      compFitsW c.w (sE(c.ℓ, Pt)) c.A cm (QEnv s gq) → WireQDom c.J c.A Q_dom (wireEval cm (QEnv s gq)) →
      let p := compilePhase c.w c.E c.EC pc cm
      RAMPhaseMPrimWordsAt (WChal c.ℓ Pt) c.w p tRun (wPreK (bhQueryKind gq)) c.ansChal snap (c.eQ gq) ∧
      RAMPhaseMPrimCountAt (WChal c.ℓ Pt) c.w p tRun (qM (bhQueryKind gq)) c.ansChal snap (c.eQ gq) ∧
      c.CanonQ qBufOK p tRun snap (c.eQ gq) := by
    intro _ _ hImp _ _ pc cm _ _ hXB hOp hAct hRm gq s snap tRun hX0 hXRo hQB hfl _ _ hDS hFit hQD
    rcases bhQueryKind_eq_zero_or_roQuery gq with hk0 | ⟨sec, rfl⟩
    · rw [show wPreK (bhQueryKind gq) = xPO / 64 by dsimp only [wPreK]; rw [hk0]; rfl]
      exact mkP hImp pc cm _ (xCap := xPO) hXB (hX0 hk0) hQB hOp hAct hRm le_rfl hfl snap _ hDS hFit hQD
    · have hw1 : ∀ a b : ℕ, (if (bhQueryKind (RoQ (S := c.S) (ℓ := c.ℓ) sec)).val = 0 then a else b) = b :=
        fun _ _ => rfl
      rw [show wPreK (bhQueryKind (RoQ sec)) = roX / 64 from hw1 (xPO / 64) (roX / 64)]
      exact mkP hImp pc cm _ (xCap := roX) hXB (hXRo sec rfl) hQB hOp hAct hRm le_rfl hfl snap _ hDS hFit hQD
  have p8 : ∀ {Γ u} {cm : Comp (aPO(c.ℓ, Pt)) c.J Γ u}, QueriesIn
    (@isPow8Tag c.ℓ Pt _ c.MP c.w c.hw0) cm → ∀ (ρ : Env Γ) {Q₂},
      (∀ g x, isPow8Tag g → Q₂ g x) → WireQDom c.J c.A Q₂ (wireEval cm ρ) := fun {_ _ _} hP ρ {_} hImp =>
    wireQDom_mono (A := c.A) _ hImp (wireQDom_of_compQFit (A := c.A) _ _ ρ (compQFit_of_queriesIn (A := c.A) _ _ ρ hP))
  have hP8_2 : ∀ g x, isPow8Tag g → prefixStage2QDom c.ℓ Pt c.MP c.w c.nIO c.hw0 g x :=
    fun g x hg sq hq => (isPow8Tag_imp_noSess g x hg sq hq).elim
  have hQKind : ∀ (M : ℕ) (gq : c.BhD), (if (bhQueryKind gq).val = 0 then M else min M 1689) =
    (if bhQueryKind gq = 1 then min M 1689 else M) :=
    fun _ gq => by rcases bhQueryKind_eq_zero_or_roQuery gq with hk0 | ⟨_, rfl⟩; simp [hk0]; rfl
  have mkT : ∀ {Γ u} (cm : Comp (aPO(c.ℓ, Pt)) c.J Γ u)
    (ρ : Env Γ) {xCap : ℕ} {X : Env Γ → ℕ}, X ρ ≤ xCap → 35 * compCostAtL cm ρ + X ρ ≤ 35 * cm.cost + xCap :=
    fun {_ _} cm ρ {_ _} hX => Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost cm ρ)) hX
  have hImp1 : ∀ rawLen bs, prefixLiftExactBuf c.MP c.hw0 _ rawLen bs → flatPrefixQBufOK1 Pt c.ℓ rawLen bs :=
    fun _ _ h => prefixLiftExactBuf_imp_flat1 h
  have hImp2 : ∀ rawLen bs, prefixLiftExactBuf c.MP c.hw0 _ rawLen bs → flatPrefixQBufOK2 Pt c.ℓ c.nIO rawLen bs :=
    fun _ _ h => prefixLiftExactBuf_imp_flat2 (nIO := c.nIO) h
  have hPInit := mkP hImp1 c.rc.init c.Rp.init (.cons () .nil) (xCap := 0) hXBI hPkg.initCdResX.1
    (hQB_I _) hOpI hU.init hRmI (mkT _ _ (hRcI.symm ▸ hPkg.initCdResX.1)) le_rfl eSnap
    (c.ws.cIn₁.encode ()) (desSerOKG_of_desSerOK hSim.dsInit) hfI (p8 hPwI _ isPow8Tag_imp_noSess)
  have hPPre := fun m snap s (gq : c.BhD) hm hI1 hR1 hLen =>
    let ⟨hfle, hdsP⟩ := hSim.dsPre m gq snap s hLen hm hI1 hR1
    mkPH hImp1 c.rc.pre c.Rp.handlePre (qM := qPreM) hXBP hOpP hU.handlePre hRmP gq s snap _
      (fun _ => hXS1_le m gq s hLen hm hR1)
      (fun sec hEq => (hPkg.roX s sec).1.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 98 (hEq ▸ hLen)) _) _))
      (by dsimp only [qPreM]; rw [hQKind]; exact hQB_P gq s) (hfle.trans (hSim.hfP gq hLen)) hdsP
        (hfP m gq s hLen hm hR1)
      (wireQDom_of_compQFit _ _ _ (hPkg.qfit12.1 gq s))
  have hPCD := fun m snap s (bOut : Bool) hm hI1 hR1 =>
    mkP hImp1 c.rc.cd c.Rp.chDone (.cons s (.cons bOut .nil)) (xCap := 250000) hXBC (hPkg.initCdResX.2.1 s bOut)
      (hQB_C _) hOpC hU.chDone hRmC (mkT _ _ (hRcC.symm ▸ hPkg.initCdResX.2.1 s bOut)) le_rfl snap
      (c.eAO bOut) (hSim.dsCD m snap s bOut hm hI1 hR1) (hfC m s bOut hm hR1) (p8 hPwC _ isPow8Tag_imp_noSess)
  have hPRes := fun snap pv s (t : c.BhD) (x₂ : Bool) hPau hLen hIP hRP =>
    mkP hImp2 c.rc.res c.Rp.resume (.cons s (.cons pv (.cons x₂ .nil))) (xCap := 0)
      hXBR (hPkg.initCdResX.2.2 s pv x₂) (hQB_R _) hOpR hU.resume hRmR
      (mkT _ _ (hRcR.symm ▸ hPkg.initCdResX.2.2 s pv x₂)) le_rfl snap (c.eI2 x₂)
      (hSim.dsRes snap pv s t x₂ hPau hLen hIP hRP) (hfR t pv s x₂ hPau hLen hRP) (p8 hPwR _ hP8_2)
  have hPPost := fun m snap s (gq : c.BhD) hm hI2 hR2 hLen =>
    let ⟨hfle, hdsO⟩ := hSim.dsPost m gq snap s hLen hm hI2 hR2
    mkPH hImp2 c.rc.post c.Rp.handlePost (qM := qPostM) hXBO hOpO hU.handlePost hRmO
      gq s snap _ (fun _ => hXS2_le m gq s hLen hm hR2)
      (fun sec hEq => (hPkg.roX s sec).2.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 98 (hEq ▸ hLen)) _) _))
      (by dsimp only [qPostM]; rw [hQKind]; exact hQB_O gq s) (hfle.trans (hSim.hfO gq hLen)) hdsO
        (hfO m gq s hLen hm hR2)
      (wireQDom_of_compQFit _ _ _ (hPkg.qfit12.2 gq s hLen))
  have hPFin := fun m snap s (bOut x₂ : Bool) hm hI2 hR2 =>
    mkP hImp2 c.rc.fin c.Rp.finish (.cons s (.cons bOut (.cons x₂ .nil))) (xCap := xF)
      hXBF (hPkg.finX m s bOut x₂ hm hR2) (hQB_F _) hOpF hU.finish hRmF
      (mkT _ _ (hRcF.symm ▸ hPkg.finX m s bOut x₂ hm hR2)) le_rfl snap (c.eAO bOut ++ c.eI2 x₂)
      (hSim.dsFin m snap s bOut x₂ hm hI2 hR2) (hfF m s bOut x₂ hm hR2) (p8 hPwF _ hP8_2)
  have hWSum : 0 + counts 0 * max (wPreK 0) (wPreK 0) + counts 1 * max (wPreK 1)
    (wPreK 1) + max 3906 0 + xF / 64 ≤ W_R_exec := by
    simp only [wPreK, Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero, max_self, Nat.zero_add]
    rw [show max 3906 0 = 3906 by decide]
  have hQSum :
      (R0.init.cost + c.qTot * max (qPreM 0) (qPreM 1) +
        max R0.chDone.cost (R0.resume.cost + c.qTot * max (qPostM 0) (qPostM 1)) +
        R0.finish.cost ≤ 2 * c_min) ∨
      (R0.init.cost + counts 0 * max (qPreM 0) (qPostM 0) +
        counts 1 * max (qPreM 1) (qPostM 1) +
        max R0.chDone.cost R0.resume.cost + R0.finish.cost ≤ 2 * c_min) :=
    prefixWords_hQSum_aux (red2_totalCost_bounds_w R0 c.qTot).2
      (by
        have h := redsHalted_prefixRed_totalCost_le_min
          (Pt := Pt) c.S c.ℓ c.MP.P c.MP.sp.C c.MP.sp.K qep c.MP.sp.decT c.MP.sp.encT b qStart qs k
        dsimp only at h; rw [← hR0, ← hqTot] at h; exact h)
      (by
        have h := redsHalted_prefixRed_unlifted_costs_le
          (Pt := Pt) c.S c.ℓ c.MP.P c.MP.sp.C c.MP.sp.K qep c.MP.sp.decT c.MP.sp.encT b qStart qs hk
        dsimp only at h; rw [← hR0] at h; exact h)
  obtain ⟨hQLeI, hQLeP, hQLeC, hQLeR, hQLeO, hQLeF⟩ := hQLe6
  let pack : PrefixFlatPhasePack (Pt := Pt) c.S c.ℓ c.w c.nIO c.nAns c.qTot c.S_R
    (2 * c_min) W_R_exec counts c.R :=
    { Inv1 := fun m snap => m ≤ c.qTot ∧ (∀ a ∈ snap.touched, a < c.S_R) ∧ ∃ s, c.Inv1 m snap s ∧ c.Reach1 m s
      InvPau := fun t snap => (∀ a ∈ snap.touched, a < c.S_R) ∧
      PausedT t ∧ (bEnc t).length ≤ c.nIO ∧ ∃ pv s, c.InvP t snap pv s ∧ c.ReachP t pv s
      Inv2 := fun m snap => m ≤ c.qTot ∧ (∀ a ∈ snap.touched, a < c.S_R) ∧ ∃ s, c.Inv2 m snap s ∧ c.Reach2 m s
      qI := R0.init.cost, qC := R0.chDone.cost, qR := R0.resume.cost, qF := R0.finish.cost, qPreM := qPreM, qPostM := qPostM
      wI := 0, wC := 3906, wR := 0, wF := xF / 64, wPreM := wPreK, wPostM := wPreK, hQSum := hQSum, hWSum := hWSum
      hInit := ⟨⟨c.Rp.init.cost, hQLeI, hStepM (fun _ _ hmem h => ⟨le_rfl, hmem, h.2⟩) (hHInit () (Nat.zero_le _)).1⟩, hPInit.2.1, hPInit.1, hPInit.2.2⟩
      hPre := fun m snap gq ⟨hm_le, hmem, s, hI1, hR1⟩ hLen =>
        let ⟨hW, hQ, hC⟩ := hPPre m snap s gq hm_le hI1 hR1 hLen
        ⟨⟨c.qPreK (bhQueryKind gq), hQLeP gq, hStepM (fun outBits _ hmem' hp => by
          rcases outBits with _ | ⟨_ | _, _⟩; trivial
          · exact ⟨hp.1, ⟨Nat.le_of_lt hm_le, hmem', hp.2.2⟩, hp.2.1⟩
          · exact ⟨hp.2.1, hmem', hp.1, hLen, hp.2.2⟩) (hHPre m snap s gq (bhQueryKind gq) hm_le hI1 hR1 rfl hLen hmem).1⟩, hQ, hW, hC⟩
      hCD := fun m snap bOut ⟨hm, hmem, s, hI1, hR1⟩ =>
        let ⟨hW, hQ, hC⟩ := hPCD m snap s bOut hm hI1 hR1
        ⟨⟨c.Rp.chDone.cost, hQLeC,
          hStepM (fun _ _ hmem' hp => ⟨hp.1, le_rfl, hmem', hp.2⟩)
            (hHCD m snap s bOut hm hI1 hR1 (hb_len_fn bOut) hmem).1⟩, hQ, hW, hC⟩
      hRes := fun gq snap x₂ ⟨hmem, hPau, hLen, pv, s, hIP, hRP⟩ =>
        let ⟨hW, hQ, hC⟩ := hPRes snap pv s gq x₂ hPau hLen hIP hRP
        ⟨⟨c.Rp.resume.cost, hQLeR,
          hStepM (fun _ _ hmem₁ hp => hp.imp_right fun ⟨hEnc, hLenB, hS1⟩ =>
            ⟨hEnc, ⟨le_rfl, hmem₁, hS1⟩, hLenB⟩)
            (hHRes snap pv s gq x₂ hPau hLen hIP hRP (hy_len_fn x₂) hmem).1⟩, hQ, hW, hC⟩
      hPost := fun m snap gq ⟨hm_le, hmem, s, hI2, hR2⟩ hLen =>
        let ⟨hW, hQ, hC⟩ := hPPost m snap s gq hm_le hI2 hR2 hLen
        ⟨⟨c.qPostK (bhQueryKind gq), hQLeO gq,
          hStepM (fun _ _ hmem' hp => hp.imp_right fun ⟨hEnc, hDl, hS'⟩ =>
            ⟨hEnc, ⟨Nat.le_of_lt hm_le, hmem', hS'⟩, hDl⟩)
            (hHPost m snap s gq (bhQueryKind gq) hm_le hI2 hR2 rfl hLen hmem).1⟩, hQ, hW, hC⟩
      hFin := fun m snap bOut x₂ ⟨hm, hmem, s, hI2, hR2⟩ =>
        let ⟨hW, hQ, hC⟩ := hPFin m snap s bOut x₂ hm hI2 hR2
        ⟨⟨c.Rp.finish.cost, hQLeF,
          hStepM (fun _ _ _ _ => trivial)
            (hHFin m snap s bOut x₂ hm hI2 hR2 (hb_len_fn bOut) (hy_len_fn x₂) hmem).1⟩, hQ, hW, hC⟩ }
  have ⟨hWChain, hQChain⟩ := pack.toWordsAndCountChains
  exact ⟨hWChain, hQChain, ramStage1ChainHalts_of_haltHyp_and_canon c (counts := counts) hHalt
    ⟨hPInit.2.2, fun m s st t hm hI1 hR1 ht => (hPPre m s st t hm hI1 hR1 ht).2.2,
     fun m s st b hm hI1 hR1 => (hPCD m s st b hm hI1 hR1).2.2,
     fun s pv st t x hp ht hIP hRP => (hPRes s pv st t x hp ht hIP hRP).2.2,
     fun m s st t hm hI2 hR2 ht => (hPPost m s st t hm hI2 hR2 ht).2.2,
     fun m s st b x hm hI2 hR2 => (hPFin m s st b x hm hI2 hR2).2.2⟩, ⟨pack⟩⟩

end PrefixDrivers

/-! ## §7. Master Build Helpers & Flat-Link Closer (`compiledHaltedPrefixFlatForNative_of_trackATight`) -/

section MasterBuild

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]

private noncomputable abbrev MasterBase.ctx (mb : MasterBase Pt)
    (B_orig MO : ℕ) (twoOps : mb.TwoTy)
    (qcs : mb.QcsTy)
    (Rp' : mb.RpTy) (rc : RedCode2) (a₁ b₁ a₂ b₂ : ℕ)
    (Reach1 : ℕ → Rp'.σ.denote → Prop)
    (ReachP : mb.BhD → Rp'.π.denote → Rp'.σ.denote → Prop)
    (Reach2 : ℕ → Rp'.σ.denote → Prop) : PrefixDriverCtx Pt :=
  { S := mb.S, ℓ := mb.ℓ, MP := mb.MP, w := mb.w, nAns := mb.nAns, nIO := mb.nIO, qTot := mb.qTot
    hw0 := mb.hw0, hw4 := mb.hw4, Rp := Rp', extraTbl := extraTblOfTwoOps twoOps,
    qc := qcs.qc, A := qcs.A, rc := rc, a₁ := a₁, b₁ := b₁, a₂ := a₂, b₂ := b₂, S_R := mb.S_R
    Inv1 := mb.Inv1 Rp' B_orig MO, Inv2 := mb.Inv2 Rp' B_orig MO, InvP := mb.InvP Rp' B_orig MO
    Reach1 := Reach1, Reach2 := Reach2, ReachP := ReachP }

private theorem guardedRp_sem_of_heq (mb : MasterBase Pt) (k : ℕ)
    {A A₀ : AnsPred mb.J} (hA : A = A₀) (huW : 2 * mb.qTot + 4 < 2 ^ (mb.w - 32))
    {Rp' : mb.RpTy} (hσ : Rp'.σ = mb.SigTy) (hπ : Rp'.π = .opt .nat)
    {R1 : ℕ → mb.SigTy.denote → Prop}
    {RP : mb.BhD → Option ℕ → mb.SigTy.denote → Prop}
    {R2 : ℕ → mb.SigTy.denote → Prop}
    (hR1_c : ∀ m s, R1 m s → mb.R1Inv k m s) (hRP_c : ∀ t pv s, RP t pv s → mb.RPInv t pv s)
    (hR2_c : ∀ m s, R2 m s → mb.R2Inv m s)
    {cI cP cC cR cO cF}
    (hI : HEq Rp'.init cI) (hP : HEq Rp'.handlePre cP) (hC : HEq Rp'.chDone cC)
    (hR : HEq Rp'.resume cR) (hO : HEq Rp'.handlePost cO) (hF : HEq Rp'.finish cF)
    (hReach : PrefixReachTightGenFor mb.S mb.ℓ mb.MP mb.w mb.nIO mb.hw0 A₀ mb.qTot R1 RP R2 cI cP cR cO)
    (hFits : PrefixFits6TightFor mb.S mb.ℓ mb.MP mb.w mb.nIO mb.hw0 A₀ mb.qTot R1 RP R2 cI cP cC cR cO cF)
    (hPreAns : GuardedPreAnsFor mb.S mb.ℓ mb.MP mb.w mb.nIO mb.hw0 A₀ mb.b mb.qStart mb.qTot
      mb.CanInv (mb.CanPreInv k) cP)
    (hResInv : PrefixResumeInvOKFor mb.S mb.ℓ mb.MP mb.w mb.nIO mb.hw0 mb.b mb.qStart mb.qTot
      mb.CanInv cR)
    (hPostSer : ∀ m t s, (bEnc t).length ≤ mb.nIO → m < mb.qTot → mb.R2Inv (m + 1) s →
      ∀ v ∈ gsupp mb.J A₀ (wireEval cO (QEnv s t)),
        2 + 3 + (5 + (bhRespPairSer mb.S mb.ℓ mb.w Pt []).time (mb.Cd.qenc t, v.1) + 5) ≤ guardedTSO mb.nIO)
    (hPostHon : ∀ m s t, m < mb.qTot → mb.R2Inv (m + 1) s → (bEnc t).length ≤ mb.nIO →
      ∀ v ∈ gsupp mb.J (prefixHonestAnsPred mb.ℓ Pt mb.MP mb.w mb.hw0) (wireEval cO (QEnv s t)),
        BhAnsOK mb.w mb.S mb.ℓ t (mb.Cd.rdec t v.1)) :
    GuardedRpSemPkg mb.S mb.ℓ mb.MP mb.w mb.qTot mb.nIO mb.hw0 A Rp'
      (fun m s => R1 m (cast (congrArg Ty.denote hσ) s))
      (fun t pv s => RP t (cast (congrArg Ty.denote hπ) pv) (cast (congrArg Ty.denote hσ) s))
      (fun m s => R2 m (cast (congrArg Ty.denote hσ) s)) := by
  cases Rp'; dsimp only at hσ hπ hI hP hC hR hO hF ⊢
  subst hσ hπ hA
  cases eq_of_heq hI; cases eq_of_heq hP; cases eq_of_heq hC
  cases eq_of_heq hR; cases eq_of_heq hO; cases eq_of_heq hF
  simp only [cast_eq]
  exact ⟨hReach, hFits,
    fun m t s ht hm hR1 ctx pv s' hInr =>
      ((prefixReachP_iff mb.S mb.ℓ mb.nIO mb.b mb.qStart mb.qTot t pv s').1
        (hRP_c t pv s' (hReach.2.1 m s hm hR1 t ht (.inr (ctx, pv, s')) hInr)).1).2.1,
    fun m t s ht hm hR1 r s' hr =>
      bhAns_of_prefixHandleAnsPost mb.S mb.ℓ mb.w _ mb.hWin (by omega) t r
        (hPreAns m s t hm (hR1_c (m + 1) s hR1) ht (.inl (r, s')) hr (r, s') rfl),
    fun t pv s y _ hRP v hv =>
      bhAns_of_prefixHandleAnsPost mb.S mb.ℓ mb.w _ mb.hWin (by omega) t v.1
        (hResInv A t pv s y (hRP_c t pv s hRP) v hv).2,
    fun m t s ht hm hR2 v hv => hPostSer m t s ht hm (hR2_c (m + 1) s hR2) v hv,
    fun m t s ht hm hR2 v hv =>
      hPostHon m s t hm (hR2_c (m + 1) s hR2) ht v
        (mem_gsupp_prefixHonestAnsPred_of_support_restrictHonest mb.ℓ Pt mb.MP mb.w mb.hw0 _ hv)⟩

private theorem guardedRp_trX_of_heq (mb : MasterBase Pt)
    {A A₀ : AnsPred mb.J} (hA : A = A₀)
    {E E₀ : ExtCode (aPO(mb.ℓ, Pt))} (hE : E = E₀)
    {EC EC₀ : ExtCodeC (aPO(mb.ℓ, Pt)) mb.J} (hEC : EC = EC₀)
    {xPO xPO₀ xF xF₀ : ℕ} (hxPO : xPO = xPO₀) (hxF : xF = xF₀)
    {Rp' : mb.RpTy} (hσ : Rp'.σ = mb.SigTy) (hπ : Rp'.π = .opt .nat)
    {R1 R2 : ℕ → mb.SigTy.denote → Prop}
    {cP : Comp (aPO(mb.ℓ, Pt)) mb.J [mb.SigTy, mb.Cd.Q]
      (.sum (.prod mb.Cd.R mb.SigTy) (.prod (prefixCtxT (ℓ := mb.ℓ) (Pt := Pt)) (.prod (.opt .nat) mb.SigTy)))}
    {cO : Comp (aPO(mb.ℓ, Pt)) mb.J [mb.SigTy, mb.Cd.Q] (.prod mb.Cd.R mb.SigTy)}
    {cF : Comp (aPO(mb.ℓ, Pt)) mb.J [mb.SigTy, .bool, .bool] .bool}
    (hP : HEq Rp'.handlePre cP) (hO : HEq Rp'.handlePost cO) (hF : HEq Rp'.finish cF)
    (hFinX : ∀ m s (bOut y : Bool), m ≤ mb.qTot → R2 m s →
      exactX A₀ E₀ EC₀ cF (.cons s (.cons bOut (.cons y .nil))) ≤ xF₀)
    (hPreX : ∀ m t s, (bEnc t).length ≤ mb.nIO → bhQueryKind t = 0 → m < mb.qTot →
      R1 (m + 1) s → exactX A₀ E₀ EC₀ cP (QEnv s t) ≤ xPO₀)
    (hPostX : ∀ m t s, (bEnc t).length ≤ mb.nIO → bhQueryKind t = 0 → m < mb.qTot →
      R2 (m + 1) s → exactX A₀ E₀ EC₀ cO (QEnv s t) ≤ xPO₀) :
    let R1' := fun m s => R1 m (cast (congrArg Ty.denote hσ) s)
    let R2' := fun m s => R2 m (cast (congrArg Ty.denote hσ) s)
    (∀ m s (bOut y : Bool), m ≤ mb.qTot → R2' m s →
      exactX A E EC Rp'.finish (.cons s (.cons bOut (.cons y .nil))) ≤ xF) ∧
    (∀ m t s, (bEnc t).length ≤ mb.nIO → bhQueryKind t = 0 → m < mb.qTot →
      R1' (m + 1) s → exactX A E EC Rp'.handlePre (QEnv s t) ≤ xPO) ∧
    (∀ m t s, (bEnc t).length ≤ mb.nIO → bhQueryKind t = 0 → m < mb.qTot →
      R2' (m + 1) s → exactX A E EC Rp'.handlePost (QEnv s t) ≤ xPO) := by
  cases Rp'; dsimp only at hσ hπ hP hO hF ⊢
  subst hσ hπ hA hE hEC hxPO hxF
  cases eq_of_heq hP; cases eq_of_heq hO; cases eq_of_heq hF
  simp only [cast_eq]; exact ⟨hFinX, hPreX, hPostX⟩

private theorem guardedRp_ro_of_heq (mb : MasterBase Pt)
    {A A₀ : AnsPred mb.J} (hA : A = A₀)
    {E E₀ : ExtCode (aPO(mb.ℓ, Pt))} (hE : E = E₀)
    {EC EC₀ : ExtCodeC (aPO(mb.ℓ, Pt)) mb.J} (hEC : EC = EC₀)
    {Rp' : mb.RpTy} (hσ : Rp'.σ = mb.SigTy) (hπ : Rp'.π = .opt .nat)
    {cP : Comp (aPO(mb.ℓ, Pt)) mb.J [mb.SigTy, mb.Cd.Q]
      (.sum (.prod mb.Cd.R mb.SigTy) (.prod (prefixCtxT (ℓ := mb.ℓ) (Pt := Pt)) (.prod (.opt .nat) mb.SigTy)))}
    {cO : Comp (aPO(mb.ℓ, Pt)) mb.J [mb.SigTy, mb.Cd.Q] (.prod mb.Cd.R mb.SigTy)}
    (hP : HEq Rp'.handlePre cP) (hO : HEq Rp'.handlePost cO)
    (hRoCost : ∀ (s : mb.SigTy.denote) (sec : _root_.SignalPqxdh.Bytes),
      compCostAtL cP (QEnv s (RoQ sec)) ≤ 122 * 1690 ∧ compCostAtL cO (QEnv s (RoQ sec)) ≤ 122 * 1690)
    (hRoX : ∀ (s : mb.SigTy.denote) (sec : _root_.SignalPqxdh.Bytes),
      exactX A₀ E₀ EC₀ cP (QEnv s (RoQ sec)) ≤
        98 * (bEnc (RoQ (S := mb.S) (ℓ := mb.ℓ) sec)).length + 10 * mb.w + 1600000 ∧
      exactX A₀ E₀ EC₀ cO (QEnv s (RoQ sec)) ≤
        98 * (bEnc (RoQ (S := mb.S) (ℓ := mb.ℓ) sec)).length + 10 * mb.w + 1600000) :
    (∀ (s : Rp'.σ.denote) (sec : _root_.SignalPqxdh.Bytes),
      compCostAtL Rp'.handlePre (QEnv s (RoQ sec)) ≤ 122 * 1690 ∧
      compCostAtL Rp'.handlePost (QEnv s (RoQ sec)) ≤ 122 * 1690) ∧
    (∀ (s : Rp'.σ.denote) (sec : _root_.SignalPqxdh.Bytes),
      exactX A E EC Rp'.handlePre (QEnv s (RoQ sec)) ≤
        98 * (bEnc (RoQ (S := mb.S) (ℓ := mb.ℓ) sec)).length + 10 * mb.w + 1600000 ∧
      exactX A E EC Rp'.handlePost (QEnv s (RoQ sec)) ≤
        98 * (bEnc (RoQ (S := mb.S) (ℓ := mb.ℓ) sec)).length + 10 * mb.w + 1600000) := by
  cases Rp'; dsimp only at hσ hπ hP hO ⊢
  subst hσ hπ hA hE hEC
  cases eq_of_heq hP; cases eq_of_heq hO
  exact ⟨hRoCost, hRoX⟩

private theorem guardedRp_static_of_eq (mb : MasterBase Pt) (k : ℕ)
    (qcs : mb.QcsTy) (hqcs : qcs = mb.qcs0)
    (E : ExtCode (aPO(mb.ℓ, Pt))) (hE : E = compFullEMFInst mb.ℓ Pt mb.w mb.hWin)
    (EC : ExtCodeC (aPO(mb.ℓ, Pt)) mb.J) (hEC : EC = mb.EC qcs)
    (Rp' : mb.RpTy) (hRpEq : Rp' = mb.RpG k) :
    (exactX qcs.A E EC Rp'.init (.cons () .nil) ≤ 0 ∧
      (∀ s bOut, exactX qcs.A E EC Rp'.chDone (.cons s (.cons bOut .nil)) ≤ 250000) ∧
      (∀ s pv y, exactX qcs.A E EC Rp'.resume (.cons s (.cons pv (.cons y .nil))) ≤ 0)) ∧
    (Rp'.init.cost ≤ 7500 ∧ Rp'.chDone.cost ≤ 20000 ∧ Rp'.resume.cost ≤ 13000) ∧
    ((∀ t s, compQFit qcs.A mb.qf1 Rp'.handlePre (QEnv s t)) ∧
      (∀ t s, (bEnc t).length ≤ mb.nIO → compQFit qcs.A mb.qf2 Rp'.handlePost (QEnv s t))) ∧
    (QueriesIn mb.p8 Rp'.init ∧ QueriesIn mb.p8 Rp'.chDone ∧
      QueriesIn mb.p8 Rp'.resume ∧ QueriesIn mb.p8 Rp'.finish) := by
  subst hqcs hE hEC
  let E0 := compFullEMFInst mb.ℓ Pt mb.w mb.hWin; let EC0 := mb.EC mb.qcs0
  have hSatProjs := guarded_eq_of_sat_proj (S := mb.S) (ℓ := mb.ℓ) (w := mb.w)
    (fun _ _ cI cC cR cF =>
      (exactX mb.qcs0.A E0 EC0 cI (.cons () .nil) ≤ 0 ∧
        (∀ s bOut, exactX mb.qcs0.A E0 EC0 cC (.cons s (.cons bOut .nil)) ≤ 250000) ∧
        (∀ s pv y, exactX mb.qcs0.A E0 EC0 cR (.cons s (.cons pv (.cons y .nil))) ≤ 0)) ∧
      (QueriesIn mb.p8 cI ∧ QueriesIn mb.p8 cC ∧ QueriesIn mb.p8 cR ∧ QueriesIn mb.p8 cF))
    (mb.RpSat k) Rp' hRpEq
    ⟨⟨(prefix_XI_eq_zero mb.S mb.ℓ mb.MP mb.qep mb.w mb.n mb.hWin mb.hLaw mb.hPtW mb.hP mb.hSpqr
        mb.b mb.qStart mb.qDR mb.qInst k).le,
      prefix_XC_le mb.S mb.ℓ mb.MP mb.qep mb.w mb.n mb.hWin mb.hLaw mb.hPtW mb.hP mb.hSpqr
        mb.b mb.qStart mb.qDR mb.qInst k,
      fun s pv y => (prefix_XR_eq_zero mb.S mb.ℓ mb.MP mb.qep mb.w mb.n mb.hWin mb.hLaw mb.hPtW
        mb.hP mb.hSpqr mb.b mb.qStart mb.qDR mb.qInst k s pv y).le⟩,
     haltedPurePrefixRed2Sat_queriesIn_isPow8Tag mb.S mb.ℓ mb.MP mb.qep mb.w mb.hw0
       mb.b mb.qStart mb.qDR mb.qInst k⟩
  have hCostQF : (Rp'.init.cost ≤ 7500 ∧ Rp'.chDone.cost ≤ 20000 ∧ Rp'.resume.cost ≤ 13000) ∧
      ((∀ t s, compQFit mb.qcs0.A mb.qf1 Rp'.handlePre (QEnv s t)) ∧
      (∀ t s, (bEnc t).length ≤ mb.nIO → compQFit mb.qcs0.A mb.qf2 Rp'.handlePost (QEnv s t))) := by
    subst hRpEq
    exact ⟨haltedPurePrefixRed2Guarded_init_cd_res_cost_le mb.S mb.ℓ mb.MP mb.qep mb.w mb.hw0
        mb.b mb.qStart mb.qDR mb.qInst k,
      ⟨(haltedPrefixGuarded_stage1_compQFit mb.S mb.ℓ mb.MP mb.qep mb.w mb.hWin
          mb.b mb.qStart mb.qDR mb.qInst k mb.qcs0.A).2.1,
       (haltedPrefixGuarded_stage2_compQFit mb.S mb.ℓ mb.MP mb.qep mb.w mb.n mb.hWin
          mb.b mb.qStart mb.qDR mb.qInst k mb.qcs0.A).2.1⟩⟩
  exact ⟨hSatProjs.1, hCostQF.1, hCostQF.2, hSatProjs.2⟩

private theorem mb_RpG_eq (mb : MasterBase Pt) (k : ℕ) :
    mb.RpG k = PfxRpG(mb.S, mb.ℓ, mb.MP, mb.qep, mb.w, mb.hWin, mb.b, mb.qStart, mb.qs, k) := rfl

private theorem mb_ROrig_eq (mb : MasterBase Pt) (k : ℕ) :
    mb.ROrig k = (redsHalted (Pt := Pt) mb.S mb.ℓ mb.MP.P mb.MP.sp.C mb.MP.sp.K mb.qep
      mb.MP.sp.decT mb.MP.sp.encT mb.b mb.qStart (PfxQDR(mb.qStart, mb.qs))
      (PfxQInst(mb.qStart, mb.qs))).prefixRed k := rfl

section
attribute [local irreducible] wireEval gsupp

private theorem guardedRp_sem_of_eq (mb : MasterBase Pt) (k : ℕ) (hW : mb.WOK)
    (B_orig cXF : ℕ)
    (Reach1B : ℕ → mb.SigTy.denote → Prop)
    (ReachPB : mb.BhD → Option ℕ → mb.SigTy.denote → Prop)
    (Reach2B : ℕ → mb.SigTy.denote → Prop)
    (trP : PrefixTrackATightProps mb.S mb.ℓ mb.MP mb.qep mb.w mb.n mb.hWin mb.hLaw mb.hPtW
      mb.hP mb.hSpqr mb.b mb.qStart mb.qs k Reach1B ReachPB Reach2B B_orig cXF)
    (qcs : mb.QcsTy) (hqcs : qcs = mb.qcs0)
    (Rp' : mb.RpTy) (hRpEq : Rp' = mb.RpG k)
    (hσ : Rp'.σ = mb.SigTy) (hπ : Rp'.π = .opt .nat) :
    GuardedRpSemPkg mb.S mb.ℓ mb.MP mb.w mb.qTot mb.nIO mb.hw0 qcs.A Rp'
      (fun m s => Reach1B m (cast (congrArg Ty.denote hσ) s))
      (fun t pv s => ReachPB t (cast (congrArg Ty.denote hπ) pv) (cast (congrArg Ty.denote hσ) s))
      (fun m s => Reach2B m (cast (congrArg Ty.denote hσ) s)) := by
  have hu144 : mb.b.q_total + mb.qStart + ∑ i ∈ Finset.range mb.qStart, mb.qs i ≤ 2 ^ 144 := by
    have h := two_prefixQTot_add_two_le_144 mb.S mb.ℓ mb.qep mb.w mb.n mb.b mb.qStart mb.qs
      mb.hWin hW
    dsimp only [prefixQTot] at h; omega
  rw [mb_RpG_eq] at hRpEq
  have hPreAns := guardedPreAns_closed mb.S mb.ℓ mb.MP mb.qep mb.w (sessionIOBound mb.ℓ mb.qep mb.n) mb.hWin
    (mprimGuardOn_prefixLiftAnsPred mb.ℓ Pt mb.MP mb.w (hwPos mb.hWin) (9 * mb.ℓ + 2 ^ 23)
      (sessionIOBound mb.ℓ mb.qep mb.n))
    mb.b mb.qStart (∑ i ∈ Finset.range mb.qStart, mb.qs i) (Finset.sup (Finset.range mb.qStart) mb.qs) k
    (mb.b.q_total + mb.qStart + ∑ i ∈ Finset.range mb.qStart, mb.qs i) hu144
  exact guardedRp_sem_of_heq mb k (congrArg PrefixLiftQueryCodecSpec.A hqcs)
    (two_qTot_add_four_lt_two_pow_sub_32_of_modelRAMWidthOK mb.hWin hW)
    hσ hπ trP.hR1_canon trP.hRP_canon trP.hR2_canon
    (heq_of_eq_proj hRpEq TwoStageCostedReduction.init)
    (heq_of_eq_proj hRpEq TwoStageCostedReduction.handlePre)
    (heq_of_eq_proj hRpEq TwoStageCostedReduction.chDone)
    (heq_of_eq_proj hRpEq TwoStageCostedReduction.resume)
    (heq_of_eq_proj hRpEq TwoStageCostedReduction.handlePost)
    (heq_of_eq_proj hRpEq TwoStageCostedReduction.finish)
    trP.reach_ok trP.fits hPreAns
    (guarded_resume_reach2_and_ansPost_with_inv mb.S mb.ℓ mb.MP mb.qep mb.w (sessionIOBound mb.ℓ mb.qep mb.n)
      (hwPos mb.hWin) mb.b mb.qStart (∑ i ∈ Finset.range mb.qStart, mb.qs i)
      (Finset.sup (Finset.range mb.qStart) mb.qs) k
      (mb.b.q_total + mb.qStart + ∑ i ∈ Finset.range mb.qStart, mb.qs i)
      (qStart_le_two_pow_32_add_prefixQTot_succ mb.b mb.qStart mb.qs)
      (drvFlipPres_canonicalInv mb.S mb.ℓ mb.b mb.qStart))
    (fun m t s ht hm hR2 v hv =>
      guarded_handlePost_ser_time_le mb.S mb.ℓ mb.MP mb.qep mb.w mb.n mb.hWin
        mb.b mb.qStart mb.qs k hW hm hR2 ht v hv)
    (prefixAnsOKWithInv_and_ex_honest mb.S mb.ℓ mb.MP mb.qep mb.w mb.n mb.hWin
      mb.b mb.qStart mb.qs k hW).1.2.2

end

section
attribute [local irreducible] exactX compCostAtL

private theorem guardedRp_trX_of_eq (mb : MasterBase Pt) (k : ℕ)
    (B_orig cXF MO : ℕ)
    (hMO : MO = max (mb.ROrig k).handlePre.cost (mb.ROrig k).handlePost.cost)
    (Reach1B : ℕ → mb.SigTy.denote → Prop)
    (ReachPB : mb.BhD → Option ℕ → mb.SigTy.denote → Prop)
    (Reach2B : ℕ → mb.SigTy.denote → Prop)
    (trP : PrefixTrackATightProps mb.S mb.ℓ mb.MP mb.qep mb.w mb.n mb.hWin mb.hLaw mb.hPtW
      mb.hP mb.hSpqr mb.b mb.qStart mb.qs k Reach1B ReachPB Reach2B B_orig cXF)
    (qcs : mb.QcsTy) (hqcs : qcs = mb.qcs0)
    (E : ExtCode (aPO(mb.ℓ, Pt))) (hE : E = compFullEMFInst mb.ℓ Pt mb.w mb.hWin)
    (EC : ExtCodeC (aPO(mb.ℓ, Pt)) mb.J) (hEC : EC = mb.EC qcs)
    (Rp' : mb.RpTy) (hRpEq : Rp' = mb.RpG k)
    (hσ : Rp'.σ = mb.SigTy) (hπ : Rp'.π = .opt .nat) :
    let R1' := fun m s => Reach1B m (cast (congrArg Ty.denote hσ) s)
    let R2' := fun m s => Reach2B m (cast (congrArg Ty.denote hσ) s)
    (∀ m s (bOut y : Bool), m ≤ mb.qTot → R2' m s →
      exactX qcs.A E EC Rp'.finish (.cons s (.cons bOut (.cons y .nil))) ≤ mb.xF cXF) ∧
    (∀ m t s, (bEnc t).length ≤ mb.nIO → bhQueryKind t = 0 → m < mb.qTot →
      R1' (m + 1) s → exactX qcs.A E EC Rp'.handlePre (QEnv s t) ≤ mb.xPO B_orig MO) ∧
    (∀ m t s, (bEnc t).length ≤ mb.nIO → bhQueryKind t = 0 → m < mb.qTot →
      R2' (m + 1) s → exactX qcs.A E EC Rp'.handlePost (QEnv s t) ≤ mb.xPO B_orig MO) := by
  rw [mb_RpG_eq] at hRpEq; rw [mb_ROrig_eq] at hMO
  exact guardedRp_trX_of_heq mb (congrArg PrefixLiftQueryCodecSpec.A hqcs) hE
    (hEC.trans (congrArg (concreteExtCodeC (O := aPO(mb.ℓ, Pt))
      (prefixSampCode mb.ℓ Pt mb.MP mb.w (hwPos mb.hWin))) (congrArg PrefixLiftQueryCodecSpec.qc hqcs)))
    (congrArg (fun m => B_orig * m + 486 * (sessionIOBound mb.ℓ mb.qep mb.n + 1)) hMO) rfl hσ hπ
    (heq_of_eq_proj hRpEq TwoStageCostedReduction.handlePre)
    (heq_of_eq_proj hRpEq TwoStageCostedReduction.handlePost)
    (heq_of_eq_proj hRpEq TwoStageCostedReduction.finish)
    trP.exactX_fin_le trP.exactX_pre_online_le trP.exactX_post_online_le

private theorem guardedRp_ro_of_eq (mb : MasterBase Pt) (k : ℕ)
    (qcs : mb.QcsTy) (hqcs : qcs = mb.qcs0)
    (E : ExtCode (aPO(mb.ℓ, Pt))) (hE : E = compFullEMFInst mb.ℓ Pt mb.w mb.hWin)
    (EC : ExtCodeC (aPO(mb.ℓ, Pt)) mb.J) (hEC : EC = mb.EC qcs)
    (Rp' : mb.RpTy) (hRpEq : Rp' = mb.RpG k)
    (hσ : Rp'.σ = mb.SigTy) (hπ : Rp'.π = .opt .nat) :
    (∀ (s : Rp'.σ.denote) (sec : _root_.SignalPqxdh.Bytes),
      compCostAtL Rp'.handlePre (QEnv s (RoQ sec)) ≤ 122 * 1690 ∧
      compCostAtL Rp'.handlePost (QEnv s (RoQ sec)) ≤ 122 * 1690) ∧
    (∀ (s : Rp'.σ.denote) (sec : _root_.SignalPqxdh.Bytes),
      exactX qcs.A E EC Rp'.handlePre (QEnv s (RoQ sec)) ≤
        98 * (bEnc (RoQ (S := mb.S) (ℓ := mb.ℓ) sec)).length + 10 * mb.w + 1600000 ∧
      exactX qcs.A E EC Rp'.handlePost (QEnv s (RoQ sec)) ≤
        98 * (bEnc (RoQ (S := mb.S) (ℓ := mb.ℓ) sec)).length + 10 * mb.w + 1600000) := by
  rw [mb_RpG_eq] at hRpEq
  exact guardedRp_ro_of_heq mb (congrArg PrefixLiftQueryCodecSpec.A hqcs) hE
    (hEC.trans (congrArg (concreteExtCodeC (O := aPO(mb.ℓ, Pt))
      (prefixSampCode mb.ℓ Pt mb.MP mb.w (hwPos mb.hWin))) (congrArg PrefixLiftQueryCodecSpec.qc hqcs)))
    hσ hπ
    (heq_of_eq_proj hRpEq TwoStageCostedReduction.handlePre)
    (heq_of_eq_proj hRpEq TwoStageCostedReduction.handlePost)
    (guarded_roQuery_compCostAtL_le mb.S mb.ℓ mb.MP mb.qep mb.w (hwPos mb.hWin)
      mb.b mb.qStart (PfxQDR(mb.qStart, mb.qs)) (PfxQInst(mb.qStart, mb.qs)) k)
    (guarded_XS1_XS2_roQuery_le mb.S mb.ℓ mb.MP mb.qep mb.w mb.n mb.hWin mb.hLaw mb.hPtW
      mb.hP mb.hSpqr mb.b mb.qStart (PfxQDR(mb.qStart, mb.qs)) (PfxQInst(mb.qStart, mb.qs)) k)

end

private theorem guardedRpPkg_of_eq (mb : MasterBase Pt) (k : ℕ) (hW : mb.WOK)
    (B_orig cXF MO : ℕ)
    (hMO : MO = max (mb.ROrig k).handlePre.cost (mb.ROrig k).handlePost.cost)
    (Reach1B : ℕ → mb.SigTy.denote → Prop)
    (ReachPB : mb.BhD → Option ℕ → mb.SigTy.denote → Prop)
    (Reach2B : ℕ → mb.SigTy.denote → Prop)
    (trP : PrefixTrackATightProps mb.S mb.ℓ mb.MP mb.qep mb.w mb.n mb.hWin mb.hLaw mb.hPtW
      mb.hP mb.hSpqr mb.b mb.qStart mb.qs k Reach1B ReachPB Reach2B B_orig cXF)
    (qcs : mb.QcsTy) (hqcs : qcs = mb.qcs0)
    (E : ExtCode (aPO(mb.ℓ, Pt))) (hE : E = compFullEMFInst mb.ℓ Pt mb.w mb.hWin)
    (EC : ExtCodeC (aPO(mb.ℓ, Pt)) mb.J) (hEC : EC = mb.EC qcs)
    (Rp' : mb.RpTy) (hRpEq : Rp' = mb.RpG k)
    (hσ : Rp'.σ = mb.SigTy) (hπ : Rp'.π = .opt .nat) :
    GuardedRpPkg mb.S mb.ℓ mb.MP mb.w mb.qTot mb.nIO mb.hw0 qcs.A E EC
      (mb.xPO B_orig MO) (mb.xF cXF) Rp'
      (fun m s => Reach1B m (cast (congrArg Ty.denote hσ) s))
      (fun t pv s => ReachPB t (cast (congrArg Ty.denote hπ) pv) (cast (congrArg Ty.denote hσ) s))
      (fun m s => Reach2B m (cast (congrArg Ty.denote hσ) s)) :=
  let hSem := guardedRp_sem_of_eq mb k hW B_orig cXF Reach1B ReachPB Reach2B trP qcs hqcs Rp' hRpEq hσ hπ
  let hTrX := guardedRp_trX_of_eq mb k B_orig cXF MO hMO Reach1B ReachPB Reach2B trP qcs hqcs E hE EC hEC Rp' hRpEq hσ hπ
  let hRo := guardedRp_ro_of_eq mb k qcs hqcs E hE EC hEC Rp' hRpEq hσ hπ
  let hSt := guardedRp_static_of_eq mb k qcs hqcs E hE EC hEC Rp' hRpEq
  { toGuardedRpSemPkg := hSem, finX := hTrX.1, preX := hTrX.2.1, postX := hTrX.2.2,
    initCdResX := hSt.1, initCdResCost := hSt.2.1, roCost := hRo.1, roX := hRo.2,
    qfit12 := hSt.2.2.1, pow8 := hSt.2.2.2 }

private theorem encode_rdec_dlIj_le_of_valFitsW {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (hw192 : w ≤ 192) (t : (BhG S ℓ).Domain) (ht : isBhDlOrIj t)
    (r : (CdSat(S, ℓ, Pt, w)).R.denote)
    (hFit : ValFitsW w (aEnc ℓ Pt) (CdSat(S, ℓ, Pt, w)).R r) :
    (bEnc ((CdSat(S, ℓ, Pt, w)).rdec t r)).length ≤ 8 * ℓ + 1024 := by
  have hNatLen : ∀ {m : ℕ}, m < 2 ^ 192 → (bEnc m).length ≤ 386 := fun {m} hm => by
    have := encode_nat_length m; have := (natToBits_length_le_iff 192 m).2 hm; omega
  have h2pow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hOpt : ∀ (rr? : (Ty.opt (_root_.ReductionDsl.recvResultT (ℓ := ℓ) (Pt := Pt))).denote),
      ValFitsW w (aEnc ℓ Pt) (.opt (_root_.ReductionDsl.recvResultT (ℓ := ℓ) (Pt := Pt))) rr? →
      (bEnc (rr?.map (_root_.ReductionDsl.recvResultDec (ℓ := ℓ) (Pt := Pt)))).length ≤ 8 * ℓ + 1024 := by
    rintro (_ | (⟨⟩ | ⟨ep, idx, m?⟩)) hrr
    · change ([false] : List Bool).length ≤ _; simp
    · change ([true, false] : List Bool).length ≤ _; simp
    · have lep := hNatLen (lt_of_lt_of_le hrr.1 h2pow); have lidx := hNatLen (lt_of_lt_of_le hrr.2.1 h2pow)
      dsimp only at lep lidx
      rcases m? with _ | m
      · change (true :: true :: (bEnc (ep : ℕ) ++ (bEnc (idx : ℕ) ++ [false]))).length ≤ _
        simp only [List.length_cons, List.length_append, List.length_nil]; omega
      · have hpl : (bEnc m).length = 8 * ℓ := by
          change (m.toList.flatMap bEnc).length = 8 * ℓ; rw [encode_bv8_flatMap_len, m.toList_length]
        change (true :: true :: (bEnc (ep : ℕ) ++ (bEnc (idx : ℕ) ++
          (true :: bEnc m)))).length ≤ _
        simp only [List.length_cons, List.length_append, hpl]; omega
  rcases t with (_ | _) | ⟨_, (((_ | _) | _) | _) | _⟩
  · exact ht.elim
  · exact ht.elim
  · exact ht.elim
  · exact ht.elim
  · rcases r with _ | sr; (change ([false] : List Bool).length ≤ _; simp); exact hOpt sr.2.1 hFit.2.1
  · rcases r with _ | sr; (change ([false] : List Bool).length ≤ _; simp); exact hOpt sr.2.1 hFit.2.1
  · exact ht.elim

private structure PrefixBuildPrep (mb : MasterBase Pt) (k B_orig cXF MO : ℕ)
    (twoOps : mb.TwoTy)
    (qcs : mb.QcsTy)
    (Rp' : mb.RpTy) (rc : RedCode2)
    (Reach1 : ℕ → Rp'.σ.denote → Prop)
    (ReachP : mb.BhD → Rp'.π.denote → Rp'.σ.denote → Prop)
    (Reach2 : ℕ → Rp'.σ.denote → Prop) : Prop where
  hqcs : qcs = prefixLiftQueryCodecSpecInst mb.ℓ mb.qep mb.w mb.n mb.MP mb.hWin mb.hLaw mb.hPtW mb.hP mb.hSpqr
  hrc : rc = mb.rc0 Rp' twoOps qcs B_orig cXF MO
  hOps : Red2Ops (OpCap mb.ℓ Pt) Rp'
  hAct : RedQueriesIn2 e2eActiveTag Rp'
  hPkg : GuardedRpPkg mb.S mb.ℓ mb.MP mb.w mb.qTot mb.nIO mb.hw0 qcs.A (mb.E twoOps) (mb.EC qcs)
    (mb.xPO B_orig MO) (mb.xF cXF) Rp' Reach1 ReachP Reach2
  hInOK : ∀ {bs : List Bool}, bs.length ≤ mb.nIO → InOK mb.w mb.HB bs
  hFitsSR : Fits mb.w mb.S_R
  hHB_le : mb.HB ≤ mb.S_R
  hRoom :
    let r := fun {Γ u} (cm : Comp (aPO(mb.ℓ, Pt)) mb.J Γ u) => compReq (mb.E twoOps) (mb.EC qcs) cm
    r Rp'.init ≤ rc.init.room ∧ r Rp'.handlePre ≤ rc.pre.room ∧ r Rp'.chDone ≤ rc.cd.room ∧
    r Rp'.resume ≤ rc.res.room ∧ r Rp'.handlePost ≤ rc.post.room ∧ r Rp'.finish ≤ rc.fin.room
  hLay :
    let L := fun {Γ u} (d : ℕ) (cm : Comp (aPO(mb.ℓ, Pt)) mb.J Γ u) =>
      LayoutOK mb.FB mb.HB d (compReq (mb.E twoOps) (mb.EC qcs) cm)
    L 3 Rp'.init ∧ L 3 Rp'.handlePre ∧ L 3 Rp'.chDone ∧ L 4 Rp'.resume ∧ L 3 Rp'.handlePost ∧ L 3 Rp'.finish
  hXB :
    let X := fun {Γ u} (cm : Comp (aPO(mb.ℓ, Pt)) mb.J Γ u) =>
      CompXB qcs.A (mb.E twoOps) (mb.EC qcs) cm (exactX qcs.A (mb.E twoOps) (mb.EC qcs) cm)
    X Rp'.init ∧ X Rp'.handlePre ∧ X Rp'.chDone ∧ X Rp'.resume ∧ X Rp'.handlePost ∧ X Rp'.finish
  hDeltaLe : mb.Δ Rp' B_orig MO ≤ mb.Δt Rp' B_orig MO
  hB_bounds :
    let H := fun q => Hmax mb.HB (mb.Δt Rp' B_orig MO) q
    H (2 * mb.qTot + 1) + compNatTSI ≤ mb.S_R ∧ H (mb.qTot + mb.qTot + 1) + compNatTSC ≤ mb.S_R ∧
    H (mb.qTot + mb.qTot + 1) + guardedTSR ≤ mb.S_R ∧
    H (mb.qTot + mb.qTot + 1) + guardedTSP mb.nIO ≤ mb.S_R ∧
    H (mb.qTot + mb.qTot + 1) + guardedTSO mb.nIO ≤ mb.S_R ∧
    mb.HB + (mb.qTot + mb.qTot + 2) * mb.Δ Rp' B_orig MO +
      (compNatTDF mb.w + (35 * Rp'.finish.cost + mb.xF cXF)) + compNatTSF ≤ mb.S_R
  hg :
    let G := fun {Γ u} (cm : Comp (aPO(mb.ℓ, Pt)) mb.J Γ u) =>
      GenOKCHT mb.P_wire mb.w mN (aEnc mb.ℓ Pt) qcs.A 35
        (compileComp mb.w (mb.E twoOps) (mb.EC qcs) cm) (compLen (mb.E twoOps) (mb.EC qcs) cm)
        (compReq (mb.E twoOps) (mb.EC qcs) cm) (exactX qcs.A (mb.E twoOps) (mb.EC qcs) cm) cm
    G Rp'.init ∧ G Rp'.handlePre ∧ G Rp'.chDone ∧ G Rp'.resume ∧ G Rp'.handlePost ∧ G Rp'.finish
  hXS1_le : ∀ m t s, (bEnc t).length ≤ mb.nIO → m < mb.qTot → Reach1 (m + 1) s →
    exactX qcs.A (mb.E twoOps) (mb.EC qcs) Rp'.handlePre (QEnv s t) ≤ mb.xPO B_orig MO
  hXS2_le : ∀ m t s, (bEnc t).length ≤ mb.nIO → m < mb.qTot → Reach2 (m + 1) s →
    exactX qcs.A (mb.E twoOps) (mb.EC qcs) Rp'.handlePost (QEnv s t) ≤ mb.xPO B_orig MO
  hResSerA : ∀ t pv s (y : Bool), PausedT t → ReachP t pv s →
    ∀ v ∈ gsupp mb.J qcs.A (wireEval Rp'.resume (.cons s (.cons pv (.cons y .nil)))),
      2 + 3 + (5 + (bhRespPairSer mb.S mb.ℓ mb.w Pt []).time (mb.Cd.qenc t, v.1) + 5) ≤ guardedTSR
  hDelta4 :
    compNatTDI mb.w + (35 * Rp'.init.cost + 0) ≤ mb.Δ Rp' B_orig MO ∧
    compNatTDI mb.w + (35 * Rp'.init.cost + exactX qcs.A (mb.E twoOps) (mb.EC qcs) Rp'.init (.cons () .nil)) ≤
      mb.Δt Rp' B_orig MO ∧
    compNatTDC mb.w + (35 * Rp'.chDone.cost + 250000) ≤ mb.Δ Rp' B_orig MO ∧
    compNatTDR mb.w + (35 * Rp'.resume.cost + 0) ≤ mb.Δ Rp' B_orig MO
  hBoolLen :
    (∀ bOut : Bool, (mb.ws.cAOut.encode bOut).length ≤ mb.nIO) ∧
    (∀ y : Bool, (mb.ws.cIn₂.encode y).length ≤ mb.nIO) ∧
    (∀ bOut y : Bool, (mb.ws.cAOut.encode bOut ++ mb.ws.cIn₂.encode y).length ≤ mb.nIO)

private theorem mkPrefixBuildPrep (mb : MasterBase Pt) {k : ℕ} (hk : k < mb.qStart)
    (hW : mb.WOK) (B_orig cXF MO : ℕ) (hB_65k : 35 * 245 + 2 * B_orig + cXF ≤ 65536)
    (twoOps : mb.TwoTy)
    (htwoOps : twoOps = compTwoOpsInst mb.ℓ Pt mb.w mb.hWin)
    (qcs : mb.QcsTy) (hqcs : qcs = mb.qcs0)
    (Rp' : mb.RpTy) (hRpEq : Rp' = mb.RpG k)
    (hCostL_U : Rp'.totalCost mb.qTot ≤ 123 * mb.cU) (hqMO : mb.qTot * MO ≤ mb.cU)
    (hCostO_K : mb.counts 0 * MO ≤ 2 * mb.cK)
    (rc : RedCode2) (hrc : rc = mb.rc0 Rp' twoOps qcs B_orig cXF MO)
    (hOps : Red2Ops (OpCap mb.ℓ Pt) Rp') (hAct : RedQueriesIn2 e2eActiveTag Rp')
    (Reach1 : ℕ → Rp'.σ.denote → Prop)
    (ReachP : mb.BhD → Rp'.π.denote → Rp'.σ.denote → Prop)
    (Reach2 : ℕ → Rp'.σ.denote → Prop)
    (hPkg : GuardedRpPkg mb.S mb.ℓ mb.MP mb.w mb.qTot mb.nIO mb.hw0 qcs.A (mb.E twoOps) (mb.EC qcs)
      (mb.xPO B_orig MO) (mb.xF cXF) Rp' Reach1 ReachP Reach2) :
    PrefixBuildPrep mb k B_orig cXF MO twoOps qcs Rp' rc Reach1 ReachP Reach2 := by
  have hw64 := mb.hWin.1; have hw192 := mb.hWin.2
  have hn268 : 268435456 ≤ mb.nIO :=
    (by norm_num : 268435456 ≤ 2 ^ 28 + 2 ^ 23).trans
      (two_pow_28_le_sessionIOBound mb.ℓ mb.qep mb.n)
  obtain ⟨hFitsIO, hFitsSR, hHB_MR_lt⟩ :=
    compNat_sR_fits_w mb.S mb.ℓ mb.qep mb.w mb.n mb.hWin mb.b mb.qStart mb.qs hW
  obtain ⟨hRoom0, hLay⟩ := guardedRC2_room_and_layout_w mb hk hW twoOps qcs Rp' hRpEq
    (mb.xPO B_orig MO) (mb.xPO B_orig MO) (mb.xF cXF)
  have hAFin : ∀ g, e2eActiveTag g → ∀ x, { y | qcs.A g x y }.Finite := by
    rw [hqcs]; exact prefixLiftAnsPred_active_finite (capM := 9 * mb.ℓ + 2 ^ 23)
      (capS := mb.nIO) mb.hLaw mb.MP mb.hw0
  have mkXB := fun {Γ u} (cm : Comp (aPO(mb.ℓ, Pt)) mb.J Γ u) h =>
    compXB_exactX_on qcs.A (mb.E twoOps) (mb.EC qcs) hAFin cm h
  have hXBI := mkXB _ hAct.init; have hXBP := mkXB _ hAct.handlePre; have hXBC := mkXB _ hAct.chDone
  have hXBR := mkXB _ hAct.resume; have hXBO := mkXB _ hAct.handlePost; have hXBF := mkXB _ hAct.finish
  obtain ⟨hDeltaLe, hHmax_le, hFin_le⟩ := guardedRC2_sR_bounds_scalar_w B_orig cXF mb.w mb.nIO mb.qTot
    (bhKindCounts mb.b mb.qStart mb.qDR 0) mb.cU mb.cK (max Rp'.handlePre.cost Rp'.handlePost.cost) Rp'.finish.cost MO
    hw192 hn268 (by dsimp only [MasterBase.qTot]; omega) (by rw [bhKindCounts_zero]; omega) hB_65k
    ((red2_totalCost_bounds_w Rp' mb.qTot).1.trans hCostL_U) hqMO hCostO_K rfl
    (Nat.mul_le_mul_left cXF (Nat.min_le_left mb.cK mb.cU)) rfl rfl le_rfl
  have hq2 : mb.qTot + mb.qTot + 1 = 2 * mb.qTot + 1 := by omega
  have hE_okT : ExtOKOnT (OpCap mb.ℓ Pt) mb.w mN (aEnc mb.ℓ Pt) 35 (mb.E twoOps) := by
    dsimp only [MasterBase.E]; rw [htwoOps]
    exact compFullEMF_twoOps_extOKOnT_cap_aEnc (B := 35) mb.ℓ Pt hw64 (by decide) mN
      (compTwoOpsInst mb.ℓ Pt mb.w mb.hWin) (extraTblOfTwoOps_twoUncoveredInlineOps97_OKT mb.ℓ Pt mb.hWin 35)
  have hEC_okT : ExtOKCHaltOn mb.P_wire e2eActiveTag mb.w mN (aEnc mb.ℓ Pt) qcs.A 35
      (mb.E twoOps) (mb.EC qcs) := by
    dsimp only [MasterBase.EC]; rw [hqcs]
    exact prefixLiftExtCodeC_extOKCHaltOn (nAns := mb.nAns) (nIO := mb.nIO) mb.MP mb.hWin mN
      (mb.E twoOps) mb.hLaw mb.hPtW (by dsimp only [MasterBase.nAns, MasterBase.nIO, sessionIOBound]; omega)
  have hw35 : 23 * mb.w + 30 ≤ 128 * 35 := by omega
  have mkXSLe : ∀ {u} (cm : Comp (aPO(mb.ℓ, Pt)) mb.J [Rp'.σ, mb.Cd.Q] u)
      (Rch : ℕ → Rp'.σ.denote → Prop),
      (∀ m t s, (bEnc t).length ≤ mb.nIO → bhQueryKind t = 0 → m < mb.qTot → Rch (m + 1) s →
        exactX qcs.A (mb.E twoOps) (mb.EC qcs) cm (QEnv s t) ≤ mb.xPO B_orig MO) →
      (∀ s sec, exactX qcs.A (mb.E twoOps) (mb.EC qcs) cm (QEnv s (RoQ sec)) ≤
        98 * (bEnc (RoQ (S := mb.S) (ℓ := mb.ℓ) sec)).length + 10 * mb.w + 1600000) →
      ∀ m t s, (bEnc t).length ≤ mb.nIO → m < mb.qTot → Rch (m + 1) s →
        exactX qcs.A (mb.E twoOps) (mb.EC qcs) cm (QEnv s t) ≤ mb.xPO B_orig MO := fun cm Rch hOn hRo m t s ht hm hR => by
    rcases bhQueryKind_eq_zero_or_roQuery t with hk0 | ⟨sec, rfl⟩
    · exact hOn m t s ht hk0 hm hR
    · have := hRo s sec; have := Nat.mul_le_mul_left 98 ht; have := Nat.zero_le (B_orig * MO)
      dsimp only [MasterBase.xPO]; linarith
  have h2_nIO : 2 ≤ mb.nIO := (by decide : 2 ≤ 512).trans (five12_le_sessionIOBound mb.ℓ mb.qep mb.n)
  have mkG := fun {Γ u} {cm : Comp (aPO(mb.ℓ, Pt)) mb.J Γ u} {X : Env Γ → ℕ}
      (hX : CompXB qcs.A (mb.E twoOps) (mb.EC qcs) cm X) (hO : CompOps (OpCap mb.ℓ Pt) cm)
        (hA : QueriesIn e2eActiveTag cm) =>
    compileComp_okOnHT mb.P_wire (mb.E twoOps) (mb.EC qcs) hE_okT hEC_okT (by decide) hw35 (X := X) hX hO hA
  have hM := fun {x} (hx : x ≤ max compNatTSI (max compNatTSC (max guardedTSR (max (guardedTSP mb.nIO) (guardedTSO mb.nIO))))) =>
    (Nat.add_le_add_left hx _).trans hHmax_le
  exact
    { hqcs := hqcs, hrc := hrc, hOps := hOps, hAct := hAct, hPkg := hPkg
      hInOK := fun hlen => compNat_inOK mb.hw0 hFitsIO hlen, hFitsSR := hFitsSR
      hHB_le := Nat.le_of_lt (lt_of_le_of_lt (Nat.le_add_right _ _) hHB_MR_lt)
      hRoom := by rw [hrc]; exact hRoom0, hLay := hLay
      hXB := ⟨hXBI, hXBP, hXBC, hXBR, hXBO, hXBF⟩, hDeltaLe := hDeltaLe
      hB_bounds :=
        ⟨hM (le_max_left _ _),
         hq2.symm ▸ hM ((le_max_left _ _).trans (le_max_right _ _)),
         hq2.symm ▸ hM ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
         hq2.symm ▸ hM ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))),
         hq2.symm ▸ hM ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))),
         hFin_le⟩
      hg :=
        ⟨mkG hXBI hOps.1 hAct.init, mkG hXBP hOps.2.1 hAct.handlePre, mkG hXBC hOps.2.2.1 hAct.chDone,
         mkG hXBR hOps.2.2.2.1 hAct.resume, mkG hXBO hOps.2.2.2.2.1 hAct.handlePost,
         mkG hXBF hOps.2.2.2.2.2 hAct.finish⟩
      hXS1_le := mkXSLe Rp'.handlePre Reach1 hPkg.preX (fun s sec => (hPkg.roX s sec).1)
      hXS2_le := mkXSLe Rp'.handlePost Reach2 hPkg.postX (fun s sec => (hPkg.roX s sec).2)
      hResSerA := fun t pv s y ⟨sid, hEq⟩ hRP v hv => by
        subst hEq; exact respPair_time_le_of_shortAnsAt_inl_w _ ⟨.inr sid, rfl⟩ v.1
          (hPkg.resAns _ pv s y ⟨sid, rfl⟩ hRP v hv).1
      hDelta4 :=
        ⟨(show compNatTDI mb.w + (35 * Rp'.init.cost + 0) ≤ 1000000 by
            dsimp only [compNatTDI]; linarith [hPkg.initCdResCost.1, hw192]).trans (Nat.le_add_left _ _),
         (show compNatTDI mb.w + (35 * Rp'.init.cost + exactX qcs.A (mb.E twoOps) (mb.EC qcs) Rp'.init (.cons () .nil)) ≤ 1000000 by
            dsimp only [compNatTDI]
            linarith [hPkg.initCdResCost.1, hPkg.initCdResX.1, hw192]).trans (Nat.le_add_left _ _),
         (show compNatTDC mb.w + (35 * Rp'.chDone.cost + 250000) ≤ 1000000 by
            dsimp only [compNatTDC]; linarith [hPkg.initCdResCost.2.1, hw192]).trans (Nat.le_add_left _ _),
         (show compNatTDR mb.w + (35 * Rp'.resume.cost + 0) ≤ 1000000 by
            dsimp only [compNatTDR]; linarith [hPkg.initCdResCost.2.2, hw192]).trans (Nat.le_add_left _ _)⟩
      hBoolLen :=
        ⟨fun bOut => (by cases bOut <;> exact Nat.le_succ 1 : _ ≤ 2).trans h2_nIO,
         fun y => (by cases y <;> exact Nat.le_succ 1 : _ ≤ 2).trans h2_nIO,
         fun bOut y => (by cases bOut <;> cases y <;> exact le_rfl : _ ≤ 2).trans h2_nIO⟩ }

section MasterBuildFromPrep

variable (mb : MasterBase Pt) {k B_orig cXF MO : ℕ}
  {twoOps : mb.TwoTy}
  {qcs : mb.QcsTy}
  {Rp' : mb.RpTy} {rc : RedCode2}
  {Reach1 : ℕ → Rp'.σ.denote → Prop}
  {ReachP : mb.BhD → Rp'.π.denote → Rp'.σ.denote → Prop}
  {Reach2 : ℕ → Rp'.σ.denote → Prop}

local notation "cpOf(" pc ", " cm ")" => compilePhase mb.w (mb.E twoOps) (mb.EC qcs) pc cm
local notation "ccOf(" cm ", " pc ")" =>
  compileComp mb.w (mb.E twoOps) (mb.EC qcs) cm (PhaseCode.offs pc) (PhaseCode.dst pc)
    (List.length (PhaseCode.pre pc))
local notation "cReq(" cm ")" => compReq (mb.E twoOps) (mb.EC qcs) cm
local notation "cLen(" cm ")" => compLen (mb.E twoOps) (mb.EC qcs) cm
local notation "eX(" cm ")" => exactX qcs.A (mb.E twoOps) (mb.EC qcs) cm
local notation "Δ0" => mb.Δ Rp' B_orig MO
local notation "Δt0" => mb.Δt Rp' B_orig MO
local notation "xPO0" => mb.xPO B_orig MO
local notation "xF0" => mb.xF cXF

local macro "unfold_sim_ctx" : tactic =>
  `(tactic| dsimp only [PrefixDriverCtx.DesSer, MasterBase.ctx, PrefixDriverCtx.J, PrefixDriverCtx.E,
    PrefixDriverCtx.EC, PrefixDriverCtx.ws, PrefixDriverCtx.Cd, PrefixDriverCtx.XS₁, PrefixDriverCtx.XS₂])

private theorem cp_preSaveQ_tD_eq {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (hw4 : 4 ≤ w) (FB room xMax lB tD₁ tD₂ tS dst : ℕ) (E : ExtCode (aPO(ℓ, Pt)))
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (EC : ExtCodeC (aPO(ℓ, Pt)) I)
    {Γ u} (c : Comp (aPO(ℓ, Pt)) I Γ u) :
    compilePhase w E EC (compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD₁ tS dst) c =
    compilePhase w E EC (compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD₂ tS dst) c := rfl

private theorem cp_handle_tD_eq {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (hw4 : 4 ≤ w) (FB room xMax lB tD₁ tD₂ tS dst : ℕ) (E : ExtCode (aPO(ℓ, Pt)))
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (EC : ExtCodeC (aPO(ℓ, Pt)) I)
    {Γ u} (c : Comp (aPO(ℓ, Pt)) I Γ u) :
    compilePhase w E EC (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD₁ tS dst) c =
    compilePhase w E EC (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD₂ tS dst) c := rfl

private theorem prefixWords_touched6_at_w
    (prep : PrefixBuildPrep mb k B_orig cXF MO twoOps qcs Rp' rc Reach1 ReachP Reach2) :
    let Touched := fun (p : RAMProgram numRegs) (snap : Snap) (bs : List Bool) =>
      ∀ fuel {out c_end}, some (out, c_end) ∈ supportWhere mb.P_wire
        (ramRunPhase (spec := wireSpec mb.J) mb.w mN p fuel snap bs) →
        ∀ a ∈ c_end.touched, a < mb.S_R
    Touched (cpOf(rc.init, Rp'.init)) eSnap (mb.ws.cIn₁.encode ()) ∧
    (∀ m snap s t, m < mb.qTot → mb.Inv1 Rp' B_orig MO (m + 1) snap s → Reach1 (m + 1) s →
      (mb.ws.game.encQ t).length ≤ mb.nIO → (∀ a ∈ snap.touched, a < mb.S_R) →
      Touched (cpOf(rc.pre, Rp'.handlePre)) snap (mb.ws.game.encQ t)) ∧
    (∀ m snap s bOut, m ≤ mb.qTot → mb.Inv1 Rp' B_orig MO m snap s → Reach1 m s → (∀ a ∈ snap.touched, a < mb.S_R) →
      Touched (cpOf(rc.cd, Rp'.chDone)) snap (mb.ws.cAOut.encode bOut)) ∧
    (∀ snap pv s t x₂, PausedT t → (mb.ws.game.encQ t).length ≤ mb.nIO → mb.InvP Rp' B_orig MO t snap pv s →
      ReachP t pv s → (∀ a ∈ snap.touched, a < mb.S_R) →
        Touched (cpOf(rc.res, Rp'.resume)) snap (mb.ws.cIn₂.encode x₂)) ∧
    (∀ m snap s t, m < mb.qTot → mb.Inv2 Rp' B_orig MO (m + 1) snap s → Reach2 (m + 1) s →
      (mb.ws.game.encQ t).length ≤ mb.nIO → (∀ a ∈ snap.touched, a < mb.S_R) →
      Touched (cpOf(rc.post, Rp'.handlePost)) snap (mb.ws.game.encQ t)) ∧
    (∀ m snap s bOut x₂, m ≤ mb.qTot → mb.Inv2 Rp' B_orig MO m snap s → Reach2 m s → (∀ a ∈ snap.touched, a < mb.S_R) →
      Touched (cpOf(rc.fin, Rp'.finish)) snap (mb.ws.cAOut.encode bOut ++ mb.ws.cIn₂.encode x₂)) := by
  have hrc := prep.hrc; subst hrc
  let FB := mb.FB; let HB := mb.HB; let rc0 := mb.rc0 Rp' twoOps qcs B_orig cXF MO
  obtain ⟨hfI, hfP_w, hfC, hfR, hfO_w, hfF⟩ := prep.hPkg.fits
  obtain ⟨hLI, hLP, hLC, hLR, hLO, hLF⟩ := prep.hLay
  obtain ⟨hB_i, hB_c, hB_r, hB_p, hB_o, hFin_le⟩ := prep.hB_bounds
  obtain ⟨hgI, hgP, hgC, hgR, hgO, hgF⟩ := prep.hg
  have hPackSR : ∀ {bs : List Bool}, bs.length ≤ mb.nIO → (packBits mb.w bs).length + 1 ≤ mb.S_R :=
    fun hlen => packBits_len_add_one_le_sR_w mb.hw0 prep.hHB_le hlen
  have hTD_mono : ∀ {a b : ℕ}, a ≤ b → bhQueryTD mb.w a ≤ bhQueryTD mb.w b :=
    fun h => by dsimp only [bhQueryTD]; linarith
  have hTSP_ge : 37250 ≤ guardedTSP mb.nIO := (by decide : 37250 ≤ 9000000).trans (Nat.le_add_left _ _)
  have hFit : ∀ {x}, x ≤ mb.S_R → Fits mb.w x := fun h => lt_of_le_of_lt h prep.hFitsSR
  have hFE := sEnc_eq_aEnc mb.ℓ Pt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro fuel _ _ hmem
    exact (compInit_dsInit_touched (I := mb.J) (σ := Rp'.σ) mb.hw0 mN FB HB 3 (cReq(Rp'.init))
      Δt0 (2 * mb.qTot + 1) 0 (cLen(Rp'.init)) (35 * Rp'.init.cost + eX(Rp'.init) (.cons () .nil))
      (compNatTDI mb.w) compNatTSI mb.S_R (ccOf(Rp'.init, rc0.init)) (hgI.1 _ _ _) mb.ws.cIn₁ mb.ws.cAIn rfl rfl
      ⟨mb.hw0, hFit hB_i⟩ hLI prep.hDelta4.2.1 le_rfl (by decide) hB_i).phaseProg_touched_where mb.P_wire hgI le_rfl fuel
      (hFE ▸ hfI) (emptySnap_touched_lt (r := numRegs) mb.S_R) (hPackSR (Nat.zero_le _)) hmem
  · intro m snap s t hm hI1 hR1 hlen hsnap fuel _ _ hmem
    let pcP := compPreSaveQPC mb.S mb.ℓ mb.w Pt mb.hw4 FB (cReq(Rp'.handlePre)) xPO0
      (cLen(Rp'.handlePre)) (bhQueryTD mb.w mb.nIO) (guardedTSP mb.nIO) 3
    have hDeltaP : bhQueryTD mb.w mb.nIO + (35 * Rp'.handlePre.cost + eX(Rp'.handlePre) (QEnv s t)) ≤ Δt0 := by
      have := prep.hXS1_le m t s hlen hm hR1; have := le_max_left Rp'.handlePre.cost Rp'.handlePost.cost
      dsimp only [MasterBase.Δt, MasterBase.xPO] at *; linarith
    have hDS := compPreSaveQ_dsPre_touched mb.hw4 mN qcs.A Rp' mb.ws.cCh rfl FB HB 3 (cReq(Rp'.handlePre)) Δt0
      mb.qTot mb.qTot xPO0 (cLen(Rp'.handlePre)) (35 * Rp'.handlePre.cost + eX(Rp'.handlePre) (QEnv s t))
      (bhQueryTD mb.w mb.nIO) (guardedTSP mb.nIO) mb.S_R (ccOf(Rp'.handlePre, pcP)) (hgP.1 _ _ _) hm
      (fun r s' hr => preSum_inl_time_le_guardedTSP_w t r (prep.hPkg.preAns m t s hlen hm hR1 r s' hr).1) hTSP_ge
      ⟨mb.hw0, hFit hB_p⟩ hLP (by decide) hDeltaP (InvN_mono_Δ prep.hDeltaLe hI1) (prep.hInOK hlen)
        (hTD_mono hlen) hB_p
    have hrcP : rc0.pre = compPreSaveQPC mb.S mb.ℓ mb.w Pt mb.hw4 FB (cReq(Rp'.handlePre)) xPO0
        (cLen(Rp'.handlePre)) (guardedTDS mb.w mb.nIO) (guardedTSP mb.nIO) 3 := rfl
    have hprog_p : cpOf(rc0.pre, Rp'.handlePre) = cpOf(pcP, Rp'.handlePre) :=
      (congrArg (fun pc => cpOf(pc, Rp'.handlePre)) hrcP).trans
        (cp_preSaveQ_tD_eq mb.hw4 FB _ xPO0 _ _ _ _ 3 _ _ Rp'.handlePre)
    rw [hprog_p] at hmem
    exact hDS.phaseProg_touched_where mb.P_wire hgP le_rfl fuel (hFE ▸ hfP_w m t s hlen hm hR1) hsnap (hPackSR hlen) hmem
  · intro m snap s bOut hm hI1 _ hsnap fuel _ _ hmem
    exact (compCd_dsCD_touched mb.hw0 mN qcs.A FB HB 3 (cReq(Rp'.chDone)) Δt0 mb.qTot mb.qTot 250000
      (cLen(Rp'.chDone)) (35 * Rp'.chDone.cost + eX(Rp'.chDone) (.cons s (.cons bOut .nil)))
        (compNatTDC mb.w) compNatTSC mb.S_R
      (ccOf(Rp'.chDone, rc0.cd)) (hgC.1 _ _ _) Rp'.chDone mb.ws.cAOut mb.ws.cCh rfl rfl hm ⟨mb.hw0, hFit hB_c⟩ hLC
      ((Nat.add_le_add_left (Nat.add_le_add_left (prep.hPkg.initCdResX.2.1 s bOut) _) _).trans (prep.hDelta4.2.2.1.trans prep.hDeltaLe))
      le_rfl (by decide) (InvN_mono_Δ prep.hDeltaLe hI1)
        (prep.hInOK (prep.hBoolLen.1 bOut)) hB_c).phaseProg_touched_where
      mb.P_wire hgC le_rfl fuel (hFE ▸ hfC m s bOut hm ‹_›) hsnap (hPackSR (prep.hBoolLen.1 bOut)) hmem
  · intro snap pv s t x₂ hpause hlen hIP hRP hsnap fuel _ _ hmem
    exact (compResPair_dsRes_touched mb.hw0 mN qcs.A FB HB 4 (cReq(Rp'.resume)) Δt0 mb.qTot mb.qTot 0
      (cLen(Rp'.resume)) (35 * Rp'.resume.cost + eX(Rp'.resume) (.cons s (.cons pv (.cons x₂ .nil))))
        (compNatTDR mb.w) guardedTSR mb.S_R
      (ccOf(Rp'.resume, rc0.res)) (hgR.1 _ _ _) Rp'.resume mb.ws.cIn₂ rfl
        (prep.hResSerA t pv s x₂ hpause hRP) ⟨mb.hw0, hFit hB_r⟩
      hLR (by decide) ((Nat.add_le_add_left (Nat.add_le_add_left (prep.hPkg.initCdResX.2.2 s pv x₂) _) _).trans (prep.hDelta4.2.2.2.trans prep.hDeltaLe))
      le_rfl (InvPQT_mono_Δ prep.hDeltaLe hIP) (prep.hInOK (prep.hBoolLen.2.1 x₂)) hB_r).phaseProg_touched_where
      mb.P_wire hgR le_rfl fuel (hFE ▸ hfR t pv s x₂ hpause hlen hRP) hsnap (hPackSR (prep.hBoolLen.2.1 x₂)) hmem
  · intro m snap s t hm hI2 hR2 hlen hsnap fuel _ _ hmem
    let pcO := compHandlePC mb.S mb.ℓ mb.w Pt mb.hw4 FB (cReq(Rp'.handlePost)) xPO0
      (cLen(Rp'.handlePost)) (bhQueryTD mb.w mb.nIO) (guardedTSO mb.nIO) 3
    have hDeltaO : bhQueryTD mb.w mb.nIO + (35 * Rp'.handlePost.cost + eX(Rp'.handlePost) (QEnv s t)) ≤ Δt0 := by
      have := prep.hXS2_le m t s hlen hm hR2; have := le_max_right Rp'.handlePre.cost Rp'.handlePost.cost
      dsimp only [MasterBase.Δt, MasterBase.xPO] at *; linarith
    have hDS := compHandle_dsPost_touched mb.hw4 mN qcs.A FB HB 3 (cReq(Rp'.handlePost)) Δt0 mb.qTot mb.qTot
      xPO0 (cLen(Rp'.handlePost)) (35 * Rp'.handlePost.cost + eX(Rp'.handlePost) (QEnv s t))
      (bhQueryTD mb.w mb.nIO) (guardedTSO mb.nIO) mb.S_R (ccOf(Rp'.handlePost, pcO))
        (hgO.1 _ _ _) Rp'.handlePost hm
      (prep.hPkg.postSer m t s hlen hm hR2) ⟨mb.hw0, hFit hB_o⟩ hLO hDeltaO (InvN_mono_Δ prep.hDeltaLe hI2)
      (prep.hInOK hlen) (hTD_mono hlen) hB_o
    have hrcO : rc0.post = compHandlePC mb.S mb.ℓ mb.w Pt mb.hw4 FB (cReq(Rp'.handlePost)) xPO0
        (cLen(Rp'.handlePost)) (guardedTDS mb.w mb.nIO) (guardedTSO mb.nIO) 3 := rfl
    have hprog_o : cpOf(rc0.post, Rp'.handlePost) = cpOf(pcO, Rp'.handlePost) :=
      (congrArg (fun pc => cpOf(pc, Rp'.handlePost)) hrcO).trans
        (cp_handle_tD_eq mb.hw4 FB _ xPO0 _ _ _ _ 3 _ _ Rp'.handlePost)
    rw [hprog_o] at hmem
    exact hDS.phaseProg_touched_where mb.P_wire hgO le_rfl fuel (hFE ▸ hfO_w m t s hlen hm hR2) hsnap (hPackSR hlen) hmem
  · intro m snap s bOut x₂ hm hI2 hR2 hsnap fuel _ _ hmem
    have hB_f : HB + (mb.qTot + mb.qTot + 2) * Δ0 +
        (compNatTDF mb.w + (35 * Rp'.finish.cost + eX(Rp'.finish) (.cons s (.cons bOut (.cons x₂ .nil))))) + compNatTSF ≤ mb.S_R :=
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (prep.hPkg.finX m s bOut x₂ hm hR2) _) _) _) _).trans hFin_le
    exact (compFin2_dsFin_touched_add mb.hw0 mN qcs.A FB HB 3 (cReq(Rp'.finish)) Δ0 mb.qTot mb.qTot xF0
      (cLen(Rp'.finish)) (35 * Rp'.finish.cost + eX(Rp'.finish) (.cons s (.cons bOut (.cons x₂ .nil))))
        (compNatTDF mb.w) compNatTSF mb.S_R
      (ccOf(Rp'.finish, rc0.fin)) (hgF.1 _ _ _) Rp'.finish mb.ws.cAOut mb.ws.cIn₂ mb.ws.cOut rfl rfl rfl hm (hFit hB_f)
      hLF (by decide) le_rfl (by decide) hI2 (prep.hInOK (prep.hBoolLen.2.2 bOut x₂)) hB_f).phaseProg_touched_where
      mb.P_wire hgF le_rfl fuel (hFE ▸ hfF m s bOut x₂ hm hR2) hsnap (hPackSR (prep.hBoolLen.2.2 bOut x₂)) hmem

private theorem build_prefix_sim
    (prep : PrefixBuildPrep mb k B_orig cXF MO twoOps qcs Rp' rc Reach1 ReachP Reach2) (a₁ b₁ a₂ b₂ : ℕ)
    (ha₁ : a₁ = phaseFuel 35 rc.pre Rp'.handlePre) (ha₂ : a₂ = phaseFuel 35 rc.post Rp'.handlePost)
    (hb₁ : b₁ = rc.pre.tPre + mb.roB + rc.pre.tSuf + 1) (hb₂ : b₂ = rc.post.tPre + mb.roB + rc.post.tSuf + 1) :
    PrefixRed2SimHyp (mb.ctx B_orig MO twoOps qcs Rp' rc a₁ b₁ a₂ b₂ Reach1 ReachP Reach2) := by
  let FB := mb.FB; let HB := mb.HB; let rc0 := mb.rc0 Rp' twoOps qcs B_orig cXF MO
  let fP := fun t => min a₁ (if mb.ws.game.kind t = 0 then a₁ else b₁)
  let fO := fun t => min a₂ (if mb.ws.game.kind t = 0 then a₂ else b₂)
  obtain ⟨hLI, hLP, hLC, hLR, hLO, hLF⟩ := prep.hLay
  obtain ⟨hB_i, hB_c, hB_r, hB_p, hB_o, hFin_le⟩ := prep.hB_bounds
  obtain ⟨hgI, hgP, hgC, hgR, hgO, hgF⟩ := prep.hg
  have hrc := prep.hrc; have hq2 : mb.qTot + mb.qTot + 1 = 2 * mb.qTot + 1 := by omega
  have hW_of : ∀ tS, Hmax HB Δt0 (mb.qTot + mb.qTot + 1) + tS ≤ mb.S_R →
      NatWidthOK mb.w HB Δ0 (mb.qTot + mb.qTot + 1) tS := fun _ hB =>
    ⟨mb.hw0, lt_of_le_of_lt ((Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ prep.hDeltaLe) _) _).trans hB) prep.hFitsSR⟩
  have mkFLe : ∀ {u} (pc : PhaseCode) (_ : pc.xMax = xPO0) (cm : Comp (aPO(mb.ℓ, Pt)) mb.J [Rp'.σ, mb.Cd.Q] u)
      (Rch : ℕ → Rp'.σ.denote → Prop), (∀ m t s, (bEnc t).length ≤ mb.nIO → m < mb.qTot → Rch (m + 1) s → eX(cm) (QEnv s t) ≤ xPO0) →
      (∀ s sec, compCostAtL cm (QEnv s (RoQ sec)) ≤ 122 * 1690) →
      (∀ s sec, eX(cm) (QEnv s (RoQ sec)) ≤ 98 * (bEnc (RoQ (S := mb.S) (ℓ := mb.ℓ) sec)).length + 10 * mb.w + 1600000) →
      ∀ m t s, (bEnc t).length ≤ mb.nIO → m < mb.qTot → Rch (m + 1) s →
        pc.tPre + (35 * compCostAtL cm (QEnv s t) + eX(cm) (QEnv s t)) + pc.tSuf + 1 ≤
          min (phaseFuel 35 pc cm) (if mb.ws.game.kind t = 0 then phaseFuel 35 pc cm else pc.tPre + mb.roB + pc.tSuf + 1) :=
    fun pc hxMax cm Rch hXL hRoC hRoX m t s ht hm hR => by
      have ha_ge : pc.tPre + (35 * compCostAtL cm (QEnv s t) + eX(cm) (QEnv s t)) + pc.tSuf + 1 ≤ phaseFuel 35 pc cm := by
        have := compCostAtL_le_cost cm (QEnv s t); have := hXL m t s ht hm hR
        change _ ≤ pc.tPre + (35 * cm.cost + pc.xMax) + pc.tSuf + 1; rw [hxMax]; linarith
      refine le_min ha_ge ?_
      rcases bhQueryKind_eq_zero_or_roQuery t with hk0 | ⟨sec, rfl⟩
      · rw [show mb.ws.game.kind t = 0 by change (bhQueryKind t).val = 0; rw [hk0]; rfl]; simpa using ha_ge
      · rw [show mb.ws.game.kind (RoQ sec) = 1 from rfl]; simp only [Nat.one_ne_zero, ↓reduceIte]
        have := hRoC s sec
        have := hRoX s sec; have := Nat.mul_le_mul_left 98 ht; dsimp only [MasterBase.roB, MasterBase.roXCap]; linarith
  have hfP_le : ∀ m t s, (bEnc t).length ≤ mb.nIO → m < mb.qTot → Reach1 (m + 1) s →
      rc.pre.tPre + (35 * compCostAtL Rp'.handlePre (QEnv s t) + eX(Rp'.handlePre) (QEnv s t)) + rc.pre.tSuf + 1 ≤ fP t := by
    rw [show fP = fun t => min (phaseFuel 35 rc.pre Rp'.handlePre) (if mb.ws.game.kind t = 0 then phaseFuel 35 rc.pre Rp'.handlePre else
      rc.pre.tPre + mb.roB + rc.pre.tSuf + 1) by rw [← ha₁, ← hb₁]]
    exact mkFLe rc.pre (by rw [hrc]; rfl) Rp'.handlePre Reach1 prep.hXS1_le
      (fun s sec => (prep.hPkg.roCost s sec).1) (fun s sec => (prep.hPkg.roX s sec).1)
  have hfO_le : ∀ m t s, (bEnc t).length ≤ mb.nIO → m < mb.qTot → Reach2 (m + 1) s →
      rc.post.tPre + (35 * compCostAtL Rp'.handlePost (QEnv s t) + eX(Rp'.handlePost) (QEnv s t)) + rc.post.tSuf + 1 ≤ fO t := by
    rw [show fO = fun t => min (phaseFuel 35 rc.post Rp'.handlePost) (if mb.ws.game.kind t = 0 then phaseFuel 35 rc.post Rp'.handlePost else
      rc.post.tPre + mb.roB + rc.post.tSuf + 1) by rw [← ha₂, ← hb₂]]
    exact mkFLe rc.post (by rw [hrc]; rfl) Rp'.handlePost Reach2 prep.hXS2_le
      (fun s sec => (prep.hPkg.roCost s sec).2) (fun s sec => (prep.hPkg.roX s sec).2)
  have hTdTight : ∀ {t : mb.BhD}, (bEnc t).length ≤ mb.nIO → bhQueryTightTD mb.w
    ((bhGame mb.S mb.ℓ).encQ t).length ≤ guardedTDS mb.w mb.nIO :=
    fun ht => by have ht' : ((bhGame mb.S mb.ℓ).encQ _).length ≤ mb.nIO := ht; dsimp only [guardedTDS, bhQueryTightTD]; linarith [ht']
  exact
    { xb6 := prep.hXB, room := prep.hRoom
      hfP := fun t _ => by dsimp only [PrefixDriverCtx.fP, MasterBase.ctx]; rw [ha₁]; exact
        (prefixRC2_stepFuel_bounds mb.S mb.ℓ mb.w rc.pre rc.post Rp'.handlePre Rp'.handlePost b₁ b₂ t).1
      hfO := fun t _ => by dsimp only [PrefixDriverCtx.fO, MasterBase.ctx]; rw [ha₂]; exact
        (prefixRC2_stepFuel_bounds mb.S mb.ℓ mb.w rc.pre rc.post Rp'.handlePre Rp'.handlePost b₁ b₂ t).2
      dsInit := by
        unfold_sim_ctx; rw [hrc, sEnc_eq_aEnc mb.ℓ Pt]
        exact compInit_dsInit (I := mb.J) (σ := Rp'.σ) mb.hw0 mN FB HB 3 (cReq(Rp'.init)) Δ0
          (mb.qTot + mb.qTot + 1) 0 (cLen(Rp'.init)) (35 * Rp'.init.cost + 0) (compNatTDI mb.w) compNatTSI
          (ccOf(Rp'.init, rc0.init)) (hgI.1 _ _ _) mb.ws.cIn₁ mb.ws.cAIn rfl rfl
            (hW_of _ (hq2.symm ▸ hB_i)) hLI prep.hDelta4.1 le_rfl (by decide)
      dsPre := fun m t snap s ht hm hI1 hR1 => by
        refine ⟨hfP_le m t s ht hm hR1, ?_⟩; unfold_sim_ctx; rw [hrc]
        exact compPreSaveQ_dsPre_tight_strong_w mb.hw4 mN qcs.A Rp' PausedT
          (BhAnsOK mb.w mb.S mb.ℓ) FB HB 3 (cReq(Rp'.handlePre))
          Δ0 mb.qTot mb.qTot xPO0 (cLen(Rp'.handlePre))
            (35 * compCostAtL Rp'.handlePre (QEnv s t) + eX(Rp'.handlePre) (QEnv s t))
          (guardedTDS mb.w mb.nIO) (guardedTSP mb.nIO) (ccOf(Rp'.handlePre, rc0.pre)) (hgP.1 _ _ _) hm
          (fun r s' hr => ⟨preSum_inl_time_le_guardedTSP_w t r (prep.hPkg.preAns m t s ht hm hR1 r s' hr).1, prep.hPkg.preAns m t s ht hm hR1 r s' hr⟩)
          (fun ch pv s' hr => prep.hPkg.prePause m t s ht hm hR1 ch pv s' hr)
            ((by decide : 37250 ≤ 9000000).trans (Nat.le_add_left _ _))
          (hW_of _ hB_p) hLP (by decide)
          (by have := compCostAtL_le_cost Rp'.handlePre (QEnv s t); have := le_max_left Rp'.handlePre.cost Rp'.handlePost.cost
              have := prep.hXS1_le m t s ht hm hR1
              dsimp only [guardedTDS, MasterBase.Δ, MasterBase.xPO] at *; linarith)
          hI1 (prep.hInOK ht) (hTdTight ht)
      dsCD := fun m snap s bOut hm hI1 _ => by
        unfold_sim_ctx; rw [hrc, sEnc_eq_aEnc mb.ℓ Pt]
        refine desSerOKG_mono_gsupp (compCd_dsCD_touched mb.hw0 mN qcs.A FB HB 3 (cReq(Rp'.chDone)) Δ0 mb.qTot mb.qTot 250000
          (cLen(Rp'.chDone)) (35 * Rp'.chDone.cost + 250000) (compNatTDC mb.w) compNatTSC
            (Hmax HB Δ0 (mb.qTot + mb.qTot + 1) + compNatTSC)
          (ccOf(Rp'.chDone, rc0.cd)) (hgC.1 _ _ _) Rp'.chDone mb.ws.cAOut mb.ws.cCh rfl rfl hm
            (hW_of _ hB_c) hLC prep.hDelta4.2.2.1
          le_rfl (by decide) hI1 (prep.hInOK (prep.hBoolLen.1 bOut)) le_rfl).toDesSerOKG fun ch _ _ h =>
            ⟨⟨[], h.1.2.2.1⟩, h.1.2.2.2, h.2⟩
      dsRes := fun snap pv s t y hpau _ hIP hRP => by
        unfold_sim_ctx; rw [hrc, sEnc_eq_aEnc mb.ℓ Pt]
        exact desSerOKG_mono_gsupp (compResPair_dsRes_strong mb.hw0 mN qcs.A FB HB 4 (cReq(Rp'.resume)) Δ0 mb.qTot mb.qTot 0
          (cLen(Rp'.resume)) (35 * Rp'.resume.cost + 0) (compNatTDR mb.w) guardedTSR
            (ccOf(Rp'.resume, rc0.res)) (hgR.1 _ _ _) Rp'.resume mb.ws.cIn₂ rfl
          (prep.hResSerA t pv s y hpau hRP) (hW_of _ hB_r) hLR (by decide) prep.hDelta4.2.2.2 le_rfl hIP
            (prep.hInOK (prep.hBoolLen.2.1 y)))
          fun v hv _ ⟨⟨hEnc, _, hDec⟩, hI2⟩ =>
            ⟨hDec.symm ▸ hEnc, hDec, prep.hPkg.resAns t pv s y hpau hRP v hv, hI2⟩
      dsPost := fun m t snap s ht hm hI2 hR2 => by
        refine ⟨hfO_le m t s ht hm hR2, ?_⟩; unfold_sim_ctx; rw [hrc, sEnc_eq_aEnc mb.ℓ Pt]
        exact compHandle_dsPost_tight mb.hw4 mN qcs.A FB HB 3 (cReq(Rp'.handlePost)) Δ0 mb.qTot mb.qTot xPO0
          (cLen(Rp'.handlePost)) (35 * compCostAtL Rp'.handlePost (QEnv s t) + eX(Rp'.handlePost) (QEnv s t)) (guardedTDS mb.w mb.nIO) (guardedTSO mb.nIO)
          (ccOf(Rp'.handlePost, rc0.post)) (hgO.1 _ _ _) Rp'.handlePost hm
            (prep.hPkg.postSer m t s ht hm hR2) (hW_of _ hB_o) hLO
          (by have := compCostAtL_le_cost Rp'.handlePost (QEnv s t); have := le_max_right Rp'.handlePre.cost Rp'.handlePost.cost
              have := prep.hXS2_le m t s ht hm hR2
              dsimp only [guardedTDS, MasterBase.Δ, MasterBase.xPO] at *; linarith)
          hI2 (prep.hInOK ht) (hTdTight ht)
      dsFin := fun m snap s bOut y hm hI2 _ => by
        unfold_sim_ctx; rw [hrc, sEnc_eq_aEnc mb.ℓ Pt]
        exact desSerOKG_mono_gsupp (compFin2_dsFin_touched_add mb.hw0 mN qcs.A FB HB 3 (cReq(Rp'.finish)) Δ0 mb.qTot mb.qTot xF0
          (cLen(Rp'.finish)) (35 * Rp'.finish.cost + xF0) (compNatTDF mb.w) compNatTSF mb.S_R
            (ccOf(Rp'.finish, rc0.fin)) (hgF.1 _ _ _)
          Rp'.finish mb.ws.cAOut mb.ws.cIn₂ mb.ws.cOut rfl rfl rfl hm (lt_of_le_of_lt hFin_le prep.hFitsSR) hLF
          (by decide) le_rfl (by decide) hI2 (prep.hInOK (prep.hBoolLen.2.2 bOut y)) hFin_le).toDesSerOKG fun o _ _ h =>
            ⟨⟨[], h.2.2.1⟩, h.2.2.2⟩ }

private theorem build_prefix_halt
    (prep : PrefixBuildPrep mb k B_orig cXF MO twoOps qcs Rp' rc Reach1 ReachP Reach2) (a₁ b₁ a₂ b₂ : ℕ)
    (hSim : PrefixRed2SimHyp (mb.ctx B_orig MO twoOps qcs Rp' rc a₁ b₁ a₂ b₂ Reach1 ReachP Reach2)) :
    PrefixRed2HaltHyp (mb.ctx B_orig MO twoOps qcs Rp' rc a₁ b₁ a₂ b₂ Reach1 ReachP Reach2) := by
  let qPreK : Fin 2 → ℕ := fun i => if i.val = 0 then Rp'.handlePre.cost else min Rp'.handlePre.cost (122 * 1690)
  let qPostK : Fin 2 → ℕ := fun i =>
    if i.val = 0 then Rp'.handlePost.cost else min Rp'.handlePost.cost (122 * 1690)
  have hPtEq := (ptWidth_eq_and_le mb.hPtW).1
  have hnAns_le : mb.nAns ≤ mb.nIO := by dsimp only [MasterBase.nAns, MasterBase.nIO, sessionIOBound]; omega
  obtain ⟨hXBI, hXBP, hXBC, hXBR, hXBO, hXBF⟩ := prep.hXB
  have hTch6 := prefixWords_touched6_at_w mb prep
  have hqc_cl : QueryCodeCleanOn (O := aPO(mb.ℓ, Pt)) mb.P_wire mb.w mN
    (aEnc mb.ℓ Pt) qcs.A 35 e2eActiveTag qcs.qc := by
    rw [prep.hqcs]; exact prefixLiftQC_cleanOn mb.hw4 hnAns_le mb.hLaw hPtEq
  have hqc_can : ∀ Q, QueryCodeCanonOn (O := aPO(mb.ℓ, Pt)) mb.P_wire Q
    (prefixLiftExactBuf mb.MP mb.hw0 Q) mb.w (aEnc mb.ℓ Pt) qcs.A 35 e2eActiveTag qcs.qc :=
    fun Q => by rw [prep.hqcs]; exact prefixLiftQC_canonOn mb.hw4 mb.hLaw hPtEq Q
  have hqCaps_gen : Rp'.init.cost ≤ Rp'.init.cost ∧ Rp'.chDone.cost ≤ Rp'.chDone.cost ∧ Rp'.resume.cost ≤ Rp'.resume.cost ∧ Rp'.finish.cost ≤ Rp'.finish.cost ∧
      (∀ (s : Rp'.σ.denote) (t : mb.BhD) (ki : Fin 2), mb.ws.game.kind t = ki.val →
        compCostAtL Rp'.handlePre (QEnv s t) ≤ qPreK ki ∧
        compCostAtL Rp'.handlePost (QEnv s t) ≤ qPostK ki) := by
    refine ⟨le_rfl, le_rfl, le_rfl, le_rfl, fun s t ki hki => ?_⟩
    have hcP := compCostAtL_le_cost Rp'.handlePre (QEnv s t)
    have hcO := compCostAtL_le_cost Rp'.handlePost (QEnv s t)
    rcases bhQueryKind_eq_zero_or_roQuery t with hk0 | ⟨sec, rfl⟩
    · have hk0' : ki.val = 0 := by rw [← hki]; change (bhQueryKind t).val = 0; rw [hk0]; rfl
      simp only [qPreK, qPostK, hk0', ↓reduceIte]; exact ⟨hcP, hcO⟩
    · have hk1 : ki.val ≠ 0 := by rw [← hki]; exact show (1 : ℕ) ≠ 0 by decide
      simp only [qPreK, qPostK, hk1, ↓reduceIte]
      exact ⟨le_min hcP (prep.hPkg.roCost s sec).1, le_min hcO (prep.hPkg.roCost s sec).2⟩
  have ⟨hfI, hfP, hfC, hfR, hfO, hfF⟩ := prep.hPkg.fits
  have ⟨hR_i, hR_p, hR_c, hR_r, hR_o⟩ := prep.hPkg.reach
  exact phases_halt_of_desSerOK_and_touched_gen mb.S mb.ℓ mb.MP mb.w mb.nAns mb.nIO mb.qTot mb.S_R mb.hWin hnAns_le
    (by dsimp only [MasterBase.nAns, sessionGameAnsBound, CryptoVerification.E2E.Abstract.sessionAnsSlack]; omega)
    mb.hPtW mb.hP mb.hSpqr twoOps qcs (by rw [prep.hqcs]; rfl) hqc_cl hqc_can Rp' prep.hOps prep.hAct prep.hPkg.pow8
    rc a₁ b₁ a₂ b₂ Rp'.init.cost Rp'.chDone.cost Rp'.resume.cost Rp'.finish.cost qPreK qPostK
    PausedT (mb.Inv1 Rp' B_orig MO) (mb.InvP Rp' B_orig MO) (mb.Inv2 Rp' B_orig MO) Reach1 ReachP Reach2
    (eX(Rp'.init)) (eX(Rp'.handlePre)) (eX(Rp'.chDone)) (eX(Rp'.resume)) (eX(Rp'.handlePost)) (eX(Rp'.finish))
    (fun t => min a₁ (if mb.ws.game.kind t = 0 then a₁ else b₁))
      (fun t => min a₂ (if mb.ws.game.kind t = 0 then a₂ else b₂))
    hSim.room ⟨hXBI, by rw [prep.hrc]; exact prep.hPkg.initCdResX.1, hXBP, hXBC, hXBR, hXBO, hXBF⟩
    ⟨fun _ _ s bOut _ _ _ => by rw [prep.hrc]; exact prep.hPkg.initCdResX.2.1 s bOut,
     fun _ _ pv s y _ _ _ _ => by rw [prep.hrc]; exact prep.hPkg.initCdResX.2.2 s pv y,
     fun m _ s bOut y hm _ hR2 => by rw [prep.hrc]; exact prep.hPkg.finX m s bOut y hm hR2⟩
    ⟨hfI, fun m t _ s ht hm _ hR1 => hfP m t s ht hm hR1, fun m _ s bOut hm _ hR1 => hfC m s bOut hm hR1,
     fun t _ pv s y hp ht _ hRP => hfR t pv s y hp ht hRP, fun m t _ s ht hm _ hR2 => hfO m t s ht hm hR2,
     fun m _ s bOut y hm _ hR2 => hfF m s bOut y hm hR2⟩
    hqCaps_gen ⟨hSim.hfP, hSim.hfO⟩ (fun _ t _ s _ _ _ _ => prep.hPkg.qfit12.1 t s)
      (fun _ t _ s ht _ _ _ => prep.hPkg.qfit12.2 t s ht)
    ⟨hR_i, fun m t s ht hm hR1 => ⟨fun r s' hr => hR_p m s hm hR1 t ht (.inl (r, s')) hr,
       fun ch pv s' hr => hR_p m s hm hR1 t ht (.inr (ch, pv, s')) hr⟩,
     fun m s _ hm hR1 _ _ => hR_c m s hm hR1, fun t pv s y hp ht hRP z hz => hR_r t pv s hp ht hRP y z hz,
     fun m t s ht hm hR2 z hz => hR_o m s hm hR2 t ht z hz⟩
    (by obtain ⟨c0, tP, tS, hw, gP, gS, hb, PreS, h1, h2, h3, h4, h5, h6, h7⟩ := hSim.dsInit
        exact ⟨c0, tP, tS, hw, gP, gS, hb, PreS, h1, h2, h3, h4, h5, h6,
          fun tm htm v c' hpc hfd => let ⟨p1, p2, p3, _, hI1⟩ := h7 tm htm v c' hpc hfd; ⟨p1, p2, p3, ⟨(), _, rfl⟩, hI1⟩⟩)
    (fun m t snap s ht hm hI1 hR1 => by
      obtain ⟨hfle, hds⟩ := hSim.dsPre m t snap s ht hm hI1 hR1
      refine ⟨hfle, desSerOKG_mono_gsupp hds fun v _ _ hRel => ?_⟩
      rcases v with ⟨r, s'⟩ | ⟨c0, pv, s'⟩
      · obtain ⟨resp, hp1, hEnc, hDec, hAns, hI1'⟩ := hRel
        have h0 := encode_bhG_range_le_of_shortAnsAt t (mb.Cd.rdec t r) hAns.1
        rw [← hDec, ← hEnc] at h0; exact ⟨resp, hp1, hEnc, h0, hI1'⟩
      · obtain ⟨hpau, chBits, hp1, _, hdec, _, hIP⟩ := hRel; exact ⟨hpau, chBits, hp1, ⟨c0, [], hdec⟩, hIP⟩)
    (fun m snap s bOut hm hI1 hR1 => desSerOKG_mono_gsupp (hSim.dsCD m snap s bOut hm hI1 hR1) fun ch _ _ h => ⟨⟨ch, h.1⟩, h.2.2⟩)
    (fun snap pv s t y hp ht hIP hRP => desSerOKG_mono_gsupp (hSim.dsRes snap pv s t y hp ht hIP hRP) fun _ _ _ h =>
        ⟨h.1, by have h0 := encode_bhG_range_le_of_shortAnsAt t _ h.2.2.1.1; rwa [← h.2.1, ← h.1] at h0, h.2.2.2⟩)
    (fun m t snap s ht hm hI2 hR2 => by
      obtain ⟨hfle, hds⟩ := hSim.dsPost m t snap s ht hm hI2 hR2
      have hEnvFit : EnvFitsW mb.w (sE(mb.ℓ, Pt)) (QEnv (w := mb.w) s t) := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hFP, _, _⟩ := hds; exact hFP.2.2.2.2.2.2
      refine ⟨hfle, desSerOKG_mono_gsupp hds fun z hz _ h => ⟨h.1, fun hDI => ?_, h.2.2⟩⟩
      have hVFit := compFitsW_val mb.w (aEnc mb.ℓ Pt) qcs.A
        Rp'.handlePost _ (sEnc_eq_aEnc mb.ℓ Pt ▸ hEnvFit) (sEnc_eq_aEnc mb.ℓ Pt ▸ hfO m t s ht hm hR2) z hz
      have h0 := encode_rdec_dlIj_le_of_valFitsW mb.hWin.2 t hDI z.1 hVFit.1
      dsimp only at h; rwa [← h.2.1, ← h.1] at h0)
    (fun m snap s bOut y hm hI2 hR2 => desSerOKG_mono_gsupp (hSim.dsFin m snap s bOut y hm hI2 hR2) fun o _ _ h => ⟨o, h.1⟩)
    hTch6

end MasterBuildFromPrep

end MasterBuild

private theorem qLe6_of_withKindFuels2 {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    (E : ExtCode (aPO(ℓ, Pt))) (EC : ExtCodeC (aPO(ℓ, Pt)) (PIf ℓ Pt MP w hw0))
    (Rp' : PRed2 S ℓ Pt MP w hw0) (rc : RedCode2) {a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : a₁ = phaseFuel 35 rc.pre Rp'.handlePre) (ha₂ : a₂ = phaseFuel 35 rc.post Rp'.handlePost)
    (hb₁ : 122 * 1690 ≤ b₁) (hb₂ : 122 * 1690 ≤ b₂) :
    let R := withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂]
    let qPreK : Fin 2 → ℕ := fun i => if i.val = 0 then Rp'.handlePre.cost else min Rp'.handlePre.cost (122 * 1690)
    let qPostK : Fin 2 → ℕ := fun i =>
      if i.val = 0 then Rp'.handlePost.cost else min Rp'.handlePost.cost (122 * 1690)
    Rp'.init.cost ≤ R.tInit ∧
    (∀ gq : (BhG S ℓ).Domain, qPreK (bhQueryKind gq) ≤ stepFuel w R.tPre R.tPreK (prefixWire S ℓ Pt).game gq) ∧
    Rp'.chDone.cost ≤ R.tCD ∧ Rp'.resume.cost ≤ R.tRes ∧
    (∀ gq : (BhG S ℓ).Domain, qPostK (bhQueryKind gq) ≤ stepFuel w R.tPost R.tPostK (prefixWire S ℓ Pt).game gq) ∧
    Rp'.finish.cost ≤ R.tFin := by
  subst ha₁ ha₂; intro R qPreK qPostK
  have hCL : ∀ {Γ u} (pc : PhaseCode) (c0 : Comp (aPO(ℓ, Pt)) (PIf ℓ Pt MP w hw0) Γ u),
      c0.cost ≤ phaseFuel 35 pc c0 := fun pc c0 => by unfold phaseFuel; omega
  have hStep : ∀ (a b c : ℕ) (gq : (BhG S ℓ).Domain), c ≤ a → 122 * 1690 ≤ b →
      (if (bhQueryKind gq).val = 0 then c else min c (122 * 1690)) ≤
        stepFuel w a [a, b] (prefixWire S ℓ Pt).game gq := fun a b c gq hca h122 => by
    unfold stepFuel
    rcases bhQueryKind_eq_zero_or_roQuery gq with hk0 | ⟨sec, rfl⟩
    · have hv : (bhQueryKind gq).val = 0 := by rw [hk0]; rfl
      have hgv : (prefixWire S ℓ Pt).game.kind gq = 0 := hv
      simp only [hv, hgv, ↓reduceIte, List.getD_cons_zero]
      exact le_min hca (hca.trans (Nat.le_add_right _ _))
    · simp only [show (bhQueryKind (RoQ (S := S) (ℓ := ℓ) sec)).val = 1 from rfl,
        show (prefixWire S ℓ Pt).game.kind (RoQ sec) = 1 from rfl,
        Nat.one_ne_zero, ↓reduceIte, List.getD_cons_succ, List.getD_cons_zero]
      exact le_min ((Nat.min_le_left _ _).trans hca) ((Nat.min_le_right _ _).trans (h122.trans (Nat.le_add_right _ _)))
  exact ⟨hCL rc.init Rp'.init, fun gq => hStep _ b₁ Rp'.handlePre.cost gq (hCL rc.pre Rp'.handlePre) hb₁,
    hCL rc.cd Rp'.chDone, hCL rc.res Rp'.resume,
    fun gq => hStep _ b₂ Rp'.handlePost.cost gq (hCL rc.post Rp'.handlePost) hb₂, hCL rc.fin Rp'.finish⟩

/-- Opaque end-to-end build+drive barrier keeping `rc`, `prep`, `hSim`, `hHalt`, `ctx` out of the master closer. -/
private theorem master_build_and_drive {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (mb : MasterBase Pt) {k : ℕ} (hk : k < mb.qStart)
    (hW : mb.WOK) (B_orig cXF MO : ℕ) (hB_65k : 35 * 245 + 2 * B_orig + cXF ≤ 65536)
    (twoOps : mb.TwoTy)
    (htwoOps : twoOps = compTwoOpsInst mb.ℓ Pt mb.w mb.hWin)
    (qcs : mb.QcsTy) (hqcs : qcs = mb.qcs0)
    (Rp' : mb.RpTy) (hRpEq : Rp' = mb.RpG k)
    (hCostL_U : Rp'.totalCost mb.qTot ≤ 123 * mb.cU) (hqMO : mb.qTot * MO ≤ mb.cU)
    (hCostO_K : mb.counts 0 * MO ≤ 2 * mb.cK)
    (rc : RedCode2) (hrc : rc = mb.rc0 Rp' twoOps qcs B_orig cXF MO)
    (hOps : Red2Ops (OpCap mb.ℓ Pt) Rp') (hAct : RedQueriesIn2 e2eActiveTag Rp')
    (Reach1 : ℕ → Rp'.σ.denote → Prop)
    (ReachP : mb.BhD → Rp'.π.denote → Rp'.σ.denote → Prop)
    (Reach2 : ℕ → Rp'.σ.denote → Prop)
    (hPkg : GuardedRpPkg mb.S mb.ℓ mb.MP mb.w mb.qTot mb.nIO mb.hw0 qcs.A (mb.E twoOps) (mb.EC qcs)
      (mb.xPO B_orig MO) (mb.xF cXF) Rp' Reach1 ReachP Reach2)
    (a₁ b₁ a₂ b₂ : ℕ)
    (ha₁ : a₁ = phaseFuel 35 rc.pre Rp'.handlePre) (ha₂ : a₂ = phaseFuel 35 rc.post Rp'.handlePost)
    (hb₁ : b₁ = rc.pre.tPre + mb.roB + rc.pre.tSuf + 1) (hb₂ : b₂ = rc.post.tPre + mb.roB + rc.post.tSuf + 1) :
    let c := mb.ctx B_orig MO twoOps qcs Rp' rc a₁ b₁ a₂ b₂ Reach1 ReachP Reach2
    let Q_in : mb.BhD → Prop := fun t => (bEnc t).length ≤ mb.nIO
    let RelM := MidRelQPausedT Rp' Q_in PausedT
      (fun snap s => c.Inv2 mb.qTot snap s ∧ Reach2 mb.qTot s)
      (fun t snap pv s => c.InvP t snap pv s ∧ ReachP t pv s)
    let W_R_exec := mb.counts 0 * (mb.xPO B_orig MO / 64) + mb.counts 1 * (mb.roXCap / 64) + 3906 + mb.xF cXF / 64
    RAMStage1ChainHonestRespPred mb.ws c.R mb.w mN 2 mb.qTot mb.qTot mb.counts mb.nIO
      (BhAnsOK mb.w mb.S mb.ℓ) (fun _ => True) (fun _ _ => True)
      (MPrimSessHonest mb.ℓ) (MPrimSessHonest mb.ℓ) (fun _ => True) ∧
    PrefixChainHonestPauseOK (Pt := Pt) mb.S mb.ℓ mb.w mb.nIO mb.qTot c.R ∧
    (∀ (Adv : Unit → OracleComp (unifSpec + BhG mb.S mb.ℓ) Bool), (∀ a, AllGameQueries Q_in (Adv a)) →
      Coup (fun p q => p.1 = q.1 ∧ RelM p.2 q.2)
        (simulateQ (liftImpl (implA c.J qcs.A))
          (c.R.eval1Kernel mb.w mN c.WSB Adv () mb.qTot))
        (simulateQ (liftImpl (implA c.J qcs.A)) (wireEval1 Rp' Adv () mb.qTot false))) ∧
    (∀ mid m, RelM mid m → ∀ y : Bool,
      simulateQ (implA c.J qcs.A)
        (c.R.eval2Kernel mb.w mN c.WSB mid y mb.qTot) =
      simulateQ (implA c.J qcs.A) (wireEval2 Rp' m y mb.qTot false)) ∧
    PrefixChainWithin (Pt := Pt) mb.S mb.ℓ mb.w mb.nIO mb.nAns mb.qTot mb.qTot (mb.counts 0)
      (mb.counts 1) W_R_exec c.R ∧
    PrefixCountChainWithin (Pt := Pt) mb.S mb.ℓ mb.w mb.nIO mb.nAns mb.qTot mb.qTot (mb.counts 0)
      (mb.counts 1) (2 * mb.cMin) c.R ∧
    RAMStage1ChainHaltsOrAbortByKind mb.ws c.R mb.w mN 2 mb.qTot mb.qTot mb.counts
      Rp'.init.cost Rp'.chDone.cost Rp'.resume.cost Rp'.finish.cost c.qPreK c.qPostK mb.nIO mb.nIO
      mb.S_R c.ansChal c.ansChal (fun _ => True) (flatPrefixQBufOK1 Pt mb.ℓ) (flatPrefixQBufOK2 Pt mb.ℓ mb.nIO) ∧
    Nonempty (PrefixFlatPhasePack (Pt := Pt) mb.S mb.ℓ mb.w mb.nIO mb.nAns mb.qTot mb.S_R (2 * mb.cMin) W_R_exec mb.counts c.R) := by
  let ctx := mb.ctx B_orig MO twoOps qcs Rp' rc a₁ b₁ a₂ b₂ Reach1 ReachP Reach2
  have hPrep := mkPrefixBuildPrep mb hk hW B_orig cXF MO hB_65k twoOps htwoOps qcs hqcs Rp' hRpEq
    hCostL_U hqMO hCostO_K rc hrc hOps hAct Reach1 ReachP Reach2 hPkg
  have hSim_rp := build_prefix_sim mb hPrep a₁ b₁ a₂ b₂ ha₁ ha₂ hb₁ hb₂
  have hHalt := build_prefix_halt mb hPrep a₁ b₁ a₂ b₂ hSim_rp
  have hPtEq := (ptWidth_eq_and_le mb.hPtW).1
  have hnAns_le : mb.nAns ≤ mb.nIO := by dsimp only [MasterBase.nAns, MasterBase.nIO, sessionIOBound]; omega
  have hrc_x : ctx.rc.init.xMax = 0 ∧ ctx.rc.cd.xMax = 250000 ∧ ctx.rc.res.xMax = 0 ∧ ctx.rc.fin.xMax = mb.xF cXF := by
    dsimp only [ctx]; rw [hrc]; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hChainHonest, hHonestPause, hK1, hK2⟩ :=
    guarded_honest_kernels_and_pause_of_simHalt ctx (counts := mb.counts)
      mb.hWin.1 mb.hWin.2 hOps hAct (extraTblOfTwoOps_ok twoOps) qcs.qc_ok
      (qcs.honest_to_A_sessionIO mb.hw0) hrc_x hPkg hSim_rp
  have hQLe6 := qLe6_of_withKindFuels2 (mb.E twoOps) (mb.EC qcs) Rp' rc
    (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂) ha₁ ha₂
    (by dsimp only [MasterBase.roB, MasterBase.roXCap] at hb₁; omega)
    (by dsimp only [MasterBase.roB, MasterBase.roXCap] at hb₂; omega)
  obtain ⟨hChainWords, hCountChain, hChainFlat, hPack⟩ :=
    prefixWords_counts_flatPack_of_simHalt ctx mb.qep mb.b mb.qStart mb.qs hk rfl mb.hWin.1
      mb.hWin.2 hnAns_le mb.hLaw hPtEq (by dsimp only [ctx]; rw [hqcs]; rfl)
      (by dsimp only [ctx]; rw [hqcs]; rfl) hRpEq hOps hAct (extraTblOfTwoOps_ok twoOps)
      (mb.xPO B_orig MO) (mb.xF cXF) hrc_x hPrep.hXS1_le hPrep.hXS2_le
      hPrep.hBoolLen.1 hPrep.hBoolLen.2.1 hPkg hSim_rp hHalt hQLe6
  exact ⟨hChainHonest, hHonestPause, hK1, hK2, hChainWords, hCountChain, hChainFlat, hPack⟩

/-- **Flat-link `#67` B2b Closer (`compiledHaltedPrefixFlatForNative_of_trackATight`):**
discharges `CompiledHaltedPrefixFlatForNative (Pt := Pt) S ℓ` for the flat-linked session prologues. -/
public theorem compiledHaltedPrefixFlatForNative_of_trackATight {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ)
    (hTrackA : PrefixTrackATightFam Pt S ℓ) (hB_tight : PrefixTrackABTight hTrackA)
    (hDescTight : PrefixTrackADescTight Pt S ℓ (fun R => R.descBits ≤ 229691774 ∧ PrefRelocLinearOK R (2 ^ 28))) :
    CompiledHaltedPrefixFlatForNative (Pt := Pt) S ℓ := by
  intro hLaw hPtWidth hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSess b qStart qs hqs
    w n hWin hnMin nAns nIO hW qDR qInst qTot counts c c_min MP_args ansChal Re k hk
  let mb : MasterBase Pt := ⟨S, ℓ, MP_args, qep, w, n, hWin, hLaw, hPtWidth, hP, hSpqr, b, qStart, qs⟩
  let hw0 := mb.hw0
  let twoOps := compTwoOpsInst ℓ Pt w hWin
  let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP_args hWin hLaw hPtWidth hP hSpqr
  let trA := hTrackA hLaw hPtWidth hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSess b qStart qs hqs w n hWin hnMin hW k hk
  obtain ⟨hB_22k, hcXF_2k⟩ :=
    hB_tight hLaw hPtWidth hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSess b qStart qs hqs w n hWin hnMin hW k hk
  obtain ⟨Rp', hRpEq⟩ : ∃ Rp', Rp' = haltedPurePrefixRed2Guarded S ℓ MP_args qep w hw0 b qStart qDR qInst k := ⟨_, rfl⟩
  obtain ⟨MO, hMO⟩ : ∃ MO, MO = max (Re.prefixRed k).handlePre.cost (Re.prefixRed k).handlePost.cost := ⟨_, rfl⟩
  let E := mb.E twoOps; let EC := mb.EC qcs
  let c_K := mb.cK; let xPO := mb.xPO trA.B_orig MO; let xF := mb.xF trA.cXF
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = mb.rc0 Rp' twoOps qcs trA.B_orig trA.cXF MO := ⟨_, rfl⟩
  obtain ⟨a₁, ha₁⟩ : ∃ a₁, a₁ = phaseFuel 35 rc.pre Rp'.handlePre := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a₂, a₂ = phaseFuel 35 rc.post Rp'.handlePost := ⟨_, rfl⟩
  obtain ⟨b₁, hb₁⟩ : ∃ b₁, b₁ = rc.pre.tPre + mb.roB + rc.pre.tSuf + 1 := ⟨_, rfl⟩
  obtain ⟨b₂, hb₂⟩ : ∃ b₂, b₂ = rc.post.tPre + mb.roB + rc.post.tSuf + 1 := ⟨_, rfl⟩
  let R := withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂]
  let S_R := mb.S_R
  let T_unif_tight := 54610 * c + 1024 * ((qTot + 1) * (nIO + 1)) + 1024
  let T_split_tight := 54610 * c_K + 1024 * ((qTot + 1) * (nIO + 1)) + 1024
  let W_R_exec := counts 0 * (xPO / 64) + counts 1 * (mb.roXCap / 64) + 3906 + xF / 64
  let qPreK : Fin 2 → ℕ := fun i => if i.val = 0 then Rp'.handlePre.cost else min Rp'.handlePre.cost (122 * 1690)
  let qPostK : Fin 2 → ℕ := fun i =>
    if i.val = 0 then Rp'.handlePost.cost else min Rp'.handlePost.cost (122 * 1690)
  have hAct : RedQueriesIn2 e2eActiveTag Rp' := by
    have h := haltedPurePrefixRed2Guarded_queriesIn_active S ℓ MP_args qep w hw0 b qStart qDR qInst k
    rwa [← hRpEq] at h
  have hOps : Red2Ops (OpCap ℓ Pt) Rp' := by
    have h := haltedPurePrefixRed2Guarded_opSize_le_cap S ℓ MP_args qep w nIO hWin b qStart qs hk hW
    dsimp only at h; rwa [← hRpEq] at h
  obtain ⟨_, hDesc, hLin⟩ : R.descBits ≤ 2 ^ 50 ∧ R.descBits ≤ 229691774 ∧ PrefRelocLinearOK R (2 ^ 28) := by
    have hD := hDescTight hLaw hPtWidth hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSess b qStart qs w n hWin hW k hk xPO xPO xF a₁ b₁ a₂ b₂
    have hTrans : ∀ {Rp₁ Rp₂ : mb.RpTy} {rc₁ rc₂ : RedCode2} (P : TwoStageRAMTransducer → Prop),
        Rp₁ = Rp₂ → rc₁ = rc₂ →
        P (withKindFuels2 (compileRed2B 35 w E EC Rp₁ rc₁) [a₁, b₁] [a₂, b₂]) →
        P (withKindFuels2 (compileRed2B 35 w E EC Rp₂ rc₂) [a₁, b₁] [a₂, b₂]) := by
      rintro _ _ _ _ _ rfl rfl h; exact h
    exact hTrans (rc₂ := rc) (fun R => R.descBits ≤ 2 ^ 50 ∧ R.descBits ≤ 229691774 ∧ PrefRelocLinearOK R (2 ^ 28))
      hRpEq.symm ((congrArg (fun x => mb.rc0 x twoOps qcs trA.B_orig trA.cXF MO) hRpEq).symm.trans hrc.symm) hD
  have h3q : 3 * (b.q_total + qStart + qDR) + 1 < 2 ^ w := by
    have hSR_lt : S_R < 2 ^ w := (compNat_sR_fits_w S ℓ qep w n hWin b qStart qs hW).2.1
    have hMR_ge : 1024 * ((qTot + 1) * (nIO + 1)) ≤ modelRAMTime S ℓ qep b qStart qs nIO := by
      unfold modelRAMTime ramTime ramQueryIOK; dsimp only [qDR, qInst, qTot]; omega
    have hmul1 : qTot + 1 ≤ (qTot + 1) * (nIO + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos nIO)
    have h2m : 2 * modelRAMTime S ℓ qep b qStart qs nIO < 2 ^ w := by
      dsimp only [S_R, MasterBase.S_R, MasterBase.nIO, nIO, mb] at hSR_lt ⊢; omega
    dsimp only [qTot] at hMR_ge hmul1; omega
  obtain ⟨⟨hB_65k, hCostL_U, hqMO, hCostO_K, -, -⟩, hPreLe, hPostLe, hTotTime, hKB2, h3Unif,
    h3Split, hSlack4, hSlack4_split⟩ :=
    prefixWords_budgets_only_at_w mb trA.B_orig trA.cXF hB_22k hcXF_2k hk h3q
      twoOps qcs Rp' hRpEq MO hMO E EC rc hrc a₁ b₁ a₂ b₂ ha₁ ha₂ hb₁ hb₂
  have hσ : Rp'.σ = PrefixExecSigmaTy S ℓ Pt :=
    (congrArg TwoStageCostedReduction.σ hRpEq).trans
      ((show ∀ R : PRed2 S ℓ Pt MP_args w hw0, (guardPurePrefixRed2 S ℓ w R).σ = R.σ from fun _ => rfl) _
        |>.trans (haltedPurePrefixRed2Sat_sigma_eq S ℓ MP_args qep w hw0 b qStart qDR qInst k))
  have hπ : Rp'.π = .opt .nat :=
    (congrArg TwoStageCostedReduction.π hRpEq).trans
      ((show ∀ R : PRed2 S ℓ Pt MP_args w hw0, (guardPurePrefixRed2 S ℓ w R).π = R.π from fun _ => rfl) _
        |>.trans ((show ∀ R : TwoStageCostedReduction (atomicE2EOps ℓ MP_args.P MP_args.sp.C MP_args.sp.K
            MP_args.sp.decT MP_args.sp.encT) (e2eSessionTargetIfaceR ℓ Pt w hw0) (BhG S ℓ)
            (CdSat(S, ℓ, Pt, w)) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool,
            (liftPureRed2 MP_args R).π = R.π from fun _ => rfl) _))
  have hPkg := guardedRpPkg_of_eq mb k hW trA.B_orig trA.cXF MO hMO trA.Reach1 trA.ReachP trA.Reach2
    trA.props qcs rfl E rfl EC rfl Rp' hRpEq hσ hπ
  let R1 := fun m s => trA.Reach1 m (cast (congrArg Ty.denote hσ) s)
  let RP := fun t pv s => trA.ReachP t (cast (congrArg Ty.denote hπ) pv) (cast (congrArg Ty.denote hσ) s)
  let R2 := fun m s => trA.Reach2 m (cast (congrArg Ty.denote hσ) s)
  obtain ⟨hChainHonest, hHonestPause, hK1, hK2, hChainWords, hCountChain, hChainFlat, hPack⟩ :=
    master_build_and_drive mb hk hW trA.B_orig trA.cXF MO hB_65k twoOps rfl qcs rfl Rp' hRpEq
      hCostL_U hqMO ((Nat.le_add_right _ _).trans hCostO_K) rc hrc hOps hAct R1 RP R2 hPkg a₁ b₁ a₂ b₂ ha₁ ha₂ hb₁ hb₂
  have hPt := (ptWidth_eq_and_le hPtWidth).2.2
  have hAHonest : ∀ g z u,
      u ∈ support (restrictAnsPred (spec := WChal ℓ Pt) (MPrimSessHonest ℓ) ((PIf ℓ Pt MP_args w hw0).enc g z)) →
      qcs.A g z ((PIf ℓ Pt MP_args w hw0).dec g z u) := by
    let B_bij := prefixWireBij ℓ Pt MP_args w hw0
    have hS : ∀ g z (q : (unifSpec + WChal ℓ Pt).Domain) (_ : q = .inr (B_bij.toQ g z))
        (dec : (unifSpec + WChal ℓ Pt).Range q → ((PIf ℓ Pt MP_args w hw0).cod g).denote)
        (_ : HEq dec (B_bij.ansBack g z)) u,
        u ∈ support (restrictAnsPred (spec := WChal ℓ Pt) (MPrimSessHonest ℓ) q) → qcs.A g z (dec u) := by
      rintro g z _ rfl _ hdec u hu; cases eq_of_heq hdec
      simp only [restrictAnsPred, support_map, Set.mem_image] at hu
      obtain ⟨⟨a', ha'⟩, _, rfl⟩ := hu; exact qcs.honest_to_A_sessionIO hw0 g z a' ha'
    exact fun g z u hu => hS g z _ (B_bij.enc_eq g z) _ (B_bij.dec_heq g z) u hu
  have hAllFit : ∀ oa : OracleComp (unifSpec + BhG S ℓ) Bool, AllGameQueriesFit nIO oa →
      AllGameQueries (fun t => (bEnc t).length ≤ nIO) oa := by
    intro oa; induction oa using OracleComp.inductionOn with
    | pure _ => intro _; trivial
    | query_bind q _ ih =>
      intro h; rcases q with _ | t; exact fun u => ih u (h u); exact ⟨h.1, fun a => ih a (h.2 a)⟩
  let s_dflt := cast (congrArg Ty.denote
      ((haltedPurePrefixRed2Sat_sigma_eq S ℓ MP_args qep w hw0 b qStart qDR qInst k).trans hσ.symm))
    (haltedPurePrefixRed2Sat_stateDflt S ℓ MP_args qep w hw0 b qStart qDR qInst k)
  obtain ⟨hQB, hJoint⟩ :=
    haltedPrefixGuardedKernel_qb_and_joint S ℓ MP_args hP qep w n hWin b qStart qs hk
      (nInst_succ_le_two_pow_of_ramWidthOK hWin hW) R Rp' hRpEq s_dflt qcs.A _
      (qcs.A_dflt (eight_ell_add_1024_le_sessionIOBound ℓ qep n))
      (qcs.A_stage1 (nine_ell_add_23_le_sessionIOBound ℓ qep n))
      hAHonest (qcs.simHonest_sessionIO hw0 hPt hP hSpqr)
      (fun oa _ hFit => hK1 (fun _ => oa) (fun _ => hAllFit oa hFit)) (fun mid m hm flip => hK2 mid m hm flip)
  have hQB_slack := kernel_qb_min_of_coup mb hk R Rp' hRpEq s_dflt qcs.A _
    hAHonest (fun oa hFit => hK1 (fun _ => oa) (fun _ => hAllFit oa hFit))
    (fun mid m hm flip => hK2 mid m hm flip) hQB
  refine ⟨R, 2 * c_min, 2 * c_min, W_R_exec, hDesc, hLin, by change numRegs ≤ 252; decide,
    le_rfl, le_rfl, hChainWords, hCountChain,
    ⟨S_R, T_unif_tight, T_split_tight, Rp'.init.cost, Rp'.chDone.cost, Rp'.resume.cost,
      Rp'.finish.cost, qPreK, qPostK,
      le_rfl, h3Unif, h3Split, hSlack4, hSlack4_split, hPreLe, hPostLe, hTotTime, hKB2,
      hChainFlat, hPack⟩,
    hChainHonest, hHonestPause, hQB_slack, ?_⟩
  clear_value R
  intro B_A hBh hFit flip _ _ _; exact hJoint B_A hBh hFit flip

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsClose
