/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds -- proof-setup: allow-public-import redsHalted appears in transparent hndlPrefixMO
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFinishBounds -- proof-setup: allow-public-import hndlPrefixRedGuarded appears in HndlPrefixCompiledPack
public import Computational.Proofs.WordRAM.Compile.CompileCodec2 -- proof-setup: allow-public-import Inv1N, Inv2N appear in transparent HndlPrefixCompiledPack
public import Computational.Proofs.WordRAM.Compile.CompileRed -- proof-setup: allow-public-import phaseFuel appears in transparent hndlPrefixTransducer
public import Computational.Proofs.WordRAM.Compile.CompileRed2 -- proof-setup: allow-public-import RedCode2 appears in transparent hndlPrefixRC2
public import Computational.Proofs.WordRAM.Compile.CompileSim -- proof-setup: allow-public-import PhaseOKG appears in transparent HndlPrefixCompiledPack
public import Computational.Proofs.WordRAM.Compile.CompileSim2 -- proof-setup: allow-public-import compileRed2B appears in transparent hndlPrefixTransducer
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC -- proof-setup: allow-public-import concreteExtCodeC appears in transparent hndlPrefixTransducer
public import Computational.Proofs.WordRAM.Compile.Phase -- proof-setup: allow-public-import Hmax, InvN, LayoutOK appear in transparent HndlPrefixCompiledPack
public import Computational.Proofs.WordRAM.Compile.Transducer -- proof-setup: allow-public-import PhaseOK appears in transparent HndlPrefixCompiledPack
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import RAMPhaseMPrimWordsAt, BhAnsWordWFSat, bhAnsBudgetTight appear in public pack
public import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer -- proof-setup: allow-public-import InvPQT appears in transparent HndlPrefixCompiledPack
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain -- proof-setup: allow-public-import RAMPhaseMPrimCountAt, PreRelCanon appear in public pack
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit -- proof-setup: allow-public-import compTwoOpsInst appears in transparent defs
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst -- proof-setup: allow-public-import e2eTargetGameCodecSat appears in transparent pack
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst -- proof-setup: allow-public-import extraTblOfTwoOps appears in transparent defs
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers -- proof-setup: allow-public-import compNatFB, compNatHB appear in transparent defs
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedClose -- proof-setup: allow-public-import guardedRC2Of appears in transparent defs
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD -- proof-setup: allow-public-import PrefixExecSigmaTy, bhQueryTightTD appear in transparent defs
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsClose -- proof-setup: allow-public-import flatPrefixQBufOK1, flatPrefixQBufOK2 appear in public statements
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst -- proof-setup: allow-public-import prefixLiftQueryCodecSpecInst appears in transparent defs
public import Computational.Proofs.WordRAM.Form1.Composition.Inst1 -- proof-setup: allow-public-import hwPos appears in transparent defs
public import Computational.Proofs.WordRAM.Form1.Composition.Inst2 -- proof-setup: allow-public-import prefixLiftIface, prefixSampCode, prefixWireBij appear in transparent pack
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink -- proof-setup: allow-public-import MPrimSessHonest appears in HndlPrefixCompiledPack.hPostHonAns
public import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps -- proof-setup: allow-public-import compFullEMF appears in transparent defs
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocTransducer2BitsTight appears in public static pack
public import Computational.Proofs.WordRAM.Form1.KindFuel -- proof-setup: allow-public-import withKindFuels2 appears in transparent defs
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly -- proof-setup: allow-public-import restrictHonest appears in HndlPrefixCompiledPack.hPostHonAns
public import Computational.Proofs.WordRAM.Native.PqLay -- proof-setup: allow-public-import aEnc appears in transparent defs
public import Computational.Proofs.WordRAM.Session.WireBijIso -- proof-setup: allow-public-import WireIso.ofBij appears in HndlPrefixCompiledPack.hPostHonAns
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
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.ReductionDsl.OpQuerySessBij
import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileRed2
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.CompileSim2On
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExprCompileOn
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Touched.ExprComp
import Computational.Proofs.WordRAM.Compile.TwoStage
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Compile.WireBridge
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindEarlyHalt
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseWords
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixCompQFit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXOnline
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXShortKeys
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedInit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedQb
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPreClosed
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDClose
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose
import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker
import Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixWrap
import Computational.Proofs.WordRAM.Form1.KindHandle
import Computational.Proofs.WordRAM.Form1.LiftModelCaps
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.RamLib.Spec
import Computational.Proofs.WordRAM.Session.AutoSessBankedCore
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.WireTransport
import ProofLib.Solvers

/-!
# Compiled HNDL Prefix-Finish 2-Stage Transducer (`HndlPrefixDslCompile`)

Compiles `hndlPrefixRedGuarded` (identical to classical `haltedPurePrefixRed2Guarded` on phases
1–5 and using HNDL `finishPrefixHndlClampedC` on phase 6) into the concrete 2-stage transducer
`hndlPrefixTransducer` (`R_h`) and exports a single transparent `HndlPrefixCompiledPack` exposing:

1. **Transparent heap geometry and invariants** (`FB`, `HB`, `Δ`, `Inv1N`, `InvPQT`, `Inv2N`,
   `Reach1`, `ReachP`, `Reach2`) with step-down monotonicity for zero-query `.revealDhSecrets`
   and `SM.corr` dispatch in `HndlPrefixWrap`;
2. **All 6 phases' `RAMPhaseHaltsStepAt`**, **`RAMPhaseMPrimCountAt`**, **`RAMPhaseMPrimWordsAt`**,
   and **`RAMPhaseCanonQueriesWhere`** — including **`flatPrefixQBufOK2NoCorr`** on `handlePostP`
   for every non-`SM.corr` query `gq` (guaranteeing zero `SessG.corr` queries);
3. **All 6 phases' `DesSerOK` / `DesSerOKG`** for direct `PhaseOK` / `PhaseOKG` coupling of the
   outer wrapper `Rw_hndl` to `bhHndlPrefixRedWithSessionTracked`;
4. **Tight time, split-budget, and relocation bounds** (`relocTransducer2BitsTight (wrapHaltCap2 ℓ R_h)
   ≤ 1_400_000_000`, `sumLen ≤ 2_320_000`, `hSplitSlack`, and `120 * nIO + 10_000_000 ≤ min a₁ a₂`
   and `≤ Δ` headroom for standalone `.revealDhSecrets` handlers).
-/


set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixDslCompile

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMCfg RAMMacros
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWordWindow ShortAnsAt
  TwoStageRAMTransducer ansBudgetSum packBits ramLoad ramRunPhase ramRunWithin
  ramTime runnerIOK stepFuel wordsFor)
open _root_.MainSecurity.RAMBound (RAMKindBudget2 RAMTwoStageTotalTime RAMWidthOK ramKindIO)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty atomicE2EOps atomicPureOps
  atomicSig prefixCtxT TwoStageCostedReduction)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes bhE2ECostBudget bhE2ECostBudgetByKindN bhE2ECostBudgetMin
  bhE2ECostBudgetSplit bhKindCounts bhQueryKind e2eTargetGameCodec)
open CryptoVerification.E2E.Abstract (modelStepCostMin mprimAnsBudget
  sessionGameAnsBound sessionIOBound)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs PrefixCtx SessG bhGame modelCls
  modelRAMTime modelRAMTimeByKind modelWireMin prefixWire)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted
  redsHalted_familyBounded redsHalted_prefixRed_totalCost_le_min)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (bhE2ECostBudgetByKind_eq_online_add_roTable
  bhKindCounts_zero onlineClampedBudget roStep_mul_le_roTableTerm)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixDslDefs (hndlPrefixRedRaw)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFinishBounds (hndlPrefixRedGuarded
  hndlPrefixRedGuarded_chDone_congr hndlPrefixRedGuarded_finish_compFitsW
  hndlPrefixRedGuarded_finish_cost_le hndlPrefixRedGuarded_finish_eval
  hndlPrefixRedGuarded_handlePost_congr hndlPrefixRedGuarded_handlePre_congr
  hndlPrefixRedGuarded_init_congr hndlPrefixRedGuarded_opSize_le_cap
  hndlPrefixRedGuarded_queriesIn_active hndlPrefixRedGuarded_queriesIn_isPow8Tag
  hndlPrefixRedGuarded_resume_congr hndlPrefixRedRaw_finish_cost_le
  hndlPrefixFinishP_raw_stats hndlPrefixWrap0_static_bounds prefixReach1Tight_step_down
  prefixReach2Tight_step_down prefix_XF_hndl_of_tables_le)
open Computational.Proofs.WordRAM.Compile.CanonQueries (QueryCodeCanonOn WireQDom
  compQFit_of_queriesIn ramPhaseCanonQueriesWhere_mono
  ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso wireQDom_mono wireQDom_of_compQFit)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (mkExtCodeC)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC GenOKC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (Inv1N Inv2N InvPN desSerOKG_of_V)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK PhaseCode compilePhase phaseFuel
  phaseOK_of_genOKC phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG PhaseOKG compQFit
  desSerOKG_of_desSerOK phaseOKG_of_genOKC phaseOverhead)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCodeOK SampR
  asmExtCodeC compReq_concreteExtCodeC_le_nodes concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW FrameRepr Repr ValFitsW gsupp
  numRegs regFp regHp wireBridge wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navCode)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (DesPre Hmax InOK InvN LayoutOK Repr_valFitsW
  desStore_facts loadCfg ramLoad_eq regLen regOut regSt stStoreCode stStoreCode_safe
  writeWords_input_ge writeWords_input_lt)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltSnap)
open Computational.Proofs.WordRAM.Compile.Prims (AgreeOn Repr_stable Repr_transfer execs)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC reSampC reSampI reSampR2)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Touched.ExprComp (compileComp_okOnHT)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_R atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Compile.WireBridge (wireBridge_sound)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat
  RAMPhaseMPrimWordsAt bhAnsBudgetTight isBhDlOrIj)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (InvPQT
  bhGame_decR_bhRespPairSer bhQueryDesCode bhQueryDesCode_length bhQueryDesLen bhQueryTD
  bhRespPairSer bhRespPairSer_bits bhRespPairSer_tS_le compCd_dsCD_touched compHandlePC
  compHandle_dsPost_touched compInit_dsInit compInit_dsInit_touched compPreSaveQPC
  compPreSaveQ_dsPre_touched compPreSumSer compPreSumSer_inl_tS_le compPreSumSer_inr_tS_le
  compResPair_dsRes_strong compResPair_dsRes_touched lawful_prefixCtx natDesSerOK_haltVS
  natSerSufS nsersBranch preQLoadSaveCode preQLoadSaveCode_exec preQLoadSaveCode_safe)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker (encode_prefixCtx_length)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (nativeWire_decodeOut_encode)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (e2eOpGuardCap_le_rawExt
  e2eOpRawExt e2eOpSer e2eOpSer_bits natToBits_length_le_iff nsersPrefixed
  one_zero_two_four_le_e2eOpGuardCap prefixLiftAnsPred prefixLiftQueryCode prefixLiftShortAns
  prefixLiftShortAns_of_shortAnsAt ptWidth qfree_rrGuardBlk)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon
  (concreteCompileComp_canonAtL_on prefixLiftExactBuf prefixLiftQueryCode_canonOn_of_qfree)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindPhaseBase (wordsFor_antitone_w)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (compCostAtL compCostAtL_le_cost
  compFullEMF_extBounds_193 concreteCompileComp_okAtL_on gen2_of_concreteOn_ops
  haltedPurePrefixRed2Cd_online_totalCost_le liftE_noExecOpLoop nine_ell_le_of_ramWidthOK noExecOpLoop)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (PreRelCanon
  RAMPhaseMPrimCountAt haltedPurePrefixRed2Sat_eq_cd)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compTwoOpsInst
  compXB_exactX_on prefixLiftAnsPred_active_finite redsHalted_prefixRed_unlifted_costs_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  e2eTargetGameCodecSat_qenc_inl haltedPurePrefixRed2Sat withCodec2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindEarlyHalt (QueryCodeCleanOn
  concreteCompileComp_cleanAtL_on)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt (WCost
  decode_sum_head_false_isLeft ramMPrimCountAt_of_wCost wCost_mono wCost_simulateQ_wireIso)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseWords (packBits_length_le_wordsFor
  qBufWD qBufWE_imp_qBufWD ramMPrimWordsAt_of_wCost_canonD wordsFor_mono_w)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (PrefixLiftQueryCodecSpec
  TwoUncoveredInlineOps extraTblOfTwoOps extraTblOfTwoOps_len extraTblOfTwoOps_ok
  extraTblOfTwoOps_req extraTblOfTwoOps_w)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (bhAnsBudgetTight_le_sessionIOBound
  compNatFB compNatHB compNatTDC compNatTDF compNatTDI compNatTDR compNatTSC compNatTSF compNatTSI
  compNat_inOK compNat_layoutOK_of_req_le compNat_sR_fits_w desSerOKG_mono_gsupp
  encode_bhG_range_le_of_shortAnsAt two_pow_28_le_sessionIOBound)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK (bhAns_of_prefixHandleAnsPost
  two_qTot_add_four_lt_two_pow_sub_32_of_modelRAMWidthOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixCompQFit
  (haltedPrefixGuarded_stage1_compQFit haltedPrefixGuarded_stage2_compQFit)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXOnline
  (guarded_XS1_online_trackA_le guarded_XS2_online_trackA_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXShortKeys
  (PrefixKeyKiAndShortInv PrefixRed2ShortKeysInvG haltedPurePrefixRed2Guarded_phases_pres_shortKeys)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedClose
  (guardedRC2Of guardedTDS guardedTSO guardedTSP guardedTSR guarded_XS1_XS2_roQuery_le
  guarded_handlePost_ser_time_le guarded_roQuery_compCostAtL_le
  haltedPurePrefixRed2Guarded_init_cd_res_cost_le haltedPurePrefixRed2Guarded_tight_size_and_nodes_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
  (bhE2ECostBudgetByKindN_ge_counts guardPurePrefixRed2 guardPurePrefixRed2_handlePost_cost_le
  guardPurePrefixRed2_handlePre_cost_le haltedPurePrefixRed2Guarded
  haltedPurePrefixRed2Guarded_totalCost_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedInit
  (PrefixResumeInvOKFor guarded_resume_reach2_and_ansPost_with_inv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt (InvN_mono_Δ
  InvPQT_mono_Δ compFin2_dsFin_touched_add isPow8Tag
  phase_clean_wCost_dom prefixLiftAnsPred_of_wireShortAns_isPow8
  prefixLiftQueryCode_cleanOn prefixNoSessQDom prefixStage2QDom
  ramPhaseHaltsAt_of_clean_wireIso_q ramPhaseHaltsAt_of_phaseOKG_q_compCostAtL_wireIso wireAnsOk)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem (drvFlipPres_canonicalInv
  guardedPreAns_closed prefixAnsOKWithInv_and_ex_honest)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPreClosed
  (qStart_le_two_pow_32_add_prefixQTot_succ)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDClose
  (GuardedPrefixReachTightOKFor PrefixPhasesCompFitsWFor PrefixReach1Tight PrefixReach2Tight
  PrefixReachPTight PrefixReachPTightEx prefixReachTight_reach_ok tight_bundle_qcs)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp
  (prefixHeadroom_of_hyps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit (prefixReachP_iff)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem
  (mem_gsupp_prefixHonestAnsPred_of_support_restrictHonest mprimGuardOn_prefixLiftAnsPred
  prefixHonestAnsPred two_prefixQTot_add_two_le_144)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy
  bhQueryDes_desOK_tight bhQueryTightTD bhRespPairSer_time_tight48_sm compHandle_dsPost_tight
  prefixRC2_stepFuel_bounds prefix_XC_le prefix_XI_eq_zero prefix_XR_eq_zero)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour
  prefixLiftQueryCodecSpecInst ptWidth_eq_and_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose
  (compFullEMF_twoOps_extOKOnT_cap_aEnc extraTblOfTwoOps_twoUncoveredInlineOps97_OKT
  prefixLiftExtCodeC_extOKCHaltOn prefixLiftShortAns_of_wireShortAns prefixLiftWireShortAns
  ramPhaseHaltsStepAt_mono_post shortAnsNonemptyAt_prefixLift touched_wireIso)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsClose (flatPrefixQBufOK1 flatPrefixQBufOK2)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (e2eActiveTag hwPos modelTblOK_modelRawTbl)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn
  e2eSessionTargetIfaceR e2eSessionWireBijR isNonHmacE2EOp liftPureRed2 prefixLiftIface
  prefixSampCode prefixWireBij)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp compFullEMF
  compFullEMF_extOKOn_cap compOpSizeCap compUnInl compUnInl_eval)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixWrap (wrapHaltCap2)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocTransducer2BitsTight)
open Computational.Proofs.WordRAM.Form1.KindFuel (phaseOKG_mono withKindFuels2)
open Computational.Proofs.WordRAM.Form1.KindHandle (phaseOKG_of_genOKCF)
open Computational.Proofs.WordRAM.Form1.LiftModelCaps (fwdU_withOpQ_isQueryBoundP_zero
  liftC_queries_wOp_le_cost wOp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (shortAnsAt_wireIso_iff)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt wordsFor_le_self)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (NatWidthOK)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)
open Computational.Proofs.WordRAM.Session.WireTransport (ramRunWithin_transport)


@[reducible] local instance instHndlPrefDomCodec {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {MP : ModelPrimArgs ℓ Pt}
    {hw0 : 0 < w} :
    BitCodec (Σ g : (prefixLiftIface ℓ Pt MP w hw0).Tag,
      ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote) :=
  (prefixWireBij ℓ Pt MP w hw0).domCodec

@[reducible] local instance instHndlPrefPairCodec {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {MP : ModelPrimArgs ℓ Pt}
    {hw0 : 0 < w} :
    BitCodec (Σ q : (Σ g : (prefixLiftIface ℓ Pt MP w hw0).Tag,
      ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote),
      (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Range q) :=
  (prefixWireBij ℓ Pt MP w hw0).pairCodec

public section

/-! ## §1. No-Corruption Stage-2 Query Buffer Predicate & Transparent Definitions -/

/-- Exact Stage-2 query-buffer predicate excluding `SessG.corr` (`¬ (sq matches .inr _)`),
matching `flatR2QBufOK Pt ℓ nIO (fun sq => ¬ (sq matches .inr _)) true`. -/
@[expose] def flatPrefixQBufOK2NoCorr (Pt : Type) [BitCodec Pt] (ℓ nIO : ℕ)
    (rawLen : ℕ) (bs : List Bool) : Prop :=
  (∃ pq : (MPrimG ℓ Pt).Domain,
    bs = BitCodec.encode (.inl pq : (MPrimG ℓ Pt + SessG ℓ).Domain)) ∨
  (∃ sq : (SessG ℓ).Domain,
    ¬ (sq matches .inr _) ∧
    (BitCodec.encode sq).length ≤ nIO ∧
    rawLen = (BitCodec.encode sq).length + 1 ∧
    bs = BitCodec.encode (.inr sq : (MPrimG ℓ Pt + SessG ℓ).Domain))

theorem flatPrefixQBufOK1_imp_noCorr {Pt : Type} [BitCodec Pt] {ℓ nIO rawLen : ℕ}
    {bs : List Bool} (h : flatPrefixQBufOK1 Pt ℓ rawLen bs) :
    flatPrefixQBufOK2NoCorr Pt ℓ nIO rawLen bs :=
  Or.inl h

theorem flatPrefixQBufOK2NoCorr_imp_flat2 {Pt : Type} [BitCodec Pt] {ℓ nIO rawLen : ℕ}
    {bs : List Bool} (h : flatPrefixQBufOK2NoCorr Pt ℓ nIO rawLen bs) :
    flatPrefixQBufOK2 Pt ℓ nIO rawLen bs := by
  rcases h with h1 | ⟨sq, _, hLen, hRaw, hBs⟩
  · exact Or.inl h1
  · exact Or.inr ⟨sq, hLen, hRaw, hBs⟩

theorem prefixLiftExactBuf_imp_flat1_hndl {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w} {rawLen : ℕ} {bs : List Bool}
    (h : prefixLiftExactBuf MP hw0 (prefixNoSessQDom ℓ Pt MP w hw0) rawLen bs) :
    flatPrefixQBufOK1 Pt ℓ rawLen bs := by
  obtain ⟨g, x, -, hQ, -, hbs⟩ := h
  cases hq : (prefixWireBij ℓ Pt MP w hw0).toQ g x with
  | inl pq => exact ⟨pq, by rw [hbs, hq]⟩
  | inr sq => exact (hQ sq hq).elim

theorem prefixLiftExactBuf_imp_flat2_hndl {ℓ w nIO : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w} {rawLen : ℕ} {bs : List Bool}
    (h : prefixLiftExactBuf MP hw0 (prefixStage2QDom ℓ Pt MP w nIO hw0) rawLen bs) :
    flatPrefixQBufOK2 Pt ℓ nIO rawLen bs := by
  obtain ⟨g, x, -, hQ, hlen, hbs⟩ := h
  cases hq : (prefixWireBij ℓ Pt MP w hw0).toQ g x with
  | inl pq => exact Or.inl ⟨pq, by rw [hbs, hq]⟩
  | inr sq =>
      refine Or.inr ⟨sq, hQ sq hq, ?_, by rw [hbs, hq]⟩
      rw [hlen, hq]; rfl

/-- Unlifted per-query online cost ceiling `MO` shared between classical and HNDL prefix reds. -/
@[expose] def hndlPrefixMO {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep : ℕ)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) : ℕ :=
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let R0 := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
    b qStart qDR qInst).prefixRed k
  max R0.handlePre.cost R0.handlePost.cost

/-- Extra-cost budget `xPO` for `handlePre` and `handlePost`. -/
@[expose] def hndlPrefixXPO {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep n : ℕ)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) : ℕ :=
  22000 * hndlPrefixMO S ℓ MP qep b qStart qs k + 486 * (sessionIOBound ℓ qep n + 1)

/-- Extra-cost budget `xF` for `finish`. -/
@[expose] def hndlPrefixXF (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ)
    (qs : ℕ → ℕ) : ℕ :=
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  2000 * min (bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ)
    (bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ)

/-- Concrete `RedCode2` for `hndlPrefixRedGuarded`. -/
@[expose] def hndlPrefixRC2 {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) : RedCode2 :=
  let twoOps := compTwoOpsInst ℓ Pt w hWin
  let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let Rp' := hndlPrefixRedGuarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
  let xPO := hndlPrefixXPO S ℓ MP qep n b qStart qs k
  let xF := hndlPrefixXF S ℓ qep b qStart qs
  guardedRC2Of S ℓ MP qep w n hWin Rp' twoOps qcs xPO xPO xF

/-- Concrete compiled HNDL 2-stage prefix transducer `R_h` (`initP..handlePostP` `rfl`-equal to
classical `R_class`; `finishP` compiled from HNDL `finishPrefixHndlClampedC`). -/
@[expose] def hndlPrefixTransducer {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) : TwoStageRAMTransducer :=
  let twoOps := compTwoOpsInst ℓ Pt w hWin
  let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let Rp' := hndlPrefixRedGuarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
  let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
  let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt) (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
  let rc := hndlPrefixRC2 S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
  let nIO := sessionIOBound ℓ qep n
  let a₁ := phaseFuel 35 rc.pre Rp'.handlePre
  let a₂ := phaseFuel 35 rc.post Rp'.handlePost
  let b₁ := rc.pre.tPre + (35 * (122 * 1690) + (98 * nIO + 10 * w + 1600000)) + rc.pre.tSuf + 1
  let b₂ := rc.post.tPre + (35 * (122 * 1690) + (98 * nIO + 10 * w + 1600000)) + rc.post.tSuf + 1
  withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂]

/-- Transparent heap stride `Δ` used by `hndlPrefixTransducer` (and shared with standalone
`.revealDhSecrets` handlers in `HndlPrefixWrap`). -/
@[expose] def hndlPrefixDelta {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) : ℕ :=
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let Rp' := hndlPrefixRedGuarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
  let nIO := sessionIOBound ℓ qep n
  bhQueryTightTD w nIO + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost +
    hndlPrefixXPO S ℓ MP qep n b qStart qs k + 1000000

/-- Transparent Stage-1 snapshot invariant (`Inv1N` at `HB = compNatHB nIO` and `Δ = hndlPrefixDelta`). -/
@[expose] def hndlPrefixInv1 {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) :
    ℕ → RAMSnapshot numRegs → (PrefixExecSigmaTy S ℓ Pt).denote → Prop :=
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qTot := b.q_total + qStart + qDR
  let nIO := sessionIOBound ℓ qep n
  Inv1N w (aEnc ℓ Pt) (compNatHB nIO) (hndlPrefixDelta S ℓ MP qep w n hWin b qStart qs k)
    qTot qTot (PrefixExecSigmaTy S ℓ Pt)

/-- Transparent paused snapshot invariant (`InvPQT` at `FB`, `HB`, `Δ`). -/
@[expose] def hndlPrefixInvP {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) :
    (BhG S ℓ).Domain → RAMSnapshot numRegs → (Ty.opt (S := atomicSig ℓ Pt) .nat).denote →
    (PrefixExecSigmaTy S ℓ Pt).denote → Prop :=
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qTot := b.q_total + qStart + qDR
  let nIO := sessionIOBound ℓ qep n
  fun t => InvPQT S ℓ w (compNatFB nIO) (compNatHB nIO)
    (hndlPrefixDelta S ℓ MP qep w n hWin b qStart qs k) qTot qTot Pt (.opt .nat)
    (PrefixExecSigmaTy S ℓ Pt) t

/-- Transparent Stage-2 snapshot invariant (`Inv2N` at `HB = compNatHB nIO` and `Δ = hndlPrefixDelta`). -/
@[expose] def hndlPrefixInv2 {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) :
    ℕ → RAMSnapshot numRegs → (PrefixExecSigmaTy S ℓ Pt).denote → Prop :=
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qTot := b.q_total + qStart + qDR
  let nIO := sessionIOBound ℓ qep n
  Inv2N w (aEnc ℓ Pt) (compNatHB nIO) (hndlPrefixDelta S ℓ MP qep w n hWin b qStart qs k)
    qTot qTot (PrefixExecSigmaTy S ℓ Pt)

/-- Transparent Stage-1 reachability invariant. -/
@[expose] def hndlPrefixReach1 {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ qep n : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) :
    ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop :=
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qTot := b.q_total + qStart + qDR
  let nInst := min qStart (min (min b.q_on b.q_total) S.N_send_tot)
  fun m s => PrefixReach1Tight S ℓ (sessionIOBound ℓ qep n) b qStart qTot k m s ∧
    PrefixKeyKiAndShortInv nInst s

/-- Transparent paused reachability invariant. -/
@[expose] def hndlPrefixReachP {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ qep n : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) :
    (BhG S ℓ).Domain → (Ty.opt (S := atomicSig ℓ Pt) .nat).denote → (PrefixExecSigmaTy S ℓ Pt).denote → Prop :=
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qTot := b.q_total + qStart + qDR
  let nInst := min qStart (min (min b.q_on b.q_total) S.N_send_tot)
  fun t pv s => PrefixReachPTight S ℓ (sessionIOBound ℓ qep n) b qStart qTot t pv s ∧
    PrefixKeyKiAndShortInv nInst s

/-- Transparent Stage-2 reachability invariant. -/
@[expose] def hndlPrefixReach2 {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ qep n : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) :
    ℕ → (PrefixExecSigmaTy S ℓ Pt).denote → Prop :=
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qTot := b.q_total + qStart + qDR
  let nInst := min qStart (min (min b.q_on b.q_total) S.N_send_tot)
  fun m s => PrefixReach2Tight S ℓ (sessionIOBound ℓ qep n) b qStart qTot m s ∧
    PrefixKeyKiAndShortInv nInst s

theorem hndlPrefixInv1_step_down {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} {qep w n : ℕ} {hWin : RAMWordWindow w}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {k m : ℕ} {snap : RAMSnapshot numRegs}
    {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (hm : m < b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
    (h : hndlPrefixInv1 S ℓ MP qep w n hWin b qStart qs k (m + 1) snap s) :
    hndlPrefixInv1 S ℓ MP qep w n hWin b qStart qs k m snap s := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, le_trans h2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _), h3⟩

theorem hndlPrefixInv2_step_down {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} {qep w n : ℕ} {hWin : RAMWordWindow w}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {k m : ℕ} {snap : RAMSnapshot numRegs}
    {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (hm : m < b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
    (h : hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k (m + 1) snap s) :
    hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k m snap s := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, le_trans h2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _), h3⟩

theorem hndlPrefixReach1_step_down {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {S : Setup} {ℓ qep n : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {k m : ℕ}
    {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (h : hndlPrefixReach1 S ℓ qep n b qStart qs k (m + 1) s) :
    hndlPrefixReach1 S ℓ qep n b qStart qs k m s :=
  ⟨prefixReach1Tight_step_down h.1, h.2⟩

theorem hndlPrefixReach2_step_down {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {S : Setup} {ℓ qep n : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {m : ℕ}
    {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (h : hndlPrefixReach2 S ℓ qep n b qStart qs (m + 1) s) :
    hndlPrefixReach2 S ℓ qep n b qStart qs m s :=
  ⟨prefixReach2Tight_step_down h.1, h.2⟩


/-! ## §3. Exported Transparent `HndlPrefixCompiledPack` & Closed Assembly -/

/-- Complete transparent compilation & execution certificate for `hndlPrefixTransducer` (`R_h`),
exposing every phase's `RAMPhaseHaltsStepAt`, `RAMPhaseMPrimCountAt`, `RAMPhaseMPrimWordsAt`,
`RAMPhaseCanonQueriesWhere` (with `flatPrefixQBufOK2NoCorr` on `handlePostP` for non-`SM.corr`
queries), and `DesSerOK` / `DesSerOKG` over the transparent `(FB, HB, Δ, Inv1, InvP, Inv2, Reach1,
ReachP, Reach2)` invariants, ready for `HndlPrefixWrap`. -/
structure HndlPrefixCompiledPack {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) : Type where
  S_R : ℕ
  T_unif : ℕ
  T_split : ℕ
  W_R_exec : ℕ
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
  hSR_le :
    let nIO := sessionIOBound ℓ qep n
    S_R ≤ 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
      modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2
  hFitsSR : Fits w S_R
  hHB_le : compNatHB (sessionIOBound ℓ qep n) ≤ S_R
  hDelta_ge : 120 * sessionIOBound ℓ qep n + 10000000 ≤
    hndlPrefixDelta S ℓ MP qep w n hWin b qStart qs k
  hHmax_le :
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    let nIO := sessionIOBound ℓ qep n
    Hmax (compNatHB nIO) (hndlPrefixDelta S ℓ MP qep w n hWin b qStart qs k)
      (qTot + qTot + 1) + 60 * nIO + 10000000 ≤ S_R
  hFuelA1_ge :
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    120 * sessionIOBound ℓ qep n + 10000000 ≤
      stepFuel w R.tPre R.tPreK (prefixWire S ℓ Pt).game (.inl (.inl .revealDhSecrets))
  hFuelA2_ge :
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    120 * sessionIOBound ℓ qep n + 10000000 ≤
      stepFuel w R.tPost R.tPostK (prefixWire S ℓ Pt).game (.inl (.inl .revealDhSecrets))
  hStatic :
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let Rw0 := wrapHaltCap2 ℓ R
    R.r ≤ 252 ∧ Rw0.r ≤ 256 ∧ R.descBits ≤ 240000000 ∧
    relocTransducer2BitsTight Rw0 ≤ 1400000000 ∧
    Rw0.initP.length + Rw0.handlePreP.length + Rw0.chDoneP.length +
      Rw0.resumeP.length + Rw0.handlePostP.length + Rw0.finishP.length ≤ 2320000
  hTotTime :
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    RAMTwoStageTotalTime R qTot T_unif
  hKB2 :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    RAMKindBudget2 R w (sessionIOBound ℓ qep n) 2 (bhKindCounts b qStart qDR) T_split
  hSplitSlack :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qTot := b.q_total + qStart + qDR
    let c_min := modelStepCostMin S ℓ qep b qStart qs
    let nIO := sessionIOBound ℓ qep n
    2 * T_split + 600 * (2 * c_min + 2 * c_min) + 12 * W_R_exec + 64 ≤
      4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min
  hQSum :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let c_min := modelStepCostMin S ℓ qep b qStart qs
    (qI + qTot * max (qPreM 0) (qPreM 1) + max qC (qR + qTot * max (qPostM 0) (qPostM 1)) + qF ≤ 2 * c_min) ∨
    (qI + counts 0 * max (qPreM 0) (qPostM 0) + counts 1 * max (qPreM 1) (qPostM 1) + max qC qR + qF ≤ 2 * c_min)
  hWSum :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let counts := bhKindCounts b qStart qDR
    wI + counts 0 * max (wPreM 0) (wPostM 0) + counts 1 * max (wPreM 1) (wPostM 1) + max wC wR + wF ≤ W_R_exec
  hInit :
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let W := MPrimG ℓ Pt + SessG ℓ
    let nAns := sessionGameAnsBound ℓ qep n
    let ansW := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
    let memOK : Finset ℕ → Prop := fun s => ∀ a ∈ s, a < S_R
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    (∃ Q ≤ R.tInit, RAMPhaseHaltsStepAt W w R.initP R.tInit Q S_R ansW memOK
      (fun _ snap₀ => ∃ s₀,
        hndlPrefixInv1 S ℓ MP qep w n hWin b qStart qs k qTot snap₀ s₀ ∧
        hndlPrefixReach1 S ℓ qep n b qStart qs k qTot s₀)
      (RAMSnapshot.empty R.r) []) ∧
    RAMPhaseMPrimCountAt W w R.initP R.tInit qI ansW (RAMSnapshot.empty R.r) [] ∧
    RAMPhaseMPrimWordsAt W w R.initP R.tInit wI ansW (RAMSnapshot.empty R.r) [] ∧
    RAMPhaseCanonQueriesWhere W w (flatPrefixQBufOK1 Pt ℓ) R.initP R.tInit ansW
      (RAMSnapshot.empty R.r) []
  hPre :
    let _ : ∀ q : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range q) := OracleRangeCodec.codec
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let W := MPrimG ℓ Pt + SessG ℓ
    let nAns := sessionGameAnsBound ℓ qep n
    let nIO := sessionIOBound ℓ qep n
    let ansW := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
    let memOK : Finset ℕ → Prop := fun s => ∀ a ∈ s, a < S_R
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    ∀ (m : ℕ) (snap : RAMSnapshot R.r) (s : (PrefixExecSigmaTy S ℓ Pt).denote)
      (gq : (BhG S ℓ).Domain),
      m < qTot →
      hndlPrefixInv1 S ℓ MP qep w n hWin b qStart qs k (m + 1) snap s →
      hndlPrefixReach1 S ℓ qep n b qStart qs k (m + 1) s →
      memOK snap.touched →
      (BitCodec.encode gq).length ≤ nIO →
      let ki := bhQueryKind gq
      let tPre := stepFuel w R.tPre R.tPreK (prefixWire S ℓ Pt).game gq
      (∃ Q ≤ tPre, RAMPhaseHaltsStepAt W w R.handlePreP tPre Q S_R ansW memOK
        (fun outBits snap' =>
          match outBits with
          | true :: chBits =>
              (∃ sid, gq = .inl (.inr (.startDR sid))) ∧
              chBits.length = 768 ∧
              (∃ ctx remC, (prefixWire S ℓ Pt).cCh.decode chBits = some (ctx, remC)) ∧
              ∃ pv s',
                hndlPrefixInvP S ℓ MP qep w n hWin b qStart qs k gq snap' pv s' ∧
                hndlPrefixReachP S ℓ qep n b qStart qs gq pv s'
          | false :: respBits =>
              respBits = BitCodec.encode ((prefixWire S ℓ Pt).game.decR gq respBits) ∧
              (ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) gq ((prefixWire S ℓ Pt).game.decR gq respBits) ∧
                BhAnsWordWFSat w S ℓ gq ((prefixWire S ℓ Pt).game.decR gq respBits)) ∧
              ∃ s',
                hndlPrefixInv1 S ℓ MP qep w n hWin b qStart qs k m snap' s' ∧
                hndlPrefixReach1 S ℓ qep n b qStart qs k m s'
          | [] => True)
        snap (BitCodec.encode gq)) ∧
      RAMPhaseMPrimCountAt W w R.handlePreP tPre (qPreM ki) ansW snap (BitCodec.encode gq) ∧
      RAMPhaseMPrimWordsAt W w R.handlePreP tPre (wPreM ki) ansW snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere W w (flatPrefixQBufOK1 Pt ℓ) R.handlePreP tPre ansW
        snap (BitCodec.encode gq)
  hCD :
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let W := MPrimG ℓ Pt + SessG ℓ
    let nAns := sessionGameAnsBound ℓ qep n
    let ansW := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
    let memOK : Finset ℕ → Prop := fun s => ∀ a ∈ s, a < S_R
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    ∀ (m : ℕ) (snap : RAMSnapshot R.r) (s : (PrefixExecSigmaTy S ℓ Pt).denote) (bOut : Bool),
      m ≤ qTot →
      hndlPrefixInv1 S ℓ MP qep w n hWin b qStart qs k m snap s →
      hndlPrefixReach1 S ℓ qep n b qStart qs k m s →
      memOK snap.touched →
      (∃ Q ≤ R.tCD, RAMPhaseHaltsStepAt W w R.chDoneP R.tCD Q S_R ansW memOK
        (fun chBits snap' =>
          (∃ ctx remC, (prefixWire S ℓ Pt).cCh.decode chBits = some (ctx, remC)) ∧
          ∃ s₂,
            hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k qTot snap' s₂ ∧
            hndlPrefixReach2 S ℓ qep n b qStart qs qTot s₂)
        snap [bOut]) ∧
      RAMPhaseMPrimCountAt W w R.chDoneP R.tCD qC ansW snap [bOut] ∧
      RAMPhaseMPrimWordsAt W w R.chDoneP R.tCD wC ansW snap [bOut] ∧
      RAMPhaseCanonQueriesWhere W w (flatPrefixQBufOK1 Pt ℓ) R.chDoneP R.tCD ansW snap [bOut]
  hRes :
    let _ : ∀ q : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range q) := OracleRangeCodec.codec
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let W := MPrimG ℓ Pt + SessG ℓ
    let nAns := sessionGameAnsBound ℓ qep n
    let nIO := sessionIOBound ℓ qep n
    let ansW := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
    let memOK : Finset ℕ → Prop := fun s => ∀ a ∈ s, a < S_R
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    ∀ (gq : (BhG S ℓ).Domain) (snap : RAMSnapshot R.r) (pv : (Ty.opt (S := atomicSig ℓ Pt) .nat).denote)
      (s : (PrefixExecSigmaTy S ℓ Pt).denote) (x₂ : Bool),
      (∃ sid, gq = .inl (.inr (.startDR sid))) →
      (BitCodec.encode gq).length ≤ nIO →
      hndlPrefixInvP S ℓ MP qep w n hWin b qStart qs k gq snap pv s →
      hndlPrefixReachP S ℓ qep n b qStart qs gq pv s →
      memOK snap.touched →
      (∃ Q ≤ R.tRes, RAMPhaseHaltsStepAt W w R.resumeP R.tRes Q S_R ansW memOK
        (fun respBits snap₁ =>
          respBits = BitCodec.encode ((prefixWire S ℓ Pt).game.decR gq respBits) ∧
          (ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) gq ((prefixWire S ℓ Pt).game.decR gq respBits) ∧
            BhAnsWordWFSat w S ℓ gq ((prefixWire S ℓ Pt).game.decR gq respBits)) ∧
          ∃ s₂,
            hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k qTot snap₁ s₂ ∧
            hndlPrefixReach2 S ℓ qep n b qStart qs qTot s₂)
        snap [x₂]) ∧
      RAMPhaseMPrimCountAt W w R.resumeP R.tRes qR ansW snap [x₂] ∧
      RAMPhaseMPrimWordsAt W w R.resumeP R.tRes wR ansW snap [x₂] ∧
      RAMPhaseCanonQueriesWhere W w (flatPrefixQBufOK1 Pt ℓ) R.resumeP R.tRes ansW snap [x₂]
  hPost :
    let _ : ∀ q : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range q) := OracleRangeCodec.codec
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let W := MPrimG ℓ Pt + SessG ℓ
    let nAns := sessionGameAnsBound ℓ qep n
    let nIO := sessionIOBound ℓ qep n
    let ansW := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
    let memOK : Finset ℕ → Prop := fun s => ∀ a ∈ s, a < S_R
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    ∀ (m : ℕ) (snap : RAMSnapshot R.r) (s : (PrefixExecSigmaTy S ℓ Pt).denote)
      (gq : (BhG S ℓ).Domain),
      m < qTot →
      hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k (m + 1) snap s →
      hndlPrefixReach2 S ℓ qep n b qStart qs (m + 1) s →
      memOK snap.touched →
      (BitCodec.encode gq).length ≤ nIO →
      let ki := bhQueryKind gq
      let tPost := stepFuel w R.tPost R.tPostK (prefixWire S ℓ Pt).game gq
      (∃ Q ≤ tPost, RAMPhaseHaltsStepAt W w R.handlePostP tPost Q S_R ansW memOK
        (fun respBits snap' =>
          respBits = [] ∨
            (respBits = BitCodec.encode ((prefixWire S ℓ Pt).game.decR gq respBits) ∧
              (isBhDlOrIj gq → respBits.length ≤ 8 * ℓ + 1024) ∧
              ∃ s',
                hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k m snap' s' ∧
                hndlPrefixReach2 S ℓ qep n b qStart qs m s'))
        snap (BitCodec.encode gq)) ∧
      RAMPhaseMPrimCountAt W w R.handlePostP tPost (qPostM ki) ansW snap (BitCodec.encode gq) ∧
      RAMPhaseMPrimWordsAt W w R.handlePostP tPost (wPostM ki) ansW snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere W w (flatPrefixQBufOK2 Pt ℓ nIO) R.handlePostP tPost ansW
        snap (BitCodec.encode gq)
  hPostHonAns :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let nIO := sessionIOBound ℓ qep n
    let Rp' := hndlPrefixRedGuarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let eW := WireIso.ofBij (prefixWireBij ℓ Pt MP w (hwPos hWin))
    ∀ (m : ℕ) (t : (BhG S ℓ).Domain) (s : (PrefixExecSigmaTy S ℓ Pt).denote),
      (BitCodec.encode t).length ≤ nIO → m < qTot →
      hndlPrefixReach2 S ℓ qep n b qStart qs (m + 1) s →
      ∀ v ∈ support (simulateQ
          (Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.restrictHonest
            (spec := MPrimG ℓ Pt + SessG ℓ)
            (Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink.MPrimSessHonest ℓ) ∘ₛ eW.impl)
          (wireEval Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil)))),
        ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t (Cd.rdec t v.1) ∧
          BhAnsWordWFSat w S ℓ t (Cd.rdec t v.1)
  hFin :
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let W := MPrimG ℓ Pt + SessG ℓ
    let nAns := sessionGameAnsBound ℓ qep n
    let ansW := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
    let memOK : Finset ℕ → Prop := fun s => ∀ a ∈ s, a < S_R
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    ∀ (m : ℕ) (snap : RAMSnapshot R.r) (s : (PrefixExecSigmaTy S ℓ Pt).denote) (bOut x₂ : Bool),
      m ≤ qTot →
      hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k m snap s →
      hndlPrefixReach2 S ℓ qep n b qStart qs m s →
      memOK snap.touched →
      (∃ Q ≤ R.tFin, RAMPhaseHaltsStepAt W w R.finishP R.tFin Q S_R ansW memOK
        (fun _ _ => True) snap [bOut, x₂]) ∧
      RAMPhaseMPrimCountAt W w R.finishP R.tFin qF ansW snap [bOut, x₂] ∧
      RAMPhaseMPrimWordsAt W w R.finishP R.tFin wF ansW snap [bOut, x₂] ∧
      RAMPhaseCanonQueriesWhere W w (flatPrefixQBufOK1 Pt ℓ) R.finishP R.tFin ansW
        snap [bOut, x₂]
  hReach :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let nIO := sessionIOBound ℓ qep n
    let Rp' := hndlPrefixRedGuarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let Reach1 := hndlPrefixReach1 S ℓ qep n b qStart qs k
    let ReachP := hndlPrefixReachP S ℓ qep n b qStart qs
    let Reach2 := hndlPrefixReach2 S ℓ qep n b qStart qs
    (∀ z ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin)) qcs.A (wireEval Rp'.init (.cons () .nil)),
      Reach1 qTot z.2) ∧
    (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach1 (m + 1) s →
      (∀ r s', .inl (r, s') ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin)) qcs.A
          (wireEval Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil))) → Reach1 m s') ∧
      (∀ ch pv s', .inr (ch, pv, s') ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin)) qcs.A
          (wireEval Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil))) → ReachP t pv s')) ∧
    (∀ m s (bOut : Bool), m ≤ qTot → Reach1 m s →
      ∀ ch ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin)) qcs.A
        (wireEval Rp'.chDone (.cons s (.cons bOut .nil))), Reach2 qTot s) ∧
    (∀ t pv s (y : Bool), (∃ sid, t = .inl (.inr (.startDR sid))) →
      (BitCodec.encode t).length ≤ nIO → ReachP t pv s →
      ∀ z ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin)) qcs.A
        (wireEval Rp'.resume (.cons s (.cons pv (.cons y .nil)))), Reach2 qTot z.2) ∧
    (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → Reach2 (m + 1) s →
      ∀ z ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin)) qcs.A
        (wireEval Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil))), Reach2 m z.2)
  hCoupInit :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let Rp' := hndlPrefixRedGuarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let ws := prefixWire S ℓ Pt
    Computational.Proofs.WordRAM.Compile.Transducer.PhaseOK w RAMMacros.none
      (@sEnc (atomicSig ℓ Pt) _) qcs.A R.initP R.tInit (RAMSnapshot.empty numRegs)
      (ws.cIn₁.encode ()) Rp'.init (.cons () .nil) id
      (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧
        hndlPrefixInv1 S ℓ MP qep w n hWin b qStart qs k qTot p.2 q.2)
  hCoupPre :
    let _ : ∀ q : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range q) := OracleRangeCodec.codec
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let nIO := sessionIOBound ℓ qep n
    let Rp' := hndlPrefixRedGuarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let ws := prefixWire S ℓ Pt
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    ∀ (m : ℕ) (t : (BhG S ℓ).Domain) (snap : RAMSnapshot numRegs)
      (s : (PrefixExecSigmaTy S ℓ Pt).denote),
      (BitCodec.encode t).length ≤ nIO → m < qTot →
      hndlPrefixInv1 S ℓ MP qep w n hWin b qStart qs k (m + 1) snap s →
      hndlPrefixReach1 S ℓ qep n b qStart qs k (m + 1) s →
      Computational.Proofs.WordRAM.Compile.CompileSim.PhaseOKG w RAMMacros.none
        (@sEnc (atomicSig ℓ Pt) _) qcs.A R.handlePreP
        (stepFuel w R.tPre R.tPreK ws.game t) snap (ws.game.encQ t)
        Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) id
        (PreRelCanon Rp' t ws.game ws.cCh (fun t' => ∃ sid, t' = .inl (.inr (.startDR sid)))
          (fun t' a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t' a ∧ BhAnsWordWFSat w S ℓ t' a)
          (hndlPrefixInv1 S ℓ MP qep w n hWin b qStart qs k m)
          (hndlPrefixInvP S ℓ MP qep w n hWin b qStart qs k t))
  hCoupCD :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let Rp' := hndlPrefixRedGuarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let ws := prefixWire S ℓ Pt
    ∀ (m : ℕ) (snap : RAMSnapshot numRegs) (s : (PrefixExecSigmaTy S ℓ Pt).denote) (bOut : Bool),
      m ≤ qTot →
      hndlPrefixInv1 S ℓ MP qep w n hWin b qStart qs k m snap s →
      hndlPrefixReach1 S ℓ qep n b qStart qs k m s →
      Computational.Proofs.WordRAM.Compile.CompileSim.PhaseOKG w RAMMacros.none
        (@sEnc (atomicSig ℓ Pt) _) qcs.A R.chDoneP R.tCD snap (ws.cAOut.encode bOut)
        Rp'.chDone (.cons s (.cons bOut .nil)) id
        (fun p ch => ws.cCh.decodeOut p.1 = ch ∧
          hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k qTot p.2 s)
  hCoupRes :
    let _ : ∀ q : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range q) := OracleRangeCodec.codec
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let nIO := sessionIOBound ℓ qep n
    let Rp' := hndlPrefixRedGuarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let ws := prefixWire S ℓ Pt
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    ∀ (snap : RAMSnapshot numRegs) (pv : (Ty.opt (S := atomicSig ℓ Pt) .nat).denote)
      (s : (PrefixExecSigmaTy S ℓ Pt).denote) (t : (BhG S ℓ).Domain) (y : Bool),
      (∃ sid, t = .inl (.inr (.startDR sid))) → (BitCodec.encode t).length ≤ nIO →
      hndlPrefixInvP S ℓ MP qep w n hWin b qStart qs k t snap pv s →
      hndlPrefixReachP S ℓ qep n b qStart qs t pv s →
      Computational.Proofs.WordRAM.Compile.CompileSim.PhaseOKG w RAMMacros.none
        (@sEnc (atomicSig ℓ Pt) _) qcs.A R.resumeP R.tRes snap (ws.cIn₂.encode y)
        Rp'.resume (.cons s (.cons pv (.cons y .nil))) (fun p => (Cd.rdec t p.1, p.2))
        (fun p q => p.1 = BitCodec.encode (ws.game.decR t p.1) ∧ ws.game.decR t p.1 = q.1 ∧
          (ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t q.1 ∧ BhAnsWordWFSat w S ℓ t q.1) ∧
          hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k qTot p.2 q.2)
  hCoupPost :
    let _ : ∀ q : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range q) := OracleRangeCodec.codec
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let nIO := sessionIOBound ℓ qep n
    let Rp' := hndlPrefixRedGuarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let ws := prefixWire S ℓ Pt
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    ∀ (m : ℕ) (t : (BhG S ℓ).Domain) (snap : RAMSnapshot numRegs)
      (s : (PrefixExecSigmaTy S ℓ Pt).denote),
      (BitCodec.encode t).length ≤ nIO → m < qTot →
      hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k (m + 1) snap s →
      hndlPrefixReach2 S ℓ qep n b qStart qs (m + 1) s →
      Computational.Proofs.WordRAM.Compile.CompileSim.PhaseOKG w RAMMacros.none
        (@sEnc (atomicSig ℓ Pt) _) qcs.A R.handlePostP
        (stepFuel w R.tPost R.tPostK ws.game t) snap (ws.game.encQ t)
        Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil)) (fun p => (Cd.rdec t p.1, p.2))
        (fun p q => p.1 = BitCodec.encode (ws.game.decR t p.1) ∧ ws.game.decR t p.1 = q.1 ∧
          hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k m p.2 q.2)
  hCoupFin :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let Rp' := hndlPrefixRedGuarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let ws := prefixWire S ℓ Pt
    ∀ (m : ℕ) (snap : RAMSnapshot numRegs) (s : (PrefixExecSigmaTy S ℓ Pt).denote) (bOut y : Bool),
      m ≤ qTot →
      hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k m snap s →
      hndlPrefixReach2 S ℓ qep n b qStart qs m s →
      Computational.Proofs.WordRAM.Compile.CompileSim.PhaseOKG w RAMMacros.none
        (@sEnc (atomicSig ℓ Pt) _) qcs.A R.finishP R.tFin snap
        (ws.cAOut.encode bOut ++ ws.cIn₂.encode y)
        Rp'.finish (.cons s (.cons bOut (.cons y .nil))) id
        (fun p o => ws.cOut.decodeOut p.1 = o)


end

/-! ## §2. Local `WCost`, `DesSerOKG`, `CompQBound1`, & Classical-Transport Helpers -/

section LocalHelpers

open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
  (liftCtx liftRen liftVar pullEnv renComp renComp_cost renExpr renExpr_eval wk1Ren)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed liftC withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2ePrimBij e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (ramPhaseHaltsAt_to_ramPhaseHaltsStepAt)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (ExtOKCHaltOn)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (MPrimSessHonest)
open Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful (lawful_prefixWire_domain)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (restrictHonest)
open Computational.Proofs.WordRAM.Session.AutoSessBankedCore
  (compQFit_true queriesIn_true wCost_of_compXB_div)

private theorem bhQueryKind_eq_zero_or_roQuery_loc {S : Setup} {ℓ : ℕ} (t : (BhG S ℓ).Domain) :
    bhQueryKind t = 0 ∨ ∃ sec, t = .inl (.inl (.roQuery sec)) := by
  rcases t with (kq | _) | _
  · cases kq with | roQuery sec => exact Or.inr ⟨sec, rfl⟩ | _ => exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl

private theorem wCost_of_isQueryBoundP_wireBridge_loc {ℓ w : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    (Ok : ∀ q : (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Domain,
      (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Range q → Prop)
    {α : Type} (oa : OracleComp (unifSpec + wireSpec (prefixLiftIface ℓ Pt MP w hw0)) α)
    (rem : ℕ)
    (hQB : IsQueryBoundP (simulateQ (wireBridge (prefixLiftIface ℓ Pt MP w hw0)) oa)
      (fun i => modelCls ℓ Pt (SessG ℓ).Domain 1 i = true) rem) :
    let e_iso := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
    WCost Ok (fun q => if (e_iso.toQ q).isLeft then 1 else 0) oa rem := by
  intro e_iso
  let I := prefixLiftIface ℓ Pt MP w hw0; let B := prefixWireBij ℓ Pt MP w hw0
  let P1 : (unifSpec + (MPrimG ℓ Pt + SessG ℓ)).Domain → Prop :=
    fun i => modelCls ℓ Pt (SessG ℓ).Domain 1 i = true
  induction oa using OracleComp.inductionOn generalizing rem with
  | pure _ => simp [WCost]
  | query_bind t mx ih =>
    simp only [WCost, construct_query_bind]
    rcases t with u | ⟨g, x⟩
    · intro v
      have hEq : simulateQ (wireBridge I)
          (liftM ((unifSpec + wireSpec I).query (.inl u)) >>= mx) =
          (liftM ((unifSpec + (MPrimG ℓ Pt + SessG ℓ)).query (.inl u)) >>=
            fun r => simulateQ (wireBridge I) (mx r)) := by rw [simulateQ_bind]; rfl
      rw [hEq, isQueryBoundP_query_bind_iff] at hQB
      have hF : ¬ modelCls ℓ Pt (SessG ℓ).Domain 1 (.inl u) = true := by simp [modelCls]
      exact ih v rem (by simpa [hF] using hQB.2 v)
    · have hEq : simulateQ (wireBridge I)
          (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩)) >>= mx) =
          (liftM ((unifSpec + (MPrimG ℓ Pt + SessG ℓ)).query (I.enc g x)) >>=
            fun r => simulateQ (wireBridge I) (mx (I.dec g x r))) := by
        rw [simulateQ_bind]
        change ((I.dec g x <$> liftM ((unifSpec + (MPrimG ℓ Pt + SessG ℓ)).query (I.enc g x))) >>=
          fun y => simulateQ (wireBridge I) (mx y)) = _
        simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
      rw [hEq] at hQB
      have hStep : ∀ (qT : (unifSpec + (MPrimG ℓ Pt + SessG ℓ)).Domain)
          (_ : qT = .inr (B.toQ g x))
          (decF : (unifSpec + (MPrimG ℓ Pt + SessG ℓ)).Range qT → (I.cod g).denote)
          (_ : HEq decF (B.ansBack g x)),
          IsQueryBoundP (liftM ((unifSpec + (MPrimG ℓ Pt + SessG ℓ)).query qT) >>=
            fun r => simulateQ (wireBridge I) (mx (decF r))) P1 rem →
          (if (B.toQ g x).isLeft then 1 else 0) ≤ rem ∧
          ∀ a, Ok ⟨g, x⟩ a →
            WCost Ok (fun q => if (e_iso.toQ q).isLeft then 1 else 0) (mx a)
              (rem - (if (B.toQ g x).isLeft then 1 else 0)) := by
        rintro _ rfl decF hDec hQ; cases eq_of_heq hDec
        rw [isQueryBoundP_query_bind_iff] at hQ
        cases hL : B.toQ g x with
        | inl pq =>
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

private def prefixXQWt_loc (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) (hw4 : 4 ≤ w) (capM capS : ℕ)
    (q : (MPrimG ℓ Pt + SessG ℓ).Domain) : ℕ :=
  let gx := (prefixWireBij ℓ Pt MP w hw0).ofQ q
  (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS).XQ gx.1 gx.2 / 64

private theorem prefixXQWt_toQ_loc {ℓ w capM capS : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w)
    (g : (prefixLiftIface ℓ Pt MP w hw0).Tag)
    (x : ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote) :
    prefixXQWt_loc ℓ Pt MP w hw0 hw4 capM capS ((prefixWireBij ℓ Pt MP w hw0).toQ g x) =
      (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS).XQ g x / 64 := by
  dsimp only [prefixXQWt_loc]; rw [(prefixWireBij ℓ Pt MP w hw0).ofQ_toQ g x]

private theorem prefixLiftExactBuf_true_imp_qBufWD_loc {ℓ w nAns nIO : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (hLaw : LawfulBitCodec Pt) (MP : ModelPrimArgs ℓ Pt)
    (hw0 : 0 < w) (hw4 : 4 ≤ w) (hw64 : 64 ≤ w) (hnAns : nAns ≤ nIO)
    (rawLen : ℕ) (bs : List Bool)
    (h : prefixLiftExactBuf MP hw0 (fun _ _ => True) rawLen bs) :
    qBufWD (MPrimG ℓ Pt + SessG ℓ) w (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
      (prefixXQWt_loc ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO) rawLen bs := by
  refine qBufWE_imp_qBufWD (lawful_prefixWire_domain ℓ Pt hLaw) w _ _ rawLen bs ?_
  intro hh; obtain ⟨g, x, hg, -, hlen, hbs⟩ := h
  let Bij := prefixWireBij ℓ Pt MP w hw0
  refine ⟨Bij.toQ g x, hbs, fun a ha => ?_⟩
  rw [prefixXQWt_toQ_loc]
  rcases g with (⟨o, ho⟩ | (s | gS)) | r
  · have hnh : isNonHmacE2EOp o = true := hg
    let g0 : (prefixLiftIface ℓ Pt MP w hw0).Tag := .inl (.inl ⟨o, ho⟩)
    let S0 := e2eOpSer MP (e2eSessionTargetIfaceR ℓ Pt w hw0) w o ho hnh
    let qlen := (BitCodec.encode (Bij.toQ g0 x)).length
    let rExt := e2eOpRawExt ℓ o qlen
    have hbits : S0.2.bits x =
        BitCodec.encode (⟨g0, x⟩ : Σ g' : (prefixLiftIface ℓ Pt MP w hw0).Tag,
          ((prefixLiftIface ℓ Pt MP w hw0).dom g').denote) :=
      e2eOpSer_bits MP _ (e2eSessionWireBijR ℓ Pt w hw0) w o ho hnh x
    have hqlen_le_tS : qlen ≤ S0.2.time x := by have hbt := S0.2.bits_le_time x; rwa [hbits] at hbt
    have hrExt_ge : 1024 ≤ rExt :=
      (one_zero_two_four_le_e2eOpGuardCap ℓ o).trans (e2eOpGuardCap_le_rawExt ℓ o qlen)
    have hSh : prefixLiftShortAns ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO g0 x (Bij.ansBack g0 x a) :=
      prefixLiftShortAns_of_shortAnsAt MP hw0 le_rfl hnAns g0 x (Bij.ansBack g0 x a)
        (by rwa [Bij.fwd_back g0 x a])
    dsimp only [prefixLiftShortAns, g0] at hSh
    have hAnsLe : (BitCodec.encode (⟨Bij.toQ g0 x, a⟩ :
        Σ q', (MPrimG ℓ Pt + SessG ℓ).Range q')).length ≤ qlen + rExt := by
      have h1 := hSh hnh; rwa [Bij.fwd_back g0 x a] at h1
    have h64 : ∀ m, wordsFor w m ≤ (m + 63) / 64 := fun m => by
      simpa [wordsFor] using wordsFor_antitone_w (by decide : 0 < 64) hw64 m
    have hw1 : wordsFor w rawLen ≤ (qlen + 63) / 64 := by rw [hlen]; exact h64 qlen
    have hw2 : (packBits w (BitCodec.encode (⟨Bij.toQ g0 x, a⟩ :
        Σ q', (MPrimG ℓ Pt + SessG ℓ).Range q'))).length ≤ (qlen + rExt + 63) / 64 :=
      (packBits_length_le_wordsFor w _).trans ((wordsFor_mono_w w hAnsLe).trans (h64 _))
    have hXQ_ge : 2 * qlen + rExt + 126 ≤
        (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO).XQ g0 x := by
      dsimp only [prefixLiftQueryCode, g0]; simp only [hnh, ↓reduceDIte]
      split_ifs <;> dsimp only [qlen, rExt, S0, Bij, g0] at hqlen_le_tS hrExt_ge ⊢ <;> omega
    have hdiv_sum : (qlen + 63) / 64 + (qlen + rExt + 63) / 64 ≤
        (2 * qlen + rExt + 126) / 64 := by
      refine (Nat.le_div_iff_mul_le (by decide : 0 < 64)).2 ?_
      rw [Nat.add_mul]
      have hd1 := Nat.div_mul_le_self (qlen + 63) 64
      have hd2 := Nat.div_mul_le_self (qlen + rExt + 63) 64
      omega
    exact (Nat.add_le_add hw1 hw2).trans (hdiv_sum.trans (Nat.div_le_div_right hXQ_ge))
  · nomatch s
  · exfalso
    have htrue : (BitCodec.encode (Bij.toQ (.inl (.inr (.inr gS))) x)).head? = some true := rfl
    rw [hbs] at hh; exact Bool.noConfusion (Option.some.inj (hh.symm.trans htrue))
  · exact hg.elim

section PrefixPhaseAux

variable {ℓ w nAns nIO : ℕ} {Pt : Type}
  [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w) (hw192 : w ≤ 192)
  {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
  {qc : QueryCode (prefixLiftIface ℓ Pt MP w hw0)}
  (hA_eq : A = prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO)
  (hqc_eq : qc = prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO)
  (E : ExtCode (atomicPureOps ℓ Pt))
  (hE_ok : ExtOKOn (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
    w RAMMacros.none (aEnc ℓ Pt) 35 E)
  (hsc_ok : SampCodeOK (O := atomicPureOps ℓ Pt) w RAMMacros.none (aEnc ℓ Pt)
    A 35 (prefixSampCode ℓ Pt MP w hw0))
  (hqc_clean : QueryCodeCleanOn (O := atomicPureOps ℓ Pt)
    (prefixLiftWireShortAns ℓ Pt MP w hw0 nAns) w RAMMacros.none (aEnc ℓ Pt)
    A 35 e2eActiveTag qc)
  {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
  (pc : PhaseCode) (cm : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0) Γ t)
  (ρ : Env Γ) {X : Env Γ → ℕ} {tB fuel : ℕ}
  (hX : CompXB A E (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) cm X)
  (hOps : CompOps (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) cm)
  (hAct : QueriesIn e2eActiveTag cm)
  (hreq : compReq E (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) cm ≤ pc.room)
  (htB : 35 * compCostAtL cm ρ + X ρ ≤ tB)
  (hfuel : pc.tPre + tB + pc.tSuf + 1 ≤ fuel)
  (snap : RAMSnapshot numRegs) (bs : List Bool)
  {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
  (hds : DesSerOKG (prefixLiftIface ℓ Pt MP w hw0) w RAMMacros.none (aEnc ℓ Pt) A pc
    (compilePhase w E (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) pc cm)
    (compLen E (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) cm)
    tB snap bs cm ρ m Rel)
  (hfits : compFitsW w (aEnc ℓ Pt) A cm ρ)

include hw4 hw192 hA_eq hqc_eq hE_ok hsc_ok hqc_clean hX hOps hAct hreq htB hfuel hds hfits

/-- Shared `WCost` transport through `phase_clean_wCost_dom` and `WireIso.ofBij`. -/
private theorem prefixPhase_wCost_transport_loc {B : ℕ}
    (wt : (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Domain → ℕ)
    (wt' : (MPrimG ℓ Pt + SessG ℓ).Domain → ℕ)
    (hwt : ∀ q, wt' ((WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)).toQ q) ≤ wt q)
    (hWE : WCost (wireAnsOk A) wt (wireEval cm ρ) B) :
    ∀ c₀, ramLoad w snap bs = some c₀ →
      WCost (ShortAnsAt (MPrimG ℓ Pt + SessG ℓ)
          (ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns))) wt'
        (ramRunWithin (spec := MPrimG ℓ Pt + SessG ℓ) w RAMMacros.none
          (compilePhase w E (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) pc cm)
          fuel fuel c₀) B := by
  subst hA_eq; subst hqc_eq
  let sc := prefixSampCode ℓ Pt MP w hw0
  let qc := prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO
  let ansChal := ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
  let e_iso := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
  let P_wire := prefixLiftWireShortAns ℓ Pt MP w hw0 nAns
  have hGenCl := concreteCompileComp_cleanAtL_on P_wire E sc qc hE_ok hsc_ok hqc_clean
    (by decide) (by omega) hX hOps hAct
  have hW_phase := phase_clean_wCost_dom (I := prefixLiftIface ℓ Pt MP w hw0) P_wire hGenCl pc hreq
    fuel snap bs ρ htB hfuel hds hfits hWE
  intro c₀ hload
  have hW_run : WCost (ShortAnsAt (wireSpec (prefixLiftIface ℓ Pt MP w hw0)) (ansChal ∘ e_iso.toQ))
      wt (ramRunWithin (spec := wireSpec (prefixLiftIface ℓ Pt MP w hw0)) w RAMMacros.none
        (compilePhase w E (concreteExtCodeC sc qc) pc cm) fuel fuel c₀) B := by
    dsimp only [P_wire, prefixLiftWireShortAns, ansChal, e_iso] at hW_phase
    simpa [ramRunPhase, hload, compilePhase] using hW_phase
  have hW_tr := wCost_simulateQ_wireIso e_iso
    (fun q a ha => (shortAnsAt_wireIso_iff e_iso ansChal q a).1 ha) hwt _ B hW_run
  rwa [← ramRunWithin_transport e_iso] at hW_tr

/-- Unified 3-conjunct `(RAMPhaseMPrimCountAt ∧ RAMPhaseMPrimWordsAt ∧ RAMPhaseCanonQueriesWhere)`
builder for any phase of `hndlPrefixTransducer`. -/
private theorem prefixPhase_aux3_loc
    (hLaw : LawfulBitCodec Pt) (hw64 : 64 ≤ w) (hnAns : nAns ≤ nIO)
    (hqc_canon : ∀ (Q : ∀ g : (prefixLiftIface ℓ Pt MP w hw0).Tag,
      ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote → Prop),
      QueryCodeCanonOn (O := atomicPureOps ℓ Pt) (prefixLiftWireShortAns ℓ Pt MP w hw0 nAns) Q
        (prefixLiftExactBuf MP hw0 Q) w (aEnc ℓ Pt) A 35 e2eActiveTag qc)
    {qCap xCap : ℕ}
    (QDom : ∀ g : (prefixLiftIface ℓ Pt MP w hw0).Tag,
      ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote → Prop)
    (QBuf : ℕ → List Bool → Prop)
    (hQBuf : ∀ rawLen bs, prefixLiftExactBuf MP hw0 QDom rawLen bs → QBuf rawLen bs)
    (hQB : IsQueryBoundP (cm.eval ρ) (fun i => modelCls ℓ Pt (SessG ℓ).Domain 1 i = true) qCap)
    (hXle : X ρ ≤ xCap)
    (hWDom : WireQDom (prefixLiftIface ℓ Pt MP w hw0) A QDom (wireEval cm ρ)) :
    let p := compilePhase w E (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) pc cm
    let ansW := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessG ℓ).Domain => nAns)
    RAMPhaseMPrimCountAt (MPrimG ℓ Pt + SessG ℓ) w p fuel qCap ansW snap bs ∧
    RAMPhaseMPrimWordsAt (MPrimG ℓ Pt + SessG ℓ) w p fuel (xCap / 64) ansW snap bs ∧
    RAMPhaseCanonQueriesWhere (MPrimG ℓ Pt + SessG ℓ) w QBuf p fuel ansW snap bs := by
  subst hA_eq; subst hqc_eq
  let sc := prefixSampCode ℓ Pt MP w hw0
  let qc := prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO
  let ansW := ansBudgetSum (W₁ := MPrimG ℓ Pt) (W₂ := SessG ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
  let e_iso := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
  let wtC : (MPrimG ℓ Pt + SessG ℓ).Domain → ℕ := fun q => if q.isLeft then 1 else 0
  let wtW := prefixXQWt_loc ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO
  have hw35 : 23 * w + 30 ≤ 128 * 35 := by omega
  refine ⟨fun c₀ hload => ?_, fun c₀ hload => ?_, ?_⟩
  · exact ramMPrimCountAt_of_wCost ansW wtC
      (fun bs' q rest hd hh => by simp [wtC, decode_sum_head_false_isLeft bs' q rest hd hh])
      w _ fuel fuel qCap c₀
      (prefixPhase_wCost_transport_loc MP hw0 hw4 hw192 rfl rfl E hE_ok hsc_ok hqc_clean pc cm ρ
        hX hOps hAct hreq htB hfuel snap bs hds hfits (fun q => wtC (e_iso.toQ q)) wtC
        (fun _ => le_rfl)
        (wCost_of_isQueryBoundP_wireBridge_loc _ (wireEval cm ρ) qCap
          (by rwa [wireBridge_sound cm ρ])) c₀ hload)
  · have hGenCan := concreteCompileComp_canonAtL_on E sc qc hE_ok hsc_ok
      (hqc_canon (fun _ _ => True)) (by decide) hw35 hX hOps hAct
    have hCanBuf := ramPhaseCanonQueriesWhere_mono (MPrimG ℓ Pt + SessG ℓ)
      (prefixLiftExactBuf_true_imp_qBufWD_loc hLaw MP hw0 hw4 hw64 hnAns)
      (ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e_iso ansW w (aEnc ℓ Pt) _ (fun _ _ => True)
        (prefixLiftExactBuf MP hw0 (fun _ _ => True)) pc cm hGenCan hreq tB fuel snap bs ρ
        htB m Rel hfits (wireQDom_of_compQFit _ _ _ (compQFit_true _ cm ρ)) hds)
    have hWC_div : WCost (wireAnsOk (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO))
        (fun q => qc.XQ q.1 q.2 / 64) (wireEval cm ρ) (xCap / 64) :=
      wCost_mono (wCost_of_compXB_div (D := 64) (Uq := fun _ => True) (by decide)
        (fun g _ x => by
          dsimp only [concreteExtCodeC, asmExtCodeC, mkExtCodeC]
          exact (Nat.mul_div_le (qc.XQ g x) 64).trans (Nat.le_add_right _ 6))
        hX (queriesIn_true cm) ρ)
        (Nat.div_le_div_right hXle)
    exact ramMPrimWordsAt_of_wCost_canonD ansW wtW w _ fuel fuel (xCap / 64) c₀
      (hCanBuf c₀ hload)
      (prefixPhase_wCost_transport_loc MP hw0 hw4 hw192 rfl rfl E hE_ok hsc_ok hqc_clean pc cm ρ
        hX hOps hAct hreq htB hfuel snap bs hds hfits (fun q => qc.XQ q.1 q.2 / 64) wtW
        (fun ⟨g, x⟩ => by dsimp only [wtW, e_iso, WireIso.ofBij]; rw [prefixXQWt_toQ_loc])
        hWC_div c₀ hload)
  · have hGenCan := concreteCompileComp_canonAtL_on E sc qc hE_ok hsc_ok (hqc_canon QDom)
      (by decide) hw35 hX hOps hAct
    exact ramPhaseCanonQueriesWhere_mono (MPrimG ℓ Pt + SessG ℓ) hQBuf
      (ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e_iso ansW w (aEnc ℓ Pt) _ QDom
        (prefixLiftExactBuf MP hw0 QDom) pc cm hGenCan hreq tB fuel snap bs ρ
        htB m Rel hfits hWDom hds)

end PrefixPhaseAux

private theorem preSum_inl_time_le_guardedTSP_loc {S : Setup} {ℓ qep w n : ℕ} {Pt : Type}
    [BitCodec Pt] (t : (BhG S ℓ).Domain) (r : (e2eTargetGameCodecSat S ℓ Pt w).R.denote)
    (hSh : ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t
      ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r)) :
    4 + 3 + (5 + (compPreSumSer S ℓ w Pt).time
      (.inl ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r)) + 5) ≤
      guardedTSP (sessionIOBound ℓ qep n) := by
  have hEnc := encode_bhG_range_le_of_shortAnsAt t _ hSh
  rcases t with (kq | cq) | ⟨i, sq⟩
  · exact (compPreSumSer_inl_tS_le S ℓ w Pt (.inl (.inl kq)) r hEnc).trans
      (by dsimp only [guardedTSP, bhAnsBudgetTight]; clear * -; bound_solve)
  · exact (compPreSumSer_inl_tS_le S ℓ w Pt (.inl (.inr cq)) r hEnc).trans
      (by dsimp only [guardedTSP, bhAnsBudgetTight]; clear * -; bound_solve)
  · have hIO := hEnc.trans (bhAnsBudgetTight_le_sessionIOBound S ℓ qep n (.inr ⟨i, sq⟩))
    have ht := (bhRespPairSer_time_tight48_sm S ℓ w Pt (π := [true]) (by decide) i sq r).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 48 hIO) 1200)
    have hn0 : (navCode ([] : List Bool)).length = 1 := rfl
    change (bhRespPairSer S ℓ w Pt [true]).time
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inr ⟨i, sq⟩), r) ≤ _ at ht
    dsimp only [compPreSumSer, nsersBranch, nsersPrefixed, List.length_singleton, guardedTSP]
    rw [hn0]
    change 4 + 3 + (5 + (1 + 3 + (16 + (bhRespPairSer S ℓ w Pt [true]).time
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inr ⟨i, sq⟩), r))) + 5) ≤ _
    clear * - ht; omega

private theorem respPair_time_le_of_shortAnsAt_inl_loc {S : Setup} {ℓ w : ℕ} {Pt : Type}
    [BitCodec Pt] (t : (BhG S ℓ).Domain) (ht : ∃ x, t = .inl x)
    (r : (e2eTargetGameCodecSat S ℓ Pt w).R.denote)
    (hSh : ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t
      ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r)) :
    2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r) + 5) ≤ guardedTSR := by
  have hEnc := encode_bhG_range_le_of_shortAnsAt t _ hSh
  obtain ⟨kq | cq, rfl⟩ := ht
  · exact (bhRespPairSer_tS_le S ℓ w Pt (.inl (.inl kq)) r hEnc).trans
      (by dsimp only [guardedTSR, bhAnsBudgetTight]; clear * -; bound_solve)
  · exact (bhRespPairSer_tS_le S ℓ w Pt (.inl (.inr cq)) r hEnc).trans
      (by dsimp only [guardedTSR, bhAnsBudgetTight]; clear * -; bound_solve)

private theorem compPreSaveQ_dsPre_tight_strong_loc {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw4 : 4 ≤ w) (M : RAMMacros) (A : AnsPred I)
    (R : TwoStageCostedReduction O I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (PausedT₀ : (BhG S ℓ).Domain → Prop)
    (respOK : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop)
    (FB HB dst room Δ q₁ q₂ xMax lB tB tD tS : ℕ)
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    {t : (BhG S ℓ).Domain} {m : ℕ} (hm : m < q₁) {snap : RAMSnapshot numRegs} {s : R.σ.denote}
    (hInl : ∀ r s',
      .inl (r, s') ∈ gsupp I A (wireEval R.handlePre
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) →
      4 + 3 + (5 + (compPreSumSer S ℓ w Pt).time
        (.inl ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r)) + 5) ≤ tS ∧
        respOK t ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r))
    (hInr : ∀ ctx pv s',
      .inr (ctx, pv, s') ∈ gsupp I A (wireEval R.handlePre
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) →
      PausedT₀ t)
    (htSR : 37250 ≤ tS)
    (hW : NatWidthOK w HB Δ (q₁ + q₂ + 1) tS) (hL : LayoutOK FB HB dst room) (hdst3 : 3 ≤ dst)
    (hΔ : tD + tB ≤ Δ)
    (hinv : Inv1N w (aEnc ℓ Pt) HB Δ q₁ q₂ R.σ (m + 1) snap s)
    (hin : InOK w HB ((bhGame S ℓ).encQ t))
    (htD : bhQueryTightTD w ((bhGame S ℓ).encQ t).length ≤ tD) :
    DesSerOKG I w M (@sEnc (atomicSig ℓ Pt) _) A
      (compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD tS dst)
      (phaseProg (compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body) lB tB
      snap ((bhGame S ℓ).encQ t) R.handlePre
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs)
           (o : ((e2eTargetGameCodecSat S ℓ Pt w).R.denote × R.σ.denote) ⊕
                (PrefixCtx × R.π.denote × R.σ.denote)) =>
        match o with
        | .inl (v, s') =>
            ∃ resp, p.1 = false :: resp ∧
              resp = @BitCodec.encode ((BhG S ℓ).Range t) (OracleRangeCodec.codec t)
                ((bhGame S ℓ).decR t resp) ∧
              (bhGame S ℓ).decR t resp = (e2eTargetGameCodecSat S ℓ Pt w).rdec t v ∧
              respOK t ((e2eTargetGameCodecSat S ℓ Pt w).rdec t v) ∧
              Inv1N w (aEnc ℓ Pt) HB Δ q₁ q₂ R.σ m p.2 s'
        | .inr (c, pv, s') =>
            PausedT₀ t ∧ ∃ chBits, p.1 = true :: chBits ∧
              chBits.length = 768 ∧
              (prefixWire S ℓ Pt).cCh.decode chBits = some (c, []) ∧
              (prefixWire S ℓ Pt).cCh.decodeOut chBits = c ∧
              InvPQT S ℓ w FB HB Δ q₁ q₂ Pt R.π R.σ t p.2 pv s') := by
  rw [sEnc_eq_aEnc ℓ Pt]
  have hw0 : 0 < w := by omega
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  set pc := compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD tS dst with hpcDef
  set P := phaseProg pc body with hPdef
  set bs := (bhGame S ℓ).encQ t
  obtain ⟨-, hWH⟩ := hW; obtain ⟨-, hHB0, hFB⟩ := hL; obtain ⟨hinv1, hinv2, hinv3⟩ := hinv
  set Hm := Hmax HB Δ (q₁ + q₂ + 1)
  have hk1 : (q₁ + q₂ + 1 - (m + 1 + q₂ + 1) + 1) * Δ + Δ ≤
      (q₁ + q₂ + 1 - (m + q₂ + 1) + 1) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hk2 : (q₁ + q₂ + 1 - (m + q₂ + 1) + 1) * Δ ≤ (q₁ + q₂ + 1 + 2) * Δ :=
    Nat.mul_le_mul_right _ (by omega)
  have hkP : (q₁ + q₂ + 1 - (m + q₂ + 1) + 1) * Δ ≤ (q₁ + q₂ + 1 - (q₂ + 1) + 1) * Δ :=
    Nat.mul_le_mul_right _ (by omega)
  have hHm' : Hm = HB + (q₁ + q₂ + 1 + 2) * Δ := rfl
  have hFm : Fits w Hm := lt_of_le_of_lt (by omega) hWH
  have hload := ramLoad_eq w HB snap bs hin (lt_of_le_of_lt (by omega) hFm)
  have hhp0 : (loadCfg w snap bs).data.regs regHp = snap.data.regs regHp := rfl
  have hst0 : (loadCfg w snap bs).data.regs regSt = snap.data.regs regSt := rfl
  have hDpre : DesPre w HB tD bs (loadCfg w snap bs) :=
    ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, by omega,
      by rw [hhp0]; exact lt_of_le_of_lt (by omega) hWH⟩
  have h0 : Computational.Proofs.WordRAM.RamLib.Spec.BlockAt P 0
      (bhQueryDesCode S ℓ w Pt hw4 0 ++ (stStoreCode FB ++ (body ++ (preQLoadSaveCode dst ++
        (natSerSufS 4 (compPreSumSer S ℓ w Pt) (bhQueryDesLen + 5 + lB + 25) ++
          [.halt regOut regLen]))))) := by
    rw [hPdef, hpcDef]; simp only [phaseProg, compPreSaveQPC, List.append_assoc]
    exact Computational.Proofs.WordRAM.Compile.CompileCodec.blockAt_whole _
  have hDes := bhQueryDes_desOK_tight (S := S) (ℓ := ℓ) (Pt := Pt) hw4 (spec := wireSpec I) M P 0
    HB tD (fun bs' q' => bs' = bs ∧ q' = Cd.qenc t)
    (fun _ _ ⟨hb, hq⟩ => ⟨t, hb, hq, hb ▸ hin.1, hb ▸ htD⟩) h0.left
  let PserS : (Ty.sum (.prod Cd.Q Cd.R) (.prod Cd.Q (prefixCtxT (ℓ := ℓ) (Pt := Pt)))).denote → Prop
    | .inl (q, r) => q = Cd.qenc t ∧ 4 + 3 + (5 + (compPreSumSer S ℓ w Pt).time (.inl (q, r)) + 5) ≤ tS
    | .inr _ => True
  have htS_all : ∀ u, PserS u → 4 + 3 + (5 + (compPreSumSer S ℓ w Pt).time u + 5) ≤ tS := by
    rintro (⟨_, _⟩ | ⟨q, ctx⟩) hu
    · exact hu.2
    · exact le_trans (compPreSumSer_inr_tS_le S ℓ w Pt q ctx) htSR
  refine desSerOKG_of_V (natDesSerOK_haltVS hw0 M (aEnc ℓ Pt) pc body lB tB
    bhQueryDesLen 4 3 HB Hm tD tS (bhQueryDesCode S ℓ w Pt hw4 0) (compPreSumSer S ℓ w Pt)
    (stStoreCode FB) (preQLoadSaveCode dst) HB (bhQueryDesCode_length S ℓ w Pt hw4 0) hlB
    rfl rfl rfl rfl (by simp [hpcDef, compPreSaveQPC, stStoreCode])
    (by simp [hpcDef, compPreSaveQPC, preQLoadSaveCode]) _ hDes PserS
    (fun bs' u => bs' = (compPreSumSer S ℓ w Pt).bits u) htS_all (fun _ _ => rfl) snap bs _
    hload _ ⟨rfl, rfl⟩ hDpre _
    (t := .sum (.prod Cd.R R.σ) (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod R.π R.σ)))
    id _ _ ?_)
  intro cD hD
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ :=
    desStore_facts w (aEnc ℓ Pt) FB HB tD Cd.Q (Cd.qenc t) (loadCfg w snap bs) hD (by omega)
  rw [hhp0] at f3 f4 f8; rw [hst0] at f5 f6
  set c1 := execs (stStoreCode FB) cD
  have hagree : AgreeOn HB (snap.data.regs regHp) snap.data.mem c1.data.mem := fun a _ _ => by
    rw [f8 a (by omega) (by omega) (by omega)]
    exact writeWords_input_ge _ bs w a (by have := hin.2; omega)
  have hs : Repr w (aEnc ℓ Pt) HB (cD.data.regs regHp) c1.data.mem R.σ s (c1.data.mem FB) := by
    rw [f6]; exact Repr_transfer w (aEnc ℓ Pt) hagree (by omega) R.σ s _ hinv3
  refine ⟨stStoreCode_safe w FB cD (lt_of_le_of_lt (by omega) hFm), ?_, ?_⟩
  · show FrameRepr w (aEnc ℓ Pt) HB (c1.data.regs regHp) c1.data.mem (c1.data.regs regFp)
        (.cons s (.cons (Cd.qenc t) .nil)) [0, 1] ∧
      (∀ o ∈ [0, 1], o < dst) ∧ 0 < HB ∧ c1.data.regs regFp + dst + room ≤ HB ∧
      HB ≤ c1.data.regs regHp ∧ Fits w (c1.data.regs regHp + tB) ∧
      EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons (Cd.qenc t) .nil))
    rw [f1, f2]
    exact ⟨⟨hs, f7, trivial⟩, fun o ho => by simp at ho; omega, hHB0, by omega, by omega,
      lt_of_le_of_lt (by omega) hFm,
      ⟨Repr_valFitsW w (aEnc ℓ Pt) _ _ _ R.σ s _ hs,
       Repr_valFitsW w (aEnc ℓ Pt) _ _ _ _ _ _ f7, trivial⟩⟩
  · intro v c' hv hG
    obtain ⟨d1, d2, d3, d4, d5⟩ := hv
    simp only [f1, f2, hpcDef, compPreSaveQPC] at d1 d2 d3 d4 d5
    obtain ⟨g1, g2, g3, -, g5⟩ := preQLoadSaveCode_exec dst c'
    rw [d1] at g2 g5
    set m1 := Function.update c'.data.mem (FB + 2) (c'.data.mem (FB + 1)) with hm1Def
    have hm1_ge : ∀ a, HB ≤ a → m1 a = c'.data.mem a := fun a _ => by
      rw [hm1Def, Function.update_of_ne (by omega)]
    have hm1_dst : m1 (FB + dst) = c'.data.mem (FB + dst) := by
      rw [hm1Def, Function.update_of_ne (by omega)]
    have hm1_1 : m1 (FB + 1) = c'.data.mem (FB + 1) := by
      rw [hm1Def, Function.update_of_ne (by omega)]
    have hm1_2 : m1 (FB + 2) = c'.data.mem (FB + 1) := by rw [hm1Def, Function.update_self]
    set cL := execs (preQLoadSaveCode dst) c'
    set m2 := Function.update (Function.update (Function.update (Function.update m1
        (c'.data.regs regHp) (m1 (FB + 1))) (c'.data.regs regHp + 1) (m1 (m1 (m1 (FB + dst) + 1))))
        (c'.data.regs regHp + 2) (m1 (m1 (FB + dst)))) (c'.data.regs regHp + 3) (c'.data.regs regHp)
      with hm2Def
    have hu4 : ∀ a < c'.data.regs regHp, m2 a = m1 a := fun a ha => by
      simp [hm2Def, Function.update_of_ne (by omega : a ≠ c'.data.regs regHp + 3),
        Function.update_of_ne (by omega : a ≠ c'.data.regs regHp + 2),
        Function.update_of_ne (by omega : a ≠ c'.data.regs regHp + 1),
        Function.update_of_ne (by omega : a ≠ c'.data.regs regHp)]
    have hagBody : AgreeOn HB (cD.data.regs regHp) c1.data.mem c'.data.mem :=
      fun a _ ha2 => d5 a ha2 (Or.inr (by omega))
    have hqR' : Repr w (aEnc ℓ Pt) HB (c'.data.regs regHp) c'.data.mem
        Cd.Q (Cd.qenc t) (c'.data.mem (FB + 1)) := by
      rw [d5 (FB + 1) (by omega) (Or.inl (by omega))]
      exact Repr_transfer w (aEnc ℓ Pt) hagBody d2 _ _ _ f7
    have hagL : AgreeOn HB (c'.data.regs regHp) c'.data.mem cL.data.mem :=
      fun a ha1 ha2 => by rw [g5, hu4 a ha2, hm1_ge a ha1]
    have hmL2_slot : cL.data.mem (FB + 2) = c'.data.mem (FB + 1) := by
      rw [g5, hu4 (FB + 2) (by omega), hm1_2]
    have hmL0 : cL.data.mem (c'.data.regs regHp) = c'.data.mem (FB + 1) := by
      rw [g5, hm2Def]; simp [hm1_1]
    have hmL1 : cL.data.mem (c'.data.regs regHp + 1) = m1 (m1 (m1 (FB + dst) + 1)) := by
      rw [g5, hm2Def]; simp
    have hmL2 : cL.data.mem (c'.data.regs regHp + 2) = m1 (m1 (FB + dst)) := by
      rw [g5, hm2Def]; simp
    have hmL3 : cL.data.mem (c'.data.regs regHp + 3) = c'.data.regs regHp := by
      rw [g5, hm2Def]; simp
    have hBranch : HB ≤ c'.data.mem (FB + dst) → c'.data.mem (FB + dst) + 2 ≤ c'.data.regs regHp →
        HB ≤ c'.data.mem (c'.data.mem (FB + dst) + 1) →
        c'.data.mem (c'.data.mem (FB + dst) + 1) + 2 ≤ c'.data.regs regHp →
        Computational.Proofs.WordRAM.Compile.Prims.SafeAll w (preQLoadSaveCode dst) c' ∧
        m1 (m1 (m1 (FB + dst) + 1)) = c'.data.mem (c'.data.mem (c'.data.mem (FB + dst) + 1)) ∧
        m1 (m1 (FB + dst)) = c'.data.mem (c'.data.mem (FB + dst)) ∧
        m1 (m1 (m1 (FB + dst) + 1) + 1) =
          c'.data.mem (c'.data.mem (c'.data.mem (FB + dst) + 1) + 1) := fun hA hA2 hB hB2 => by
      have hq : m1 (m1 (FB + dst) + 1) = c'.data.mem (c'.data.mem (FB + dst) + 1) := by
        rw [hm1_dst, hm1_ge _ (by omega)]
      refine ⟨preQLoadSaveCode_safe w dst c' (lt_of_le_of_lt (by omega) hFm) hdst3
          (by rw [d1]; exact lt_of_le_of_lt (by omega) hFm)
          (by rw [d1]; exact lt_of_le_of_lt (by omega) hFm) (by rw [d1]; omega)
          (by rw [d1]; exact lt_of_le_of_lt (by omega) hFm)
          (by rw [d1]; exact lt_of_le_of_lt (by omega) hFm) (lt_of_le_of_lt (by omega) hWH),
        by rw [hq, hm1_ge _ (by omega)], by rw [hm1_dst, hm1_ge _ (by omega)],
        by rw [hq, hm1_ge _ (by omega)]⟩
    have hPairRepr : ∀ {u : Ty (atomicSig ℓ Pt)} (x : u.denote),
        Repr w (aEnc ℓ Pt) HB (c'.data.regs regHp) c'.data.mem u x
          (c'.data.mem (c'.data.mem (c'.data.mem (FB + dst) + 1))) →
        m1 (m1 (m1 (FB + dst) + 1)) = c'.data.mem (c'.data.mem (c'.data.mem (FB + dst) + 1)) →
        Repr w (aEnc ℓ Pt) HB (c'.data.regs regHp + 4) cL.data.mem (.prod Cd.Q u) (Cd.qenc t, x)
          (cL.data.mem (c'.data.regs regHp + 2 + 1)) := fun x hx hpm => by
      rw [show c'.data.regs regHp + 2 + 1 = c'.data.regs regHp + 3 by omega, hmL3]
      exact ⟨by omega, by omega, by omega,
        by rw [hmL0]; exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ hqR',
        by rw [hmL1, hpm]; exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ hx⟩
    rcases v with ⟨r, s'⟩ | ⟨ctx, pv, s'⟩
    · obtain ⟨_, p1, p2, ptag, _, q1, q2, hrR, hsR⟩ := d4
      obtain ⟨hPr, hROK⟩ := hInl r s' hG
      obtain ⟨hSafe, hpay_m1, htag_m1, hst_m1⟩ := hBranch p1 p2 q1 q2
      refine ⟨hSafe, .inl (Cd.qenc t, r), ⟨rfl, hPr⟩,
        ⟨by rw [g1, g3]; exact ⟨by omega, by omega, le_rfl, by rw [hmL2, htag_m1, ptag],
              hPairRepr r hrR hpay_m1⟩,
          by rw [g3]; omega, by rw [g3]; omega, hWH⟩, fun c'' o1 o3 _ o5 o6 => ?_⟩
      let _ : ∀ q : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range q) := OracleRangeCodec.codec
      have hDec := bhGame_decR_bhRespPairSer S ℓ w Pt [true] t r
      have hBits := bhRespPairSer_bits S ℓ w Pt [true] t r
      refine ⟨(bhRespPairSer S ℓ w Pt [true]).bits (Cd.qenc t, r), o1,
        hBits.trans (congrArg BitCodec.encode hDec.symm), hDec, hDec ▸ hROK, ?_⟩
      simp only [Inv1N, InvN, haltSnap]; rw [o3, g3, o5, g2, hst_m1]
      exact ⟨by omega, by omega, Repr_stable w (aEnc ℓ Pt)
        (fun a _ ha => by rw [o6 a (by rw [g3]; exact ha)]; exact hagL a (by omega) ha)
        R.σ s' _ hsR⟩
    · obtain ⟨_, p1, p2, ptag, _, q1, q2, hcR, hpsR⟩ := d4
      obtain ⟨hSafe, hpay_m1, htag_m1, hst_m1⟩ := hBranch p1 p2 q1 q2
      refine ⟨hSafe, .inr (Cd.qenc t, ctx), trivial,
        ⟨by rw [g1, g3]; exact ⟨by omega, by omega, le_rfl, by rw [hmL2, htag_m1, ptag],
              hPairRepr ctx hcR hpay_m1⟩,
          by rw [g3]; omega, by rw [g3]; omega, hWH⟩, fun c'' o1 o3 _ o5 o6 => ?_⟩
      have hLawCtx : LawfulBitCodec PrefixCtx := lawful_prefixCtx
      refine ⟨hInr ctx pv s' hG, BitCodec.encode ctx, o1, encode_prefixCtx_length ctx,
        by change BitCodec.decode (BitCodec.encode ctx) = some (ctx, []); simpa using hLawCtx ctx [],
        nativeWire_decodeOut_encode hLawCtx _ ctx, ?_, ?_⟩
      · simp only [InvPN, InvN, haltSnap]; rw [o3, g3, o5, g2, hst_m1]
        exact ⟨by omega, by omega, Repr_stable w (aEnc ℓ Pt)
          (fun a _ ha => by rw [o6 a (by rw [g3]; exact ha)]; exact hagL a (by omega) ha)
          (.prod R.π R.σ) (pv, s') _ hpsR⟩
      · simp only [haltSnap]; rw [o3, g3, o6 (FB + 2) (by rw [g3]; omega), hmL2_slot]
        exact Repr_stable w (aEnc ℓ Pt)
          (fun a _ ha => by rw [o6 a (by rw [g3]; exact ha)]; exact hagL a (by omega) ha)
          _ _ _ hqR'

private theorem bhE2ECostBudgetByKindN_le_two_mul_bhE2ECostBudgetMin_loc
    (S : Setup) (b : QueryBudget) (qStart qDR qInst qep ℓ w : ℕ)
    (hw192 : w ≤ 192)
    (h3q : 3 * (b.q_total + qStart + qDR) + 1 < 2 ^ w) :
    bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ ≤
      2 * bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ := by
  have hM_on : min b.q_on b.q_total ≤ b.q_total := Nat.min_le_right _ _
  have hM_ro : min b.q_ro b.q_total ≤ b.q_total := Nat.min_le_right _ _
  have hLogLe : Nat.log 2 (min b.q_ro b.q_total + 2 * (min b.q_on b.q_total + qStart + qDR) + 1) ≤ 191 := by
    have hPow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
    have hArgLt : min b.q_ro b.q_total + 2 * (min b.q_on b.q_total + qStart + qDR) + 1 < 2 ^ 192 :=
      lt_of_le_of_lt (by clear * - hM_on hM_ro; omega) (lt_of_lt_of_le h3q hPow)
    have hLt := Nat.log_lt_of_lt_pow (by omega) hArgLt; clear * - hLt; omega
  have hMFJ : 25000 ≤ _root_.CryptoGames.LibsignalSession.maxForwardJumps := by
    unfold _root_.CryptoGames.LibsignalSession.maxForwardJumps; decide
  have hRoTerm :
      2 ^ 13 * (min b.q_ro b.q_total + (min b.q_on b.q_total + qStart + qDR)) *
        (Nat.log 2 (min b.q_ro b.q_total + 2 * (min b.q_on b.q_total + qStart + qDR) + 1) + 1 + 4) ≤
      2 ^ 10 * (b.q_total + qStart + qDR + 1) * 25000 := by
    have hL : 2 ^ 13 * (min b.q_ro b.q_total + (min b.q_on b.q_total + qStart + qDR)) *
        (Nat.log 2 (min b.q_ro b.q_total + 2 * (min b.q_on b.q_total + qStart + qDR) + 1) + 1 + 4) ≤
        2 ^ 13 * (2 * (b.q_total + qStart + qDR + 1)) * 196 := by
      clear * - hM_on hM_ro hLogLe; bound_solve
    have hM := Nat.mul_le_mul_right (b.q_total + qStart + qDR + 1) (by decide : (2 : ℕ) ^ 13 * 2 * 196 ≤ 2 ^ 10 * 25000)
    have hE1 : 2 ^ 13 * (2 * (b.q_total + qStart + qDR + 1)) * 196 =
        (2 ^ 13 * 2 * 196) * (b.q_total + qStart + qDR + 1) := by nat_ring
    have hE2 : (2 ^ 10 * 25000) * (b.q_total + qStart + qDR + 1) =
        2 ^ 10 * (b.q_total + qStart + qDR + 1) * 25000 := by nat_ring
    exact hL.trans (by rw [hE1, ← hE2]; exact hM)
  let inner : ℕ → ℕ := fun q =>
    q + min q S.N_opk_tot + min qStart (min q S.N_send_tot) + qInst + Nat.log 2 qep +
      10 * (min q S.N_id + min q S.N_spk_tot + min q S.N_send_tot + min q S.N_recv_tot) +
      _root_.CryptoGames.LibsignalSession.maxForwardJumps + ℓ + 1
  have hInnerGe : ∀ q, 25000 ≤ inner q := fun q => by dsimp only [inner]; clear * - hMFJ; omega
  unfold bhE2ECostBudgetMin
  rcases le_total (bhE2ECostBudget S b qStart qDR qInst qep ℓ)
      (bhE2ECostBudgetSplit S b qStart qDR qInst qep ℓ) with hle | hle
  · rw [Nat.min_eq_left hle]; unfold bhE2ECostBudgetByKindN bhE2ECostBudget; dsimp only
    have hId : min (min b.q_on b.q_total) S.N_id ≤ min b.q_total S.N_id := min_le_min_right _ hM_on
    have hSpk : min (min b.q_on b.q_total) S.N_spk_tot ≤ min b.q_total S.N_spk_tot := min_le_min_right _ hM_on
    have hOpk : min (min b.q_on b.q_total) S.N_opk_tot ≤ min b.q_total S.N_opk_tot := min_le_min_right _ hM_on
    have hSend : min (min b.q_on b.q_total) S.N_send_tot ≤ min b.q_total S.N_send_tot := min_le_min_right _ hM_on
    have hRecv : min (min b.q_on b.q_total) S.N_recv_tot ≤ min b.q_total S.N_recv_tot := min_le_min_right _ hM_on
    have hInst : min qStart (min (min b.q_on b.q_total) S.N_send_tot) ≤
        min qStart (min b.q_total S.N_send_tot) := min_le_min_left _ hSend
    have hInLe : inner (min b.q_on b.q_total) ≤ inner b.q_total := by
      dsimp only [inner]; clear * - hM_on hId hSpk hOpk hSend hRecv hInst; bound_solve
    have hT1 : 2 ^ 10 * (min b.q_on b.q_total + qStart + qDR + 1) * inner (min b.q_on b.q_total) ≤
        2 ^ 10 * (b.q_total + qStart + qDR + 1) * inner b.q_total := by
      clear * - hM_on hInLe; bound_solve
    have hT2 := hRoTerm.trans (Nat.mul_le_mul_left _ (hInnerGe b.q_total))
    have hT3 : 2 ^ 13 * min qStart (min (min b.q_on b.q_total) S.N_send_tot) *
          (min (min b.q_on b.q_total) S.N_id + min (min b.q_on b.q_total) S.N_spk_tot +
            min (min b.q_on b.q_total) S.N_recv_tot + 1) ≤
        2 ^ 13 * min qStart (min b.q_total S.N_send_tot) *
          (min b.q_total S.N_id + min b.q_total S.N_spk_tot + min b.q_total S.N_recv_tot + 1) := by
      clear * - hInst hId hSpk hRecv; bound_solve
    change _ ≤ 2 * (2 ^ 10 * (b.q_total + qStart + qDR + 1) * inner b.q_total + _)
    dsimp only [inner] at hT1 hT2 ⊢; clear * - hT1 hT2 hT3; omega
  · rw [Nat.min_eq_right hle]; unfold bhE2ECostBudgetByKindN bhE2ECostBudgetSplit; dsimp only
    have hT1 : 2 ^ 10 * (min b.q_on b.q_total + qStart + qDR + 1) * inner (min b.q_on b.q_total) ≤
        2 ^ 11 * (b.q_total + qStart + qDR + 1) * inner (min b.q_on b.q_total) := by
      clear * - hM_on; bound_solve
    have hT2 := hRoTerm.trans
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : (2 : ℕ) ^ 10 ≤ 2 ^ 11))
        (hInnerGe (min b.q_on b.q_total)))
    dsimp only [inner] at hT1 hT2; clear * - hT1 hT2; omega

private theorem encode_rdec_dlIj_le_of_valFitsW_loc {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (hw192 : w ≤ 192) (t : (BhG S ℓ).Domain) (ht : isBhDlOrIj t)
    (r : (e2eTargetGameCodecSat S ℓ Pt w).R.denote)
    (hFit : ValFitsW w (aEnc ℓ Pt) (e2eTargetGameCodecSat S ℓ Pt w).R r) :
    letI : ∀ q : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range q) := OracleRangeCodec.codec
    (BitCodec.encode ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r)).length ≤ 8 * ℓ + 1024 := by
  let _ : ∀ q : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range q) := OracleRangeCodec.codec
  have h2pow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hNatLen : ∀ {m : ℕ}, m < 2 ^ w → (BitCodec.encode m).length ≤ 2 * 192 + 2 := fun {m} hm => by
    change (((_root_.MainSecurity.natToBits m).flatMap fun b => [true, b]) ++ [false, false]).length ≤ _
    have hnb : (_root_.MainSecurity.natToBits m).length ≤ 192 :=
      (natToBits_length_le_iff 192 m).2 (lt_of_lt_of_le hm h2pow)
    list_sum_solve
  have hPlainLen : ∀ (m : CryptoGames.CBC.Plain ℓ), (BitCodec.encode m).length = 8 * ℓ := fun m => by
    change (m.toList.flatMap BitCodec.encode).length = 8 * ℓ
    have hbv : ∀ b : BitVec 8, (BitCodec.encode b).length = 8 := fun _ => List.length_ofFn
    rw [List.length_flatMap]; simp only [hbv, List.map_const', List.sum_replicate, smul_eq_mul,
      m.toList_length]; exact Nat.mul_comm ℓ 8
  have hOpt : ∀ (rr? : (Ty.opt (_root_.ReductionDsl.recvResultT (ℓ := ℓ) (Pt := Pt))).denote),
      ValFitsW w (aEnc ℓ Pt) (.opt (_root_.ReductionDsl.recvResultT (ℓ := ℓ) (Pt := Pt))) rr? →
      (BitCodec.encode (rr?.map (_root_.ReductionDsl.recvResultDec (ℓ := ℓ) (Pt := Pt)))).length ≤
        8 * ℓ + 1024 := by
    rintro (_ | ⟨⟩ | ⟨ep, idx, m?⟩) hrr
    · change ([false] : List Bool).length ≤ _; simp
    · change ([true, false] : List Bool).length ≤ _; simp
    · have lep := hNatLen hrr.1; have lidx := hNatLen hrr.2.1
      rcases m? with _ | m
      · change (true :: true :: (BitCodec.encode ep ++ (BitCodec.encode idx ++ [false]))).length ≤ _
        list_sum_solve
      · change (true :: true :: (BitCodec.encode ep ++
          (BitCodec.encode idx ++ (true :: BitCodec.encode m)))).length ≤ _
        have hm := hPlainLen m; list_sum_solve
  rcases t with (_ | _) | ⟨_, (((_ | _) | _) | _) | _⟩
  all_goals try exact False.elim ht
  all_goals rcases r with _ | sr
  all_goals try (change ([false] : List Bool).length ≤ _; simp)
  all_goals exact hOpt sr.2.1 hFit.2.1

private theorem envFitsW_of_desSerOKG_loc {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool} {Ans : AnsPred I}
    {pc : PhaseCode} {p : RAMProgram numRegs} {lB tB : ℕ} {snap : RAMSnapshot numRegs}
    {bs : List Bool} {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {ρ : Env Γ}
    {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (h : DesSerOKG I w M enc Ans pc p lB tB snap bs cm ρ m Rel) :
    EnvFitsW w enc ρ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hFP, _, _⟩ := h
  exact hFP.2.2.2.2.2.2

private theorem get_liftRen_asb_loc {S₀ : Sig} {Γ₁ Γ₂ : List (Ty S₀)} {a : Ty S₀}
    {f : ∀ {u}, _root_.ReductionDsl.Var Γ₁ u → _root_.ReductionDsl.Var Γ₂ u}
    {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hf : ∀ {u} (v : _root_.ReductionDsl.Var Γ₁ u), ρ₂.get (f v) = ρ₁.get v) (x : a.denote) :
    ∀ {u} (v : _root_.ReductionDsl.Var (a :: Γ₁) u),
      (Env.cons x ρ₂).get (liftRen f v) = (Env.cons x ρ₁).get v
  | _, .zero => rfl
  | _, .succ v => hf v

private theorem pullEnv_eq_loc {S₀ : Sig} :
    ∀ {Γ₁ Γ₂ : List (Ty S₀)}
      (f : ∀ {u}, _root_.ReductionDsl.Var Γ₁ u → _root_.ReductionDsl.Var Γ₂ u)
      {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂},
      (∀ {u} (v : _root_.ReductionDsl.Var Γ₁ u), ρ₂.get (f v) = ρ₁.get v) →
      pullEnv f ρ₂ = ρ₁
  | [], _, _, .nil, _, _ => rfl
  | _ :: _, _, f, .cons _ _, ρ₂, hf => by
    change Env.cons (ρ₂.get (f .zero)) (pullEnv (fun v => f (.succ v)) ρ₂) = _
    rw [hf .zero, pullEnv_eq_loc (fun v => f (.succ v)) (fun v => hf (.succ v))]; rfl

private theorem renExpr_eval_env_loc {S₀ : Sig} {O : Ops S₀} {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    {f : ∀ {u}, _root_.ReductionDsl.Var Γ₁ u → _root_.ReductionDsl.Var Γ₂ u}
    (e : Expr O Γ₁ t) {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hf : ∀ {u} (v : _root_.ReductionDsl.Var Γ₁ u), ρ₂.get (f v) = ρ₁.get v) :
    (renExpr f e).eval ρ₂ = e.eval ρ₁ :=
  (renExpr_eval f e ρ₂).trans (congrArg e.eval (pullEnv_eq_loc f hf))

private theorem renExpr_noExecOpLoop_loc {S₀ : Sig} {O : Ops S₀} {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    {f : ∀ {u}, _root_.ReductionDsl.Var Γ₁ u → _root_.ReductionDsl.Var Γ₂ u}
    (e : Expr O Γ₁ t) {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hf : ∀ {u} (v : _root_.ReductionDsl.Var Γ₁ u), ρ₂.get (f v) = ρ₁.get v) :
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
    simp [renExpr, noExecOpLoop, renExpr_eval_env_loc x hf, ihx hf,
      ihb (get_liftRen_asb_loc hf (x.eval ρ₁))]
  | ite c _ _ ihc iha ihb =>
    simp [renExpr, noExecOpLoop, renExpr_eval_env_loc c hf, ihc hf, iha hf, ihb hf]
  | caseOpt e _ _ ihe ihn ihs =>
    simp only [renExpr, noExecOpLoop, renExpr_eval_env_loc e hf, ihe hf]
    cases e.eval ρ₁ with
    | none => simp [ihn hf]
    | some v => simp [ihs (get_liftRen_asb_loc hf v)]
  | caseSum e _ _ ihe ihl ihr =>
    simp only [renExpr, noExecOpLoop, renExpr_eval_env_loc e hf, ihe hf]
    cases e.eval ρ₁ with
    | inl x => simp [ihl (get_liftRen_asb_loc hf x)]
    | inr y => simp [ihr (get_liftRen_asb_loc hf y)]

private inductive CompQBound1_loc {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} : ∀ {Γ : List (Ty S₀)} {u : Ty S₀}, Comp O I Γ u → Env Γ → Nat → Prop where
  | static {Γ u} (c : Comp O I Γ u) (ρ : Env Γ) {D} (h : c.cost ≤ D) : CompQBound1_loc c ρ D
  | bind_ret {Γ t u} {e : Expr O Γ t} {k : Comp O I (t :: Γ) u} {ρ : Env Γ} {D}
      (hno : noExecOpLoop e ρ = true) (hk : CompQBound1_loc k (.cons (e.eval ρ) ρ) D) :
      CompQBound1_loc (.bind (.ret e) k) ρ D
  | bind_cost {Γ t u} {c : Comp O I Γ t} {k : Comp O I (t :: Γ) u} {ρ : Env Γ} {Dc D}
      (hc : CompQBound1_loc c ρ Dc) (hD : Dc + k.cost ≤ D) : CompQBound1_loc (.bind c k) ρ D
  | ite {Γ u} {b : Expr O Γ .bool} {c₁ c₂ : Comp O I Γ u} {ρ : Env Γ} {D₁ D₂ D}
      (hno : noExecOpLoop b ρ = true)
      (h₁ : b.eval ρ = true → CompQBound1_loc c₁ ρ D₁)
      (h₂ : b.eval ρ = false → CompQBound1_loc c₂ ρ D₂)
      (hD : (if b.eval ρ then D₁ else D₂) ≤ D) : CompQBound1_loc (.ite b c₁ c₂) ρ D
  | caseSum_inl {Γ t₁ t₂ u} {e : Expr O Γ (.sum t₁ t₂)}
      {l : Comp O I (t₁ :: Γ) u} {r : Comp O I (t₂ :: Γ) u} {ρ : Env Γ} {x : t₁.denote} {D}
      (hno : noExecOpLoop e ρ = true) (he : e.eval ρ = .inl x)
      (hl : CompQBound1_loc l (.cons x ρ) D) : CompQBound1_loc (.caseSum e l r) ρ D
  | caseSum_inr {Γ t₁ t₂ u} {e : Expr O Γ (.sum t₁ t₂)}
      {l : Comp O I (t₁ :: Γ) u} {r : Comp O I (t₂ :: Γ) u} {ρ : Env Γ} {y : t₂.denote} {D}
      (hno : noExecOpLoop e ρ = true) (he : e.eval ρ = .inr y)
      (hr : CompQBound1_loc r (.cons y ρ) D) : CompQBound1_loc (.caseSum e l r) ρ D

private theorem CompQBound1_loc.renComp {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ₁ Γ₂ : List (Ty S₀)} {u : Ty S₀} {c : Comp O I Γ₁ u} {ρ₁ : Env Γ₁} {D : Nat}
    (h : CompQBound1_loc c ρ₁ D)
    (f : ∀ {v}, _root_.ReductionDsl.Var Γ₁ v → _root_.ReductionDsl.Var Γ₂ v) {ρ₂ : Env Γ₂}
    (hf : ∀ {v} (x : _root_.ReductionDsl.Var Γ₁ v), ρ₂.get (f x) = ρ₁.get x) :
    CompQBound1_loc (renComp f c) ρ₂ D := by
  induction h generalizing Γ₂ with
  | static _ _ hD => exact .static _ ρ₂ (by rw [renComp_cost]; exact hD)
  | bind_ret hno _ ihk =>
    refine .bind_ret (by rw [renExpr_noExecOpLoop_loc _ hf]; exact hno) ?_
    rw [renExpr_eval_env_loc _ hf]; exact ihk _ (get_liftRen_asb_loc hf _)
  | bind_cost _ hD ihc => exact .bind_cost (ihc f hf) (by rw [renComp_cost]; exact hD)
  | ite hno _ _ hD ih₁ ih₂ =>
    refine .ite (by rw [renExpr_noExecOpLoop_loc _ hf]; exact hno)
      (fun hb => ih₁ (by rwa [renExpr_eval_env_loc _ hf] at hb) f hf)
      (fun hb => ih₂ (by rwa [renExpr_eval_env_loc _ hf] at hb) f hf) ?_
    rwa [renExpr_eval_env_loc _ hf]
  | caseSum_inl hno he _ ihl =>
    exact .caseSum_inl (by rw [renExpr_noExecOpLoop_loc _ hf]; exact hno)
      (by rw [renExpr_eval_env_loc _ hf]; exact he) (ihl _ (get_liftRen_asb_loc hf _))
  | caseSum_inr hno he _ ihr =>
    exact .caseSum_inr (by rw [renExpr_noExecOpLoop_loc _ hf]; exact hno)
      (by rw [renExpr_eval_env_loc _ hf]; exact he) (ihr _ (get_liftRen_asb_loc hf _))

private theorem isQueryBoundP_liftC_reSampC_of_compQBound1_loc {S₀ : Sig} {O : Ops S₀}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S₀ T}
    (fn : SampFn I) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl (reSampI I fn) T')
    (P_q : T'.Domain → Prop) [DecidablePred P_q]
    (hcost : ∀ o io, tbl o = some io → 1 ≤ O.cost o)
    (hwTag : ∀ g z, P_q ((withOpQ (reSampI I fn) Emb tbl stbl).enc g z) →
      1 ≤ wOp (reSampI I fn) Emb tbl stbl g)
    (hU : ∀ m', ((withOpQ (reSampI I fn) Emb tbl stbl).fwdU m').IsQueryBoundP P_q 0)
    {Γ : List (Ty S₀)} {u : Ty S₀} {c : Comp O I Γ u} {ρ : Env Γ} {D : Nat}
    (h : CompQBound1_loc c ρ D) :
    IsQueryBoundP ((liftC (reSampI I fn) Emb tbl stbl (reSampC fn c)).eval ρ) P_q D := by
  have hStatic : ∀ {Γ' u'} (c0 : Comp O I Γ' u') (ρ0 : Env Γ'),
      IsQueryBoundP ((liftC (reSampI I fn) Emb tbl stbl (reSampC fn c0)).eval ρ0) P_q c0.cost :=
    fun c0 ρ0 => (Comp.queryBound_eval P_q (wOp (reSampI I fn) Emb tbl stbl) (fun _ => 0) hwTag hU
      (liftC (reSampI I fn) Emb tbl stbl (reSampC fn c0)) ρ0).mono
      ((liftC_queries_wOp_le_cost hcost (reSampC fn c0)).trans (cost_reSampC fn c0).le)
  have hEv : ∀ {Γ' u'} (e : Expr O Γ' u') (ρ0 : Env Γ'), noExecOpLoop e ρ0 = true →
      (Computational.Proofs.ReductionDsl.OpQuery.liftE (reSampI I fn) Emb tbl stbl e).eval ρ0 =
        pure (e.eval ρ0) := fun e ρ0 hno =>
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

/-- Shared `IsQueryBoundP` lifting from `CompQBound1_loc` through `Comp.inlR ∘ liftC ∘ reSampC`. -/
private theorem hndlPrefix_lift_mprimQB_loc {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
    (c0 : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) Γ u)
    (ρ : Env Γ) {D : ℕ} (hQB : CompQBound1_loc c0 ρ D) :
    IsQueryBoundP
      ((Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
        (liftC (reSampI (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0))
          (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP)
          (noStbl (reSampI (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0)))
          (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c0))).eval ρ)
      (fun i => modelCls ℓ Pt (SessG ℓ).Domain 1 i = true) D := by
  let fn := e2eSessionReSampFn ℓ Pt w hw0
  let I := reSampI (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) fn
  let P1 : (ℕ ⊕ ((MPrimG ℓ Pt).Domain ⊕ (SessG ℓ).Domain)) → Prop :=
    fun i => modelCls ℓ Pt (SessG ℓ).Domain 1 i = true
  have htbl := modelTblOK_modelRawTbl ℓ Pt (SessG ℓ) MP
  have hM1F : ∀ i : ℕ ⊕ (SessG ℓ).Domain,
      modelCls ℓ Pt (SessG ℓ).Domain 1 ((modelE ℓ Pt (SessG ℓ)).emb i) = false := by
    rintro (_ | _) <;> rfl
  have hwTag : ∀ g z, P1 ((withOpQ I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (noStbl I)).enc g z) →
      1 ≤ wOp I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I) g := by
    rintro (⟨_, _⟩ | (⟨_, hs⟩ | g)) z hp
    · exact le_rfl
    · cases hs
    · change modelCls ℓ Pt (SessG ℓ).Domain 1 ((modelE ℓ Pt (SessG ℓ)).emb (I.enc g z)) = true at hp
      exact absurd hp (by simp [hM1F])
  have hF0 : ∀ {ι₀ : Type} {spec₀ : OracleSpec ι₀} {α : Type} (X : OracleComp spec₀ α),
      X.IsQueryBoundP (fun _ => False) 0 := by
    intro ι₀ spec₀ α X
    induction X using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind _ _ ih =>
      rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl id, fun u => by simp [ih u]⟩
  have hU_op : ∀ m', ((withOpQ I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (noStbl I)).fwdU m').IsQueryBoundP P1 0 :=
    fwdU_withOpQ_isQueryBoundP_zero P1
      (fun m'' => by dsimp only [P1]; simp only [hM1F, Bool.false_eq_true]; exact hF0 (I.fwdU m''))
  rw [Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR_eval]
  exact isQueryBoundP_liftC_reSampC_of_compQBound1_loc fn (modelE ℓ Pt (SessG ℓ))
    (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I) P1 (fun o io hio => (htbl o io hio).1) hwTag hU_op hQB

section RoQueryCompQBound1
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (prefixSubprogramsHalted)
open Computational.Proofs.E2E.Dsl.E2EStateRepr (bhDrvKiQueryOkE bhE2EMirrorE cost_bhE2EMirrorE
  drvBase drvInstMeta e2eDrvStateTy kiQueryOkE kqAcceptHdr? kqAsAcceptNoOPK? kqAsAcceptOPK?
  kqAsCorruptIK? kqAsInitiateNoOPK? kqAsInitiateOPK? kqAsRevealDhSecrets? kqAsTestSession?
  kqR1 kqR2 kqR3 kqR4 kqR5 kqR6 kqR7 kqR8 kqR9 kqR10 optSumLeft? optSumRight? sumRight?)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (kiStepBodyClampedC kiStepHaltedClampedC)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (lift1Comp liftE2EExpr liftSessionComp
  liftSessionComp_cost)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy)
open Computational.Proofs.E2E.Dsl.M3Interfaces (cost_drvSetStE drvSetStE)
open Computational.Proofs.E2E.Dsl.PqxdhSim (pqxdh1KeyRealBodyClampedG pqxdh1KeyRealStepClampedC
  pqxdh1KeyRealStepClampedG)
open Computational.Proofs.E2E.Dsl.PqxdhSimBranches (ro1KeyRealB)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext bindV eCaseOpt eLet e2eKeyIndStateTy isNoneE
  isSomeE mkStepAPqxdhHooks optMapE orE rDrKeyE rsE v)
open Computational.Proofs.E2E.Dsl.PrefixRedHalted (prefixHandlePostHalted prefixHandlePreHalted
  prefixKiStepHaltedC prefixRedHalted)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (drvSt)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2eCryptoOp)
open Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables (E2ECryptoOp
  e2eCryptoOps e2eOps e2ePrimOps e2eSessionTargetIface e2eSig)

private theorem redsHalted_prefixRed_roQuery_compQBound1_loc (S : Setup) (ℓ : ℕ) (Pt : Type)
    (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (qep : ℕ) (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (s : ((redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k).σ.denote)
    (sec : _root_.SignalPqxdh.Bytes) :
    CompQBound1_loc
        ((redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k).handlePre
        (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl (.roQuery sec)))) .nil)) 1689 ∧
      CompQBound1_loc
        ((redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k).handlePost
        (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl (.roQuery sec)))) .nil)) 1689 := by
  let cKiQT := Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndQT (ℓ := ℓ)
  let cKiRT := Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndRT (ℓ := ℓ)
  have hStep : ∀ (b' : QueryBudget) {Γ : List (Ty (atomicSig ℓ Pt))}
      (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (drvTy S ℓ Pt))
      (kqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (_root_.ReductionDsl.keyIndQT (ℓ := ℓ) (Pt := Pt) S))
      (ρ : Env Γ), noExecOpLoop σE ρ = true → noExecOpLoop kqE ρ = true →
      kqE.eval ρ = _root_.ReductionDsl.keyIndQenc (.roQuery sec) →
      CompQBound1_loc (kiStepHaltedClampedC (S := S) (Pt := Pt) (ℓ := ℓ) (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT) qStart b' σE kqE) ρ 1520 := by
    intro b' Γ σE kqE ρ hσ hkq0 hkq
    let nInst := min qStart (min b'.q_total S.N_send_tot)
    let τ0 : Ty (e2eSig ℓ) := .prod (e2eDrvStateTy S ℓ) (cKiQT S)
    let τr : Ty (e2eSig ℓ) := .prod cKiRT (e2eKeyIndStateTy ℓ S)
    let ρ_b : Env (liftCtx (Pt := Pt) [τ0]) :=
      .cons (σE.eval ρ, _root_.ReductionDsl.keyIndQenc (S := S) (ℓ := ℓ) (Pt := Pt) (.roQuery sec)) .nil
    have hOkNo : noExecOpLoop (liftE2EExpr (Pt := Pt) (Γ := [τ0])
        (kiQueryOkE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          b'.q_total nInst (Γ := [τ0]) (.fst (.var .zero)) (.snd (.var .zero)))) ρ_b = true := by
      dsimp only [ρ_b]; unfold kiQueryOkE bhDrvKiQueryOkE
      simp only [kqAcceptHdr?, kqAsTestSession?, kqAsRevealDhSecrets?, kqAsInitiateOPK?,
        kqAsInitiateNoOPK?, kqAsAcceptOPK?, kqAsAcceptNoOPK?, kqAsCorruptIK?,
        kqR1, kqR2, kqR3, kqR4, kqR5, kqR6, kqR7, kqR8, kqR9, kqR10, drvBase, drvInstMeta,
        sumRight?, optSumLeft?, optSumRight?, orE, isSomeE, isNoneE, optMapE, eLet, eCaseOpt,
        v, Ext.wk, liftE2EExpr, liftVar, _root_.ReductionDsl.keyIndQenc, Expr.v0, Expr.eval,
        Env.get, noExecOpLoop, Bool.not_false, Bool.not_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
    have hRo1 : CompQBound1_loc (liftSessionComp (Pt := Pt)
        (pqxdh1KeyRealStepClampedC (Pt := Pt) ℓ S P C K decT encT
          (e2eSessionTargetIface ℓ) b'.q_total (Γ := [τ0]) (drvSt (.fst .v0)) (.snd .v0))) ρ_b 200 := by
      unfold pqxdh1KeyRealStepClampedC pqxdh1KeyRealStepClampedG pqxdh1KeyRealBodyClampedG
      simp only [liftSessionComp, liftE2EExpr, drvSt, Expr.v0, liftVar]
      refine .bind_ret rfl (.bind_ret rfl
        (.caseSum_inr rfl rfl (.caseSum_inr rfl rfl (.caseSum_inr rfl rfl
          (.caseSum_inr rfl rfl (.caseSum_inr rfl rfl (.caseSum_inr rfl rfl
            (.caseSum_inr rfl rfl (.caseSum_inr rfl rfl (.caseSum_inr rfl rfl
              (.caseSum_inl rfl rfl (.static _ _ ?_))))))))))))
      dsimp only [ro1KeyRealB, mkStepAPqxdhHooks, bindV, rsE, rDrKeyE, v, Ext.wk, e2eCryptoOp]
      rw [liftSessionComp_cost]
      dsimp only [e2eOps, e2ePrimOps, e2eCryptoOps, E2ECryptoOp.cost, Ops.sum, Sum.elim,
        Comp.cost, Expr.cost]; omega
    let kMir : Comp (e2eOps ℓ P C K decT encT) (e2eSessionTargetIface ℓ) [τr, τ0]
        (.prod cKiRT (e2eDrvStateTy S ℓ)) :=
      .ret (.pair (.fst .v0)
        (bhE2EMirrorE (drvSetStE (.fst (.var (.succ .zero))) (.snd .v0))
          (.snd (.var (.succ .zero))) (.fst .v0)))
    have hset := cost_drvSetStE (O := e2eOps ℓ P C K decT encT) (S := S) (ℓ := ℓ) (Γ := [τr, τ0])
      (.fst (.var (.succ .zero))) (.snd .v0)
    have hmir := cost_bhE2EMirrorE (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) (Γ := [τr, τ0])
      (drvSetStE (.fst (.var (.succ .zero))) (.snd .v0)) (.snd (.var (.succ .zero))) (.fst .v0)
    have hkMir : (liftSessionComp (Pt := Pt) kMir).cost ≤ 1250 := by
      rw [liftSessionComp_cost]; dsimp only [kMir, Comp.cost, Expr.cost, Expr.v0] at hset hmir ⊢; omega
    have hBody : CompQBound1_loc (liftSessionComp (Pt := Pt)
        (kiStepBodyClampedC (P := P) (C := C) (K := K) (decT := decT) (encT := encT) qStart b'))
        ρ_b 1470 := by
      change CompQBound1_loc
        (Comp.ite (liftE2EExpr (Pt := Pt) (kiQueryOkE b'.q_total nInst (.fst .v0) (.snd .v0)))
          (Comp.bind (liftSessionComp (Pt := Pt)
              (pqxdh1KeyRealStepClampedC (Pt := Pt) ℓ S P C K decT encT
                (e2eSessionTargetIface ℓ) b'.q_total (Γ := [τ0]) (drvSt (.fst .v0)) (.snd .v0)))
            (liftSessionComp (Pt := Pt) kMir))
          (liftSessionComp (Pt := Pt)
            (Comp.ret (O := e2eOps ℓ P C K decT encT) (I := e2eSessionTargetIface ℓ) (Γ := [τ0])
              (t := .prod cKiRT (e2eDrvStateTy S ℓ)) (.pair (.inl .unit) (.fst .v0)))))
        ρ_b 1470
      refine .ite hOkNo (fun _ => .bind_cost hRo1 (D := 1450) (by omega))
        (fun _ => .static _ _ (D := 20) (by
          rw [liftSessionComp_cost]; simp only [Comp.cost, Expr.cost, Expr.v0]; omega))
        (by split_ifs <;> omega)
    dsimp only [kiStepHaltedClampedC, lift1Comp]
    refine .bind_cost (Dc := 1470)
      (.bind_ret (by simp [noExecOpLoop, hσ, hkq0]) ?_)
      (by simp only [Comp.cost, Expr.cost, Expr.v0]; omega)
    dsimp only [Expr.eval]; rw [hkq]
    exact hBody.renComp (fun {v} x => wk1Ren x)
      (fun {v} x => by cases x with | zero => rfl | succ w => nomatch w)
  let b_on : QueryBudget := { b with q_total := min b.q_on b.q_total }
  dsimp only [redsHalted, prefixRedHalted]
  constructor
  · dsimp only [prefixHandlePreHalted, prefixKiStepHaltedC, prefixSubprogramsHalted]
    exact .caseSum_inl rfl rfl (.caseSum_inl rfl rfl
      (.bind_cost (Dc := 1570)
        (.bind_ret rfl (.bind_cost (hStep b_on (.fst (.fst .v0)) (.snd .v0) _ rfl rfl rfl)
          (by simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1]; omega)))
        (by simp only [Comp.cost, Expr.cost, Expr.v0]; omega)))
  · dsimp only [prefixHandlePostHalted, prefixKiStepHaltedC, prefixSubprogramsHalted]
    exact .caseSum_inl rfl rfl (.caseSum_inl rfl rfl
      (.bind_ret rfl (.bind_cost (hStep b_on (.fst (.fst .v0)) (.snd .v0) _ rfl rfl rfl)
        (by simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1]; omega))))

end RoQueryCompQBound1

private theorem haltedPurePrefixRed2Guarded_phase_mprimQB_loc {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ}
    (R0 : TwoStageCostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hR0 : R0 = (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).prefixRed k) :
    let Rp' := guardPurePrefixRed2 S ℓ w
      (liftPureRed2 MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R0)))
    let P1 := fun i => modelCls ℓ Pt (SessG ℓ).Domain 1 i = true
    (∀ ρ, IsQueryBoundP (Rp'.init.eval ρ) P1 R0.init.cost) ∧
    (∀ ρ, IsQueryBoundP (Rp'.chDone.eval ρ) P1 R0.chDone.cost) ∧
    (∀ ρ, IsQueryBoundP (Rp'.resume.eval ρ) P1 R0.resume.cost) ∧
    (∀ (t : (BhG S ℓ).Domain) (s : Rp'.σ.denote),
      IsQueryBoundP (Rp'.handlePre.eval (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)))
        P1 (if bhQueryKind t = 1 then min R0.handlePre.cost 1689 else R0.handlePre.cost)) ∧
    (∀ (t : (BhG S ℓ).Domain) (s : Rp'.σ.denote),
      IsQueryBoundP (Rp'.handlePost.eval (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)))
        P1 (if bhQueryKind t = 1 then min R0.handlePost.cost 1689 else R0.handlePost.cost)) := by
  intro Rp' P1
  have hUnInl : ∀ {Γ u} {O₁ O₂ : Ops (atomicSig ℓ Pt)}
      {I₀ : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
      (c0 : Comp (O₁.sum O₂) I₀ Γ u) (h : CompOps IsInlOp c0) (ρ : Env Γ) {n0 : ℕ},
      IsQueryBoundP (c0.eval ρ) P1 n0 → IsQueryBoundP ((compUnInl c0 h).eval ρ) P1 n0 :=
    fun c0 h ρ _ hc => by rw [compUnInl_eval]; exact hc
  have hHandle : ∀ {u} (c0 : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt)
      [R0.σ, (e2eTargetGameCodec S ℓ Pt).Q] u)
      (hRo : ∀ (s : R0.σ.denote) (sec : _root_.SignalPqxdh.Bytes),
        CompQBound1_loc c0 (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl (.roQuery sec)))) .nil)) 1689)
      (t : (BhG S ℓ).Domain) (s : R0.σ.denote),
      let fn := e2eSessionReSampFn ℓ Pt w hw0
      let I := reSampI (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) fn
      IsQueryBoundP
        ((Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
          (liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)
            (reSampC fn c0))).eval (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)))
        P1 (if bhQueryKind t = 1 then min c0.cost 1689 else c0.cost) := by
    intro u c0 hRo t s
    rcases bhQueryKind_eq_zero_or_roQuery_loc t with hk0 | ⟨sec, rfl⟩
    · have hne : bhQueryKind t ≠ 1 := by rw [hk0]; decide
      simp only [hne, ↓reduceIte]
      exact hndlPrefix_lift_mprimQB_loc MP hw0 c0 _ (.static c0 _ le_rfl)
    · have hk1 : bhQueryKind (.inl (.inl (.roQuery sec)) : (BhG S ℓ).Domain) = 1 := rfl
      simp only [hk1, ↓reduceIte]
      rcases le_total c0.cost 1689 with hle | hle
      · rw [min_eq_left hle]; exact hndlPrefix_lift_mprimQB_loc MP hw0 c0 _ (.static c0 _ le_rfl)
      · rw [min_eq_right hle, e2eTargetGameCodecSat_qenc_inl]
        exact hndlPrefix_lift_mprimQB_loc MP hw0 c0 _ (hRo s sec)
  have hRoBoth : ∀ (s : R0.σ.denote) (sec : _root_.SignalPqxdh.Bytes),
      CompQBound1_loc R0.handlePre (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl (.roQuery sec)))) .nil)) 1689 ∧
      CompQBound1_loc R0.handlePost (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl (.roQuery sec)))) .nil)) 1689 := by
    subst hR0
    exact fun s sec => redsHalted_prefixRed_roQuery_compQBound1_loc S ℓ Pt MP.P MP.sp.C MP.sp.K
      MP.sp.decT MP.sp.encT qep b qStart (∑ i ∈ Finset.range qStart, qs i)
      (Finset.sup (Finset.range qStart) qs) k s sec
  have hIteQB : ∀ {α : Type} (cond : Bool)
      (c₁ c₂ : OracleComp (unifSpec + (MPrimG ℓ Pt + SessG ℓ)) α) {n0 : ℕ},
      IsQueryBoundP c₁ P1 n0 → IsQueryBoundP c₂ P1 n0 →
      IsQueryBoundP (if cond then c₁ else c₂) P1 n0 := fun cond _ _ _ h1 h2 => by
    cases cond <;> assumption
  exact ⟨fun ρ => hUnInl _ _ ρ (hUnInl _ _ ρ (hndlPrefix_lift_mprimQB_loc MP hw0 R0.init ρ (.static _ _ le_rfl))),
    fun ρ => hUnInl _ _ ρ (hUnInl _ _ ρ (hndlPrefix_lift_mprimQB_loc MP hw0 R0.chDone ρ (.static _ _ le_rfl))),
    fun ρ => hUnInl _ _ ρ (hUnInl _ _ ρ (hndlPrefix_lift_mprimQB_loc MP hw0 R0.resume ρ (.static _ _ le_rfl))),
    fun t s => hIteQB _ _ _ (hUnInl _ _ _ (hUnInl _ _ _ (hHandle R0.handlePre (fun s sec => (hRoBoth s sec).1) t s)))
      ((isQueryBoundP_pure P1 _ 0).mono (Nat.zero_le _)),
    fun t s => hIteQB _ _ _ (hUnInl _ _ _ (hUnInl _ _ _ (hHandle R0.handlePost (fun s sec => (hRoBoth s sec).2) t s)))
      ((isQueryBoundP_pure P1 _ 0).mono (Nat.zero_le _))⟩

/-- Opaque-`cG`/`cR` wrapper avoiding `whnf` on `hndlPrefixRedGuarded` / `hndlPrefixRedRaw`. -/
private theorem hndlPrefix_finish_mprimQB_of_eq_loc {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
    (cG : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0) Γ u)
    (cR : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) Γ u)
    {D : ℕ} (hCost : cR.cost ≤ D)
    (hEv : ∀ ρ, cG.eval ρ =
      (Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
        (liftC (reSampI (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0))
          (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP)
          (noStbl (reSampI (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0)))
          (reSampC (e2eSessionReSampFn ℓ Pt w hw0) cR))).eval ρ) (ρ : Env Γ) :
    IsQueryBoundP (cG.eval ρ) (fun i => modelCls ℓ Pt (SessG ℓ).Domain 1 i = true) D := by
  rw [hEv ρ]; exact (hndlPrefix_lift_mprimQB_loc MP hw0 cR ρ (.static cR ρ le_rfl)).mono hCost

private theorem guardPurePrefixRed2_icr_cost_loc {Pt : Type} [BitCodec Pt] (S : Setup) (ℓ w : ℕ)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool) :
    (guardPurePrefixRed2 S ℓ w Rp).init.cost = Rp.init.cost ∧
    (guardPurePrefixRed2 S ℓ w Rp).chDone.cost = Rp.chDone.cost ∧
    (guardPurePrefixRed2 S ℓ w Rp).resume.cost = Rp.resume.cost ∧
    max (guardPurePrefixRed2 S ℓ w Rp).handlePre.cost (guardPurePrefixRed2 S ℓ w Rp).handlePost.cost ≤
      max Rp.handlePre.cost Rp.handlePost.cost + 110 :=
  ⟨rfl, rfl, rfl, by
    have h1 := guardPurePrefixRed2_handlePre_cost_le S ℓ w Rp
    have h2 := guardPurePrefixRed2_handlePost_cost_le S ℓ w Rp; omega⟩

private theorem guardPurePrefixRed2_icr_exactX_loc {Pt : Type} [BitCodec Pt] (S : Setup) (ℓ w : ℕ)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (A : AnsPred I) (E : ExtCode (atomicPureOps ℓ Pt)) (EC : ExtCodeC (atomicPureOps ℓ Pt) I)
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hI : exactX A E EC Rp.init (.cons () .nil) = 0)
    (hC : ∀ s bOut, exactX A E EC Rp.chDone (.cons s (.cons bOut .nil)) ≤ 250000)
    (hR : ∀ s pv y, exactX A E EC Rp.resume (.cons s (.cons pv (.cons y .nil))) = 0) :
    exactX A E EC (guardPurePrefixRed2 S ℓ w Rp).init (.cons () .nil) = 0 ∧
    (∀ s bOut, exactX A E EC (guardPurePrefixRed2 S ℓ w Rp).chDone (.cons s (.cons bOut .nil)) ≤ 250000) ∧
    (∀ s pv y, exactX A E EC (guardPurePrefixRed2 S ℓ w Rp).resume (.cons s (.cons pv (.cons y .nil))) = 0) :=
  ⟨hI, hC, hR⟩

private theorem hndlPrefixRedGuarded_heq_15_loc {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    let Rp' := hndlPrefixRedGuarded S ℓ MP qep w hw0 b qStart qDR qInst k
    let Rp_c := haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k
    HEq Rp'.init Rp_c.init ∧ HEq Rp'.handlePre Rp_c.handlePre ∧
    HEq Rp'.chDone Rp_c.chDone ∧ HEq Rp'.resume Rp_c.resume ∧
    HEq Rp'.handlePost Rp_c.handlePost :=
  ⟨(Sigma.mk.inj_iff.mp (hndlPrefixRedGuarded_init_congr S ℓ MP qep w hw0 b qStart qDR qInst k
      (fun σ c => (⟨σ, c⟩ : Σ σ : Ty (atomicSig ℓ Pt),
        Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0) [.unit] (.prod .unit σ))))).2,
   (Sigma.mk.inj_iff.mp (hndlPrefixRedGuarded_handlePre_congr S ℓ MP qep w hw0 b qStart qDR qInst k
      (fun σ π c => (⟨⟨σ, π⟩, c⟩ : Σ p : Ty (atomicSig ℓ Pt) × Ty (atomicSig ℓ Pt),
        Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
          [p.1, (e2eTargetGameCodecSat S ℓ Pt w).Q]
          (.sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R p.1)
            (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod p.2 p.1))))))).2,
   (Sigma.mk.inj_iff.mp (hndlPrefixRedGuarded_chDone_congr S ℓ MP qep w hw0 b qStart qDR qInst k
      (fun σ c => (⟨σ, c⟩ : Σ σ : Ty (atomicSig ℓ Pt),
        Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
          [σ, .bool] (prefixCtxT (ℓ := ℓ) (Pt := Pt)))))).2,
   (Sigma.mk.inj_iff.mp (hndlPrefixRedGuarded_resume_congr S ℓ MP qep w hw0 b qStart qDR qInst k
      (fun σ π c => (⟨⟨σ, π⟩, c⟩ : Σ p : Ty (atomicSig ℓ Pt) × Ty (atomicSig ℓ Pt),
        Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
          [p.1, p.2, .bool] (.prod (e2eTargetGameCodecSat S ℓ Pt w).R p.1))))).2,
   (Sigma.mk.inj_iff.mp (hndlPrefixRedGuarded_handlePost_congr S ℓ MP qep w hw0 b qStart qDR qInst k
      (fun σ c => (⟨σ, c⟩ : Σ σ : Ty (atomicSig ℓ Pt),
        Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
          [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ))))).2⟩

/-! ## §3. Shared Compilation Context `HndlPfxBase` & Phase 1–5 Transport -/

private structure HndlPfxBase (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] : Type 1 where
  S : Setup
  ℓ : ℕ
  MP : ModelPrimArgs ℓ Pt
  qep : ℕ
  w : ℕ
  n : ℕ
  hWin : RAMWordWindow w
  hLaw : LawfulBitCodec Pt
  hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw
  hP : CryptoWellFormedPrimitivesδ MP.P
  hSpqr : SpqrOutBounded MP.P
  b : QueryBudget
  qStart : ℕ
  qs : ℕ → ℕ
  k : ℕ

namespace HndlPfxBase
variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (mb : HndlPfxBase Pt)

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
abbrev Cd := e2eTargetGameCodecSat mb.S mb.ℓ Pt mb.w
abbrev J := prefixLiftIface mb.ℓ Pt mb.MP mb.w mb.hw0
abbrev P_wire := prefixLiftWireShortAns mb.ℓ Pt mb.MP mb.w mb.hw0 mb.nAns
abbrev HB := compNatHB mb.nIO
abbrev FB := compNatFB mb.nIO
abbrev RpTy := TwoStageCostedReduction (atomicPureOps mb.ℓ Pt) mb.J (BhG mb.S mb.ℓ) mb.Cd
  .unit .unit .bool (prefixCtxT (ℓ := mb.ℓ) (Pt := Pt)) .bool .bool
abbrev R0 :=
  (redsHalted (Pt := Pt) mb.S mb.ℓ mb.MP.P mb.MP.sp.C mb.MP.sp.K mb.qep
    mb.MP.sp.decT mb.MP.sp.encT mb.b mb.qStart mb.qDR mb.qInst).prefixRed mb.k
abbrev RpG :=
  haltedPurePrefixRed2Guarded mb.S mb.ℓ mb.MP mb.qep mb.w mb.hw0 mb.b mb.qStart mb.qDR mb.qInst mb.k
abbrev RpSat :=
  haltedPurePrefixRed2Sat mb.S mb.ℓ mb.MP mb.qep mb.w mb.hw0 mb.b mb.qStart mb.qDR mb.qInst mb.k
abbrev MO := hndlPrefixMO mb.S mb.ℓ mb.MP mb.qep mb.b mb.qStart mb.qs mb.k
abbrev xPO := hndlPrefixXPO mb.S mb.ℓ mb.MP mb.qep mb.n mb.b mb.qStart mb.qs mb.k
abbrev xF := hndlPrefixXF mb.S mb.ℓ mb.qep mb.b mb.qStart mb.qs
abbrev TwoTy := TwoUncoveredInlineOps mb.ℓ Pt mb.w
abbrev QcsTy := PrefixLiftQueryCodecSpec mb.ℓ mb.MP mb.w mb.hw0 mb.nIO
abbrev two0 : mb.TwoTy := compTwoOpsInst mb.ℓ Pt mb.w mb.hWin
abbrev qcs0 : mb.QcsTy :=
  prefixLiftQueryCodecSpecInst mb.ℓ mb.qep mb.w mb.n mb.MP mb.hWin mb.hLaw mb.hPtW mb.hP mb.hSpqr
abbrev sc := prefixSampCode mb.ℓ Pt mb.MP mb.w mb.hw0
abbrev E (twoOps : mb.TwoTy) := compFullEMF mb.ℓ Pt mb.w (extraTblOfTwoOps twoOps)
abbrev EC (qcs : mb.QcsTy) := concreteExtCodeC (O := atomicPureOps mb.ℓ Pt) mb.sc qcs.qc
abbrev rc (Rp' : mb.RpTy) (twoOps : mb.TwoTy) (qcs : mb.QcsTy) :=
  guardedRC2Of mb.S mb.ℓ mb.MP mb.qep mb.w mb.n mb.hWin Rp' twoOps qcs mb.xPO mb.xPO mb.xF
abbrev a₁ (Rp' : mb.RpTy) (twoOps : mb.TwoTy) (qcs : mb.QcsTy) :=
  phaseFuel 35 (mb.rc Rp' twoOps qcs).pre Rp'.handlePre
abbrev a₂ (Rp' : mb.RpTy) (twoOps : mb.TwoTy) (qcs : mb.QcsTy) :=
  phaseFuel 35 (mb.rc Rp' twoOps qcs).post Rp'.handlePost
abbrev roXCap := 98 * mb.nIO + 10 * mb.w + 1600000
abbrev b₁ (Rp' : mb.RpTy) (twoOps : mb.TwoTy) (qcs : mb.QcsTy) :=
  (mb.rc Rp' twoOps qcs).pre.tPre + (35 * (122 * 1690) + mb.roXCap) +
    (mb.rc Rp' twoOps qcs).pre.tSuf + 1
abbrev b₂ (Rp' : mb.RpTy) (twoOps : mb.TwoTy) (qcs : mb.QcsTy) :=
  (mb.rc Rp' twoOps qcs).post.tPre + (35 * (122 * 1690) + mb.roXCap) +
    (mb.rc Rp' twoOps qcs).post.tSuf + 1
abbrev R (Rp' : mb.RpTy) (twoOps : mb.TwoTy) (qcs : mb.QcsTy) :=
  withKindFuels2 (compileRed2B 35 mb.w (mb.E twoOps) (mb.EC qcs) Rp' (mb.rc Rp' twoOps qcs))
    [mb.a₁ Rp' twoOps qcs, mb.b₁ Rp' twoOps qcs] [mb.a₂ Rp' twoOps qcs, mb.b₂ Rp' twoOps qcs]
abbrev T_unif := 54610 * mb.cU + 1024 * ((mb.qTot + 1) * (mb.nIO + 1)) + 1024
abbrev T_split := 54610 * mb.cK + 1024 * ((mb.qTot + 1) * (mb.nIO + 1)) + 1024
abbrev W_R_exec := mb.counts 0 * (mb.xPO / 64) + mb.counts 1 * (mb.roXCap / 64) + 3906 + mb.xF / 64
abbrev Δ (Rp' : mb.RpTy) :=
  bhQueryTightTD mb.w mb.nIO + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost + mb.xPO + 1000000
abbrev Δt (Rp' : mb.RpTy) :=
  bhQueryTD mb.w mb.nIO + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost + mb.xPO + 1000000
abbrev Inv1 (Rp' : mb.RpTy) := Inv1N mb.w (aEnc mb.ℓ Pt) mb.HB (mb.Δ Rp') mb.qTot mb.qTot Rp'.σ
abbrev InvP (Rp' : mb.RpTy) :=
  fun t => InvPQT mb.S mb.ℓ mb.w mb.FB mb.HB (mb.Δ Rp') mb.qTot mb.qTot Pt Rp'.π Rp'.σ t
abbrev Inv2 (Rp' : mb.RpTy) := Inv2N mb.w (aEnc mb.ℓ Pt) mb.HB (mb.Δ Rp') mb.qTot mb.qTot Rp'.σ
abbrev PausedT : (BhG mb.S mb.ℓ).Domain → Prop := fun t => ∃ sid, t = .inl (.inr (.startDR sid))
abbrev Reach1 (Rp' : mb.RpTy) (hσ : Rp'.σ = PrefixExecSigmaTy mb.S mb.ℓ Pt) (m : ℕ) (s : Rp'.σ.denote) : Prop :=
  hndlPrefixReach1 mb.S mb.ℓ mb.qep mb.n mb.b mb.qStart mb.qs mb.k m (cast (congrArg Ty.denote hσ) s)
abbrev ReachP (Rp' : mb.RpTy) (hσ : Rp'.σ = PrefixExecSigmaTy mb.S mb.ℓ Pt) (hπ : Rp'.π = .opt .nat)
    (t : (BhG mb.S mb.ℓ).Domain) (pv : Rp'.π.denote) (s : Rp'.σ.denote) : Prop :=
  hndlPrefixReachP mb.S mb.ℓ mb.qep mb.n mb.b mb.qStart mb.qs t
    (cast (congrArg Ty.denote hπ) pv) (cast (congrArg Ty.denote hσ) s)
abbrev Reach2 (Rp' : mb.RpTy) (hσ : Rp'.σ = PrefixExecSigmaTy mb.S mb.ℓ Pt) (m : ℕ) (s : Rp'.σ.denote) : Prop :=
  hndlPrefixReach2 mb.S mb.ℓ mb.qep mb.n mb.b mb.qStart mb.qs m (cast (congrArg Ty.denote hσ) s)
abbrev P1 : (ℕ ⊕ ((MPrimG mb.ℓ Pt).Domain ⊕ (SessG mb.ℓ).Domain)) → Prop :=
  fun i => modelCls mb.ℓ Pt (SessG mb.ℓ).Domain 1 i = true
abbrev ansChal :=
  ansBudgetSum (W₁ := MPrimG mb.ℓ Pt) (W₂ := SessG mb.ℓ) (mprimAnsBudget mb.ℓ) (fun _ => mb.nAns)
abbrev e_iso := WireIso.ofBij (prefixWireBij mb.ℓ Pt mb.MP mb.w mb.hw0)
abbrev WOK : Prop :=
  RAMWidthOK mb.w (2 * (modelRAMTime mb.S mb.ℓ mb.qep mb.b mb.qStart mb.qs mb.nIO +
    modelRAMTimeByKind mb.S mb.ℓ mb.qep mb.b mb.qStart mb.qs mb.nIO)) mb.nIO
abbrev qPreK (Rp' : mb.RpTy) : Fin 2 → ℕ :=
  fun i => if i.val = 0 then Rp'.handlePre.cost else min Rp'.handlePre.cost (122 * 1690)
abbrev qPostK (Rp' : mb.RpTy) : Fin 2 → ℕ :=
  fun i => if i.val = 0 then Rp'.handlePost.cost else min Rp'.handlePost.cost (122 * 1690)
abbrev qPreM : Fin 2 → ℕ :=
  fun ki => if ki.val = 0 then mb.R0.handlePre.cost else min mb.R0.handlePre.cost 1689
abbrev qPostM : Fin 2 → ℕ :=
  fun ki => if ki.val = 0 then mb.R0.handlePost.cost else min mb.R0.handlePost.cost 1689
abbrev wPreM : Fin 2 → ℕ :=
  fun ki => if ki.val = 0 then mb.xPO / 64 else mb.roXCap / 64
abbrev OpsOK := fun o => (atomicPureOps mb.ℓ Pt).opSize o ≤ compOpSizeCap
abbrev sEnc0 := @sEnc (atomicSig mb.ℓ Pt) _
abbrev AnsOK (t : (BhG mb.S mb.ℓ).Domain) (a : (BhG mb.S mb.ℓ).Range t) : Prop :=
  ShortAnsAt (BhG mb.S mb.ℓ) (bhAnsBudgetTight mb.S mb.ℓ) t a ∧ BhAnsWordWFSat mb.w mb.S mb.ℓ t a
abbrev TchOK (p : RAMProgram numRegs) (snap : RAMSnapshot numRegs) (bs : List Bool) : Prop :=
  ∀ fuel {out : List Bool} {c_end : RAMCfg numRegs},
    some (out, c_end) ∈ supportWhere mb.P_wire
      (ramRunPhase (spec := wireSpec mb.J) mb.w RAMMacros.none p fuel snap bs) →
    ∀ a ∈ c_end.touched, a < mb.S_R

end HndlPfxBase

section Phase15
variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (mb : HndlPfxBase Pt)

private abbrev HndlPhase15PropA (A : AnsPred mb.J) (Rp : mb.RpTy)
    (hσ : Rp.σ = PrefixExecSigmaTy mb.S mb.ℓ Pt) (hπ : Rp.π = .opt .nat) : Prop :=
  ((∀ z ∈ gsupp mb.J A (wireEval Rp.init (.cons () .nil)), mb.Reach1 Rp hσ mb.qTot z.2) ∧
    (∀ m t s, (BitCodec.encode t).length ≤ mb.nIO → m < mb.qTot → mb.Reach1 Rp hσ (m + 1) s →
      (∀ r s', .inl (r, s') ∈ gsupp mb.J A
          (wireEval Rp.handlePre (.cons s (.cons (mb.Cd.qenc t) .nil))) → mb.Reach1 Rp hσ m s') ∧
      (∀ ch pv s', .inr (ch, pv, s') ∈ gsupp mb.J A
          (wireEval Rp.handlePre (.cons s (.cons (mb.Cd.qenc t) .nil))) → mb.ReachP Rp hσ hπ t pv s')) ∧
    (∀ m s (bOut : Bool), m ≤ mb.qTot → mb.Reach1 Rp hσ m s →
      ∀ ch ∈ gsupp mb.J A (wireEval Rp.chDone (.cons s (.cons bOut .nil))), mb.Reach2 Rp hσ mb.qTot s) ∧
    (∀ t pv s (y : Bool), mb.PausedT t → (BitCodec.encode t).length ≤ mb.nIO → mb.ReachP Rp hσ hπ t pv s →
      ∀ z ∈ gsupp mb.J A (wireEval Rp.resume (.cons s (.cons pv (.cons y .nil)))), mb.Reach2 Rp hσ mb.qTot z.2) ∧
    (∀ m t s, (BitCodec.encode t).length ≤ mb.nIO → m < mb.qTot → mb.Reach2 Rp hσ (m + 1) s →
      ∀ z ∈ gsupp mb.J A (wireEval Rp.handlePost (.cons s (.cons (mb.Cd.qenc t) .nil))), mb.Reach2 Rp hσ m z.2)) ∧
  (compFitsW mb.w mb.sEnc0 A Rp.init (.cons () .nil) ∧
    (∀ m t s, (BitCodec.encode t).length ≤ mb.nIO → m < mb.qTot → mb.Reach1 Rp hσ (m + 1) s →
      compFitsW mb.w mb.sEnc0 A Rp.handlePre (.cons s (.cons (mb.Cd.qenc t) .nil))) ∧
    (∀ m s bOut, m ≤ mb.qTot → mb.Reach1 Rp hσ m s →
      compFitsW mb.w mb.sEnc0 A Rp.chDone (.cons s (.cons bOut .nil))) ∧
    (∀ t pv s (y : Bool), mb.PausedT t → (BitCodec.encode t).length ≤ mb.nIO → mb.ReachP Rp hσ hπ t pv s →
      compFitsW mb.w mb.sEnc0 A Rp.resume (.cons s (.cons pv (.cons y .nil)))) ∧
    (∀ m t s, (BitCodec.encode t).length ≤ mb.nIO → m < mb.qTot → mb.Reach2 Rp hσ (m + 1) s →
      compFitsW mb.w mb.sEnc0 A Rp.handlePost (.cons s (.cons (mb.Cd.qenc t) .nil)))) ∧
  ((∀ m t s, (BitCodec.encode t).length ≤ mb.nIO → m < mb.qTot → mb.Reach1 Rp hσ (m + 1) s →
      ∀ ctx pv s', .inr (ctx, pv, s') ∈ gsupp mb.J A
        (wireEval Rp.handlePre (.cons s (.cons (mb.Cd.qenc t) .nil))) → mb.PausedT t) ∧
    (∀ m t s, (BitCodec.encode t).length ≤ mb.nIO → m < mb.qTot → mb.Reach1 Rp hσ (m + 1) s →
      ∀ r s', .inl (r, s') ∈ gsupp mb.J A
        (wireEval Rp.handlePre (.cons s (.cons (mb.Cd.qenc t) .nil))) → mb.AnsOK t (mb.Cd.rdec t r)) ∧
    (∀ t pv s (y : Bool), mb.PausedT t → mb.ReachP Rp hσ hπ t pv s →
      ∀ v ∈ gsupp mb.J A (wireEval Rp.resume (.cons s (.cons pv (.cons y .nil)))),
      mb.AnsOK t (mb.Cd.rdec t v.1)) ∧
    (∀ m t s, (BitCodec.encode t).length ≤ mb.nIO → m < mb.qTot → mb.Reach2 Rp hσ (m + 1) s →
      ∀ v ∈ gsupp mb.J A (wireEval Rp.handlePost (.cons s (.cons (mb.Cd.qenc t) .nil))),
      2 + 3 + (5 + (bhRespPairSer mb.S mb.ℓ mb.w Pt []).time (mb.Cd.qenc t, v.1) + 5) ≤ guardedTSO mb.nIO) ∧
    (∀ m t s, (BitCodec.encode t).length ≤ mb.nIO → m < mb.qTot → mb.Reach2 Rp hσ (m + 1) s →
      ∀ v ∈ support (simulateQ
          (restrictHonest (spec := MPrimG mb.ℓ Pt + SessG mb.ℓ) (MPrimSessHonest mb.ℓ) ∘ₛ mb.e_iso.impl)
          (wireEval Rp.handlePost (.cons s (.cons (mb.Cd.qenc t) .nil)))),
      mb.AnsOK t (mb.Cd.rdec t v.1)))

private abbrev HndlPhase15PropB (A : AnsPred mb.J) (E : ExtCode (atomicPureOps mb.ℓ Pt))
    (EC : ExtCodeC (atomicPureOps mb.ℓ Pt) mb.J) (Rp : mb.RpTy)
    (hσ : Rp.σ = PrefixExecSigmaTy mb.S mb.ℓ Pt) : Prop :=
  (Rp.init.cost ≤ 7500 ∧ Rp.chDone.cost ≤ 20000 ∧ Rp.resume.cost ≤ 13000) ∧
  (exactX A E EC Rp.init (.cons () .nil) = 0) ∧
  (∀ s bOut, exactX A E EC Rp.chDone (.cons s (.cons bOut .nil)) ≤ 250000) ∧
  (∀ s pv y, exactX A E EC Rp.resume (.cons s (.cons pv (.cons y .nil))) = 0) ∧
  (∀ m t s, (BitCodec.encode t).length ≤ mb.nIO → bhQueryKind t = 0 → m < mb.qTot → mb.Reach1 Rp hσ (m + 1) s →
    exactX A E EC Rp.handlePre (.cons s (.cons (mb.Cd.qenc t) .nil)) ≤ 22000 * mb.MO + 486 * (mb.nIO + 1)) ∧
  (∀ m t s, (BitCodec.encode t).length ≤ mb.nIO → bhQueryKind t = 0 → m < mb.qTot → mb.Reach2 Rp hσ (m + 1) s →
    exactX A E EC Rp.handlePost (.cons s (.cons (mb.Cd.qenc t) .nil)) ≤ 22000 * mb.MO + 486 * (mb.nIO + 1)) ∧
  (∀ s sec, compCostAtL Rp.handlePre (.cons s (.cons (mb.Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤ 122 * 1690 ∧
    compCostAtL Rp.handlePost (.cons s (.cons (mb.Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤ 122 * 1690) ∧
  (∀ s sec, (BitCodec.encode (.inl (.inl (.roQuery sec)) : (BhG mb.S mb.ℓ).Domain)).length ≤ mb.nIO →
    exactX A E EC Rp.handlePre (.cons s (.cons (mb.Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤ mb.roXCap ∧
    exactX A E EC Rp.handlePost (.cons s (.cons (mb.Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤ mb.roXCap) ∧
  (∀ t s, compQFit A (prefixNoSessQDom mb.ℓ Pt mb.MP mb.w mb.hw0) Rp.handlePre (.cons s (.cons (mb.Cd.qenc t) .nil))) ∧
  (∀ t s, (BitCodec.encode t).length ≤ mb.nIO →
    compQFit A (prefixStage2QDom mb.ℓ Pt mb.MP mb.w mb.nIO mb.hw0) Rp.handlePost (.cons s (.cons (mb.Cd.qenc t) .nil))) ∧
  ((∀ ρ, IsQueryBoundP (Rp.init.eval ρ) mb.P1 mb.R0.init.cost) ∧
    (∀ ρ, IsQueryBoundP (Rp.chDone.eval ρ) mb.P1 mb.R0.chDone.cost) ∧
    (∀ ρ, IsQueryBoundP (Rp.resume.eval ρ) mb.P1 mb.R0.resume.cost) ∧
    (∀ (t : (BhG mb.S mb.ℓ).Domain) (s : Rp.σ.denote),
      IsQueryBoundP (Rp.handlePre.eval (.cons s (.cons (mb.Cd.qenc t) .nil)))
        mb.P1 (if bhQueryKind t = 1 then min mb.R0.handlePre.cost 1689 else mb.R0.handlePre.cost)) ∧
    (∀ (t : (BhG mb.S mb.ℓ).Domain) (s : Rp.σ.denote),
      IsQueryBoundP (Rp.handlePost.eval (.cons s (.cons (mb.Cd.qenc t) .nil)))
        mb.P1 (if bhQueryKind t = 1 then min mb.R0.handlePost.cost 1689 else mb.R0.handlePost.cost)))

private abbrev HndlPhase15Prop (A : AnsPred mb.J) (E : ExtCode (atomicPureOps mb.ℓ Pt))
    (EC : ExtCodeC (atomicPureOps mb.ℓ Pt) mb.J) (Rp : mb.RpTy)
    (hσ : Rp.σ = PrefixExecSigmaTy mb.S mb.ℓ Pt) (hπ : Rp.π = .opt .nat) : Prop :=
  HndlPhase15PropA mb A Rp hσ hπ ∧ HndlPhase15PropB mb A E EC Rp hσ

private theorem hndlRp_phase15_heq_loc (A : AnsPred mb.J) (E : ExtCode (atomicPureOps mb.ℓ Pt))
    (EC : ExtCodeC (atomicPureOps mb.ℓ Pt) mb.J) (Rp' Rp_c : mb.RpTy)
    (hσ' : Rp'.σ = PrefixExecSigmaTy mb.S mb.ℓ Pt) (hπ' : Rp'.π = .opt .nat)
    (hσc : Rp_c.σ = PrefixExecSigmaTy mb.S mb.ℓ Pt) (hπc : Rp_c.π = .opt .nat)
    (hI : HEq Rp'.init Rp_c.init) (hP' : HEq Rp'.handlePre Rp_c.handlePre)
    (hC : HEq Rp'.chDone Rp_c.chDone) (hR : HEq Rp'.resume Rp_c.resume)
    (hO : HEq Rp'.handlePost Rp_c.handlePost)
    (hCl : HndlPhase15Prop mb A E EC Rp_c hσc hπc) :
    (Rp'.init.cost = Rp_c.init.cost ∧ Rp'.handlePre.cost = Rp_c.handlePre.cost ∧
      Rp'.chDone.cost = Rp_c.chDone.cost ∧ Rp'.resume.cost = Rp_c.resume.cost ∧
      Rp'.handlePost.cost = Rp_c.handlePost.cost ∧
      compNodes Rp'.init = compNodes Rp_c.init ∧ compNodes Rp'.handlePre = compNodes Rp_c.handlePre ∧
      compNodes Rp'.chDone = compNodes Rp_c.chDone ∧ compNodes Rp'.resume = compNodes Rp_c.resume ∧
      compNodes Rp'.handlePost = compNodes Rp_c.handlePost) ∧
    HndlPhase15Prop mb A E EC Rp' hσ' hπ' := by
  cases Rp'; cases Rp_c; dsimp only at hσ' hπ' hσc hπc hI hP' hC hR hO hCl ⊢
  subst hσ'; subst hπ'; subst hσc; subst hπc
  have eI := eq_of_heq hI; subst eI; have eP := eq_of_heq hP'; subst eP
  have eC := eq_of_heq hC; subst eC; have eR := eq_of_heq hR; subst eR
  have eO := eq_of_heq hO; subst eO
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hCl⟩

section HndlPhase15ClassicalIrred
attribute [local irreducible] wireEval gsupp compFitsW exactX compCostAtL compQFit IsQueryBoundP

private theorem hndlRp_phase15A_classical_loc (hS : SetupFits32 mb.S) (hℓ : mb.ℓ < 10 ^ 6)
    (hW : mb.WOK) : HndlPhase15PropA mb mb.qcs0.A mb.RpG rfl rfl := by
  let H := prefixHeadroom_of_hyps mb.S mb.ℓ mb.qep mb.w mb.n hS mb.hWin mb.b mb.qStart mb.qs mb.hPtW hW
  have hcap8ℓ : 18 * mb.ℓ + 2 ^ 26 ≤ mb.nIO := le_trans (by omega) H.hnIO_18
  have hu144 : 2 * mb.qTot + 2 ≤ 2 ^ 144 :=
    two_prefixQTot_add_two_le_144 mb.S mb.ℓ mb.qep mb.w mb.n mb.b mb.qStart mb.qs mb.hWin hW
  have hqStart_le := qStart_le_two_pow_32_add_prefixQTot_succ mb.b mb.qStart mb.qs
  have hMPrimA := mprimGuardOn_prefixLiftAnsPred mb.ℓ Pt mb.MP mb.w mb.hw0 (9 * mb.ℓ + 2 ^ 23) mb.nIO
  have huW := two_qTot_add_four_lt_two_pow_sub_32_of_modelRAMWidthOK mb.hWin hW
  have hReachT := (prefixReachTight_reach_ok mb.S mb.ℓ mb.MP mb.qep mb.w mb.n mb.nIO hS mb.hWin
    mb.b mb.qStart mb.qs mb.k mb.hPtW hW hℓ hcap8ℓ H.hnIO_fit (A := mb.qcs0.A) (fun _ _ _ _ h => h)).1
  have hShort := haltedPurePrefixRed2Guarded_phases_pres_shortKeys mb.S mb.ℓ mb.MP mb.qep mb.w mb.hw0
    mb.b mb.qStart mb.qDR mb.qInst mb.k mb.qcs0.A
  have hFitsT := tight_bundle_qcs mb.S mb.ℓ mb.MP mb.qep mb.w mb.n hS mb.hWin mb.hLaw mb.hPtW
    mb.hP mb.hSpqr mb.b mb.qStart mb.qs mb.k hW hℓ
  have hPreAns := guardedPreAns_closed mb.S mb.ℓ mb.MP mb.qep mb.w mb.nIO mb.hWin hMPrimA
    mb.b mb.qStart mb.qDR mb.qInst mb.k mb.qTot (by clear * - hu144; omega)
  have hResInv := guarded_resume_reach2_and_ansPost_with_inv mb.S mb.ℓ mb.MP mb.qep mb.w mb.nIO mb.hw0
    mb.b mb.qStart mb.qDR mb.qInst mb.k mb.qTot hqStart_le (drvFlipPres_canonicalInv mb.S mb.ℓ mb.b mb.qStart)
  have hPostSer := @guarded_handlePost_ser_time_le Pt _ _ _ mb.S mb.ℓ mb.MP mb.qep mb.w mb.n mb.hWin
    mb.b mb.qStart mb.qs mb.k hW
  have hPostHon := (prefixAnsOKWithInv_and_ex_honest mb.S mb.ℓ mb.MP mb.qep mb.w mb.n mb.hWin
    mb.b mb.qStart mb.qs mb.k hW).1.2.2
  obtain ⟨hR1, hR2, hR3, hR4, hR5⟩ := hReachT; obtain ⟨hS1, hS2, hS3, hS4⟩ := hShort
  refine ⟨⟨fun z hz => ⟨hR1 z hz, hS1 z hz⟩,
      fun m t s ht hm h1 =>
        ⟨fun r s' hr => ⟨hR2 m s hm h1.1 t ht (.inl (r, s')) hr, hS2 s _ h1.2 (.inl (r, s')) hr⟩,
         fun ch pv s' hr => ⟨hR2 m s hm h1.1 t ht (.inr (ch, pv, s')) hr, hS2 s _ h1.2 (.inr (ch, pv, s')) hr⟩⟩,
      fun m s _ hm h1 _ _ => ⟨hR3 m s hm h1.1, h1.2⟩,
      fun t pv s y ⟨sid, hsid⟩ ht hP1 z hz =>
        ⟨hR4 t pv s ⟨.startDR sid, hsid⟩ ht hP1.1 y z hz, hS3 s pv y hP1.2 z hz⟩,
      fun m t s ht hm h2 z hz => ⟨hR5 m s hm h2.1 t ht z hz, hS4 s _ h2.2 z hz⟩⟩,
    ⟨hFitsT.1, fun m t s ht hm h1 => hFitsT.2.1 m t s ht hm h1.1,
      fun m s bOut hm h1 => hFitsT.2.2.1 m s bOut hm h1.1,
      fun t pv s y _ _ hP1 => hFitsT.2.2.2.1 pv s y ⟨⟨⟨t, hP1.1.1.1⟩, hP1.1.1.2⟩, hP1.1.2⟩,
      fun m t s ht hm h2 => hFitsT.2.2.2.2.1 m t s ht hm h2.1⟩,
    ⟨fun m t s ht hm h1 ctx pv s' hInr => by
        rcases ((prefixReachP_iff mb.S mb.ℓ mb.nIO mb.b mb.qStart mb.qTot t pv s').1
          (hR2 m s hm h1.1 t ht (.inr (ctx, pv, s')) hInr).1.1).2.1 with ⟨ctl, hctl⟩
        cases ctl with | startDR sid => exact ⟨sid, hctl⟩,
      fun m t s ht hm h1 r s' hr => bhAns_of_prefixHandleAnsPost mb.S mb.ℓ mb.w (mb.qTot - m) mb.hWin
        (by dsimp only [HndlPfxBase.qTot, HndlPfxBase.qDR]; clear * - huW; omega) t r
        (hPreAns m s t hm h1.1.1 ht (.inl (r, s')) hr (r, s') rfl),
      fun t pv s y _ hP1 v hv => bhAns_of_prefixHandleAnsPost mb.S mb.ℓ mb.w (mb.qTot + 1) mb.hWin
        (by dsimp only [HndlPfxBase.qTot, HndlPfxBase.qDR]; clear * - huW; omega) t v.1
        (hResInv mb.qcs0.A t pv s y hP1.1.1 v hv).2,
      fun m t s ht hm h2 v hv => hPostSer hm h2.1.1 ht v hv,
      fun m t s ht hm h2 v hv => hPostHon m s t hm h2.1.1 ht v
        (mem_gsupp_prefixHonestAnsPred_of_support_restrictHonest mb.ℓ Pt mb.MP mb.w mb.hw0 _ hv)⟩⟩

private theorem hndlRp_phase15B_classical_loc (hS : SetupFits32 mb.S) (hℓ : mb.ℓ < 10 ^ 6)
    (hW : mb.WOK) : HndlPhase15PropB mb mb.qcs0.A (mb.E mb.two0) (mb.EC mb.qcs0) mb.RpG rfl := by
  have hICR := haltedPurePrefixRed2Guarded_init_cd_res_cost_le mb.S mb.ℓ mb.MP mb.qep mb.w mb.hw0
    mb.b mb.qStart mb.qDR mb.qInst mb.k
  have hXI0 := prefix_XI_eq_zero mb.S mb.ℓ mb.MP mb.qep mb.w mb.n mb.hWin mb.hLaw mb.hPtW mb.hP mb.hSpqr
    mb.b mb.qStart mb.qDR mb.qInst mb.k
  have hXC := prefix_XC_le mb.S mb.ℓ mb.MP mb.qep mb.w mb.n mb.hWin mb.hLaw mb.hPtW mb.hP mb.hSpqr
    mb.b mb.qStart mb.qDR mb.qInst mb.k
  have hXR0 := prefix_XR_eq_zero mb.S mb.ℓ mb.MP mb.qep mb.w mb.n mb.hWin mb.hLaw mb.hPtW mb.hP mb.hSpqr
    mb.b mb.qStart mb.qDR mb.qInst mb.k
  have hPreX := guarded_XS1_online_trackA_le mb.S mb.ℓ mb.MP mb.qep mb.w mb.n mb.hWin mb.hLaw mb.hPtW
    mb.hP mb.hSpqr hS hℓ mb.b mb.qStart mb.qs mb.k hW
  have hPostX := guarded_XS2_online_trackA_le mb.S mb.ℓ mb.MP mb.qep mb.w mb.n mb.hWin mb.hLaw mb.hPtW
    mb.hP mb.hSpqr hS hℓ mb.b mb.qStart mb.qs mb.k hW
  have hRoC := guarded_roQuery_compCostAtL_le mb.S mb.ℓ mb.MP mb.qep mb.w mb.hw0
    mb.b mb.qStart mb.qDR mb.qInst mb.k
  have hRoX := guarded_XS1_XS2_roQuery_le mb.S mb.ℓ mb.MP mb.qep mb.w mb.n mb.hWin mb.hLaw mb.hPtW
    mb.hP mb.hSpqr mb.b mb.qStart mb.qDR mb.qInst mb.k
  have hQF1 := haltedPrefixGuarded_stage1_compQFit mb.S mb.ℓ mb.MP mb.qep mb.w mb.hWin
    mb.b mb.qStart mb.qDR mb.qInst mb.k mb.qcs0.A
  have hQF2 := haltedPrefixGuarded_stage2_compQFit mb.S mb.ℓ mb.MP mb.qep mb.w mb.n mb.hWin
    mb.b mb.qStart mb.qDR mb.qInst mb.k mb.qcs0.A
  have hQB := haltedPurePrefixRed2Guarded_phase_mprimQB_loc mb.S mb.ℓ mb.MP mb.qep mb.w mb.hw0
    mb.b mb.qStart mb.qs mb.R0 rfl
  obtain ⟨hXI0', hXC', hXR0'⟩ := guardPurePrefixRed2_icr_exactX_loc mb.S mb.ℓ mb.w mb.qcs0.A
    (mb.E mb.two0) (mb.EC mb.qcs0) mb.RpSat hXI0 hXC hXR0
  exact ⟨hICR, hXI0', hXC', hXR0',
    fun m t s ht hk0 hm h1 => hPreX m t s ht hk0 hm ⟨h1.1.1.1, ⟨h1.1.1.2.1, h1.2.2⟩, h1.1.1.2.2⟩,
    fun m t s ht hk0 hm h2 => hPostX m t s ht hk0 hm ⟨h2.1.1.1, ⟨h2.1.1.2, h2.2.2⟩⟩,
    hRoC,
    fun s sec hlen =>
      ⟨(hRoX s sec).1.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 98 hlen) _) _),
       (hRoX s sec).2.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 98 hlen) _) _)⟩,
    hQF1.2.1, hQF2.2.1, hQB⟩

end HndlPhase15ClassicalIrred

end Phase15

end LocalHelpers


/-! ## §4. Budget, Phase-Abstraction, & Full Pack Assembly -/

section PackAssembly

open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2ePrimBij)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (ramPhaseHaltsAt_to_ramPhaseHaltsStepAt)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (ExtOKCHaltOn)

private theorem compilePhase_compPreSaveQPC_congr {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
    (hw4 : 4 ≤ w) (E : ExtCode O) (EC : ExtCodeC O I)
    (FB room xMax lB tD₁ tD₂ tS dst : ℕ) (c : Comp O I Γ u) :
    compilePhase w E EC (compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD₁ tS dst) c =
    compilePhase w E EC (compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD₂ tS dst) c := rfl

private theorem compilePhase_compHandlePC_congr {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
    (hw4 : 4 ≤ w) (E : ExtCode O) (EC : ExtCodeC O I)
    (FB room xMax lB tD₁ tD₂ tS dst : ℕ) (c : Comp O I Γ u) :
    compilePhase w E EC (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD₁ tS dst) c =
    compilePhase w E EC (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD₂ tS dst) c := rfl

private theorem redsHalted_onlineClamped_eq_loc {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    (redsHalted (Pt := Pt) S ℓ P C K qep decT encT (onlineClampedBudget b) qStart qDR qInst).prefixRed k =
      (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k := by
  dsimp only [redsHalted, onlineClampedBudget]; cases b; simp

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (mb : HndlPfxBase Pt)

/-- Pure-`ℕ` arithmetic core for `hTotTime`, `hKB2`, `hSplitSlack`, and `hHmax_core`
(avoids `maxRecDepth` / `mb.*` unfolding in `nat_ring` and `bound_solve`). -/
private theorem pfx_time_arith_loc {w nIO qTot c0 c1 cU cK cMin MO xF rI rC rR rF rPO : ℕ}
    (hw192 : w ≤ 192) (hnIO_28 : 268435456 ≤ nIO)
    (hc0_le : c0 ≤ qTot) (hc1_le : c1 ≤ qTot)
    (hCdCost : rC ≤ 20000) (hCost15_U : rI + qTot * rPO + max rC rR ≤ 123 * cU)
    (hFinC_u : rF ≤ 122 * cU)
    (hCostK_L : (rI + rC + rR + rF) + c0 * rPO + c1 * (122 * 1690) ≤ 245 * cK)
    (hqMO : qTot * MO ≤ cU) (hCostO_K : c0 * MO + c1 * 1689 ≤ 2 * cK)
    (hxF_c : xF ≤ 2000 * cU) (hxF_K : xF ≤ 2000 * cK) (hxF_min : xF ≤ 2000 * cMin)
    (hc_K_le_min : cK ≤ 2 * cMin)
    {ov1 aMax bMax ioW : ℕ}
    (hOv1 : ov1 ≤ xF + 20000000 + 200 * w)
    (haMax : aMax ≤ 35 * rPO + 22000 * MO + 651 * (nIO + 1))
    (hbMax : bMax ≤ 35 * (122 * 1690) + 22000 * 1689 + 263 * (nIO + 1))
    (hIOw : ioW ≤ 17 * (nIO + 1)) :
    let xPO := 22000 * MO + 486 * (nIO + 1)
    let roX := 98 * nIO + 10 * w + 1600000
    let T_unif := 54610 * cU + 1024 * ((qTot + 1) * (nIO + 1)) + 1024
    let T_split := 54610 * cK + 1024 * ((qTot + 1) * (nIO + 1)) + 1024
    let W_exec := c0 * (xPO / 64) + c1 * (roX / 64) + 3906 + xF / 64
    (35 * rI + 35 * rC + 35 * rR + 35 * rF + ov1 + qTot * aMax ≤ T_unif) ∧
    (35 * rI + 35 * rC + 35 * rR + 35 * rF + ov1 + (c0 * (aMax + ioW) + c1 * (bMax + ioW)) ≤ T_split) ∧
    (2 * T_split + 600 * (2 * cMin + 2 * cMin) + 12 * W_exec + 64 ≤
      4 * (65536 * cMin + 1024 * ((qTot + 1) * (nIO + 1)) + 1024) + 131072 * cMin) := by
  intro xPO roX T_unif T_split W_exec
  have hqMax : qTot * aMax ≤ 35 * (qTot * rPO) + 22000 * cU + qTot * (651 * (nIO + 1)) := by
    have h1 := Nat.mul_le_mul_left qTot haMax
    have h2 : qTot * (35 * rPO + 22000 * MO + 651 * (nIO + 1)) =
        35 * (qTot * rPO) + 22000 * (qTot * MO) + qTot * (651 * (nIO + 1)) := by nat_ring
    clear * - h1 h2 hqMO; omega
  have hqTot651 : qTot * (651 * (nIO + 1)) + (35 * 20000 + 20000000 + 200 * w) ≤
      1024 * ((qTot + 1) * (nIO + 1)) + 1024 := by
    have h1 := Nat.mul_le_mul_left qTot (by clear * -; grind : 651 * (nIO + 1) ≤ 1024 * (nIO + 1))
    have h2 : 35 * 20000 + 20000000 + 200 * w ≤ 1024 * (nIO + 1) := by clear * - hw192 hnIO_28; grind
    have h3 : qTot * (1024 * (nIO + 1)) + 1024 * (nIO + 1) = 1024 * ((qTot + 1) * (nIO + 1)) := by nat_ring
    exact (Nat.add_le_add h1 h2).trans (by rw [h3]; exact Nat.le_add_right _ _)
  have h0 : c0 * (aMax + ioW) ≤ 35 * (c0 * rPO) + 22000 * (c0 * MO) + c0 * (668 * (nIO + 1)) := by
    have hm := Nat.mul_le_mul_left c0 (by clear * - haMax hIOw; grind : aMax + ioW ≤ 35 * rPO + 22000 * MO + 668 * (nIO + 1))
    have hd : c0 * (35 * rPO + 22000 * MO + 668 * (nIO + 1)) =
        35 * (c0 * rPO) + 22000 * (c0 * MO) + c0 * (668 * (nIO + 1)) := by nat_ring
    exact hm.trans hd.le
  have h1 : c1 * (bMax + ioW) ≤ 35 * (c1 * (122 * 1690)) + 22000 * (c1 * 1689) + c1 * (320 * (nIO + 1)) := by
    have hm := Nat.mul_le_mul_left c1 (by clear * - hbMax hIOw; grind : bMax + ioW ≤ 35 * (122 * 1690) + 22000 * 1689 + 320 * (nIO + 1))
    have hd : c1 * (35 * (122 * 1690) + 22000 * 1689 + 320 * (nIO + 1)) =
        35 * (c1 * (122 * 1690)) + 22000 * (c1 * 1689) + c1 * (320 * (nIO + 1)) := by nat_ring
    exact hm.trans hd.le
  have hIOsum : c0 * (668 * (nIO + 1)) + c1 * (320 * (nIO + 1)) + (20000000 + 200 * w) ≤
      1024 * ((qTot + 1) * (nIO + 1)) + 1024 := by
    have hmc0 := Nat.mul_le_mul_right (668 * (nIO + 1)) hc0_le
    have hmc1 := Nat.mul_le_mul_right (320 * (nIO + 1)) hc1_le
    have hConst : 20000000 + 200 * w ≤ 1024 * (nIO + 1) := by clear * - hw192 hnIO_28; grind
    have hq988 : qTot * (668 * (nIO + 1)) + qTot * (320 * (nIO + 1)) ≤ qTot * (1024 * (nIO + 1)) := by
      have hEq : qTot * (668 * (nIO + 1)) + qTot * (320 * (nIO + 1)) = qTot * (988 * (nIO + 1)) := by nat_ring
      rw [hEq]; exact Nat.mul_le_mul_left qTot (by clear * -; grind)
    have hRing : qTot * (1024 * (nIO + 1)) + 1024 * (nIO + 1) = 1024 * ((qTot + 1) * (nIO + 1)) := by nat_ring
    exact (Nat.add_le_add (Nat.add_le_add hmc0 hmc1) hConst).trans
      ((Nat.add_le_add_right hq988 _).trans (by rw [hRing]; exact Nat.le_add_right _ _))
  have hW_bound : 12 * W_exec ≤ 12 * (344 * (c0 * MO) + c0 * (8 * (nIO + 1)) + c1 * (2 * nIO + 30000) + 3906 + 32 * cMin) := by
    have hD0 : xPO / 64 ≤ 344 * MO + 8 * (nIO + 1) := by dsimp only [xPO]; clear * -; grind
    have hD1 : roX / 64 ≤ 2 * nIO + 30000 := by dsimp only [roX]; clear * - hw192; grind
    have hDF : xF / 64 ≤ 32 * cMin := by clear * - hxF_min; grind
    have hm0 := Nat.mul_le_mul_left c0 hD0
    have hd0 : c0 * (344 * MO + 8 * (nIO + 1)) = 344 * (c0 * MO) + c0 * (8 * (nIO + 1)) := by nat_ring
    have hm1 := Nat.mul_le_mul_left c1 hD1
    dsimp only [W_exec]; rw [hd0] at hm0; clear * - hm0 hm1 hDF; omega
  have hW_IO : c0 * (8 * (nIO + 1)) + c1 * (2 * nIO + 30000) + 3906 ≤ 11 * ((qTot + 1) * (nIO + 1)) := by
    have hmc0 := Nat.mul_le_mul_right (8 * (nIO + 1)) hc0_le
    have hmc1 := Nat.mul_le_mul_right (2 * nIO + 30000) hc1_le
    have hsum : 8 * (nIO + 1) + (2 * nIO + 30000) ≤ 11 * (nIO + 1) := by clear * - hnIO_28; grind
    have h1 : qTot * (8 * (nIO + 1)) + qTot * (2 * nIO + 30000) ≤ qTot * (11 * (nIO + 1)) := by
      have hEq : qTot * (8 * (nIO + 1)) + qTot * (2 * nIO + 30000) = qTot * (8 * (nIO + 1) + (2 * nIO + 30000)) := by nat_ring
      rw [hEq]; exact Nat.mul_le_mul_left qTot hsum
    have h2 : 3906 ≤ 11 * (nIO + 1) := by clear * - hnIO_28; grind
    have h3 : qTot * (11 * (nIO + 1)) + 11 * (nIO + 1) = 11 * ((qTot + 1) * (nIO + 1)) := by nat_ring
    exact (Nat.add_le_add (Nat.add_le_add hmc0 hmc1) h2).trans
      ((Nat.add_le_add_right h1 _).trans (by rw [h3]))
  refine ⟨?_, ?_, ?_⟩
  · have hCR : rC + rR ≤ max rC rR + 20000 := by
      have hm1 := le_max_left rC rR; have hm2 := le_max_right rC rR; clear * - hm1 hm2 hCdCost; omega
    dsimp only [T_unif]; clear * - hOv1 hqMax hqTot651 hCR hCost15_U hFinC_u hxF_c; omega
  · dsimp only [T_split]; clear * - hOv1 h0 h1 hCostK_L hCostO_K hIOsum hxF_K; omega
  · have hc0MO : c0 * MO ≤ 2 * cK := by clear * - hCostO_K; omega
    dsimp only [T_split]; clear * - hc_K_le_min hW_bound hW_IO hc0MO; omega

private theorem pfx_hmax_arith_loc {w nIO qTot cU cK MO xF rPO rF : ℕ}
    (hw192 : w ≤ 192) (hnIO_28 : 268435456 ≤ nIO) (hq1 : 1 ≤ qTot)
    (hqMaxPO : qTot * rPO ≤ 123 * cU) (hFinC_u : rF ≤ 122 * cU)
    (hqMO : qTot * MO ≤ cU) (hMO_cK : MO ≤ 2 * cK) (hxF_K : xF ≤ 2000 * cK) :
    (nIO + 756000016) + (2 * qTot + 3) *
      ((215 * nIO + w + 2200) + 35 * rPO + (22000 * MO + 486 * (nIO + 1)) + 1000000) +
      100 * (nIO + 1) + 35 * rF + xF ≤
    2 * (65536 * cU + 1024 * ((qTot + 1) * (nIO + 1)) + 1024 +
      (65536 * cK + 1024 * ((qTot + 1) * (nIO + 1)) + 1024)) + nIO + 2 := by
  have hMaxPO_le : rPO ≤ 123 * cU := (Nat.le_mul_of_pos_left rPO hq1).trans hqMaxPO
  have hMO_c : MO ≤ cU := (Nat.le_mul_of_pos_left MO hq1).trans hqMO
  have h35ML : (2 * qTot + 3) * rPO ≤ 5 * (123 * cU) := by
    have h1 : (2 * qTot + 3) * rPO = 2 * (qTot * rPO) + 3 * rPO := by nat_ring
    clear * - h1 hqMaxPO hMaxPO_le; omega
  have hBMO : (2 * qTot + 3) * MO ≤ 3 * cU + 4 * cK := by
    have h1 : (2 * qTot + 3) * MO = 2 * (qTot * MO) + MO + 2 * MO := by nat_ring
    clear * - h1 hqMO hMO_c hMO_cK; omega
  have hTD : (215 * nIO + w + 2200) + 486 * (nIO + 1) + 1000000 ≤ 702 * (nIO + 1) := by
    clear * - hw192 hnIO_28; grind
  have hIOPart : (2 * qTot + 3) * ((215 * nIO + w + 2200) + 486 * (nIO + 1) + 1000000) ≤
      3 * (1024 * ((qTot + 1) * (nIO + 1))) := by
    have h1 := Nat.mul_le_mul (by clear * -; omega : 2 * qTot + 3 ≤ 3 * (qTot + 1)) hTD
    have h2 : (3 * (qTot + 1)) * (702 * (nIO + 1)) = 2106 * ((qTot + 1) * (nIO + 1)) := by nat_ring
    have h3 : 2106 * ((qTot + 1) * (nIO + 1)) ≤ 3072 * ((qTot + 1) * (nIO + 1)) :=
      Nat.mul_le_mul_right _ (by decide)
    have h4 : 3072 * ((qTot + 1) * (nIO + 1)) = 3 * (1024 * ((qTot + 1) * (nIO + 1))) := by nat_ring
    rw [h2] at h1; exact h1.trans (h3.trans h4.le)
  have hDtch_eq : (2 * qTot + 3) * ((215 * nIO + w + 2200) + 35 * rPO + (22000 * MO + 486 * (nIO + 1)) + 1000000) =
      35 * ((2 * qTot + 3) * rPO) + 22000 * ((2 * qTot + 3) * MO) +
      (2 * qTot + 3) * ((215 * nIO + w + 2200) + 486 * (nIO + 1) + 1000000) := by nat_ring
  have hHB_io : (nIO + 756000016) + 100 * (nIO + 1) ≤ 1024 * ((qTot + 1) * (nIO + 1)) := by
    have hq2 : 2 * (nIO + 1) ≤ (qTot + 1) * (nIO + 1) := Nat.mul_le_mul_right _ (by clear * - hq1; omega)
    clear * - hnIO_28 hq2; grind
  rw [hDtch_eq]; clear * - h35ML hBMO hIOPart hHB_io hFinC_u hxF_K; omega

/-- Unified budgets: static bounds, layout, uniform/kinded time, split slack, heap `Hmax`, `hQSum`/`hWSum`, and `stepFuel`. -/
private theorem hndlPrefix_budgets_loc (hLam : mb.MP.sp.lam = 0)
    (hS : SetupFits32 mb.S) (hℓ : mb.ℓ < 10 ^ 6) (hW : mb.WOK) (hk : mb.k < mb.qStart)
    (twoOps : mb.TwoTy) (hTwoEq : twoOps = mb.two0)
    (qcs : mb.QcsTy) (hQcsEq : qcs = mb.qcs0)
    (Rp' : mb.RpTy)
    (hRpEq : Rp' = hndlPrefixRedGuarded mb.S mb.ℓ mb.MP mb.qep mb.w mb.hw0 mb.b mb.qStart mb.qDR mb.qInst mb.k)
    (hEqCN : Rp'.init.cost = mb.RpG.init.cost ∧ Rp'.handlePre.cost = mb.RpG.handlePre.cost ∧
      Rp'.chDone.cost = mb.RpG.chDone.cost ∧ Rp'.resume.cost = mb.RpG.resume.cost ∧
      Rp'.handlePost.cost = mb.RpG.handlePost.cost ∧
      compNodes Rp'.init = compNodes mb.RpG.init ∧ compNodes Rp'.handlePre = compNodes mb.RpG.handlePre ∧
      compNodes Rp'.chDone = compNodes mb.RpG.chDone ∧ compNodes Rp'.resume = compNodes mb.RpG.resume ∧
      compNodes Rp'.handlePost = compNodes mb.RpG.handlePost)
    (hCdCost : Rp'.chDone.cost ≤ 20000) :
    let R := mb.R Rp' twoOps qcs; let rc := mb.rc Rp' twoOps qcs
    let E := mb.E twoOps; let EC := mb.EC qcs
    (R.r ≤ 252 ∧ (wrapHaltCap2 mb.ℓ R).r ≤ 256 ∧ R.descBits ≤ 240000000 ∧
      relocTransducer2BitsTight (wrapHaltCap2 mb.ℓ R) ≤ 1400000000 ∧
      (wrapHaltCap2 mb.ℓ R).initP.length + (wrapHaltCap2 mb.ℓ R).handlePreP.length +
        (wrapHaltCap2 mb.ℓ R).chDoneP.length + (wrapHaltCap2 mb.ℓ R).resumeP.length +
        (wrapHaltCap2 mb.ℓ R).handlePostP.length + (wrapHaltCap2 mb.ℓ R).finishP.length ≤ 2320000) ∧
    (Fits mb.w mb.nIO ∧ Fits mb.w mb.S_R ∧ mb.HB ≤ mb.S_R) ∧
    (compReq E EC Rp'.init ≤ rc.init.room ∧ compReq E EC Rp'.handlePre ≤ rc.pre.room ∧
      compReq E EC Rp'.chDone ≤ rc.cd.room ∧ compReq E EC Rp'.resume ≤ rc.res.room ∧
      compReq E EC Rp'.handlePost ≤ rc.post.room ∧ compReq E EC Rp'.finish ≤ rc.fin.room) ∧
    (LayoutOK mb.FB mb.HB 3 (compReq E EC Rp'.init) ∧ LayoutOK mb.FB mb.HB 3 (compReq E EC Rp'.handlePre) ∧
      LayoutOK mb.FB mb.HB 3 (compReq E EC Rp'.chDone) ∧ LayoutOK mb.FB mb.HB 4 (compReq E EC Rp'.resume) ∧
      LayoutOK mb.FB mb.HB 3 (compReq E EC Rp'.handlePost) ∧ LayoutOK mb.FB mb.HB 3 (compReq E EC Rp'.finish)) ∧
    RAMTwoStageTotalTime R mb.qTot mb.T_unif ∧
    RAMKindBudget2 R mb.w mb.nIO 2 mb.counts mb.T_split ∧
    (2 * mb.T_split + 600 * (2 * mb.cMin + 2 * mb.cMin) + 12 * mb.W_R_exec + 64 ≤
      4 * ramTime mb.cMin mb.qTot mb.nIO + 2 ^ 17 * mb.cMin) ∧
    (mb.Δ Rp' ≤ mb.Δt Rp' ∧ 120 * mb.nIO + 10000000 ≤ mb.Δ Rp' ∧
      120 * mb.nIO + 10000000 ≤ stepFuel mb.w R.tPre R.tPreK mb.ws.game (.inl (.inl .revealDhSecrets)) ∧
      120 * mb.nIO + 10000000 ≤ stepFuel mb.w R.tPost R.tPostK mb.ws.game (.inl (.inl .revealDhSecrets))) ∧
    ((Hmax mb.HB (mb.Δt Rp') (2 * mb.qTot + 1) +
        max compNatTSI (max compNatTSC (max guardedTSR (max (guardedTSP mb.nIO) (guardedTSO mb.nIO)))) ≤ mb.S_R ∧
      Hmax mb.HB (mb.Δ Rp') (2 * mb.qTot + 1) + (compNatTDF mb.w + 35 * Rp'.finish.cost + mb.xF + compNatTSF + 1) ≤ mb.S_R) ∧
      Hmax mb.HB (mb.Δ Rp') (mb.qTot + mb.qTot + 1) + 60 * mb.nIO + 10000000 ≤ mb.S_R) ∧
    (((mb.R0.init.cost + mb.qTot * max (mb.qPreM 0) (mb.qPreM 1) +
        max mb.R0.chDone.cost (mb.R0.resume.cost + mb.qTot * max (mb.qPostM 0) (mb.qPostM 1)) + mb.R0.finish.cost ≤ 2 * mb.cMin) ∨
      (mb.R0.init.cost + mb.counts 0 * max (mb.qPreM 0) (mb.qPostM 0) +
        mb.counts 1 * max (mb.qPreM 1) (mb.qPostM 1) + max mb.R0.chDone.cost mb.R0.resume.cost + mb.R0.finish.cost ≤ 2 * mb.cMin)) ∧
      0 + mb.counts 0 * max (mb.wPreM 0) (mb.wPreM 0) + mb.counts 1 * max (mb.wPreM 1) (mb.wPreM 1) +
        max 3906 0 + mb.xF / 64 ≤ mb.W_R_exec) ∧
    (Rp'.init.cost ≤ R.tInit ∧ (∀ gq, mb.qPreK Rp' (bhQueryKind gq) ≤ stepFuel mb.w R.tPre R.tPreK mb.ws.game gq) ∧
      Rp'.chDone.cost ≤ R.tCD ∧ Rp'.resume.cost ≤ R.tRes ∧
      (∀ gq, mb.qPostK Rp' (bhQueryKind gq) ≤ stepFuel mb.w R.tPost R.tPostK mb.ws.game gq) ∧
      Rp'.finish.cost ≤ R.tFin) := by
  have hw64 : 64 ≤ mb.w := mb.hWin.1; have hw192 : mb.w ≤ 192 := mb.hWin.2
  have hStatic :
      (mb.R Rp' twoOps qcs).r ≤ 252 ∧ (wrapHaltCap2 mb.ℓ (mb.R Rp' twoOps qcs)).r ≤ 256 ∧
      (mb.R Rp' twoOps qcs).descBits ≤ 240000000 ∧
      relocTransducer2BitsTight (wrapHaltCap2 mb.ℓ (mb.R Rp' twoOps qcs)) ≤ 1400000000 ∧
      (wrapHaltCap2 mb.ℓ (mb.R Rp' twoOps qcs)).initP.length +
        (wrapHaltCap2 mb.ℓ (mb.R Rp' twoOps qcs)).handlePreP.length +
        (wrapHaltCap2 mb.ℓ (mb.R Rp' twoOps qcs)).chDoneP.length +
        (wrapHaltCap2 mb.ℓ (mb.R Rp' twoOps qcs)).resumeP.length +
        (wrapHaltCap2 mb.ℓ (mb.R Rp' twoOps qcs)).handlePostP.length +
        (wrapHaltCap2 mb.ℓ (mb.R Rp' twoOps qcs)).finishP.length ≤ 2320000 := by
    subst hRpEq; subst hTwoEq; subst hQcsEq
    exact hndlPrefixWrap0_static_bounds mb.S mb.ℓ mb.MP hLam mb.qep mb.w mb.n mb.hWin hS hℓ
      mb.hLaw mb.hPtW mb.hP mb.hSpqr mb.b mb.qStart mb.qs hW hk mb.xPO mb.xPO mb.xF _ _ _ _
  obtain ⟨hFitsIO, hFitsSR, hHB_MR_lt⟩ := compNat_sR_fits_w mb.S mb.ℓ mb.qep mb.w mb.n mb.hWin mb.b mb.qStart mb.qs hW
  have hHB_le : mb.HB ≤ mb.S_R := Nat.le_of_lt (lt_of_le_of_lt (Nat.le_add_right _ _) hHB_MR_lt)
  have hnIO_28 : 268435456 ≤ mb.nIO :=
    (by decide : 268435456 ≤ 2 ^ 28).trans (le_trans (Nat.le_add_right _ _) (two_pow_28_le_sessionIOBound mb.ℓ mb.qep mb.n))
  let E := mb.E twoOps; let EC := mb.EC qcs; let rc := mb.rc Rp' twoOps qcs; let R := mb.R Rp' twoOps qcs
  have hq1 : 1 ≤ mb.qTot := by unfold HndlPfxBase.qTot; clear * - hk; omega
  have hcnt_le : mb.counts 0 ≤ mb.qTot ∧ mb.counts 1 ≤ mb.qTot := by
    unfold HndlPfxBase.counts HndlPfxBase.qTot bhKindCounts; dsimp only; omega
  obtain ⟨hER, _, _⟩ := compFullEMF_extBounds_193 mb.ℓ Pt mb.w hw64 hw192
    (nine_ell_le_of_ramWidthOK hw192 hW) (extraTblOfTwoOps twoOps)
    (extraTblOfTwoOps_req twoOps) (extraTblOfTwoOps_len twoOps) (extraTblOfTwoOps_w twoOps)
  have hscR : SampR 7 mb.sc := atomicSampCodeR_R mb.hw0 (by decide) rfl
  obtain ⟨_, hNodes_c⟩ :=
    haltedPurePrefixRed2Guarded_tight_size_and_nodes_le mb.S mb.ℓ mb.MP mb.qep mb.w mb.nIO mb.hWin mb.b mb.qStart mb.qs hk hW
  have hFinNodes : compNodes Rp'.finish ≤ 15000 := by
    rw [hRpEq]
    exact (hndlPrefixFinishP_raw_stats mb.S mb.ℓ mb.MP mb.qep mb.w mb.n mb.hWin hS mb.hLaw mb.hPtW
      mb.hP mb.hSpqr mb.b mb.qStart mb.qs hW hk mb.xPO mb.xPO mb.xF).1
  have hReqLe : ∀ {Γ u} (cm : Comp (atomicPureOps mb.ℓ Pt) mb.J Γ u),
      compReq E EC cm ≤ 7 * compNodes cm := fun cm =>
    compReq_concreteExtCodeC_le_nodes E mb.sc qcs.qc (le_refl 7) hER hscR qcs.qc_r cm
  have hLay : LayoutOK mb.FB mb.HB 3 (compReq E EC Rp'.init) ∧
      LayoutOK mb.FB mb.HB 3 (compReq E EC Rp'.handlePre) ∧
      LayoutOK mb.FB mb.HB 3 (compReq E EC Rp'.chDone) ∧
      LayoutOK mb.FB mb.HB 4 (compReq E EC Rp'.resume) ∧
      LayoutOK mb.FB mb.HB 3 (compReq E EC Rp'.handlePost) ∧
      LayoutOK mb.FB mb.HB 3 (compReq E EC Rp'.finish) := by
    have hnc : compNodes Rp'.init + compNodes Rp'.handlePre + compNodes Rp'.chDone +
        compNodes Rp'.resume + compNodes Rp'.handlePost ≤ 108000000 := by
      rw [hEqCN.2.2.2.2.2.1, hEqCN.2.2.2.2.2.2.1, hEqCN.2.2.2.2.2.2.2.1,
        hEqCN.2.2.2.2.2.2.2.2.1, hEqCN.2.2.2.2.2.2.2.2.2]
      dsimp only [HndlPfxBase.RpG, HndlPfxBase.qDR, HndlPfxBase.qInst, HndlPfxBase.hw0] at hNodes_c ⊢
      clear * - hNodes_c; omega
    have hMkLay : ∀ (dst : ℕ) {Γ u} (cm : Comp (atomicPureOps mb.ℓ Pt) mb.J Γ u),
        1 < dst → dst ≤ 4 → compNodes cm ≤ 108000000 → LayoutOK mb.FB mb.HB dst (compReq E EC cm) :=
      fun dst _ _ cm hd1 hd4 hn => compNat_layoutOK_of_req_le mb.nIO dst _ hd1 hd4
        ((hReqLe cm).trans (Nat.mul_le_mul_left 7 hn))
    exact ⟨hMkLay 3 Rp'.init (by decide) (by decide) (by clear * - hnc; omega),
      hMkLay 3 Rp'.handlePre (by decide) (by decide) (by clear * - hnc; omega),
      hMkLay 3 Rp'.chDone (by decide) (by decide) (by clear * - hnc; omega),
      hMkLay 4 Rp'.resume (by decide) (by decide) (by clear * - hnc; omega),
      hMkLay 3 Rp'.handlePost (by decide) (by decide) (by clear * - hnc; omega),
      hMkLay 3 Rp'.finish (by decide) (by decide) (by clear * - hFinNodes; omega)⟩
  -- Core cost bounds (avoiding `nat_ring` / `dsimp` unfolding of `mb.RpSat`/`mb.RpG`)
  have hFinCostLe : Rp'.finish.cost ≤ 122 * mb.R0.finish.cost := by
    rw [hRpEq]; exact hndlPrefixRedGuarded_finish_cost_le mb.S mb.ℓ mb.MP mb.qep mb.w mb.hw0 mb.b mb.qStart mb.qDR mb.qInst mb.k
  have hCostO_U : mb.R0.totalCost mb.qTot ≤ mb.cU :=
    redsHalted_prefixRed_totalCost_le_min (Pt := Pt) mb.S mb.ℓ mb.MP.P mb.MP.sp.C mb.MP.sp.K mb.qep
      mb.MP.sp.decT mb.MP.sp.encT mb.b mb.qStart mb.qs mb.k
  have hCostO_full := redsHalted_prefixRed_unlifted_costs_le (Pt := Pt) mb.S mb.ℓ
    mb.MP.P mb.MP.sp.C mb.MP.sp.K mb.qep mb.MP.sp.decT mb.MP.sp.encT mb.b mb.qStart mb.qs hk
  have hCost15_U : Rp'.init.cost + mb.qTot * max Rp'.handlePre.cost Rp'.handlePost.cost +
      max Rp'.chDone.cost Rp'.resume.cost ≤ 123 * mb.cU := by
    have hC : mb.RpG.totalCost mb.qTot ≤ 123 * mb.cU :=
      haltedPurePrefixRed2Guarded_totalCost_le mb.S mb.ℓ mb.MP mb.qep mb.w mb.hw0 mb.b mb.qStart mb.qs hk
    rw [hEqCN.1, hEqCN.2.1, hEqCN.2.2.1, hEqCN.2.2.2.1, hEqCN.2.2.2.2.1]
    unfold TwoStageCostedReduction.totalCost at hC
    have h1 : max mb.RpG.handlePre.cost mb.RpG.handlePost.cost ≤
        max mb.J.uCost (max mb.RpG.handlePre.cost mb.RpG.handlePost.cost + mb.Cd.codecCost) :=
      (Nat.le_add_right _ _).trans (le_max_right _ _)
    have hmul := Nat.mul_le_mul_left mb.qTot h1
    dsimp only [HndlPfxBase.J, HndlPfxBase.Cd] at hmul; clear * - hC hmul; omega
  have hFinC_u : Rp'.finish.cost ≤ 122 * mb.cU := by
    have hR0f : mb.R0.finish.cost ≤ mb.cU := by
      have hU := hCostO_U; unfold TwoStageCostedReduction.totalCost at hU; clear * - hU; omega
    exact hFinCostLe.trans (Nat.mul_le_mul_left 122 hR0f)
  have hCostK_L : (Rp'.init.cost + Rp'.chDone.cost + Rp'.resume.cost + Rp'.finish.cost) +
      mb.counts 0 * max Rp'.handlePre.cost Rp'.handlePost.cost + mb.counts 1 * (122 * 1690) ≤ 245 * mb.cK := by
    have hG := guardPurePrefixRed2_icr_cost_loc mb.S mb.ℓ mb.w mb.RpSat
    have hInitSat : Rp'.init.cost = mb.RpSat.init.cost := hEqCN.1.trans hG.1
    have hCdSatEq : Rp'.chDone.cost = mb.RpSat.chDone.cost := hEqCN.2.2.1.trans hG.2.1
    have hResSatEq : Rp'.resume.cost = mb.RpSat.resume.cost := hEqCN.2.2.2.1.trans hG.2.2.1
    have hR0_on : mb.R0.totalCost (mb.counts 0) ≤ bhE2ECostBudget mb.S (onlineClampedBudget mb.b) mb.qStart mb.qDR mb.qInst mb.qep mb.ℓ := by
      have hFam := ((redsHalted_familyBounded (Pt := Pt) mb.S mb.ℓ mb.MP.P mb.MP.sp.C mb.MP.sp.K mb.qep
        mb.MP.sp.decT mb.MP.sp.encT (onlineClampedBudget mb.b) mb.qStart mb.qs).1.2 mb.k hk).1
      have hEq := redsHalted_onlineClamped_eq_loc (Pt := Pt) mb.S mb.ℓ mb.MP.P mb.MP.sp.C mb.MP.sp.K mb.qep
        mb.MP.sp.decT mb.MP.sp.encT mb.b mb.qStart mb.qDR mb.qInst mb.k
      dsimp only [HndlPfxBase.R0, HndlPfxBase.counts, HndlPfxBase.qDR]; rw [bhKindCounts_zero, ← hEq]; exact hFam
    have hFin_on : Rp'.finish.cost ≤ 122 * bhE2ECostBudget mb.S (onlineClampedBudget mb.b) mb.qStart mb.qDR mb.qInst mb.qep mb.ℓ := by
      have hR0f : mb.R0.finish.cost ≤ bhE2ECostBudget mb.S (onlineClampedBudget mb.b) mb.qStart mb.qDR mb.qInst mb.qep mb.ℓ := by
        unfold TwoStageCostedReduction.totalCost at hR0_on; clear * - hR0_on; omega
      exact hFinCostLe.trans (Nat.mul_le_mul_left 122 hR0f)
    have hSat_on : mb.RpSat.totalCost (mb.counts 0) ≤
        122 * bhE2ECostBudget mb.S (onlineClampedBudget mb.b) mb.qStart mb.qDR mb.qInst mb.qep mb.ℓ := by
      have hCd := haltedPurePrefixRed2Cd_online_totalCost_le mb.S mb.ℓ Pt mb.MP mb.qep mb.w mb.hw0
        mb.b mb.qStart mb.qs hk mb.Cd rfl rfl (by dsimp only [HndlPfxBase.Cd, e2eTargetGameCodecSat, e2eTargetGameCodec]; decide)
      have hEq := haltedPurePrefixRed2Sat_eq_cd mb.S mb.ℓ mb.MP mb.qep mb.w mb.hw0 mb.b mb.qStart mb.qDR mb.qInst mb.k
      dsimp only [HndlPfxBase.RpSat, HndlPfxBase.qDR, HndlPfxBase.qInst, HndlPfxBase.hw0]; rw [hEq]; exact hCd
    have hSat_pre : mb.RpSat.init.cost + mb.RpSat.chDone.cost + mb.RpSat.resume.cost +
        mb.counts 0 * max mb.RpSat.handlePre.cost mb.RpSat.handlePost.cost ≤
        122 * bhE2ECostBudget mb.S (onlineClampedBudget mb.b) mb.qStart mb.qDR mb.qInst mb.qep mb.ℓ + 20000 := by
      have h1 : max mb.RpSat.handlePre.cost mb.RpSat.handlePost.cost ≤
          max mb.J.uCost (max mb.RpSat.handlePre.cost mb.RpSat.handlePost.cost + mb.Cd.codecCost) :=
        (Nat.le_add_right _ _).trans (le_max_right _ _)
      have hmul := Nat.mul_le_mul_left (mb.counts 0) h1
      have hCdSat : mb.RpSat.chDone.cost ≤ 20000 := hCdSatEq ▸ hCdCost
      dsimp only [HndlPfxBase.J, HndlPfxBase.Cd] at hmul
      unfold TwoStageCostedReduction.totalCost at hSat_on; clear * - hSat_on hmul hCdSat; omega
    have hMaxG : mb.counts 0 * max Rp'.handlePre.cost Rp'.handlePost.cost ≤
        mb.counts 0 * max mb.RpSat.handlePre.cost mb.RpSat.handlePost.cost + 110 * mb.counts 0 := by
      rw [hEqCN.2.1, hEqCN.2.2.2.2.1]
      have h1 : mb.counts 0 * max mb.RpG.handlePre.cost mb.RpG.handlePost.cost ≤
          mb.counts 0 * (max mb.RpSat.handlePre.cost mb.RpSat.handlePost.cost + 110) :=
        Nat.mul_le_mul_left (mb.counts 0) hG.2.2.2
      rw [Nat.mul_add, Nat.mul_comm (mb.counts 0) 110] at h1; exact h1
    let roT := 2 ^ 13 * (min mb.b.q_ro mb.b.q_total + (min mb.b.q_on mb.b.q_total + mb.qStart + mb.qDR)) *
      (_root_.ReductionDsl.bits (min mb.b.q_ro mb.b.q_total + 2 * (min mb.b.q_on mb.b.q_total + mb.qStart + mb.qDR) + 1) + 4)
    have hRo : min mb.b.q_ro mb.b.q_total * 1689 ≤ roT :=
      roStep_mul_le_roTableTerm (min mb.b.q_on mb.b.q_total) (min mb.b.q_ro mb.b.q_total) mb.qStart mb.qDR 1689 (by omega)
    have hRo122 : mb.counts 1 * (122 * 1690) ≤ 122 * roT + 122 * mb.counts 1 := by
      have hEq1 : mb.counts 1 * (122 * 1690) = 122 * (min mb.b.q_ro mb.b.q_total * 1689) + 122 * mb.counts 1 := by
        change min mb.b.q_ro mb.b.q_total * (122 * 1690) =
          122 * (min mb.b.q_ro mb.b.q_total * 1689) + 122 * min mb.b.q_ro mb.b.q_total; nat_ring
      rw [hEq1]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 122 hRo) _
    have hBud := bhE2ECostBudgetByKindN_ge_counts mb.S mb.b mb.qStart mb.qDR mb.qInst mb.qep mb.ℓ
    have hBud' : 20000 + 110 * mb.counts 0 + 122 * mb.counts 1 ≤ mb.cK := by
      change 20000 + 110 * bhKindCounts mb.b mb.qStart mb.qDR 0 + 122 * bhKindCounts mb.b mb.qStart mb.qDR 1 ≤
        bhE2ECostBudgetByKindN mb.S mb.b mb.qStart mb.qDR mb.qInst mb.qep mb.ℓ
      clear * - hBud; omega
    have hcK_split : mb.cK = bhE2ECostBudget mb.S (onlineClampedBudget mb.b) mb.qStart mb.qDR mb.qInst mb.qep mb.ℓ + roT :=
      bhE2ECostBudgetByKind_eq_online_add_roTable mb.S mb.b mb.qStart mb.qDR mb.qInst mb.qep mb.ℓ
    rw [hInitSat, hCdSatEq, hResSatEq]
    clear * - hSat_pre hFin_on hMaxG hRo122 hBud' hcK_split; omega
  have hqMO : mb.qTot * mb.MO ≤ mb.cU := by
    have hSum : mb.qTot * mb.MO ≤ mb.R0.totalCost mb.qTot := by
      unfold TwoStageCostedReduction.totalCost
      have h1 : mb.MO ≤ max (_root_.ReductionDsl.e2eSessionTargetIface mb.ℓ Pt).uCost
            (max mb.R0.handlePre.cost mb.R0.handlePost.cost + (e2eTargetGameCodec mb.S mb.ℓ Pt).codecCost) :=
        (Nat.le_add_right _ _).trans (le_max_right _ _)
      have hmul := Nat.mul_le_mul_left mb.qTot h1; clear * - hmul; omega
    exact hSum.trans hCostO_U
  have hCostO_K : mb.counts 0 * mb.MO + mb.counts 1 * 1689 ≤ 2 * mb.cK := by
    dsimp only [HndlPfxBase.counts, HndlPfxBase.MO, hndlPrefixMO, HndlPfxBase.R0, HndlPfxBase.cK,
      HndlPfxBase.qDR, HndlPfxBase.qInst] at hCostO_full ⊢
    clear * - hCostO_full; omega
  have hOv1 : phaseOverhead rc.init + phaseOverhead rc.cd +
      phaseOverhead rc.res + phaseOverhead rc.fin ≤ mb.xF + 20000000 + 200 * mb.w := by
    change ((1 + ((mb.w + 25) + 5)) + (7 + (2 + 2 * 10)) + 0 + 1) +
      (((mb.w + 50) + 5) + (4 + (2 + 2 * 37210)) + 250000 + 1) +
      (((mb.w + 50) + 18) + (14 + (3 + 2 * 9000000)) + 0 + 1) +
      (((mb.w + 90) + 11) + (3 + (2 + 2 * 23)) + mb.xF + 1) ≤ _
    clear * -; grind
  have hPreOv : phaseOverhead rc.pre ≤ mb.xPO + 165 * (mb.nIO + 1) := by
    change ((68 * mb.nIO + mb.w + 2200) + 5) + (25 + (3 + 2 * (48 * mb.nIO + 9000000))) + mb.xPO + 1 ≤ _
    clear * - hw192 hnIO_28; grind
  have hPostOv : phaseOverhead rc.post ≤ mb.xPO + 165 * (mb.nIO + 1) := by
    change ((68 * mb.nIO + mb.w + 2200) + 5) + (14 + (3 + 2 * (48 * mb.nIO + 9000000))) + mb.xPO + 1 ≤ _
    clear * - hw192 hnIO_28; grind
  have hPF_eq : ∀ (pc : PhaseCode) {Γ u} (cm : Comp (atomicPureOps mb.ℓ Pt) mb.J Γ u),
      phaseFuel 35 pc cm = 35 * cm.cost + phaseOverhead pc := fun pc cm => by
    unfold phaseFuel phaseOverhead; omega
  have ha1Eq := hPF_eq rc.pre Rp'.handlePre; have ha2Eq := hPF_eq rc.post Rp'.handlePost
  have haMax : max (mb.a₁ Rp' twoOps qcs) (mb.a₂ Rp' twoOps qcs) ≤
      35 * max Rp'.handlePre.cost Rp'.handlePost.cost + 22000 * mb.MO + 651 * (mb.nIO + 1) := by
    change max (phaseFuel 35 rc.pre Rp'.handlePre) (phaseFuel 35 rc.post Rp'.handlePost) ≤ _
    rw [ha1Eq, ha2Eq]
    have hxPOeq : mb.xPO = 22000 * mb.MO + 486 * (mb.nIO + 1) := rfl
    rw [hxPOeq] at hPreOv hPostOv
    refine max_le ?_ ?_
    · have := Nat.mul_le_mul_left 35 (le_max_left Rp'.handlePre.cost Rp'.handlePost.cost)
      clear * - this hPreOv; omega
    · have := Nat.mul_le_mul_left 35 (le_max_right Rp'.handlePre.cost Rp'.handlePost.cost)
      clear * - this hPostOv; omega
  have hbMax : max (mb.b₁ Rp' twoOps qcs) (mb.b₂ Rp' twoOps qcs) ≤
      35 * (122 * 1690) + 22000 * 1689 + 263 * (mb.nIO + 1) := by
    change max (((68 * mb.nIO + mb.w + 2200) + 5) + (35 * (122 * 1690) + (98 * mb.nIO + 10 * mb.w + 1600000)) +
        (25 + (3 + 2 * (48 * mb.nIO + 9000000))) + 1)
      (((68 * mb.nIO + mb.w + 2200) + 5) + (35 * (122 * 1690) + (98 * mb.nIO + 10 * mb.w + 1600000)) +
        (14 + (3 + 2 * (48 * mb.nIO + 9000000))) + 1) ≤ _
    clear * - hw192 hnIO_28; grind
  have hIOw : ramKindIO mb.w mb.nIO ≤ 17 * (mb.nIO + 1) := by
    change 1024 * (mb.nIO / mb.w + 1) ≤ _
    have hDiv : mb.nIO / mb.w ≤ mb.nIO / 64 := Nat.div_le_div_left hw64 (by decide)
    have h64 : 64 * (mb.nIO / 64) ≤ mb.nIO := Nat.mul_div_le mb.nIO 64
    clear * - hDiv h64 hnIO_28; grind
  have h3q : 3 * mb.qTot + 1 < 2 ^ mb.w := by
    have h1 : mb.qTot + 1 ≤ (mb.qTot + 1) * (mb.nIO + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hMR_u : modelRAMTime mb.S mb.ℓ mb.qep mb.b mb.qStart mb.qs mb.nIO =
        65536 * mb.cU + 1024 * ((mb.qTot + 1) * (mb.nIO + 1)) + 1024 := rfl
    have h3le : 3 * mb.qTot + 1 ≤ mb.S_R := by
      dsimp only [HndlPfxBase.S_R]; rw [hMR_u]; clear * - h1; omega
    exact lt_of_le_of_lt h3le hFitsSR
  have hcK_le_c := bhE2ECostBudgetByKindN_le_two_mul_bhE2ECostBudgetMin_loc
    mb.S mb.b mb.qStart mb.qDR mb.qInst mb.qep mb.ℓ mb.w hw192 h3q
  have hc_K_le_min : mb.cK ≤ 2 * mb.cMin := by
    change mb.cK ≤ 2 * min mb.cU mb.cK
    rcases le_total mb.cU mb.cK with h | h <;> [rw [min_eq_left h]; rw [min_eq_right h]] <;>
      (clear * - hcK_le_c; omega)
  have hxF_c : mb.xF ≤ 2000 * mb.cU := Nat.mul_le_mul_left 2000 (Nat.min_le_right _ _)
  have hxF_K : mb.xF ≤ 2000 * mb.cK := Nat.mul_le_mul_left 2000 (Nat.min_le_left _ _)
  have hxF_min : mb.xF ≤ 2000 * mb.cMin := by
    change 2000 * min mb.cK mb.cU ≤ 2000 * min mb.cU mb.cK; rw [min_comm]
  obtain ⟨hAr1, hAr2, hAr3⟩ := pfx_time_arith_loc hw192 hnIO_28 hcnt_le.1 hcnt_le.2 hCdCost
    hCost15_U hFinC_u hCostK_L hqMO hCostO_K hxF_c hxF_K hxF_min hc_K_le_min
    hOv1 haMax hbMax hIOw
  have hTotTime : RAMTwoStageTotalTime R mb.qTot mb.T_unif := by
    unfold RAMTwoStageTotalTime
    change phaseFuel 35 rc.init Rp'.init + phaseFuel 35 rc.cd Rp'.chDone +
      phaseFuel 35 rc.res Rp'.resume + phaseFuel 35 rc.fin Rp'.finish +
      mb.qTot * max (mb.a₁ Rp' twoOps qcs) (mb.a₂ Rp' twoOps qcs) ≤ mb.T_unif
    rw [hPF_eq rc.init, hPF_eq rc.cd, hPF_eq rc.res, hPF_eq rc.fin]
    dsimp only [HndlPfxBase.T_unif]; clear * - hAr1; omega
  have hKB2 : RAMKindBudget2 R mb.w mb.nIO 2 mb.counts mb.T_split := by
    refine ⟨rfl, rfl, ?_⟩
    rw [Fin.sum_univ_two]
    change phaseFuel 35 rc.init Rp'.init + phaseFuel 35 rc.cd Rp'.chDone +
      phaseFuel 35 rc.res Rp'.resume + phaseFuel 35 rc.fin Rp'.finish +
      (mb.counts 0 * (max (mb.a₁ Rp' twoOps qcs) (mb.a₂ Rp' twoOps qcs) + ramKindIO mb.w mb.nIO) +
        mb.counts 1 * (max (mb.b₁ Rp' twoOps qcs) (mb.b₂ Rp' twoOps qcs) + ramKindIO mb.w mb.nIO)) ≤ mb.T_split
    rw [hPF_eq rc.init, hPF_eq rc.cd, hPF_eq rc.res, hPF_eq rc.fin]
    dsimp only [HndlPfxBase.T_split]; clear * - hAr2; omega
  have hSplitSlack :
      2 * mb.T_split + 600 * (2 * mb.cMin + 2 * mb.cMin) + 12 * mb.W_R_exec + 64 ≤
        4 * ramTime mb.cMin mb.qTot mb.nIO + 2 ^ 17 * mb.cMin := by
    change _ ≤ 4 * (65536 * mb.cMin + 1024 * ((mb.qTot + 1) * (mb.nIO + 1)) + 1024) + 131072 * mb.cMin
    exact hAr3
  have hDeltaLe : mb.Δ Rp' ≤ mb.Δt Rp' := by
    change (68 * mb.nIO + mb.w + 2200) + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost + mb.xPO + 1000000 ≤
      (215 * mb.nIO + mb.w + 2200) + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost + mb.xPO + 1000000
    clear * -; bound_solve
  have hDelta_ge : 120 * mb.nIO + 10000000 ≤ mb.Δ Rp' := by
    change 120 * mb.nIO + 10000000 ≤ (68 * mb.nIO + mb.w + 2200) + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost +
      (22000 * mb.MO + 486 * (mb.nIO + 1)) + 1000000
    clear * - hnIO_28; bound_solve
  have hFuelA1_ge : 120 * mb.nIO + 10000000 ≤
      stepFuel mb.w R.tPre R.tPreK mb.ws.game (.inl (.inl .revealDhSecrets)) := by
    have hEq : stepFuel mb.w R.tPre R.tPreK mb.ws.game (.inl (.inl .revealDhSecrets)) =
        min (mb.a₁ Rp' twoOps qcs) (mb.a₁ Rp' twoOps qcs + runnerIOK * ((mb.ws.game.encQ (.inl (.inl .revealDhSecrets))).length / mb.w + 1)) := rfl
    rw [hEq, Nat.min_eq_left (Nat.le_add_right _ _)]
    change 120 * mb.nIO + 10000000 ≤ ((68 * mb.nIO + mb.w + 2200) + 5) +
      (35 * Rp'.handlePre.cost + (22000 * mb.MO + 486 * (mb.nIO + 1))) +
      (25 + (3 + 2 * (48 * mb.nIO + 9000000))) + 1
    clear * - hnIO_28; bound_solve
  have hFuelA2_ge : 120 * mb.nIO + 10000000 ≤
      stepFuel mb.w R.tPost R.tPostK mb.ws.game (.inl (.inl .revealDhSecrets)) := by
    have hEq : stepFuel mb.w R.tPost R.tPostK mb.ws.game (.inl (.inl .revealDhSecrets)) =
        min (mb.a₂ Rp' twoOps qcs) (mb.a₂ Rp' twoOps qcs + runnerIOK * ((mb.ws.game.encQ (.inl (.inl .revealDhSecrets))).length / mb.w + 1)) := rfl
    rw [hEq, Nat.min_eq_left (Nat.le_add_right _ _)]
    change 120 * mb.nIO + 10000000 ≤ ((68 * mb.nIO + mb.w + 2200) + 5) +
      (35 * Rp'.handlePost.cost + (22000 * mb.MO + 486 * (mb.nIO + 1))) +
      (14 + (3 + 2 * (48 * mb.nIO + 9000000))) + 1
    clear * - hnIO_28; bound_solve
  have hHmax_core : Hmax mb.HB (mb.Δt Rp') (2 * mb.qTot + 1) + 100 * (mb.nIO + 1) + 35 * Rp'.finish.cost + mb.xF ≤ mb.S_R := by
    have hqMaxPO : mb.qTot * max Rp'.handlePre.cost Rp'.handlePost.cost ≤ 123 * mb.cU := by
      clear * - hCost15_U; omega
    have hMO_le_cK : mb.MO ≤ 2 * mb.cK := by
      have hcnt0 : 1 ≤ mb.counts 0 := by change 1 ≤ min mb.b.q_on mb.b.q_total + mb.qStart + mb.qDR; clear * - hk; omega
      have h1 : 1 * mb.MO ≤ mb.counts 0 * mb.MO := Nat.mul_le_mul_right mb.MO hcnt0
      clear * - h1 hCostO_K; omega
    exact pfx_hmax_arith_loc hw192 hnIO_28 hq1 hqMaxPO hFinC_u hqMO hMO_le_cK hxF_K
  have hHmaxD_le : Hmax mb.HB (mb.Δ Rp') (2 * mb.qTot + 1) ≤ Hmax mb.HB (mb.Δt Rp') (2 * mb.qTot + 1) :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ hDeltaLe) _
  have hHmax_all :
      (Hmax mb.HB (mb.Δt Rp') (2 * mb.qTot + 1) +
        max compNatTSI (max compNatTSC (max guardedTSR (max (guardedTSP mb.nIO) (guardedTSO mb.nIO)))) ≤ mb.S_R ∧
      Hmax mb.HB (mb.Δ Rp') (2 * mb.qTot + 1) + (compNatTDF mb.w + 35 * Rp'.finish.cost + mb.xF + compNatTSF + 1) ≤ mb.S_R) ∧
      Hmax mb.HB (mb.Δ Rp') (mb.qTot + mb.qTot + 1) + 60 * mb.nIO + 10000000 ≤ mb.S_R := by
    have hTail : max compNatTSI (max compNatTSC (max guardedTSR (max (guardedTSP mb.nIO) (guardedTSO mb.nIO)))) ≤
        100 * (mb.nIO + 1) := by
      change max 10 (max 37210 (max 9000000 (max (48 * mb.nIO + 9000000) (48 * mb.nIO + 9000000)))) ≤ _
      clear * - hnIO_28; bound_solve
    have hFinConst : compNatTDF mb.w + compNatTSF + 1 ≤ 100 * (mb.nIO + 1) := by
      change (mb.w + 90) + 23 + 1 ≤ _; clear * - hw192 hnIO_28; bound_solve
    have hExtra : 60 * mb.nIO + 10000000 ≤ 100 * (mb.nIO + 1) := by clear * - hnIO_28; bound_solve
    have hq2 : mb.qTot + mb.qTot + 1 = 2 * mb.qTot + 1 := by clear * -; omega
    exact ⟨⟨by clear * - hHmax_core hTail; omega,
            by clear * - hHmax_core hHmaxD_le hFinConst; omega⟩,
           by rw [hq2]; clear * - hHmax_core hHmaxD_le hExtra; omega⟩
  have hQSum :
      (mb.R0.init.cost + mb.qTot * max (mb.qPreM 0) (mb.qPreM 1) +
        max mb.R0.chDone.cost (mb.R0.resume.cost + mb.qTot * max (mb.qPostM 0) (mb.qPostM 1)) + mb.R0.finish.cost ≤ 2 * mb.cMin) ∨
      (mb.R0.init.cost + mb.counts 0 * max (mb.qPreM 0) (mb.qPostM 0) +
        mb.counts 1 * max (mb.qPreM 1) (mb.qPostM 1) + max mb.R0.chDone.cost mb.R0.resume.cost + mb.R0.finish.cost ≤ 2 * mb.cMin) := by
    have hmin : mb.cMin = min mb.cU mb.cK := rfl; rw [hmin]
    rcases le_total mb.cU mb.cK with h | h
    · rw [min_eq_left h]; left
      have hm1 : max (mb.qPreM 0) (mb.qPreM 1) = mb.R0.handlePre.cost := by
        dsimp only [HndlPfxBase.qPreM]; simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero]
        exact max_eq_left (Nat.min_le_left _ _)
      have hm2 : max (mb.qPostM 0) (mb.qPostM 1) = mb.R0.handlePost.cost := by
        dsimp only [HndlPfxBase.qPostM]; simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero]
        exact max_eq_left (Nat.min_le_left _ _)
      rw [hm1, hm2]
      have hmA := Nat.mul_le_mul_left mb.qTot
        (((le_max_left mb.R0.handlePre.cost mb.R0.handlePost.cost).trans
          (Nat.le_add_right _ (e2eTargetGameCodec mb.S mb.ℓ Pt).codecCost)).trans
          (le_max_right (_root_.ReductionDsl.e2eSessionTargetIface mb.ℓ Pt).uCost _))
      have hmB := Nat.mul_le_mul_left mb.qTot
        (((le_max_right mb.R0.handlePre.cost mb.R0.handlePost.cost).trans
          (Nat.le_add_right _ (e2eTargetGameCodec mb.S mb.ℓ Pt).codecCost)).trans
          (le_max_right (_root_.ReductionDsl.e2eSessionTargetIface mb.ℓ Pt).uCost _))
      have hU := hCostO_U; unfold TwoStageCostedReduction.totalCost at hU; clear * - hU hmA hmB; omega
    · rw [min_eq_right h]; right
      have hm0 : max (mb.qPreM 0) (mb.qPostM 0) = max mb.R0.handlePre.cost mb.R0.handlePost.cost := rfl
      have hm1 : max (mb.qPreM 1) (mb.qPostM 1) ≤ 1689 := by
        dsimp only [HndlPfxBase.qPreM, HndlPfxBase.qPostM]; simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
        exact max_le (Nat.min_le_right _ _) (Nat.min_le_right _ _)
      rw [hm0]; have hMul := Nat.mul_le_mul_left (mb.counts 1) hm1
      dsimp only [HndlPfxBase.counts, HndlPfxBase.R0, HndlPfxBase.cK, HndlPfxBase.qDR, HndlPfxBase.qInst] at hMul ⊢
      clear * - hCostO_full hMul; omega
  have hQLeStep : ∀ (pc : PhaseCode) {Γ u} (cm : Comp (atomicPureOps mb.ℓ Pt) mb.J Γ u) (bK : ℕ)
      (hbK : 122 * 1690 ≤ bK) (gq : (BhG mb.S mb.ℓ).Domain),
      (if (bhQueryKind gq).val = 0 then cm.cost else min cm.cost (122 * 1690)) ≤
        stepFuel mb.w (phaseFuel 35 pc cm) [phaseFuel 35 pc cm, bK] mb.ws.game gq := by
    intro pc Γ u cm bK hbK gq
    have hCL : cm.cost ≤ phaseFuel 35 pc cm := by unfold phaseFuel; clear * -; omega
    rcases bhQueryKind_eq_zero_or_roQuery_loc gq with hk0 | ⟨_, rfl⟩
    · have hgk : mb.ws.game.kind gq = 0 := by change (bhQueryKind gq).val = 0; rw [hk0]; rfl
      dsimp only [stepFuel]; rw [hk0, hgk]; simp only [Fin.val_zero, ↓reduceIte, List.getD_cons_zero]
      exact le_min hCL (hCL.trans (Nat.le_add_right _ _))
    · change min cm.cost (122 * 1690) ≤
        min (phaseFuel 35 pc cm) (bK + runnerIOK * ((mb.ws.game.encQ _).length / mb.w + 1))
      exact le_min ((Nat.min_le_left _ _).trans hCL) ((Nat.min_le_right _ _).trans (by clear * - hbK; omega))
  have hCL : ∀ {Γ u} (pc : PhaseCode) (cm : Comp (atomicPureOps mb.ℓ Pt) mb.J Γ u),
      cm.cost ≤ phaseFuel 35 pc cm := fun pc cm => by unfold phaseFuel; clear * -; omega
  exact ⟨hStatic, ⟨hFitsIO, hFitsSR, hHB_le⟩, ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩,
    hLay, hTotTime, hKB2, hSplitSlack, ⟨hDeltaLe, hDelta_ge, hFuelA1_ge, hFuelA2_ge⟩, hHmax_all,
    ⟨hQSum, by dsimp only [HndlPfxBase.wPreM, HndlPfxBase.W_R_exec]
               simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero, max_self]; omega⟩,
    ⟨hCL _ Rp'.init, hQLeStep _ Rp'.handlePre _ (by change _ ≤ _ + (35 * (122 * 1690) + _) + _ + 1; clear * -; omega),
     hCL _ Rp'.chDone, hCL _ Rp'.resume,
     hQLeStep _ Rp'.handlePost _ (by change _ ≤ _ + (35 * (122 * 1690) + _) + _ + 1; clear * -; omega),
     hCL _ Rp'.finish⟩⟩

/-- Unified kinded-phase abstraction builder for both `handlePre` and `handlePost`. -/
private theorem hndlPrefix_kindedPhase_abs_loc
    (twoOps : mb.TwoTy) (qcs : mb.QcsTy)
    (hA_qcs : qcs.A = prefixLiftAnsPred mb.ℓ Pt mb.MP mb.w mb.hw0 (9 * mb.ℓ + 2 ^ 23) mb.nIO)
    (hqc_qcs : qcs.qc = prefixLiftQueryCode mb.ℓ Pt mb.MP mb.w mb.hw0 mb.hw4 (9 * mb.ℓ + 2 ^ 23) mb.nIO)
    (hnAns_le : mb.nAns ≤ mb.nIO)
    {Γ : List (Ty (atomicSig mb.ℓ Pt))} {u : Ty (atomicSig mb.ℓ Pt)}
    (pc : PhaseCode) (cm : Comp (atomicPureOps mb.ℓ Pt) mb.J Γ u)
    (X : Env Γ → ℕ) (ρ : Env Γ) (gq : (BhG mb.S mb.ℓ).Domain)
    (snap : RAMSnapshot numRegs) (tFuel cOrig : ℕ) (qK : Fin 2 → ℕ)
    (QDom : ∀ g : mb.J.Tag, (mb.J.dom g).denote → Prop)
    (QBuf : ℕ → List Bool → Prop)
    (hQBuf : ∀ rawLen bs, prefixLiftExactBuf mb.MP mb.hw0 QDom rawLen bs → QBuf rawLen bs)
    {β : Type} (mFn : u.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (post : List Bool → RAMSnapshot numRegs → Prop)
    (hNonempty : ShortAnsNonemptyAt (MPrimG mb.ℓ Pt + SessG mb.ℓ) mb.ansChal)
    (hE_okOn : ExtOKOn (fun o => (atomicPureOps mb.ℓ Pt).opSize o ≤ compOpSizeCap)
      mb.w RAMMacros.none (aEnc mb.ℓ Pt) 35 (mb.E twoOps))
    (hsc_ok : SampCodeOK (O := atomicPureOps mb.ℓ Pt) mb.w RAMMacros.none (aEnc mb.ℓ Pt) qcs.A 35 mb.sc)
    (hqc_clean : QueryCodeCleanOn (O := atomicPureOps mb.ℓ Pt) mb.P_wire mb.w RAMMacros.none
      (aEnc mb.ℓ Pt) qcs.A 35 e2eActiveTag qcs.qc)
    (hqc_canon : ∀ (Q : ∀ g : mb.J.Tag, (mb.J.dom g).denote → Prop),
      QueryCodeCanonOn (O := atomicPureOps mb.ℓ Pt) mb.P_wire Q (prefixLiftExactBuf mb.MP mb.hw0 Q)
        mb.w (aEnc mb.ℓ Pt) qcs.A 35 e2eActiveTag qcs.qc)
    (hXB : CompXB qcs.A (mb.E twoOps) (mb.EC qcs) cm X)
    (hOps : CompOps (fun o => (atomicPureOps mb.ℓ Pt).opSize o ≤ compOpSizeCap) cm)
    (hAct : QueriesIn e2eActiveTag cm)
    (hRoom : compReq (mb.E twoOps) (mb.EC qcs) cm ≤ pc.room)
    (hQLe : qK (bhQueryKind gq) ≤ tFuel)
    (hCostK : compCostAtL cm ρ ≤ qK (bhQueryKind gq))
    (hQB : IsQueryBoundP (cm.eval ρ) mb.P1 (if bhQueryKind gq = 1 then min cOrig 1689 else cOrig))
    (hX_le : X ρ ≤ mb.xPO)
    (hRoX : ∀ sec, gq = .inl (.inl (.roQuery sec)) → X ρ ≤ mb.roXCap)
    (hCFit : compFitsW mb.w (aEnc mb.ℓ Pt) qcs.A cm ρ)
    (hQFit : compQFit qcs.A QDom cm ρ)
    (hFuelLe : pc.tPre + (35 * compCostAtL cm ρ + X ρ) + pc.tSuf + 1 ≤ tFuel)
    (hds : DesSerOKG mb.J mb.w RAMMacros.none (aEnc mb.ℓ Pt) qcs.A pc
      (compilePhase mb.w (mb.E twoOps) (mb.EC qcs) pc cm) (compLen (mb.E twoOps) (mb.EC qcs) cm)
      (35 * compCostAtL cm ρ + X ρ) snap (BitCodec.encode gq) cm ρ mFn Rel)
    (hTch : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere mb.P_wire
        (ramRunPhase (spec := wireSpec mb.J) mb.w RAMMacros.none
          (compilePhase mb.w (mb.E twoOps) (mb.EC qcs) pc cm) tFuel snap (BitCodec.encode gq)) →
      ∀ a ∈ c_end.touched, a < mb.S_R)
    (hNil : ∀ sn, post [] sn)
    (hPostRel : ∀ out sn (v : u.denote), v ∈ gsupp mb.J qcs.A (wireEval cm ρ) →
      Rel (out, sn) (mFn v) → post out sn) :
    let p := compilePhase mb.w (mb.E twoOps) (mb.EC qcs) pc cm
    let qM : Fin 2 → ℕ := fun ki => if ki.val = 0 then cOrig else min cOrig 1689
    (∃ Q ≤ tFuel, RAMPhaseHaltsStepAt (MPrimG mb.ℓ Pt + SessG mb.ℓ) mb.w p tFuel Q mb.S_R mb.ansChal
      (fun s => ∀ a ∈ s, a < mb.S_R) post snap (BitCodec.encode gq)) ∧
    RAMPhaseMPrimCountAt (MPrimG mb.ℓ Pt + SessG mb.ℓ) mb.w p tFuel (qM (bhQueryKind gq)) mb.ansChal snap (BitCodec.encode gq) ∧
    RAMPhaseMPrimWordsAt (MPrimG mb.ℓ Pt + SessG mb.ℓ) mb.w p tFuel (mb.wPreM (bhQueryKind gq)) mb.ansChal snap (BitCodec.encode gq) ∧
    RAMPhaseCanonQueriesWhere (MPrimG mb.ℓ Pt + SessG mb.ℓ) mb.w QBuf p tFuel mb.ansChal snap (BitCodec.encode gq) := by
  have hw64 : 64 ≤ mb.w := mb.hWin.1; have hw192 : mb.w ≤ 192 := mb.hWin.2
  have hGenCl := concreteCompileComp_cleanAtL_on mb.P_wire (mb.E twoOps) mb.sc qcs.qc hE_okOn hsc_ok
    hqc_clean (by decide) (by clear * - hw192; omega) hXB hOps hAct
  have hHalt := ramPhaseHaltsAt_of_clean_wireIso_q mb.e_iso mb.w RAMMacros.none (aEnc mb.ℓ Pt) qcs.A
    pc cm ρ mFn Rel tFuel (qK (bhQueryKind gq)) mb.S_R mb.ansChal snap (BitCodec.encode gq) post
    hGenCl hRoom le_rfl hCostK hFuelLe hCFit hds (fun ho => hTch ho) (fun sn _ => hNil sn)
    (fun out sn v _ hv hRel => hPostRel out sn v hv hRel)
  have hStep := ramPhaseHaltsStepAt_mono_post (MPrimG mb.ℓ Pt + SessG mb.ℓ) (fun _ _ h => h.1)
    (ramPhaseHaltsAt_to_ramPhaseHaltsStepAt (MPrimG mb.ℓ Pt + SessG mb.ℓ) mb.hw0 hNonempty le_rfl hHalt
      (fun hm' => touched_wireIso mb.e_iso mb.ansChal (fun ho => hTch ho) hm'))
  have hQBEq : (if bhQueryKind gq = 1 then min cOrig 1689 else cOrig) =
      (if (bhQueryKind gq).val = 0 then cOrig else min cOrig 1689) := by
    rcases bhQueryKind_eq_zero_or_roQuery_loc gq with hk0 | ⟨_, rfl⟩
    · have hne : bhQueryKind gq ≠ 1 := by rw [hk0]; decide
      simp only [hne, ↓reduceIte]; rw [hk0]; rfl
    · rfl
  have hXCap : X ρ ≤ if (bhQueryKind gq).val = 0 then mb.xPO else mb.roXCap := by
    rcases bhQueryKind_eq_zero_or_roQuery_loc gq with hk0 | ⟨sec, rfl⟩
    · rw [hk0]; exact hX_le
    · exact hRoX sec rfl
  have hAux3 := prefixPhase_aux3_loc mb.MP mb.hw0 mb.hw4 hw192 hA_qcs hqc_qcs (mb.E twoOps) hE_okOn
    hsc_ok hqc_clean pc cm ρ hXB hOps hAct hRoom le_rfl hFuelLe snap (BitCodec.encode gq) hds hCFit
    mb.hLaw hw64 hnAns_le hqc_canon QDom QBuf hQBuf (hQBEq ▸ hQB) hXCap
    (wireQDom_of_compQFit _ _ _ hQFit)
  have hWDiv : (if (bhQueryKind gq).val = 0 then mb.xPO else mb.roXCap) / 64 = mb.wPreM (bhQueryKind gq) := by
    dsimp only [HndlPfxBase.wPreM]; split_ifs <;> rfl
  exact ⟨⟨qK (bhQueryKind gq), hQLe, hStep⟩, hAux3.1, hWDiv ▸ hAux3.2.1, hAux3.2.2⟩

/-- Unified `isPow8`-phase abstraction builder for `init`, `chDone`, `resume`, and `finish`. -/
private theorem hndlPrefix_pow8Phase_abs_loc
    (twoOps : mb.TwoTy) (qcs : mb.QcsTy)
    (hA_qcs : qcs.A = prefixLiftAnsPred mb.ℓ Pt mb.MP mb.w mb.hw0 (9 * mb.ℓ + 2 ^ 23) mb.nIO)
    (hqc_qcs : qcs.qc = prefixLiftQueryCode mb.ℓ Pt mb.MP mb.w mb.hw0 mb.hw4 (9 * mb.ℓ + 2 ^ 23) mb.nIO)
    (hnAns_le : mb.nAns ≤ mb.nIO)
    {Γ : List (Ty (atomicSig mb.ℓ Pt))} {u : Ty (atomicSig mb.ℓ Pt)}
    (pc : PhaseCode) (cm : Comp (atomicPureOps mb.ℓ Pt) mb.J Γ u)
    (ρ : Env Γ) {qCap xCap : ℕ} (snap : RAMSnapshot numRegs) (bs : List Bool)
    {β : Type} (mFn : u.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (post : List Bool → RAMSnapshot numRegs → Prop)
    (hNonempty : ShortAnsNonemptyAt (MPrimG mb.ℓ Pt + SessG mb.ℓ) mb.ansChal)
    (hE_okOn : ExtOKOn mb.OpsOK mb.w RAMMacros.none (aEnc mb.ℓ Pt) 35 (mb.E twoOps))
    (hsc_ok : SampCodeOK (O := atomicPureOps mb.ℓ Pt) mb.w RAMMacros.none (aEnc mb.ℓ Pt) qcs.A 35 mb.sc)
    (hqc_clean : QueryCodeCleanOn (O := atomicPureOps mb.ℓ Pt) mb.P_wire mb.w RAMMacros.none
      (aEnc mb.ℓ Pt) qcs.A 35 e2eActiveTag qcs.qc)
    (hqc_canon : ∀ (Q : ∀ g : mb.J.Tag, (mb.J.dom g).denote → Prop),
      QueryCodeCanonOn (O := atomicPureOps mb.ℓ Pt) mb.P_wire Q (prefixLiftExactBuf mb.MP mb.hw0 Q)
        mb.w (aEnc mb.ℓ Pt) qcs.A 35 e2eActiveTag qcs.qc)
    (hGen : GenOKC mb.w RAMMacros.none (aEnc mb.ℓ Pt) qcs.A 35
      (compileComp mb.w (mb.E twoOps) (mb.EC qcs) cm) (compLen (mb.E twoOps) (mb.EC qcs) cm)
      (compReq (mb.E twoOps) (mb.EC qcs) cm) (exactX qcs.A (mb.E twoOps) (mb.EC qcs) cm) cm)
    (hXB : CompXB qcs.A (mb.E twoOps) (mb.EC qcs) cm (exactX qcs.A (mb.E twoOps) (mb.EC qcs) cm))
    (hQB : IsQueryBoundP (cm.eval ρ) mb.P1 qCap)
    (hXle : exactX qcs.A (mb.E twoOps) (mb.EC qcs) cm ρ ≤ xCap) (hxMax : xCap ≤ pc.xMax)
    (hP8 : QueriesIn (isPow8Tag (MP := mb.MP) (hw0 := mb.hw0)) cm)
    (hOps : CompOps mb.OpsOK cm) (hAct : QueriesIn e2eActiveTag cm)
    (hRoom : compReq (mb.E twoOps) (mb.EC qcs) cm ≤ pc.room)
    (hds : DesSerOKG mb.J mb.w RAMMacros.none (aEnc mb.ℓ Pt) qcs.A pc
      (compilePhase mb.w (mb.E twoOps) (mb.EC qcs) pc cm) (compLen (mb.E twoOps) (mb.EC qcs) cm)
      (35 * cm.cost + pc.xMax) snap bs cm ρ mFn Rel)
    (hCFit : compFitsW mb.w (aEnc mb.ℓ Pt) qcs.A cm ρ)
    (hTch : mb.TchOK (compilePhase mb.w (mb.E twoOps) (mb.EC qcs) pc cm) snap bs)
    (hPost : ∀ out sn (v : u.denote), v ∈ gsupp mb.J qcs.A (wireEval cm ρ) →
      Rel (out, sn) (mFn v) → post out sn) :
    let p := compilePhase mb.w (mb.E twoOps) (mb.EC qcs) pc cm
    let tF := phaseFuel 35 pc cm
    (∃ Q ≤ tF, RAMPhaseHaltsStepAt (MPrimG mb.ℓ Pt + SessG mb.ℓ) mb.w p tF Q mb.S_R mb.ansChal
      (fun s => ∀ a ∈ s, a < mb.S_R) post snap bs) ∧
    RAMPhaseMPrimCountAt (MPrimG mb.ℓ Pt + SessG mb.ℓ) mb.w p tF qCap mb.ansChal snap bs ∧
    RAMPhaseMPrimWordsAt (MPrimG mb.ℓ Pt + SessG mb.ℓ) mb.w p tF (xCap / 64) mb.ansChal snap bs ∧
    RAMPhaseCanonQueriesWhere (MPrimG mb.ℓ Pt + SessG mb.ℓ) mb.w (flatPrefixQBufOK1 Pt mb.ℓ) p tF mb.ansChal snap bs := by
  have hw64 : 64 ≤ mb.w := mb.hWin.1; have hw192 : mb.w ≤ 192 := mb.hWin.2
  have hPow8_to_noSess : ∀ g x, @isPow8Tag mb.ℓ Pt _ mb.MP mb.w mb.hw0 g →
      prefixNoSessQDom mb.ℓ Pt mb.MP mb.w mb.hw0 g x := by
    rintro ((g | _) | _) x hg sq hq
    · have h1 : (prefixWireBij mb.ℓ Pt mb.MP mb.w mb.hw0).toQ (.inl (.inl g)) x =
          .inl ((e2ePrimBij mb.ℓ Pt (SessG mb.ℓ) mb.MP (e2eSessionTargetIfaceR mb.ℓ Pt mb.w mb.hw0)).toP (.inl g) x) := rfl
      rw [h1] at hq; exact nomatch hq
    · exact False.elim hg
    · exact False.elim hg
  have hPhase := phaseOKG_of_genOKC hGen pc hRoom snap bs ρ (hXle.trans hxMax) mFn Rel hds hCFit
  have hHalt := ramPhaseHaltsAt_of_phaseOKG_q_compCostAtL_wireIso mb.e_iso mb.w RAMMacros.none
    (aEnc mb.ℓ Pt) qcs.A (fun g _ => @isPow8Tag mb.ℓ Pt _ mb.MP mb.w mb.hw0 g)
    (compilePhase mb.w (mb.E twoOps) (mb.EC qcs) pc cm) (phaseFuel 35 pc cm) cm.cost mb.S_R mb.ansChal
    snap bs cm ρ mFn Rel post hPhase (compQFit_of_queriesIn _ _ _ hP8)
    (fun g x y hg hSh => hA_qcs ▸ prefixLiftAnsPred_of_wireShortAns_isPow8 mb.MP mb.hw0 hnAns_le g x y hg hSh)
    (compCostAtL_le_cost cm ρ)
    (fun o ho _ _ hs => by subst hs; exact hTch (phaseFuel 35 pc cm) ho)
    (fun out sn v _ _ hv hRel => hPost out sn v hv hRel)
  have hStep := ramPhaseHaltsStepAt_mono_post (MPrimG mb.ℓ Pt + SessG mb.ℓ) (fun _ _ h => h.1)
    (ramPhaseHaltsAt_to_ramPhaseHaltsStepAt (MPrimG mb.ℓ Pt + SessG mb.ℓ) mb.hw0 hNonempty le_rfl hHalt
      (fun hm' => touched_wireIso mb.e_iso mb.ansChal (fun ho => hTch (phaseFuel 35 pc cm) ho) hm'))
  have hAux3 := prefixPhase_aux3_loc mb.MP mb.hw0 mb.hw4 hw192 hA_qcs hqc_qcs (mb.E twoOps) hE_okOn
    hsc_ok hqc_clean pc cm ρ hXB hOps hAct hRoom
    (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost cm ρ)) (hXle.trans hxMax))
    le_rfl snap bs hds hCFit mb.hLaw hw64 hnAns_le hqc_canon
    (prefixNoSessQDom mb.ℓ Pt mb.MP mb.w mb.hw0) (flatPrefixQBufOK1 Pt mb.ℓ)
    (fun _ _ h => prefixLiftExactBuf_imp_flat1_hndl h) hQB hXle
    (wireQDom_mono _ hPow8_to_noSess (wireQDom_of_compQFit _ _ _ (compQFit_of_queriesIn _ _ _ hP8)))
  exact ⟨⟨cm.cost, by unfold phaseFuel; clear * -; omega, hStep⟩, hAux3.1, hAux3.2.1, hAux3.2.2⟩

/-- All 6 `touched < S_R` bounds for `hndlPrefixTransducer` (split from `hndlPrefix_pack_abs_loc` to keep `whnf` heartbeats low). -/
private theorem hndlPrefix_touched6_loc
    (twoOps : mb.TwoTy) (hTwoEq : twoOps = mb.two0)
    (qcs : mb.QcsTy) (hQcsEq : qcs = mb.qcs0)
    (Rp' : mb.RpTy) (hσ : Rp'.σ = PrefixExecSigmaTy mb.S mb.ℓ Pt) (hπ : Rp'.π = .opt .nat)
    (hP15 : HndlPhase15Prop mb qcs.A (mb.E twoOps) (mb.EC qcs) Rp' hσ hπ)
    (hOps : Red2Ops mb.OpsOK Rp') (hAct : RedQueriesIn2 e2eActiveTag Rp')
    (hFitsIO : Fits mb.w mb.nIO) (hFitsSR : Fits mb.w mb.S_R) (hHB_le : mb.HB ≤ mb.S_R)
    (hLay : LayoutOK mb.FB mb.HB 3 (compReq (mb.E twoOps) (mb.EC qcs) Rp'.init) ∧
      LayoutOK mb.FB mb.HB 3 (compReq (mb.E twoOps) (mb.EC qcs) Rp'.handlePre) ∧
      LayoutOK mb.FB mb.HB 3 (compReq (mb.E twoOps) (mb.EC qcs) Rp'.chDone) ∧
      LayoutOK mb.FB mb.HB 4 (compReq (mb.E twoOps) (mb.EC qcs) Rp'.resume) ∧
      LayoutOK mb.FB mb.HB 3 (compReq (mb.E twoOps) (mb.EC qcs) Rp'.handlePost) ∧
      LayoutOK mb.FB mb.HB 3 (compReq (mb.E twoOps) (mb.EC qcs) Rp'.finish))
    (hDeltaLe : mb.Δ Rp' ≤ mb.Δt Rp')
    (hHmax_tch_le :
      Hmax mb.HB (mb.Δt Rp') (2 * mb.qTot + 1) +
        max compNatTSI (max compNatTSC (max guardedTSR (max (guardedTSP mb.nIO) (guardedTSO mb.nIO)))) ≤ mb.S_R ∧
      Hmax mb.HB (mb.Δ Rp') (2 * mb.qTot + 1) +
        (compNatTDF mb.w + 35 * Rp'.finish.cost + mb.xF + compNatTSF + 1) ≤ mb.S_R)
    (hFitsFin : ∀ m (s : Rp'.σ.denote) (bOut y : Bool), m ≤ mb.qTot → mb.Reach2 Rp' hσ m s →
      compFitsW mb.w mb.sEnc0 qcs.A Rp'.finish (.cons s (.cons bOut (.cons y .nil))))
    (hXF_le : ∀ m (s : Rp'.σ.denote) (bOut y : Bool), m ≤ mb.qTot → mb.Reach2 Rp' hσ m s →
      exactX qcs.A (mb.E twoOps) (mb.EC qcs) Rp'.finish (.cons s (.cons bOut (.cons y .nil))) ≤ mb.xF) :
    let E := mb.E twoOps; let EC := mb.EC qcs; let rc := mb.rc Rp' twoOps qcs
    mb.TchOK (compilePhase mb.w E EC rc.init Rp'.init) (RAMSnapshot.empty numRegs) (mb.ws.cIn₁.encode ()) ∧
    (∀ m snap s t, m < mb.qTot → mb.Inv1 Rp' (m + 1) snap s → mb.Reach1 Rp' hσ (m + 1) s →
      (mb.ws.game.encQ t).length ≤ mb.nIO → (∀ a ∈ snap.touched, a < mb.S_R) →
      mb.TchOK (compilePhase mb.w E EC rc.pre Rp'.handlePre) snap (mb.ws.game.encQ t)) ∧
    (∀ m snap s bOut, m ≤ mb.qTot → mb.Inv1 Rp' m snap s → mb.Reach1 Rp' hσ m s → (∀ a ∈ snap.touched, a < mb.S_R) →
      mb.TchOK (compilePhase mb.w E EC rc.cd Rp'.chDone) snap (mb.ws.cAOut.encode bOut)) ∧
    (∀ snap pv s t x₂, mb.PausedT t → (mb.ws.game.encQ t).length ≤ mb.nIO →
      mb.InvP Rp' t snap pv s → mb.ReachP Rp' hσ hπ t pv s → (∀ a ∈ snap.touched, a < mb.S_R) →
      mb.TchOK (compilePhase mb.w E EC rc.res Rp'.resume) snap (mb.ws.cIn₂.encode x₂)) ∧
    (∀ m snap s t, m < mb.qTot → mb.Inv2 Rp' (m + 1) snap s → mb.Reach2 Rp' hσ (m + 1) s →
      (mb.ws.game.encQ t).length ≤ mb.nIO → (∀ a ∈ snap.touched, a < mb.S_R) →
      mb.TchOK (compilePhase mb.w E EC rc.post Rp'.handlePost) snap (mb.ws.game.encQ t)) ∧
    (∀ m snap s bOut x₂, m ≤ mb.qTot → mb.Inv2 Rp' m snap s → mb.Reach2 Rp' hσ m s → (∀ a ∈ snap.touched, a < mb.S_R) →
      mb.TchOK (compilePhase mb.w E EC rc.fin Rp'.finish) snap (mb.ws.cAOut.encode bOut ++ mb.ws.cIn₂.encode x₂)) := by
  let _ : ∀ q : (BhG mb.S mb.ℓ).Domain, BitCodec ((BhG mb.S mb.ℓ).Range q) := OracleRangeCodec.codec
  let E := mb.E twoOps; let EC := mb.EC qcs; let rc := mb.rc Rp' twoOps qcs
  have hw64 : 64 ≤ mb.w := mb.hWin.1; have hw192 : mb.w ≤ 192 := mb.hWin.2
  obtain ⟨⟨-, hFits15, ⟨-, hPreAnsA, hResAnsA, hPostSer, -⟩⟩,
      ⟨⟨hInitCost, hCdCost, hResCost⟩, hXI0, hXC, hXR0, hPreX, hPostX, -, hRoX, -, -, -⟩⟩ := hP15
  have hnIO_28 : 268435456 ≤ mb.nIO :=
    (by decide : 268435456 ≤ 2 ^ 28).trans (le_trans (Nat.le_add_right _ _) (two_pow_28_le_sessionIOBound mb.ℓ mb.qep mb.n))
  have hnAns_le : mb.nAns ≤ mb.nIO := by unfold HndlPfxBase.nAns HndlPfxBase.nIO sessionIOBound; omega
  have hRoLeXPO : mb.roXCap ≤ mb.xPO := by
    change 98 * mb.nIO + 10 * mb.w + 1600000 ≤ 22000 * mb.MO + 486 * (mb.nIO + 1)
    clear * - hw192 hnIO_28; bound_solve
  have hAFin : ∀ g, e2eActiveTag g → ∀ x, {y | qcs.A g x y}.Finite := by
    rw [hQcsEq]; exact prefixLiftAnsPred_active_finite (capM := 9 * mb.ℓ + 2 ^ 23) (capS := mb.nIO) mb.hLaw mb.MP mb.hw0
  have hw35 : 23 * mb.w + 30 ≤ 128 * 35 := by clear * - hw192; omega
  have hTwoOKT : Computational.Proofs.WordRAM.Compile.Touched.Basic.InlineTbl.OKT mb.w mb.sEnc0 35 (extraTblOfTwoOps twoOps) := by
    rw [hTwoEq]; exact extraTblOfTwoOps_twoUncoveredInlineOps97_OKT mb.ℓ Pt mb.hWin 35
  have hE_okT := compFullEMF_twoOps_extOKOnT_cap_aEnc (B := 35) mb.ℓ Pt hw64 (by decide) RAMMacros.none twoOps hTwoOKT
  have hEC_okT : ExtOKCHaltOn mb.P_wire e2eActiveTag mb.w RAMMacros.none (aEnc mb.ℓ Pt) qcs.A 35 E EC := by
    dsimp only [EC]; rw [hQcsEq]
    exact prefixLiftExtCodeC_extOKCHaltOn (nAns := mb.nAns) (nIO := mb.nIO) mb.MP mb.hWin
      RAMMacros.none E mb.hLaw mb.hPtW hnAns_le
  have hgI := compileComp_okOnHT mb.P_wire E EC hE_okT hEC_okT (by decide) hw35 (compXB_exactX_on qcs.A E EC hAFin _ hAct.init) hOps.1 hAct.init
  have hgP := compileComp_okOnHT mb.P_wire E EC hE_okT hEC_okT (by decide) hw35 (compXB_exactX_on qcs.A E EC hAFin _ hAct.handlePre) hOps.2.1 hAct.handlePre
  have hgC := compileComp_okOnHT mb.P_wire E EC hE_okT hEC_okT (by decide) hw35 (compXB_exactX_on qcs.A E EC hAFin _ hAct.chDone) hOps.2.2.1 hAct.chDone
  have hgR := compileComp_okOnHT mb.P_wire E EC hE_okT hEC_okT (by decide) hw35 (compXB_exactX_on qcs.A E EC hAFin _ hAct.resume) hOps.2.2.2.1 hAct.resume
  have hgO := compileComp_okOnHT mb.P_wire E EC hE_okT hEC_okT (by decide) hw35 (compXB_exactX_on qcs.A E EC hAFin _ hAct.handlePost) hOps.2.2.2.2.1 hAct.handlePost
  have hgF := compileComp_okOnHT mb.P_wire E EC hE_okT hEC_okT (by decide) hw35 (compXB_exactX_on qcs.A E EC hAFin _ hAct.finish) hOps.2.2.2.2.2 hAct.finish
  have hq2 : mb.qTot + mb.qTot + 1 = 2 * mb.qTot + 1 := by clear * -; omega
  have hB_i : Hmax mb.HB (mb.Δt Rp') (2 * mb.qTot + 1) + compNatTSI ≤ mb.S_R :=
    (Nat.add_le_add_left (le_max_left _ _) _).trans hHmax_tch_le.1
  have hB_c : Hmax mb.HB (mb.Δt Rp') (mb.qTot + mb.qTot + 1) + compNatTSC ≤ mb.S_R := by
    rw [hq2]; exact (Nat.add_le_add_left ((le_max_left _ _).trans (le_max_right _ _)) _).trans hHmax_tch_le.1
  have hB_r : Hmax mb.HB (mb.Δt Rp') (mb.qTot + mb.qTot + 1) + guardedTSR ≤ mb.S_R := by
    rw [hq2]; exact (Nat.add_le_add_left ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) _).trans hHmax_tch_le.1
  have hB_p : Hmax mb.HB (mb.Δt Rp') (mb.qTot + mb.qTot + 1) + guardedTSP mb.nIO ≤ mb.S_R := by
    rw [hq2]; exact (Nat.add_le_add_left ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) _).trans hHmax_tch_le.1
  have hB_o : Hmax mb.HB (mb.Δt Rp') (mb.qTot + mb.qTot + 1) + guardedTSO mb.nIO ≤ mb.S_R := by
    rw [hq2]; exact (Nat.add_le_add_left ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) _).trans hHmax_tch_le.1
  have hBoolLen : ∀ (bs : List Bool), bs.length ≤ 2 → bs.length ≤ mb.nIO := fun _ h =>
    h.trans ((by decide : 2 ≤ 268435456).trans hnIO_28)
  have hb_len : ∀ b : Bool, (mb.ws.cAOut.encode b).length ≤ mb.nIO := fun b =>
    hBoolLen _ (by change (BitCodec.encode b).length ≤ 2; cases b <;> decide)
  have hy_len : ∀ y : Bool, (mb.ws.cIn₂.encode y).length ≤ mb.nIO := fun y =>
    hBoolLen _ (by change (BitCodec.encode y).length ≤ 2; cases y <;> decide)
  have hby_len : ∀ b y : Bool, (mb.ws.cAOut.encode b ++ mb.ws.cIn₂.encode y).length ≤ mb.nIO :=
    fun b y => hBoolLen _ (by change (BitCodec.encode b ++ BitCodec.encode y).length ≤ 2; cases b <;> cases y <;> decide)
  have hPackLe : ∀ {bs : List Bool}, bs.length ≤ mb.nIO → (packBits mb.w bs).length + 1 ≤ mb.S_R := fun {bs} hlen => by
    have h1 := (packBits_length_le_wordsFor mb.w bs).trans (wordsFor_le_self mb.w bs.length)
    have h3 : mb.nIO + 1 ≤ mb.HB := by change mb.nIO + 1 ≤ mb.nIO + 756000016; clear * -; omega
    clear * - hlen h1 h3 hHB_le; omega
  have hHm_q2_le : mb.HB + (mb.qTot + mb.qTot + 2) * mb.Δ Rp' ≤ Hmax mb.HB (mb.Δ Rp') (2 * mb.qTot + 1) :=
    Nat.add_le_add_left (Nat.mul_le_mul_right (mb.Δ Rp') (by clear * -; omega)) mb.HB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro fuel _ _ hmem
    exact (compInit_dsInit_touched (I := mb.J) (σ := Rp'.σ) mb.hw0 RAMMacros.none mb.FB mb.HB 3
      (compReq E EC Rp'.init) (mb.Δt Rp') (2 * mb.qTot + 1) 0 (compLen E EC Rp'.init)
      (35 * Rp'.init.cost + exactX qcs.A E EC Rp'.init (.cons () .nil)) (compNatTDI mb.w) compNatTSI mb.S_R
      (compileComp mb.w E EC Rp'.init rc.init.offs rc.init.dst rc.init.pre.length) (hgI.1 _ _ _)
      mb.ws.cIn₁ mb.ws.cAIn rfl rfl ⟨mb.hw0, lt_of_le_of_lt hB_i hFitsSR⟩ hLay.1
      (by rw [hXI0]; change (mb.w + 25) + _ ≤ (215 * mb.nIO + mb.w + 2200) + 35 * max _ _ + mb.xPO + 1000000
          clear * - hInitCost; bound_solve)
      le_rfl (by decide) hB_i).phaseProg_touched_where
      mb.P_wire hgI le_rfl fuel (by rw [← sEnc_eq_aEnc mb.ℓ Pt]; exact hFits15.1)
      (fun a ha => by simp [RAMSnapshot.empty] at ha)
      (hPackLe (show (mb.ws.cIn₁.encode ()).length ≤ mb.nIO from Nat.zero_le _)) hmem
  · intro m snap s t hm hI1 hR1 hlen hsnap fuel _ _ hmem
    let pcP_tch := compPreSaveQPC mb.S mb.ℓ mb.w Pt mb.hw4 mb.FB (compReq E EC Rp'.handlePre)
      mb.xPO (compLen E EC Rp'.handlePre) (bhQueryTD mb.w mb.nIO) (guardedTSP mb.nIO) 3
    have hprog_p : compilePhase mb.w E EC rc.pre Rp'.handlePre =
        compilePhase mb.w E EC pcP_tch Rp'.handlePre :=
      compilePhase_compPreSaveQPC_congr mb.hw4 E EC mb.FB (compReq E EC Rp'.handlePre) mb.xPO
        (compLen E EC Rp'.handlePre) (guardedTDS mb.w mb.nIO) (bhQueryTD mb.w mb.nIO) (guardedTSP mb.nIO) 3 Rp'.handlePre
    change some _ ∈ supportWhere mb.P_wire (ramRunPhase mb.w RAMMacros.none
      (compilePhase mb.w E EC rc.pre Rp'.handlePre) fuel snap (mb.ws.game.encQ t)) at hmem
    rw [hprog_p] at hmem
    exact (compPreSaveQ_dsPre_touched mb.hw4 RAMMacros.none qcs.A Rp' mb.ws.cCh rfl mb.FB mb.HB 3
      (compReq E EC Rp'.handlePre) (mb.Δt Rp') mb.qTot mb.qTot mb.xPO (compLen E EC Rp'.handlePre)
      (35 * Rp'.handlePre.cost + exactX qcs.A E EC Rp'.handlePre (.cons s (.cons (mb.Cd.qenc t) .nil)))
      (bhQueryTD mb.w mb.nIO) (guardedTSP mb.nIO) mb.S_R
      (compileComp mb.w E EC Rp'.handlePre pcP_tch.offs pcP_tch.dst pcP_tch.pre.length) (hgP.1 _ _ _) hm
      (fun r s' hr => preSum_inl_time_le_guardedTSP_loc t r (hPreAnsA m t s hlen hm hR1 r s' hr).1)
      (by change 37250 ≤ 48 * mb.nIO + 9000000; clear * -; bound_solve)
      ⟨mb.hw0, lt_of_le_of_lt hB_p hFitsSR⟩ hLay.2.1 (by decide)
      (by have hx : exactX qcs.A E EC Rp'.handlePre (.cons s (.cons (mb.Cd.qenc t) .nil)) ≤ mb.xPO := by
            rcases bhQueryKind_eq_zero_or_roQuery_loc t with hk0 | ⟨sec, rfl⟩
            · exact hPreX m t s hlen hk0 hm hR1
            · exact (hRoX s sec hlen).1.trans hRoLeXPO
          have hm1 := le_max_left Rp'.handlePre.cost Rp'.handlePost.cost
          change (215 * mb.nIO + mb.w + 2200) + _ ≤ (215 * mb.nIO + mb.w + 2200) + 35 * max _ _ + mb.xPO + 1000000
          clear * - hx hm1; omega)
      (InvN_mono_Δ hDeltaLe hI1) (compNat_inOK mb.hw0 hFitsIO hlen)
      (by change (BitCodec.encode t).length ≤ mb.nIO at hlen
          change 215 * (BitCodec.encode t).length + mb.w + 2200 ≤ 215 * mb.nIO + mb.w + 2200
          clear * - hlen; bound_solve)
      hB_p).phaseProg_touched_where mb.P_wire hgP le_rfl fuel
      (by rw [← sEnc_eq_aEnc mb.ℓ Pt]; exact hFits15.2.1 m t s hlen hm hR1) hsnap (hPackLe hlen) hmem
  · intro m snap s bOut hm hI1 hR1 hsnap fuel _ _ hmem
    exact (compCd_dsCD_touched mb.hw0 RAMMacros.none qcs.A mb.FB mb.HB 3
      (compReq E EC Rp'.chDone) (mb.Δt Rp') mb.qTot mb.qTot 250000 (compLen E EC Rp'.chDone)
      (35 * Rp'.chDone.cost + exactX qcs.A E EC Rp'.chDone (.cons s (.cons bOut .nil)))
      (compNatTDC mb.w) compNatTSC mb.S_R
      (compileComp mb.w E EC Rp'.chDone rc.cd.offs rc.cd.dst rc.cd.pre.length) (hgC.1 _ _ _)
      Rp'.chDone mb.ws.cAOut mb.ws.cCh rfl rfl hm ⟨mb.hw0, lt_of_le_of_lt hB_c hFitsSR⟩ hLay.2.2.1
      (by have hx := hXC s bOut; dsimp only [E, EC]
          change (mb.w + 50) + _ ≤ (215 * mb.nIO + mb.w + 2200) + 35 * max _ _ + mb.xPO + 1000000
          clear * - hCdCost hx; omega)
      le_rfl (by decide) (InvN_mono_Δ hDeltaLe hI1) (compNat_inOK mb.hw0 hFitsIO (hb_len bOut))
      hB_c).phaseProg_touched_where mb.P_wire hgC le_rfl fuel
      (by rw [← sEnc_eq_aEnc mb.ℓ Pt]; exact hFits15.2.2.1 m s bOut hm hR1) hsnap
      (hPackLe (hb_len bOut)) hmem
  · intro snap pv s t x₂ hpause hlen hIP hRP hsnap fuel _ _ hmem
    exact (compResPair_dsRes_touched mb.hw0 RAMMacros.none qcs.A mb.FB mb.HB 4
      (compReq E EC Rp'.resume) (mb.Δt Rp') mb.qTot mb.qTot 0 (compLen E EC Rp'.resume)
      (35 * Rp'.resume.cost + exactX qcs.A E EC Rp'.resume (.cons s (.cons pv (.cons x₂ .nil))))
      (compNatTDR mb.w) guardedTSR mb.S_R
      (compileComp mb.w E EC Rp'.resume rc.res.offs rc.res.dst rc.res.pre.length) (hgR.1 _ _ _)
      Rp'.resume mb.ws.cIn₂ rfl
      (fun v hv => by
        obtain ⟨sid, rfl⟩ := hpause
        exact respPair_time_le_of_shortAnsAt_inl_loc _ ⟨.inr (.startDR sid), rfl⟩ v.1
          (hResAnsA _ pv s x₂ ⟨sid, rfl⟩ hRP v hv).1)
      ⟨mb.hw0, lt_of_le_of_lt hB_r hFitsSR⟩ hLay.2.2.2.1 (by decide)
      (by rw [hXR0 s pv x₂]; change (mb.w + 50) + _ ≤ (215 * mb.nIO + mb.w + 2200) + 35 * max _ _ + mb.xPO + 1000000
          clear * - hResCost; bound_solve)
      le_rfl (InvPQT_mono_Δ hDeltaLe hIP) (compNat_inOK mb.hw0 hFitsIO (hy_len x₂))
      hB_r).phaseProg_touched_where mb.P_wire hgR le_rfl fuel
      (by rw [← sEnc_eq_aEnc mb.ℓ Pt]; exact hFits15.2.2.2.1 t pv s x₂ hpause hlen hRP) hsnap
      (hPackLe (hy_len x₂)) hmem
  · intro m snap s t hm hI2 hR2 hlen hsnap fuel _ _ hmem
    let pcO_tch := compHandlePC mb.S mb.ℓ mb.w Pt mb.hw4 mb.FB (compReq E EC Rp'.handlePost)
      mb.xPO (compLen E EC Rp'.handlePost) (bhQueryTD mb.w mb.nIO) (guardedTSO mb.nIO) 3
    have hprog_o : compilePhase mb.w E EC rc.post Rp'.handlePost =
        compilePhase mb.w E EC pcO_tch Rp'.handlePost :=
      compilePhase_compHandlePC_congr mb.hw4 E EC mb.FB (compReq E EC Rp'.handlePost) mb.xPO
        (compLen E EC Rp'.handlePost) (guardedTDS mb.w mb.nIO) (bhQueryTD mb.w mb.nIO) (guardedTSO mb.nIO) 3 Rp'.handlePost
    change some _ ∈ supportWhere mb.P_wire (ramRunPhase mb.w RAMMacros.none
      (compilePhase mb.w E EC rc.post Rp'.handlePost) fuel snap (mb.ws.game.encQ t)) at hmem
    rw [hprog_o] at hmem
    exact (compHandle_dsPost_touched mb.hw4 RAMMacros.none qcs.A mb.FB mb.HB 3
      (compReq E EC Rp'.handlePost) (mb.Δt Rp') mb.qTot mb.qTot mb.xPO (compLen E EC Rp'.handlePost)
      (35 * Rp'.handlePost.cost + exactX qcs.A E EC Rp'.handlePost (.cons s (.cons (mb.Cd.qenc t) .nil)))
      (bhQueryTD mb.w mb.nIO) (guardedTSO mb.nIO) mb.S_R
      (compileComp mb.w E EC Rp'.handlePost pcO_tch.offs pcO_tch.dst pcO_tch.pre.length) (hgO.1 _ _ _)
      Rp'.handlePost hm (hPostSer m t s hlen hm hR2) ⟨mb.hw0, lt_of_le_of_lt hB_o hFitsSR⟩ hLay.2.2.2.2.1
      (by have hx : exactX qcs.A E EC Rp'.handlePost (.cons s (.cons (mb.Cd.qenc t) .nil)) ≤ mb.xPO := by
            rcases bhQueryKind_eq_zero_or_roQuery_loc t with hk0 | ⟨sec, rfl⟩
            · exact hPostX m t s hlen hk0 hm hR2
            · exact (hRoX s sec hlen).2.trans hRoLeXPO
          have hm2 := le_max_right Rp'.handlePre.cost Rp'.handlePost.cost
          change (215 * mb.nIO + mb.w + 2200) + _ ≤ (215 * mb.nIO + mb.w + 2200) + 35 * max _ _ + mb.xPO + 1000000
          clear * - hx hm2; omega)
      (InvN_mono_Δ hDeltaLe hI2) (compNat_inOK mb.hw0 hFitsIO hlen)
      (by change (BitCodec.encode t).length ≤ mb.nIO at hlen
          change 215 * (BitCodec.encode t).length + mb.w + 2200 ≤ 215 * mb.nIO + mb.w + 2200
          clear * - hlen; bound_solve)
      hB_o).phaseProg_touched_where mb.P_wire hgO le_rfl fuel
      (by rw [← sEnc_eq_aEnc mb.ℓ Pt]; exact hFits15.2.2.2.2 m t s hlen hm hR2) hsnap (hPackLe hlen) hmem
  · intro m snap s bOut x₂ hm hI2 hR2 hsnap fuel _ _ hmem
    have hB_f : mb.HB + (mb.qTot + mb.qTot + 2) * mb.Δ Rp' +
        (compNatTDF mb.w + (35 * Rp'.finish.cost +
          exactX qcs.A E EC Rp'.finish (.cons s (.cons bOut (.cons x₂ .nil))))) + compNatTSF ≤ mb.S_R := by
      have hx := hXF_le m s bOut x₂ hm hR2; have h2 := hHmax_tch_le.2
      dsimp only [E, EC]; clear * - hHm_q2_le hx h2; omega
    exact (compFin2_dsFin_touched_add mb.hw0 RAMMacros.none qcs.A mb.FB mb.HB 3
      (compReq E EC Rp'.finish) (mb.Δ Rp') mb.qTot mb.qTot mb.xF (compLen E EC Rp'.finish)
      (35 * Rp'.finish.cost + exactX qcs.A E EC Rp'.finish (.cons s (.cons bOut (.cons x₂ .nil))))
      (compNatTDF mb.w) compNatTSF mb.S_R
      (compileComp mb.w E EC Rp'.finish rc.fin.offs rc.fin.dst rc.fin.pre.length) (hgF.1 _ _ _)
      Rp'.finish mb.ws.cAOut mb.ws.cIn₂ mb.ws.cOut rfl rfl rfl hm (lt_of_le_of_lt hB_f hFitsSR)
      hLay.2.2.2.2.2 (by decide) le_rfl (by decide) hI2
      (compNat_inOK mb.hw0 hFitsIO (hby_len bOut x₂)) hB_f).phaseProg_touched_where
      mb.P_wire hgF le_rfl fuel
      (by rw [← sEnc_eq_aEnc mb.ℓ Pt]; exact hFitsFin m s bOut x₂ hm hR2) hsnap
      (hPackLe (hby_len bOut x₂)) hmem

section PackIrred
attribute [local irreducible] gsupp wireEval

private theorem hndlPrefix_pack_abs_loc (hLam : mb.MP.sp.lam = 0)
    (hS : SetupFits32 mb.S) (hℓ : mb.ℓ < 10 ^ 6) (hW : mb.WOK) (hk : mb.k < mb.qStart)
    (twoOps : mb.TwoTy) (hTwoEq : twoOps = mb.two0)
    (qcs : mb.QcsTy) (hQcsEq : qcs = mb.qcs0)
    (Rp' : mb.RpTy)
    (hRpEq : Rp' = hndlPrefixRedGuarded mb.S mb.ℓ mb.MP mb.qep mb.w mb.hw0 mb.b mb.qStart mb.qDR mb.qInst mb.k) :
    Nonempty (HndlPrefixCompiledPack mb.S mb.ℓ mb.MP mb.qep mb.w mb.n mb.hWin mb.hLaw mb.hPtW
      mb.hP mb.hSpqr mb.b mb.qStart mb.qs mb.k) := by
  let _ : ∀ q : (BhG mb.S mb.ℓ).Domain, BitCodec ((BhG mb.S mb.ℓ).Range q) := OracleRangeCodec.codec
  have hw64 : 64 ≤ mb.w := mb.hWin.1; have hw192 : mb.w ≤ 192 := mb.hWin.2
  have hPtEq : ∀ p : Pt, (BitCodec.encode p).length = ptWidth Pt := (ptWidth_eq_and_le mb.hPtW).1
  have hσ : Rp'.σ = PrefixExecSigmaTy mb.S mb.ℓ Pt := (congrArg TwoStageCostedReduction.σ hRpEq).trans rfl
  have hπ : Rp'.π = .opt .nat := (congrArg TwoStageCostedReduction.π hRpEq).trans rfl
  obtain ⟨hHEqI, hHEqP, hHEqC, hHEqR, hHEqO⟩ :
      HEq Rp'.init mb.RpG.init ∧ HEq Rp'.handlePre mb.RpG.handlePre ∧
      HEq Rp'.chDone mb.RpG.chDone ∧ HEq Rp'.resume mb.RpG.resume ∧
      HEq Rp'.handlePost mb.RpG.handlePost := by
    subst hRpEq; exact hndlPrefixRedGuarded_heq_15_loc mb.S mb.ℓ mb.MP mb.qep mb.w mb.hw0 mb.b mb.qStart mb.qDR mb.qInst mb.k
  have hCl : HndlPhase15Prop mb qcs.A (mb.E twoOps) (mb.EC qcs) mb.RpG rfl rfl := by
    rw [hTwoEq, hQcsEq]
    exact ⟨hndlRp_phase15A_classical_loc mb hS hℓ hW, hndlRp_phase15B_classical_loc mb hS hℓ hW⟩
  obtain ⟨hEqCN, hP15⟩ := hndlRp_phase15_heq_loc mb qcs.A (mb.E twoOps) (mb.EC qcs) Rp' mb.RpG
    hσ hπ rfl rfl hHEqI hHEqP hHEqC hHEqR hHEqO hCl
  have ⟨⟨hReach6, hFits15, ⟨hPrePauseA, hPreAnsA, hResAnsA, hPostSer, hPostHonAns⟩⟩,
      ⟨⟨hInitCost, hCdCost, hResCost⟩, hXI0, hXC, hXR0, hPreX, hPostX, hRoCost, hRoX,
        hQFit1, hQFit2, hQB15⟩⟩ := hP15
  have hOps : Red2Ops mb.OpsOK Rp' := by
    rw [hRpEq]; exact hndlPrefixRedGuarded_opSize_le_cap mb.S mb.ℓ mb.MP mb.qep mb.w mb.nIO mb.hWin mb.b mb.qStart mb.qs hk hW
  have hAct : RedQueriesIn2 e2eActiveTag Rp' := by
    rw [hRpEq]; exact hndlPrefixRedGuarded_queriesIn_active mb.S mb.ℓ mb.MP mb.qep mb.w mb.hw0 mb.b mb.qStart mb.qDR mb.qInst mb.k
  have hPow8 : QueriesIn (isPow8Tag (MP := mb.MP) (hw0 := mb.hw0)) Rp'.init ∧
      QueriesIn (isPow8Tag (MP := mb.MP) (hw0 := mb.hw0)) Rp'.chDone ∧
      QueriesIn (isPow8Tag (MP := mb.MP) (hw0 := mb.hw0)) Rp'.resume ∧
      QueriesIn (isPow8Tag (MP := mb.MP) (hw0 := mb.hw0)) Rp'.finish := by
    rw [hRpEq]; exact hndlPrefixRedGuarded_queriesIn_isPow8Tag mb.S mb.ℓ mb.MP mb.qep mb.w mb.hw0 mb.b mb.qStart mb.qDR mb.qInst mb.k
  obtain ⟨hStatic, ⟨hFitsIO, hFitsSR, hHB_le⟩, hRoom, hLay, hTotTime, hKB2, hSplitSlack,
      ⟨hDeltaLe, hDelta_ge, hFuelA1_ge, hFuelA2_ge⟩, ⟨hHmax_tch_le, hHmax_le⟩,
      ⟨hQSum, hWSum⟩, hQLe6⟩ :=
    hndlPrefix_budgets_loc mb hLam hS hℓ hW hk twoOps hTwoEq qcs hQcsEq Rp' hRpEq hEqCN hCdCost
  have hnIO_28 : 268435456 ≤ mb.nIO :=
    (by decide : 268435456 ≤ 2 ^ 28).trans (le_trans (Nat.le_add_right _ _) (two_pow_28_le_sessionIOBound mb.ℓ mb.qep mb.n))
  have hnAns_le : mb.nAns ≤ mb.nIO := by unfold HndlPfxBase.nAns HndlPfxBase.nIO sessionIOBound; omega
  have hnAns_pos : 1 ≤ mb.nAns := by
    unfold HndlPfxBase.nAns sessionGameAnsBound CryptoVerification.E2E.Abstract.sessionAnsSlack; omega
  have hFitsFin : ∀ m (s : Rp'.σ.denote) (bOut y : Bool), m ≤ mb.qTot →
      PrefixReach2Tight (Pt := Pt) mb.S mb.ℓ mb.nIO mb.b mb.qStart mb.qTot m (cast (congrArg Ty.denote hσ) s) →
      compFitsW mb.w mb.sEnc0 qcs.A Rp'.finish (.cons s (.cons bOut (.cons y .nil))) := by
    clear * - hS hW hRpEq hQcsEq; subst hRpEq; subst hQcsEq
    exact fun m s bOut y hm hR2t =>
      hndlPrefixRedGuarded_finish_compFitsW mb.S mb.ℓ mb.MP mb.qep mb.w mb.n hS mb.hWin mb.b mb.qStart mb.qs mb.k
        mb.hPtW hW m s bOut y hm hR2t.1.1
  have hXF_le : ∀ m (s : Rp'.σ.denote) (bOut y : Bool), m ≤ mb.qTot → mb.Reach2 Rp' hσ m s →
      exactX qcs.A (mb.E twoOps) (mb.EC qcs) Rp'.finish (.cons s (.cons bOut (.cons y .nil))) ≤ mb.xF := by
    have hFinX : ∀ (s : Rp'.σ.denote) (bOut y : Bool),
        PrefixKeyKiAndShortInv (min mb.qStart (min (min mb.b.q_on mb.b.q_total) mb.S.N_send_tot))
          (cast (congrArg Ty.denote hσ) s) →
        exactX qcs.A (mb.E twoOps) (mb.EC qcs) Rp'.finish (.cons s (.cons bOut (.cons y .nil))) ≤ mb.xF := by
      clear * - hRpEq hTwoEq hQcsEq; subst hRpEq; subst hTwoEq; subst hQcsEq
      exact fun s bOut y hSh => prefix_XF_hndl_of_tables_le mb.S mb.ℓ mb.MP mb.qep mb.w mb.n mb.hWin mb.hLaw mb.hPtW
        mb.hP mb.hSpqr mb.b mb.qStart mb.qDR mb.qInst mb.k s hSh.2.stSess_short hSh.2.stResp_short bOut y
    exact fun _ s bOut y _ hR2 => hFinX s bOut y hR2.2
  have hFinQB : ∀ ρ, IsQueryBoundP (Rp'.finish.eval ρ) mb.P1 mb.R0.finish.cost := by
    clear * - hRpEq; subst hRpEq
    exact hndlPrefix_finish_mprimQB_of_eq_loc mb.MP mb.hw0
      (hndlPrefixRedGuarded mb.S mb.ℓ mb.MP mb.qep mb.w mb.hw0 mb.b mb.qStart mb.qDR mb.qInst mb.k).finish
      (hndlPrefixRedRaw mb.S mb.ℓ mb.MP.P mb.MP.sp.C mb.MP.sp.K mb.qep mb.MP.sp.decT mb.MP.sp.encT
        mb.b mb.qStart mb.qDR mb.qInst mb.k).finish
      (hndlPrefixRedRaw_finish_cost_le mb.S mb.ℓ mb.MP.P mb.MP.sp.C mb.MP.sp.K mb.qep
        mb.MP.sp.decT mb.MP.sp.encT mb.b mb.qStart mb.qDR mb.qInst mb.k)
      (hndlPrefixRedGuarded_finish_eval mb.S mb.ℓ mb.MP mb.qep mb.w mb.hw0 mb.b mb.qStart mb.qDR mb.qInst mb.k)
  let E := mb.E twoOps; let EC := mb.EC qcs; let rc := mb.rc Rp' twoOps qcs; let R := mb.R Rp' twoOps qcs
  have hRoLeXPO : mb.roXCap ≤ mb.xPO := by
    change 98 * mb.nIO + 10 * mb.w + 1600000 ≤ 22000 * mb.MO + 486 * (mb.nIO + 1)
    clear * - hw192 hnIO_28; bound_solve
  have hXS1_le : ∀ m t s, (BitCodec.encode t).length ≤ mb.nIO → m < mb.qTot → mb.Reach1 Rp' hσ (m + 1) s →
      exactX qcs.A E EC Rp'.handlePre (.cons s (.cons (mb.Cd.qenc t) .nil)) ≤ mb.xPO := fun m t s ht hm hR1 => by
    rcases bhQueryKind_eq_zero_or_roQuery_loc t with hk0 | ⟨sec, rfl⟩
    · exact hPreX m t s ht hk0 hm hR1
    · exact (hRoX s sec ht).1.trans hRoLeXPO
  have hXS2_le : ∀ m t s, (BitCodec.encode t).length ≤ mb.nIO → m < mb.qTot → mb.Reach2 Rp' hσ (m + 1) s →
      exactX qcs.A E EC Rp'.handlePost (.cons s (.cons (mb.Cd.qenc t) .nil)) ≤ mb.xPO := fun m t s ht hm hR2 => by
    rcases bhQueryKind_eq_zero_or_roQuery_loc t with hk0 | ⟨sec, rfl⟩
    · exact hPostX m t s ht hk0 hm hR2
    · exact (hRoX s sec ht).2.trans hRoLeXPO
  have hAFin : ∀ g, e2eActiveTag g → ∀ x, {y | qcs.A g x y}.Finite := by
    rw [hQcsEq]; exact prefixLiftAnsPred_active_finite (capM := 9 * mb.ℓ + 2 ^ 23) (capS := mb.nIO) mb.hLaw mb.MP mb.hw0
  have hXBI := compXB_exactX_on qcs.A E EC hAFin _ hAct.init
  have hXBP := compXB_exactX_on qcs.A E EC hAFin _ hAct.handlePre
  have hXBC := compXB_exactX_on qcs.A E EC hAFin _ hAct.chDone
  have hXBR := compXB_exactX_on qcs.A E EC hAFin _ hAct.resume
  have hXBO := compXB_exactX_on qcs.A E EC hAFin _ hAct.handlePost
  have hXBF := compXB_exactX_on qcs.A E EC hAFin _ hAct.finish
  have hw35 : 23 * mb.w + 30 ≤ 128 * 35 := by clear * - hw192; omega
  have hE_okOn : ExtOKOn mb.OpsOK mb.w RAMMacros.none (aEnc mb.ℓ Pt) 35 E :=
    compFullEMF_extOKOn_cap mb.ℓ Pt mb.w 35 hw64 (by decide) RAMMacros.none (extraTblOfTwoOps twoOps)
      (extraTblOfTwoOps_ok twoOps).1 (extraTblOfTwoOps_ok twoOps).2
  have hsc_ok : SampCodeOK (O := atomicPureOps mb.ℓ Pt) mb.w RAMMacros.none (aEnc mb.ℓ Pt) qcs.A 35 mb.sc :=
    atomicSampCodeR_ok35' (O := atomicPureOps mb.ℓ Pt) (I := mb.J)
      (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) _ hw64 rfl
  have hqc_ok_a := qcs.qc_ok; rw [sEnc_eq_aEnc mb.ℓ Pt] at hqc_ok_a
  have hGen2_a := gen2_of_concreteOn_ops E mb.sc qcs.qc e2eActiveTag Rp' hE_okOn hsc_ok hqc_ok_a
    hOps hAct (by decide) hw35
  obtain ⟨hTch_init, hTch_pre, hTch_cd, hTch_res, hTch_post, hTch_fin⟩ :=
    hndlPrefix_touched6_loc mb twoOps hTwoEq qcs hQcsEq Rp' hσ hπ hP15 hOps hAct
      hFitsIO hFitsSR hHB_le hLay hDeltaLe hHmax_tch_le
      (fun m s bOut y hm hR2 => hFitsFin m s bOut y hm hR2.1) hXF_le
  have hq2 : mb.qTot + mb.qTot + 1 = 2 * mb.qTot + 1 := by clear * -; omega
  have hB_i : Hmax mb.HB (mb.Δt Rp') (2 * mb.qTot + 1) + compNatTSI ≤ mb.S_R :=
    (Nat.add_le_add_left (le_max_left _ _) _).trans hHmax_tch_le.1
  have hB_c : Hmax mb.HB (mb.Δt Rp') (mb.qTot + mb.qTot + 1) + compNatTSC ≤ mb.S_R := by
    rw [hq2]; exact (Nat.add_le_add_left ((le_max_left _ _).trans (le_max_right _ _)) _).trans hHmax_tch_le.1
  have hB_r : Hmax mb.HB (mb.Δt Rp') (mb.qTot + mb.qTot + 1) + guardedTSR ≤ mb.S_R := by
    rw [hq2]; exact (Nat.add_le_add_left ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) _).trans hHmax_tch_le.1
  have hB_p : Hmax mb.HB (mb.Δt Rp') (mb.qTot + mb.qTot + 1) + guardedTSP mb.nIO ≤ mb.S_R := by
    rw [hq2]; exact (Nat.add_le_add_left ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) _).trans hHmax_tch_le.1
  have hB_o : Hmax mb.HB (mb.Δt Rp') (mb.qTot + mb.qTot + 1) + guardedTSO mb.nIO ≤ mb.S_R := by
    rw [hq2]; exact (Nat.add_le_add_left ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) _).trans hHmax_tch_le.1
  have hW_of_tch : ∀ tS, Hmax mb.HB (mb.Δt Rp') (mb.qTot + mb.qTot + 1) + tS ≤ mb.S_R →
      NatWidthOK mb.w mb.HB (mb.Δ Rp') (mb.qTot + mb.qTot + 1) tS := fun tS h =>
    ⟨mb.hw0, lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ hDeltaLe) _) _) (lt_of_le_of_lt h hFitsSR)⟩
  have hBoolLen : ∀ (bs : List Bool), bs.length ≤ 2 → bs.length ≤ mb.nIO := fun _ h =>
    h.trans ((by decide : 2 ≤ 268435456).trans hnIO_28)
  have hb_len_fn : ∀ bOut : Bool, (mb.ws.cAOut.encode bOut).length ≤ mb.nIO := fun bOut =>
    hBoolLen _ (by change (BitCodec.encode bOut).length ≤ 2; cases bOut <;> decide)
  have hy_len_fn : ∀ y : Bool, (mb.ws.cIn₂.encode y).length ≤ mb.nIO := fun y =>
    hBoolLen _ (by change (BitCodec.encode y).length ≤ 2; cases y <;> decide)
  have hby_len_fn : ∀ bOut y : Bool, (mb.ws.cAOut.encode bOut ++ mb.ws.cIn₂.encode y).length ≤ mb.nIO :=
    fun bOut y => hBoolLen _ (by change (BitCodec.encode bOut ++ BitCodec.encode y).length ≤ 2; cases bOut <;> cases y <;> decide)
  have hFuelPO : ∀ (pc : PhaseCode) {u} (cm : Comp (atomicPureOps mb.ℓ Pt) mb.J [Rp'.σ, mb.Cd.Q] u)
      (hXMax : pc.xMax = mb.xPO) (t : (BhG mb.S mb.ℓ).Domain) (s : Rp'.σ.denote),
      exactX qcs.A E EC cm (.cons s (.cons (mb.Cd.qenc t) .nil)) ≤ mb.xPO →
      (∀ sec, t = .inl (.inl (.roQuery sec)) →
        compCostAtL cm (.cons s (.cons (mb.Cd.qenc t) .nil)) ≤ 122 * 1690 ∧
        exactX qcs.A E EC cm (.cons s (.cons (mb.Cd.qenc t) .nil)) ≤ mb.roXCap) →
      let aK := phaseFuel 35 pc cm
      let bK := pc.tPre + (35 * (122 * 1690) + mb.roXCap) + pc.tSuf + 1
      pc.tPre + (35 * compCostAtL cm (.cons s (.cons (mb.Cd.qenc t) .nil)) +
        exactX qcs.A E EC cm (.cons s (.cons (mb.Cd.qenc t) .nil))) + pc.tSuf + 1 ≤
        min aK (if mb.ws.game.kind t = 0 then aK else bK) := by
    intro pc u cm hXMax t s hx hRo aK bK
    have hA : pc.tPre + (35 * compCostAtL cm (.cons s (.cons (mb.Cd.qenc t) .nil)) +
        exactX qcs.A E EC cm (.cons s (.cons (mb.Cd.qenc t) .nil))) + pc.tSuf + 1 ≤ aK := by
      have hc := compCostAtL_le_cost cm (.cons s (.cons (mb.Cd.qenc t) .nil))
      have ha : aK = pc.tPre + (35 * cm.cost + mb.xPO) + pc.tSuf + 1 := by
        dsimp only [aK, phaseFuel]; rw [hXMax]
      rw [ha]; clear * - hc hx; omega
    refine le_min hA ?_
    rcases bhQueryKind_eq_zero_or_roQuery_loc t with hk0 | ⟨sec, rfl⟩
    · have hgk : mb.ws.game.kind t = 0 := by change (bhQueryKind t).val = 0; rw [hk0]; rfl
      rw [hgk]; simp only [↓reduceIte]; exact hA
    · have hgk : mb.ws.game.kind (.inl (.inl (.roQuery sec))) = 1 := rfl
      rw [hgk]; simp only [Nat.one_ne_zero, ↓reduceIte]
      obtain ⟨hrc, hrx⟩ := hRo sec rfl; dsimp only [bK]; clear * - hrc hrx; omega
  have hHm_q2_le : mb.HB + (mb.qTot + mb.qTot + 2) * mb.Δ Rp' ≤ Hmax mb.HB (mb.Δ Rp') (2 * mb.qTot + 1) :=
    Nat.add_le_add_left (Nat.mul_le_mul_right (mb.Δ Rp') (by clear * -; omega)) mb.HB
  have hDS_init := compInit_dsInit (I := mb.J) (σ := Rp'.σ) mb.hw0 RAMMacros.none mb.FB mb.HB 3
    (compReq E EC Rp'.init) (mb.Δ Rp') (mb.qTot + mb.qTot + 1) 0 (compLen E EC Rp'.init)
    (35 * Rp'.init.cost + 0) (compNatTDI mb.w) compNatTSI
    (compileComp mb.w E EC Rp'.init rc.init.offs rc.init.dst rc.init.pre.length) ((hGen2_a.init hXBI).1 _ _ _)
    mb.ws.cIn₁ mb.ws.cAIn rfl rfl (hW_of_tch compNatTSI (by rw [hq2]; exact hB_i)) hLay.1
    (by change (mb.w + 25) + _ ≤ (68 * mb.nIO + mb.w + 2200) + 35 * max _ _ + mb.xPO + 1000000
        clear * - hInitCost; bound_solve)
    le_rfl (by decide)
  have hDS_pre_strong := fun m t snap s (ht : (BitCodec.encode t).length ≤ mb.nIO) (hm : m < mb.qTot)
      (hI1 : mb.Inv1 Rp' (m + 1) snap s) (hR1 : mb.Reach1 Rp' hσ (m + 1) s) =>
    And.intro (hFuelPO rc.pre Rp'.handlePre rfl t s (hXS1_le m t s ht hm hR1)
        (fun sec hsec => by subst hsec; exact ⟨(hRoCost s sec).1, (hRoX s sec ht).1⟩))
      (compPreSaveQ_dsPre_tight_strong_loc mb.hw4 RAMMacros.none qcs.A Rp' mb.PausedT mb.AnsOK
        mb.FB mb.HB 3 (compReq E EC Rp'.handlePre) (mb.Δ Rp') mb.qTot mb.qTot mb.xPO (compLen E EC Rp'.handlePre)
        (35 * compCostAtL Rp'.handlePre (.cons s (.cons (mb.Cd.qenc t) .nil)) +
          exactX qcs.A E EC Rp'.handlePre (.cons s (.cons (mb.Cd.qenc t) .nil)))
        (guardedTDS mb.w mb.nIO) (guardedTSP mb.nIO)
        (compileComp mb.w E EC Rp'.handlePre rc.pre.offs rc.pre.dst rc.pre.pre.length) ((hGen2_a.handlePre hXBP).1 _ _ _) hm
        (fun r s' hr => have hA := hPreAnsA m t s ht hm hR1 r s' hr; ⟨preSum_inl_time_le_guardedTSP_loc t r hA.1, hA⟩)
        (fun ctx pv s' hr => hPrePauseA m t s ht hm hR1 ctx pv s' hr)
        (by change 37250 ≤ 48 * mb.nIO + 9000000; clear * -; bound_solve)
        (hW_of_tch (guardedTSP mb.nIO) hB_p) hLay.2.1 (by decide)
        (by have hc := compCostAtL_le_cost Rp'.handlePre (.cons s (.cons (mb.Cd.qenc t) .nil))
            have hx := hXS1_le m t s ht hm hR1; have hm1 := le_max_left Rp'.handlePre.cost Rp'.handlePost.cost
            change (68 * mb.nIO + mb.w + 2200) + _ ≤ (68 * mb.nIO + mb.w + 2200) + 35 * max _ _ + mb.xPO + 1000000
            clear * - hc hx hm1; omega)
        hI1 (compNat_inOK mb.hw0 hFitsIO ht)
        (by change 68 * (BitCodec.encode t).length + mb.w + 2200 ≤ 68 * mb.nIO + mb.w + 2200
            clear * - ht; bound_solve))
  have hDS_cd_strong := fun m snap s bOut (hm : m ≤ mb.qTot) (hI1 : mb.Inv1 Rp' m snap s) =>
    (compCd_dsCD_touched mb.hw0 RAMMacros.none qcs.A mb.FB mb.HB 3
      (compReq E EC Rp'.chDone) (mb.Δ Rp') mb.qTot mb.qTot 250000 (compLen E EC Rp'.chDone)
      (35 * Rp'.chDone.cost + 250000) (compNatTDC mb.w) compNatTSC
      (Hmax mb.HB (mb.Δ Rp') (mb.qTot + mb.qTot + 1) + compNatTSC)
      (compileComp mb.w E EC Rp'.chDone rc.cd.offs rc.cd.dst rc.cd.pre.length) ((hGen2_a.chDone hXBC).1 _ _ _)
      Rp'.chDone mb.ws.cAOut mb.ws.cCh rfl rfl hm (hW_of_tch compNatTSC hB_c) hLay.2.2.1
      (by change (mb.w + 50) + _ ≤ (68 * mb.nIO + mb.w + 2200) + 35 * max _ _ + mb.xPO + 1000000
          clear * - hCdCost; bound_solve)
      le_rfl (by decide) hI1 (compNat_inOK mb.hw0 hFitsIO (hb_len_fn bOut)) le_rfl).toDesSerOKG
  have hDS_res := fun snap pv s t y (hpau : mb.PausedT t) (_ : (BitCodec.encode t).length ≤ mb.nIO)
      (hIP : mb.InvP Rp' t snap pv s) (hRP : mb.ReachP Rp' hσ hπ t pv s) =>
    desSerOKG_mono_gsupp
      (Rel₂ := fun p q => p.1 = BitCodec.encode (mb.ws.game.decR t p.1) ∧ mb.ws.game.decR t p.1 = q.1 ∧
        mb.AnsOK t q.1 ∧ mb.Inv2 Rp' mb.qTot p.2 q.2)
      (compResPair_dsRes_strong mb.hw0 RAMMacros.none qcs.A mb.FB mb.HB 4
        (compReq E EC Rp'.resume) (mb.Δ Rp') mb.qTot mb.qTot 0 (compLen E EC Rp'.resume)
        (35 * Rp'.resume.cost + 0) (compNatTDR mb.w) guardedTSR
        (compileComp mb.w E EC Rp'.resume rc.res.offs rc.res.dst rc.res.pre.length) ((hGen2_a.resume hXBR).1 _ _ _)
        Rp'.resume mb.ws.cIn₂ rfl
        (fun v hv => by
          obtain ⟨sid, rfl⟩ := hpau
          exact respPair_time_le_of_shortAnsAt_inl_loc _ ⟨.inr (.startDR sid), rfl⟩ v.1
            (hResAnsA _ pv s y ⟨sid, rfl⟩ hRP v hv).1)
        (hW_of_tch guardedTSR hB_r) hLay.2.2.2.1 (by decide)
        (by change (mb.w + 50) + _ ≤ (68 * mb.nIO + mb.w + 2200) + 35 * max _ _ + mb.xPO + 1000000
            clear * - hResCost; bound_solve)
        le_rfl hIP (compNat_inOK mb.hw0 hFitsIO (hy_len_fn y)))
      fun v hv _ ⟨⟨hEnc, _, hDec⟩, hI2⟩ => ⟨hDec.symm ▸ hEnc, hDec, hResAnsA t pv s y hpau hRP v hv, hI2⟩
  have hDS_post := fun m t snap s (ht : (BitCodec.encode t).length ≤ mb.nIO) (hm : m < mb.qTot)
      (hI2 : mb.Inv2 Rp' (m + 1) snap s) (hR2 : mb.Reach2 Rp' hσ (m + 1) s) =>
    And.intro (hFuelPO rc.post Rp'.handlePost rfl t s (hXS2_le m t s ht hm hR2)
        (fun sec hsec => by subst hsec; exact ⟨(hRoCost s sec).2, (hRoX s sec ht).2⟩))
      (compHandle_dsPost_tight mb.hw4 RAMMacros.none qcs.A mb.FB mb.HB 3
        (compReq E EC Rp'.handlePost) (mb.Δ Rp') mb.qTot mb.qTot mb.xPO (compLen E EC Rp'.handlePost)
        (35 * compCostAtL Rp'.handlePost (.cons s (.cons (mb.Cd.qenc t) .nil)) +
          exactX qcs.A E EC Rp'.handlePost (.cons s (.cons (mb.Cd.qenc t) .nil)))
        (guardedTDS mb.w mb.nIO) (guardedTSO mb.nIO)
        (compileComp mb.w E EC Rp'.handlePost rc.post.offs rc.post.dst rc.post.pre.length) ((hGen2_a.handlePost hXBO).1 _ _ _)
        Rp'.handlePost hm (hPostSer m t s ht hm hR2) (hW_of_tch (guardedTSO mb.nIO) hB_o) hLay.2.2.2.2.1
        (by have hc := compCostAtL_le_cost Rp'.handlePost (.cons s (.cons (mb.Cd.qenc t) .nil))
            have hx := hXS2_le m t s ht hm hR2; have hm2 := le_max_right Rp'.handlePre.cost Rp'.handlePost.cost
            change (68 * mb.nIO + mb.w + 2200) + _ ≤ (68 * mb.nIO + mb.w + 2200) + 35 * max _ _ + mb.xPO + 1000000
            clear * - hc hx hm2; omega)
        hI2 (compNat_inOK mb.hw0 hFitsIO ht)
        (by change 68 * (BitCodec.encode t).length + mb.w + 2200 ≤ 68 * mb.nIO + mb.w + 2200
            clear * - ht; bound_solve))
  have hDS_fin_tch := fun m snap s bOut y (hm : m ≤ mb.qTot) (hI2 : mb.Inv2 Rp' m snap s) => by
    have hFinB : mb.HB + (mb.qTot + mb.qTot + 2) * mb.Δ Rp' +
        (compNatTDF mb.w + (35 * Rp'.finish.cost + mb.xF)) + compNatTSF ≤ mb.S_R := by
      have h2 := hHmax_tch_le.2; clear * - hHm_q2_le h2; omega
    exact compFin2_dsFin_touched_add mb.hw0 RAMMacros.none qcs.A mb.FB mb.HB 3
      (compReq E EC Rp'.finish) (mb.Δ Rp') mb.qTot mb.qTot mb.xF (compLen E EC Rp'.finish)
      (35 * Rp'.finish.cost + mb.xF) (compNatTDF mb.w) compNatTSF mb.S_R
      (compileComp mb.w E EC Rp'.finish rc.fin.offs rc.fin.dst rc.fin.pre.length) ((hGen2_a.finish hXBF).1 _ _ _)
      Rp'.finish mb.ws.cAOut mb.ws.cIn₂ mb.ws.cOut rfl rfl rfl hm (lt_of_le_of_lt hFinB hFitsSR)
      hLay.2.2.2.2.2 (by decide) le_rfl (by decide) hI2 (compNat_inOK mb.hw0 hFitsIO (hby_len_fn bOut y)) hFinB
  have hqc_clean : QueryCodeCleanOn (O := atomicPureOps mb.ℓ Pt) mb.P_wire mb.w RAMMacros.none (aEnc mb.ℓ Pt)
      qcs.A 35 e2eActiveTag qcs.qc := by
    rw [hQcsEq]; exact prefixLiftQueryCode_cleanOn mb.P_wire mb.hLaw hPtEq mb.hw4
      (fun g x y _ hSh => prefixLiftShortAns_of_wireShortAns mb.MP mb.hw0 hnAns_le g x y hSh)
  have hqc_canon : ∀ (Q : ∀ g : mb.J.Tag, (mb.J.dom g).denote → Prop),
      QueryCodeCanonOn (O := atomicPureOps mb.ℓ Pt) mb.P_wire Q (prefixLiftExactBuf mb.MP mb.hw0 Q)
        mb.w (aEnc mb.ℓ Pt) qcs.A 35 e2eActiveTag qcs.qc := fun Q => by
    rw [hQcsEq]
    exact prefixLiftQueryCode_canonOn_of_qfree (O := atomicPureOps mb.ℓ Pt) (capM := 9 * mb.ℓ + 2 ^ 23)
      (capS := mb.nIO) (B := 35) mb.P_wire Q (prefixLiftExactBuf mb.MP mb.hw0 Q)
      mb.hLaw hPtEq mb.hw4 (fun g x hg hQx => ⟨g, x, hg, hQx, rfl, rfl⟩) (fun o => qfree_rrGuardBlk mb.w mb.nIO o)
  have hfPO_bounds :
      (∀ t, (mb.ws.game.encQ t).length ≤ mb.nIO →
        min (mb.a₁ Rp' twoOps qcs) (if mb.ws.game.kind t = 0 then mb.a₁ Rp' twoOps qcs else mb.b₁ Rp' twoOps qcs) ≤
          stepFuel mb.w (mb.a₁ Rp' twoOps qcs) [mb.a₁ Rp' twoOps qcs, mb.b₁ Rp' twoOps qcs] mb.ws.game t) ∧
      (∀ t, (mb.ws.game.encQ t).length ≤ mb.nIO →
        min (mb.a₂ Rp' twoOps qcs) (if mb.ws.game.kind t = 0 then mb.a₂ Rp' twoOps qcs else mb.b₂ Rp' twoOps qcs) ≤
          stepFuel mb.w (mb.a₂ Rp' twoOps qcs) [mb.a₂ Rp' twoOps qcs, mb.b₂ Rp' twoOps qcs] mb.ws.game t) :=
    ⟨fun t _ => (prefixRC2_stepFuel_bounds mb.S mb.ℓ mb.w rc.pre rc.post
        Rp'.handlePre Rp'.handlePost (mb.b₁ Rp' twoOps qcs) (mb.b₂ Rp' twoOps qcs) t).1,
     fun t _ => (prefixRC2_stepFuel_bounds mb.S mb.ℓ mb.w rc.pre rc.post
        Rp'.handlePre Rp'.handlePost (mb.b₁ Rp' twoOps qcs) (mb.b₂ Rp' twoOps qcs) t).2⟩
  have hqCaps_gen : Rp'.init.cost ≤ Rp'.init.cost ∧ Rp'.chDone.cost ≤ Rp'.chDone.cost ∧
      Rp'.resume.cost ≤ Rp'.resume.cost ∧ Rp'.finish.cost ≤ Rp'.finish.cost ∧
      (∀ (s : Rp'.σ.denote) (t : (BhG mb.S mb.ℓ).Domain) (ki : Fin 2), mb.ws.game.kind t = ki.val →
        compCostAtL Rp'.handlePre (.cons s (.cons (mb.Cd.qenc t) .nil)) ≤ mb.qPreK Rp' ki ∧
        compCostAtL Rp'.handlePost (.cons s (.cons (mb.Cd.qenc t) .nil)) ≤ mb.qPostK Rp' ki) := by
    refine ⟨le_rfl, le_rfl, le_rfl, le_rfl, fun s t ki hki => ?_⟩
    have hcP := compCostAtL_le_cost Rp'.handlePre (.cons s (.cons (mb.Cd.qenc t) .nil))
    have hcO := compCostAtL_le_cost Rp'.handlePost (.cons s (.cons (mb.Cd.qenc t) .nil))
    rcases bhQueryKind_eq_zero_or_roQuery_loc t with hk0 | ⟨sec, rfl⟩
    · have hkv : ki.val = 0 := by rw [← hki]; change (bhQueryKind t).val = 0; rw [hk0]; rfl
      dsimp only [HndlPfxBase.qPreK, HndlPfxBase.qPostK]; rw [hkv]; simp only [↓reduceIte]; exact ⟨hcP, hcO⟩
    · have hne : ki.val ≠ 0 := by
        rw [← hki]; change (bhQueryKind (.inl (.inl (.roQuery sec)) : (BhG mb.S mb.ℓ).Domain)).val ≠ 0
        simp [bhQueryKind]
      have hRo := hRoCost s sec
      dsimp only [HndlPfxBase.qPreK, HndlPfxBase.qPostK]; simp only [hne, ↓reduceIte]; exact ⟨le_min hcP hRo.1, le_min hcO hRo.2⟩
  have hA_qcs : qcs.A = prefixLiftAnsPred mb.ℓ Pt mb.MP mb.w mb.hw0 (9 * mb.ℓ + 2 ^ 23) mb.nIO :=
    congrArg PrefixLiftQueryCodecSpec.A hQcsEq
  have hqc_qcs : qcs.qc = prefixLiftQueryCode mb.ℓ Pt mb.MP mb.w mb.hw0 mb.hw4 (9 * mb.ℓ + 2 ^ 23) mb.nIO :=
    congrArg PrefixLiftQueryCodecSpec.qc hQcsEq
  have hNonempty : ShortAnsNonemptyAt (MPrimG mb.ℓ Pt + SessG mb.ℓ) mb.ansChal :=
    shortAnsNonemptyAt_prefixLift (let ⟨kw, hkw, hPtEq⟩ := mb.hPtW; fun p => (hPtEq p).le.trans hkw)
      mb.MP mb.hP mb.hSpqr hnAns_pos
  have hInit_abs := hndlPrefix_pow8Phase_abs_loc mb twoOps qcs hA_qcs hqc_qcs hnAns_le
    rc.init Rp'.init (.cons () .nil) (xCap := 0) (RAMSnapshot.empty numRegs) [] id _
    (fun _ snap₀ => ∃ s₀, mb.Inv1 Rp' mb.qTot snap₀ s₀ ∧ mb.Reach1 Rp' hσ mb.qTot s₀)
    hNonempty hE_okOn hsc_ok hqc_clean hqc_canon (hGen2_a.init hXBI) hXBI (hQB15.1 _)
    (le_of_eq hXI0) le_rfl hPow8.1 hOps.1 hAct.init hRoom.1 (desSerOKG_of_desSerOK hDS_init)
    (by rw [← sEnc_eq_aEnc mb.ℓ Pt]; exact hFits15.1) hTch_init
    (fun _ _ v hv hRel => ⟨v.2, hRel.2, hReach6.1 v hv⟩)
  have hPre_abs := fun m (snap : RAMSnapshot R.r) (s : Rp'.σ.denote) (gq : (BhG mb.S mb.ℓ).Domain)
      (hm : m < mb.qTot) (hI1 : mb.Inv1 Rp' (m + 1) snap s) (hR1 : mb.Reach1 Rp' hσ (m + 1) s)
      (hMem : ∀ a ∈ snap.touched, a < mb.S_R) (hLen : (BitCodec.encode gq).length ≤ mb.nIO) => by
    obtain ⟨hfle, hdsP⟩ := hDS_pre_strong m gq snap s hLen hm hI1 hR1
    rw [sEnc_eq_aEnc mb.ℓ Pt] at hdsP
    exact hndlPrefix_kindedPhase_abs_loc mb twoOps qcs hA_qcs hqc_qcs hnAns_le
      rc.pre Rp'.handlePre (exactX qcs.A E EC Rp'.handlePre) (.cons s (.cons (mb.Cd.qenc gq) .nil)) gq snap
      (stepFuel mb.w R.tPre R.tPreK mb.ws.game gq) mb.R0.handlePre.cost (mb.qPreK Rp')
      (prefixNoSessQDom mb.ℓ Pt mb.MP mb.w mb.hw0) (flatPrefixQBufOK1 Pt mb.ℓ)
      (fun _ _ h => prefixLiftExactBuf_imp_flat1_hndl h) id _
      (fun outBits snap' => match outBits with
        | true :: chBits => mb.PausedT gq ∧ chBits.length = 768 ∧
            (∃ ctx remC, mb.ws.cCh.decode chBits = some (ctx, remC)) ∧ ∃ pv s', mb.InvP Rp' gq snap' pv s' ∧ mb.ReachP Rp' hσ hπ gq pv s'
        | false :: respBits => respBits = BitCodec.encode (mb.ws.game.decR gq respBits) ∧
            mb.AnsOK gq (mb.ws.game.decR gq respBits) ∧ ∃ s', mb.Inv1 Rp' m snap' s' ∧ mb.Reach1 Rp' hσ m s'
        | [] => True)
      hNonempty hE_okOn hsc_ok hqc_clean hqc_canon hXBP hOps.2.1 hAct.handlePre hRoom.2.1
      (hQLe6.2.1 gq) (hqCaps_gen.2.2.2.2 s gq (bhQueryKind gq) rfl).1 (hQB15.2.2.2.1 gq s)
      (hXS1_le m gq s hLen hm hR1) (fun sec hsec => by subst hsec; exact (hRoX s sec hLen).1)
      (by rw [← sEnc_eq_aEnc mb.ℓ Pt]; exact hFits15.2.1 m gq s hLen hm hR1) (hQFit1 gq s)
      (hfle.trans (hfPO_bounds.1 gq hLen)) hdsP
      (fun ho => hTch_pre m snap s gq hm hI1 hR1 hLen hMem _ ho) (fun _ => trivial)
      (fun _ _ v hv hRel => by
        rcases v with ⟨r, s'⟩ | ⟨ch, pv, s'⟩
        · obtain ⟨resp, hp1, hEnc, hDec, hROK, hI1'⟩ := hRel; dsimp only at hp1 hI1'; rw [hp1]
          exact ⟨hEnc, hDec.symm ▸ hROK, s', hI1', (hReach6.2.1 m gq s hLen hm hR1).1 r s' hv⟩
        · obtain ⟨hpau, chBits, hp1, h768, hDec, _, hIP'⟩ := hRel; dsimp only at hp1 hIP'; rw [hp1]
          exact ⟨hpau, h768, ⟨ch, [], hDec⟩, pv, s', hIP', (hReach6.2.1 m gq s hLen hm hR1).2 ch pv s' hv⟩)
  have hCD_abs := fun m (snap : RAMSnapshot R.r) (s : Rp'.σ.denote) (bOut : Bool)
      (hm : m ≤ mb.qTot) (hI1 : mb.Inv1 Rp' m snap s) (hR1 : mb.Reach1 Rp' hσ m s) (hMem : ∀ a ∈ snap.touched, a < mb.S_R) =>
    hndlPrefix_pow8Phase_abs_loc mb twoOps qcs hA_qcs hqc_qcs hnAns_le
      rc.cd Rp'.chDone (.cons s (.cons bOut .nil)) (xCap := 250000) snap [bOut] id _
      (fun chBits snap' => (∃ ctx remC, mb.ws.cCh.decode chBits = some (ctx, remC)) ∧
        ∃ s₂, mb.Inv2 Rp' mb.qTot snap' s₂ ∧ mb.Reach2 Rp' hσ mb.qTot s₂)
      hNonempty hE_okOn hsc_ok hqc_clean hqc_canon (hGen2_a.chDone hXBC) hXBC (hQB15.2.1 _)
      (hXC s bOut) le_rfl hPow8.2.1 hOps.2.2.1 hAct.chDone hRoom.2.2.1
      (hDS_cd_strong m snap s bOut hm hI1)
      (by rw [← sEnc_eq_aEnc mb.ℓ Pt]; exact hFits15.2.2.1 m s bOut hm hR1)
      (hTch_cd m snap s bOut hm hI1 hR1 hMem)
      (fun _ _ ch hv hRel => ⟨⟨ch, [], hRel.1.2.2.1⟩, s, hRel.2, hReach6.2.2.1 m s bOut hm hR1 ch hv⟩)
  have hRes_abs := fun (gq : (BhG mb.S mb.ℓ).Domain) (snap : RAMSnapshot R.r) (pv : Rp'.π.denote)
      (s : Rp'.σ.denote) (x₂ : Bool) (hpau : mb.PausedT gq) (hLen : (BitCodec.encode gq).length ≤ mb.nIO)
      (hIP : mb.InvP Rp' gq snap pv s) (hRP : mb.ReachP Rp' hσ hπ gq pv s) (hMem : ∀ a ∈ snap.touched, a < mb.S_R) =>
    hndlPrefix_pow8Phase_abs_loc mb twoOps qcs hA_qcs hqc_qcs hnAns_le
      rc.res Rp'.resume (.cons s (.cons pv (.cons x₂ .nil))) (xCap := 0) snap [x₂]
      (fun p => (mb.Cd.rdec gq p.1, p.2)) _
      (fun respBits snap₁ => respBits = BitCodec.encode (mb.ws.game.decR gq respBits) ∧
        mb.AnsOK gq (mb.ws.game.decR gq respBits) ∧
        ∃ s₂, mb.Inv2 Rp' mb.qTot snap₁ s₂ ∧ mb.Reach2 Rp' hσ mb.qTot s₂)
      hNonempty hE_okOn hsc_ok hqc_clean hqc_canon (hGen2_a.resume hXBR) hXBR (hQB15.2.2.1 _)
      (le_of_eq (hXR0 s pv x₂)) le_rfl hPow8.2.2.1 hOps.2.2.2.1 hAct.resume hRoom.2.2.2.1
      (hDS_res snap pv s gq x₂ hpau hLen hIP hRP)
      (by rw [← sEnc_eq_aEnc mb.ℓ Pt]; exact hFits15.2.2.2.1 gq pv s x₂ hpau hLen hRP)
      (hTch_res snap pv s gq x₂ hpau hLen hIP hRP hMem)
      (fun _ _ v hv ⟨h1, h2, h3, h4⟩ =>
        ⟨h1, h2.symm ▸ h3, v.2, h4, hReach6.2.2.2.1 gq pv s x₂ hpau hLen hRP v hv⟩)
  have hPost_abs := fun m (snap : RAMSnapshot R.r) (s : Rp'.σ.denote) (gq : (BhG mb.S mb.ℓ).Domain)
      (hm : m < mb.qTot) (hI2 : mb.Inv2 Rp' (m + 1) snap s) (hR2 : mb.Reach2 Rp' hσ (m + 1) s)
      (hMem : ∀ a ∈ snap.touched, a < mb.S_R) (hLen : (BitCodec.encode gq).length ≤ mb.nIO) => by
    obtain ⟨hfle, hdsO⟩ := hDS_post m gq snap s hLen hm hI2 hR2
    have hEnvFitO := envFitsW_of_desSerOKG_loc hdsO
    have hCFitO : compFitsW mb.w (aEnc mb.ℓ Pt) qcs.A Rp'.handlePost (.cons s (.cons (mb.Cd.qenc gq) .nil)) := by
      rw [← sEnc_eq_aEnc mb.ℓ Pt]; exact hFits15.2.2.2.2 m gq s hLen hm hR2
    exact hndlPrefix_kindedPhase_abs_loc mb twoOps qcs hA_qcs hqc_qcs hnAns_le
      rc.post Rp'.handlePost (exactX qcs.A E EC Rp'.handlePost) (.cons s (.cons (mb.Cd.qenc gq) .nil)) gq snap
      (stepFuel mb.w R.tPost R.tPostK mb.ws.game gq) mb.R0.handlePost.cost (mb.qPostK Rp')
      (prefixStage2QDom mb.ℓ Pt mb.MP mb.w mb.nIO mb.hw0) (flatPrefixQBufOK2 Pt mb.ℓ mb.nIO)
      (fun _ _ h => prefixLiftExactBuf_imp_flat2_hndl h) (fun p => (mb.Cd.rdec gq p.1, p.2)) _
      (fun respBits snap' => respBits = [] ∨
        (respBits = BitCodec.encode (mb.ws.game.decR gq respBits) ∧
          (isBhDlOrIj gq → respBits.length ≤ 8 * mb.ℓ + 1024) ∧ ∃ s', mb.Inv2 Rp' m snap' s' ∧ mb.Reach2 Rp' hσ m s'))
      hNonempty hE_okOn hsc_ok hqc_clean hqc_canon hXBO hOps.2.2.2.2.1 hAct.handlePost hRoom.2.2.2.2.1
      (hQLe6.2.2.2.2.1 gq) (hqCaps_gen.2.2.2.2 s gq (bhQueryKind gq) rfl).2 (hQB15.2.2.2.2 gq s)
      (hXS2_le m gq s hLen hm hR2) (fun sec hsec => by subst hsec; exact (hRoX s sec hLen).2)
      hCFitO (hQFit2 gq s hLen) (hfle.trans (hfPO_bounds.2 gq hLen)) hdsO
      (fun ho => hTch_post m snap s gq hm hI2 hR2 hLen hMem _ ho) (fun _ => Or.inl rfl)
      (fun _ _ v hv hRel => Or.inr ⟨hRel.1, fun hDI => by
        have hVFit := compFitsW_val mb.w (aEnc mb.ℓ Pt) qcs.A Rp'.handlePost _ hEnvFitO hCFitO v hv
        have hDecZ := hRel.2.1; dsimp only at hDecZ
        have h0 := encode_rdec_dlIj_le_of_valFitsW_loc hw192 gq hDI v.1 hVFit.1
        rwa [← hDecZ, ← hRel.1] at h0, v.2, hRel.2.2, hReach6.2.2.2.2 m gq s hLen hm hR2 v hv⟩)
  have hFin_abs := fun m (snap : RAMSnapshot R.r) (s : Rp'.σ.denote) (bOut x₂ : Bool)
      (hm : m ≤ mb.qTot) (hI2 : mb.Inv2 Rp' m snap s) (hR2 : mb.Reach2 Rp' hσ m s) (hMem : ∀ a ∈ snap.touched, a < mb.S_R) =>
    hndlPrefix_pow8Phase_abs_loc mb twoOps qcs hA_qcs hqc_qcs hnAns_le
      rc.fin Rp'.finish (.cons s (.cons bOut (.cons x₂ .nil))) (xCap := mb.xF) snap [bOut, x₂] id _
      (fun _ _ => True)
      hNonempty hE_okOn hsc_ok hqc_clean hqc_canon (hGen2_a.finish hXBF) hXBF (hFinQB _)
      (hXF_le m s bOut x₂ hm hR2) le_rfl hPow8.2.2.2 hOps.2.2.2.2.2 hAct.finish hRoom.2.2.2.2.2
      (hDS_fin_tch m snap s bOut x₂ hm hI2).toDesSerOKG
      (by rw [← sEnc_eq_aEnc mb.ℓ Pt]; exact hFitsFin m s bOut x₂ hm hR2.1)
      (hTch_fin m snap s bOut x₂ hm hI2 hR2 hMem)
      (fun _ _ _ _ _ => trivial)
  have hE_s : ExtOKOn mb.OpsOK mb.w RAMMacros.none mb.sEnc0 35 E := by
    dsimp only [HndlPfxBase.sEnc0]; rw [sEnc_eq_aEnc mb.ℓ Pt]; exact hE_okOn
  have hsc_s : SampCodeOK (O := atomicPureOps mb.ℓ Pt) mb.w RAMMacros.none mb.sEnc0 qcs.A 35 mb.sc := by
    dsimp only [HndlPfxBase.sEnc0]; rw [sEnc_eq_aEnc mb.ℓ Pt]; exact hsc_ok
  have hGen2_s := gen2_of_concreteOn_ops (B := 35) (w := mb.w) (M := RAMMacros.none)
    (enc := mb.sEnc0) (A := qcs.A) E mb.sc qcs.qc e2eActiveTag Rp' hE_s hsc_s qcs.qc_ok hOps hAct (by decide) hw35
  have hCoupInit_abs := phaseOK_of_genOKC (hGen2_s.init hXBI) rc.init hRoom.1
    (RAMSnapshot.empty numRegs) (mb.ws.cIn₁.encode ()) (.cons () .nil) (le_of_eq hXI0) id _
    (by dsimp only [HndlPfxBase.sEnc0]; rw [sEnc_eq_aEnc mb.ℓ Pt]; exact hDS_init) hFits15.1
  have hCoupPre_abs := fun m t snap s (ht : (BitCodec.encode t).length ≤ mb.nIO) (hm : m < mb.qTot)
      (hI1 : mb.Inv1 Rp' (m + 1) snap s) (hR1 : mb.Reach1 Rp' hσ (m + 1) s) => by
    obtain ⟨hfle, hdsP⟩ := hDS_pre_strong m t snap s ht hm hI1 hR1
    have hGenF := concreteCompileComp_okAtL_on (B := 35) (w := mb.w) (M := RAMMacros.none)
      (enc := mb.sEnc0) (A := qcs.A) E mb.sc qcs.qc e2eActiveTag
      hE_s hsc_s qcs.qc_ok (by decide) hw35 hXBP hOps.2.1 hAct.handlePre
    let relPre := PreRelCanon Rp' t mb.ws.game mb.ws.cCh mb.PausedT mb.AnsOK (mb.Inv1 Rp' m) (mb.InvP Rp' t)
    exact phaseOKG_mono mb.w RAMMacros.none mb.sEnc0 qcs.A R.handlePreP (hfle.trans (hfPO_bounds.1 t ht))
      snap (mb.ws.game.encQ t) Rp'.handlePre (.cons s (.cons (mb.Cd.qenc t) .nil)) id relPre
      (phaseOKG_of_genOKCF hGenF rc.pre hRoom.2.1 snap (mb.ws.game.encQ t)
        (.cons s (.cons (mb.Cd.qenc t) .nil)) _ le_rfl id relPre
        (desSerOKG_mono_gsupp (Rel₂ := relPre) hdsP fun v _ _ hRel => by
          rcases v with ⟨_, _⟩ | ⟨_, _, _⟩
          · exact hRel
          · obtain ⟨hpau, chBits, hp1, _, _, hdecOut, hIP⟩ := hRel
            exact ⟨hpau, chBits, hp1, hdecOut, hIP⟩)
        (hFits15.2.1 m t s ht hm hR1))
  have hCoupCD_abs := fun m snap s bOut (hm : m ≤ mb.qTot) (hI1 : mb.Inv1 Rp' m snap s) (hR1 : mb.Reach1 Rp' hσ m s) =>
    phaseOKG_of_genOKC (hGen2_s.chDone hXBC) rc.cd hRoom.2.2.1 snap (mb.ws.cAOut.encode bOut)
      (.cons s (.cons bOut .nil)) (hXC s bOut) id
      (fun p ch => mb.ws.cCh.decodeOut p.1 = ch ∧ mb.Inv2 Rp' mb.qTot p.2 s)
      (by dsimp only [HndlPfxBase.sEnc0]; rw [sEnc_eq_aEnc mb.ℓ Pt]
          exact desSerOKG_mono_gsupp (hDS_cd_strong m snap s bOut hm hI1) fun _ _ _ h => ⟨h.1.2.2.2, h.2⟩)
      (hFits15.2.2.1 m s bOut hm hR1)
  have hCoupRes_abs := fun snap pv s t (y : Bool) (hpau : mb.PausedT t) (ht : (BitCodec.encode t).length ≤ mb.nIO)
      (hIP : mb.InvP Rp' t snap pv s) (hRP : mb.ReachP Rp' hσ hπ t pv s) =>
    phaseOKG_of_genOKC (hGen2_s.resume hXBR) rc.res hRoom.2.2.2.1 snap (mb.ws.cIn₂.encode y)
      (.cons s (.cons pv (.cons y .nil))) (le_of_eq (hXR0 s pv y)) (fun p => (mb.Cd.rdec t p.1, p.2)) _
      (by dsimp only [HndlPfxBase.sEnc0]; rw [sEnc_eq_aEnc mb.ℓ Pt]; exact hDS_res snap pv s t y hpau ht hIP hRP)
      (hFits15.2.2.2.1 t pv s y hpau ht hRP)
  have hCoupPost_abs := fun m t snap s (ht : (BitCodec.encode t).length ≤ mb.nIO) (hm : m < mb.qTot)
      (hI2 : mb.Inv2 Rp' (m + 1) snap s) (hR2 : mb.Reach2 Rp' hσ (m + 1) s) => by
    obtain ⟨hfle, hdsO⟩ := hDS_post m t snap s ht hm hI2 hR2
    have hGenF := concreteCompileComp_okAtL_on (B := 35) (w := mb.w) (M := RAMMacros.none)
      (enc := mb.sEnc0) (A := qcs.A) E mb.sc qcs.qc e2eActiveTag
      hE_s hsc_s qcs.qc_ok (by decide) hw35 hXBO hOps.2.2.2.2.1 hAct.handlePost
    exact phaseOKG_mono mb.w RAMMacros.none mb.sEnc0 qcs.A R.handlePostP (hfle.trans (hfPO_bounds.2 t ht))
      snap (mb.ws.game.encQ t) Rp'.handlePost (.cons s (.cons (mb.Cd.qenc t) .nil))
      (fun p => (mb.Cd.rdec t p.1, p.2)) _
      (phaseOKG_of_genOKCF hGenF rc.post hRoom.2.2.2.2.1 snap (mb.ws.game.encQ t)
        (.cons s (.cons (mb.Cd.qenc t) .nil)) _ le_rfl (fun p => (mb.Cd.rdec t p.1, p.2)) _
        (by dsimp only [HndlPfxBase.sEnc0]; rw [sEnc_eq_aEnc mb.ℓ Pt]; exact hdsO)
        (hFits15.2.2.2.2 m t s ht hm hR2))
  have hCoupFin_abs := fun m snap s bOut (y : Bool) (hm : m ≤ mb.qTot) (hI2 : mb.Inv2 Rp' m snap s) (hR2 : mb.Reach2 Rp' hσ m s) =>
    phaseOKG_of_genOKC (hGen2_s.finish hXBF) rc.fin hRoom.2.2.2.2.2 snap
      (mb.ws.cAOut.encode bOut ++ mb.ws.cIn₂.encode y) (.cons s (.cons bOut (.cons y .nil)))
      (hXF_le m s bOut y hm hR2) id _
      (by dsimp only [HndlPfxBase.sEnc0]; rw [sEnc_eq_aEnc mb.ℓ Pt]
          exact desSerOKG_mono_gsupp (hDS_fin_tch m snap s bOut y hm hI2).toDesSerOKG fun _ _ _ h => h.2.2.2)
      (hFitsFin m s bOut y hm hR2.1)
  dsimp only [HndlPfxBase.qDR, HndlPfxBase.qInst, HndlPfxBase.hw0] at hRpEq
  dsimp only [HndlPfxBase.two0] at hTwoEq; dsimp only [HndlPfxBase.qcs0] at hQcsEq
  subst hRpEq; subst hTwoEq; subst hQcsEq
  exact ⟨{
    S_R := mb.S_R, T_unif := mb.T_unif, T_split := mb.T_split, W_R_exec := mb.W_R_exec,
    qI := mb.R0.init.cost, qC := mb.R0.chDone.cost, qR := mb.R0.resume.cost, qF := mb.R0.finish.cost,
    qPreM := mb.qPreM, qPostM := mb.qPostM, wI := 0, wC := 3906, wR := 0, wF := mb.xF / 64,
    wPreM := mb.wPreM, wPostM := mb.wPreM, hSR_le := le_rfl, hFitsSR := hFitsSR, hHB_le := hHB_le,
    hDelta_ge := hDelta_ge, hHmax_le := hHmax_le, hFuelA1_ge := hFuelA1_ge, hFuelA2_ge := hFuelA2_ge,
    hStatic := hStatic, hTotTime := hTotTime, hKB2 := hKB2, hSplitSlack := hSplitSlack,
    hQSum := hQSum, hWSum := hWSum, hInit := hInit_abs, hPre := hPre_abs, hCD := hCD_abs,
    hRes := hRes_abs, hPost := hPost_abs, hPostHonAns := hPostHonAns, hFin := hFin_abs,
    hReach := (hndlRp_phase15_heq_loc mb _ _ _ _ mb.RpG rfl rfl rfl rfl hHEqI hHEqP hHEqC hHEqR hHEqO hCl).2.1.1,
    hCoupInit := hCoupInit_abs, hCoupPre := hCoupPre_abs, hCoupCD := hCoupCD_abs,
    hCoupRes := hCoupRes_abs, hCoupPost := hCoupPost_abs, hCoupFin := hCoupFin_abs }⟩

end PackIrred

end PackAssembly

public section

/-- Closed compilation & execution theorem producing `HndlPrefixCompiledPack` for `hndlPrefixTransducer`
across all `RAMWordWindow w` (`64 ≤ w ≤ 192`), all `ℓ < 10 ^ 6`, and every session `k < qStart`. -/
theorem hndlPrefixCompiledPack_closed {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (hLam : MP.sp.lam = 0)
    (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6) (hnMin : modelWireMin ≤ n)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    {k : ℕ} (hk : k < qStart) :
    Nonempty (HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k) := by
  have _ := hnMin
  exact hndlPrefix_pack_abs_loc ⟨S, ℓ, MP, qep, w, n, hWin, hLaw, hPtW, hP, hSpqr, b, qStart, qs, k⟩
    hLam hS hℓ hW hk _ rfl _ rfl _ rfl

end

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixDslCompile
