/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.CliBudgets
-- proof-setup: allow-public-import (cliDslBA_hop1Keygen in exported Stage-1 bundle)
public import Computational.Proofs.LibsignalCli.Keygen.Hop1FixA
-- proof-setup: allow-public-import (cliAdapterHop1KeygenPureSat, hop1KeygenKFuel0 in exported Stage-1 bundle)
public import Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift
-- proof-setup: allow-public-import (hop1KindMatchQBufOK, hop1KindMatchDomPred, cliNatTSS in exported Stage-1 bundle)
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile
-- proof-setup: allow-public-import (bhGoodAns, RAMPhaseHaltsStepAt in exported Stage-1 bundle)
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker
-- proof-setup: allow-public-import (relocTransducer1BitsTight in exported Stage-1 bundle)
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight
-- proof-setup: allow-public-import (bhQueryTD in exported Stage-1 bundle)
public import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
import Computational.Proofs.E2E.Dsl.AtomicLiftDefs
import Computational.Proofs.E2E.Dsl.CliAdapterCosted
import Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs
import Computational.Proofs.E2E.Dsl.CliAdapterTblByKind
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.Auto.AstMetric
import Computational.Proofs.WordRAM.Compile.Auto.PostTouched
import Computational.Proofs.WordRAM.Compile.Auto.StaticCaps
import Computational.Proofs.WordRAM.Compile.CanonLoops
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles
import Computational.Proofs.WordRAM.Compile.CodeSizeCompile
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompConsumeFirst
import Computational.Proofs.WordRAM.Compile.CompGen
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.DescBits
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineBeConvOps
import Computational.Proofs.WordRAM.Compile.InlineBlobEq
import Computational.Proofs.WordRAM.Compile.InlineBytesOps
import Computational.Proofs.WordRAM.Compile.InlineConvOps
import Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord
import Computational.Proofs.WordRAM.Compile.InlineLitOps
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.InlineSpqrPreamble
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit
import Computational.Proofs.WordRAM.Compile.InlineWordOps
import Computational.Proofs.WordRAM.Compile.InlineWordOps2
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.LoopBaseW
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.PqMFDescTight
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.QueryGN
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Compile.Templates.Scalar
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Compile.UnifSamp
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport
import Computational.Proofs.WordRAM.Form1.AutoV3.TotalPhase
import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1TightDesc
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched
import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Composition.CompPlainProg
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight
import Computational.Proofs.WordRAM.Form1.Composition.CompTightCompilerBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkTwoKind
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstStats
import Computational.Proofs.WordRAM.Form1.GenOKCAt
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.KindHandle
import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.TransducerLink1
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Native.Code
import Computational.Proofs.WordRAM.Native.Des
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.DesFOKN
import Computational.Proofs.WordRAM.Native.DesI
import Computational.Proofs.WordRAM.Native.DesList
import Computational.Proofs.WordRAM.Native.DesSlope
import Computational.Proofs.WordRAM.Native.DesTag
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqPhaseCodecAt
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.WireTransport
import Mathlib.Tactic.Ring

/-!
# Tight Compilation & Unified Flat-Link Stage-1 Bundle for the `keygen` Hop-1 Adapter

**Not trusted.** Untrusted proof-side module (`Computational/Proofs/`), strictly disjoint from
`CliElfLib`.

Compiles `Hop1FixA.cliAdapterHop1KeygenProg` (including its `Comp.sample E2EUnifBase.bv256` draw
via macro-free `UnifSampRandAtomic`) and discharges the exact Stage-1 flat-link contract consumed by
all three flat-link closers (`FlatCliModelInstBank3.flatLink_cli_clause1_of_stage1`,
`FlatCliModelInstAdapt.kiInner_hop1_adapt_of_stage1` + `FlatCliModelInst.flatLink_cli_clause2_of_stage1`,
and `FlatSessionPrologueCliInst.cli_sessLeafMPrimBoundFlat_tight33_of_stage1`):

1. **§1. Tight Per-Op Bounds (`hop1KeygenOpLen`, `hop1KeygenOpW`)**: extends `CliHop1TightDesc` on
   the 15 additional `AtomicPureOp`s used by `Hop1FixA`.
2. **§2. `.sample`-Aware Tight Lengths, `N = 2 ^ 27` Wide-Bit Bounds, & Static Evaluation**:
   generalizes `tightCompLen` and `compileComp_genW_op` to allow `.sample` nodes (`+75` instrs,
   `+29,250` wide bits at `N = 2 ^ 27`), proving tight length, `descBits`, and `relocTransducer1BitsTight`
   bounds on `cliAdapterHop1KeygenProg`.
-/

set_option autoImplicit false

namespace Computational.Proofs.LibsignalCli.Keygen.Hop1TightCompile

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (AllQueriesFit BitCodec Fits OracleRAMTransducer RAMCfg RAMInstr
  RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK
  RAMWordWindow ShortAnsAt ansBudgetSum natFieldBits nativeWire ramKindIO ramProgramBits
  ramQueryIOK ramRunHaltsAt ramRunPhase ramTime ramTime0 ramTimeK runnerIOK stepFuel)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open CryptoVerification.SignalSession (realPEParams stdinCapBytes)
open CryptoVerification.E2E (BHDRCtlQuery CliGameAdversary CliGameAdversaryPerInstanceBounded
  UnreachedPqxdhPrimitives bhKindCounts bhQueryKind cliGameAdversaryReassoc e2eBhAdapterCodec
  e2eBhAdapterIface modelPrims)
open CryptoVerification.E2E.Abstract (BhCliGA BhGA MPrimGA ModelPrimBundle cliAdapterStepCostMin
  cliGameAnsBudget cliModelPrimsA mprimAnsBudget sessionGameAnsBound sessionIOBound simMPrimAdv)
open CryptoVerification.E2E.Costed (e2eAdapterIface e2eAdapterOps e2eSig)
open CryptoVerification.E2E.RAM (BhCliG BhG adapterWire cliBhGame)
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction Env Expr Iface Ops Sig Ty
  atomicAdapterOps atomicPureOps atomicSig bits)
open Computational.Proofs.E2E.Dsl.AtomicLiftDefs (IfaceHom OpsHom adapterIfaceHom adapterOpsHom
  castComp castCompCtx castExpr mapComp mapCostedReduction mapExpr ιPureOp)
open Computational.Proofs.E2E.Dsl.CliAdapterCosted (sidEqExpr)
open Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs (byte1ToNatE capOkBytesExpr cliQuery
  initRegIdExpr isEmptyBytesExpr)
open Computational.Proofs.E2E.Dsl.CliAdapterTblByKind (isRoQueryExpr)
open Computational.Proofs.E2E.Dsl.TablesHonest (adapterCrArm adapterNoneSmRespExpr adapterPureOp)
open Computational.Proofs.LibsignalCli.Keygen.Hop1FixA (bv256LowU32Expr byteAt32ToNatExpr
  clampScalar25519Expr cliAdapterChArmKeygen cliAdapterDlArmKeygen cliAdapterHop1KeygenAtomic
  cliAdapterHop1KeygenHandle cliAdapterHop1KeygenHandle_queries_eq_one cliAdapterHop1KeygenProg
  cliAdapterIjArmKeygen cliAdapterKiOrCtlArmHop1Keygen cliAdapterSmDispatchKeygen
  cliAdapterTrArmKeygen cliAliceUpdateStateKeygenExpr cliBobUpdateStateKeygenExpr
  cliDslBA_hop1Keygen drvMirrorKeygenTy guardPromoteKeygenExpr isUninitGenOpkExpr natToByte1Expr
  shiftBundleDownExpr shiftBundleUpExpr shiftHdrDownExpr shiftHdrUpExpr shiftPu32DownExpr
  shiftPu32UpExpr sidInitPrinExpr stepBaseMirrorKeygenNonInitExpr translateKeyIndQDownExpr
  translateKeyIndRUpExpr)
open Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift (cliAdapterHop1KeygenPureSat
  cliAdapterHop1KeygenPureSat_exact_metrics cliAdapterHop1KeygenPureSat_queriesIn_active
  cliAdapterHop1KeygenPureSat_static_bounds compOps_cliAdapterHop1KeygenProg
  deqOnAnsPred_cliDslBA_hop1Keygen_pureSat fullLiftC_queries_of_simple hop1KeygenKFuel0
  hop1Keygen_split_cost_le_two_stepCostMin hop1Keygen_stepMax_and_time_bounds
  pSatKeygen_finish_eq_fullLiftC pSatKeygen_handle_eq_fullLiftC pSatKeygen_init_eq_fullLiftC
  redOps_isInl_cliAdapterHop1KeygenAtomic simpleCompWithSamp_cliAdapterHop1KeygenProg
  simpleCompWithSamp_fullLiftC simpleCompWithSamp_totalGenOKCF)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR OpQTbl RestQ TEmbed liftC liftE qFree
  withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (adapterRest)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelAdapterTbl modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (modelPrims_spqrOutBounded)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (AstCostSpec astCompM astCompM_reSampC
  astExprM astExprM_renameM)
open Computational.Proofs.WordRAM.Compile.Auto.PostTouched (compFitsW_congr_enc compXB_congr_EC
  desSerOKG_congr_pc_prog desSerOKG_mono_rel desSerOK_congr_pc_prog genCanonCF_congr_EC
  touched_where_congr_pc_prog)
open Computational.Proofs.WordRAM.Compile.Auto.StaticCaps (liftE_eq_ret_of_exprOps qFree_of_exprOps)
open Computational.Proofs.WordRAM.Compile.CanonLoops (concreteCompileComp_canonOn_on
  concreteLoopCanonOK)
open Computational.Proofs.WordRAM.Compile.CanonQueries (GenCanonCF WireQDom
  asmCompileComp_canonAtOn_on ramPhaseCanonQueriesWhere_mono
  ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso ramPhaseCanonQueriesWhere_of_desSerOK_wireIso)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes exprLitW exprNodes fmax
  wideBits wideBits_le wideSum wideSum_append wideSum_cons)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (sp_storeSlot_regX)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (GenW genW_let offs_cons sp_copyFin
  wideSum_of_smallP)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps ExtWOp RedOps compOpW
  compileExpr_genW_op exprOpW genW_mono_L)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompConsumeFirst (consumeFirstMLen_le)
open Computational.Proofs.WordRAM.Compile.CompGen (codePrim)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compBlobEqTbl compLitAllTbl compLitK
  compMFTbl compMFTbl0 compMFTbl0_bnd compMFTblX compSz compSz_bytes_ge)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (desSerOKG_of_V)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK PhaseCode RedCode compilePhase
  compilePhase_length phaseFuel phaseProg phaseOK_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileSim (AnswersInOpt DesSerOKG PhaseOKG
  answersInOpt_liftImpl compileRedB desSerOKG_of_desSerOK phaseOKG_of_genOKC
  transducer_eval_eq_opt_of_kernel)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.DescBits (natFieldBits_mono natFieldBits_two_pow)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen exprLen)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryW SampCode SampL SampR SampW
  anyMLen asmExtCodeC compReq_concreteExtCodeC_le_nodes concreteCompMapCfmCode concreteExtCodeC
  concreteExtCodeC_extWC findMLen)
open Computational.Proofs.WordRAM.Compile.InlineBeConvOps (atomicBeConvTbl atomicBeConvTbl_bnd16)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE)
open Computational.Proofs.WordRAM.Compile.InlineBytesOps (atomicBytesTbl atomicBytesTbl_bnd capK
  genW_cat genW_drop genW_take)
open Computational.Proofs.WordRAM.Compile.InlineConvOps (atomicConvTbl atomicConvTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineLitOps (atomicLitTbl)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineSpqrPreamble (atomicSpqrPreambleTbl
  atomicSpqrPreambleTbl_bnd0)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (atomicWordTbl atomicWordTbl_genW
  atomicWordTbl_len_le)
open Computational.Proofs.WordRAM.Compile.InlineWordOps2 (atomicL1bTbl atomicScalarTbl
  atomicScalarTbl_genW atomicScalarTbl_len_le)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs wireBridge wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.LoopBaseW (loopBase_extWOp)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (InOK LayoutOK)
open Computational.Proofs.WordRAM.Compile.PqMFDescTight (bits_capK_le_w ramProgramBits16_le)
open Computational.Proofs.WordRAM.Compile.Prims (storeSlot)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC)
open Computational.Proofs.WordRAM.Compile.Simulation (liftImpl optionT_lift_inj simulateQ_liftImpl)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.StatefulChal (implA)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin_length)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (ramPhaseHaltsAt_to_ramPhaseHaltsStepAt
  ramRunHaltsAt_mono_post)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_L atomicSampCodeR_R
  atomicSampCodeR_W atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport (astCompM_compLitWSpec
  astCompM_compOpWSpec astCompM_compUnInl astCompM_inlR astCompM_mapComp astExprM_compLitWSpec
  astExprM_compOpWSpec castCompCtx_eq_self compLitWSpec compOpWSpec compOps_mono
  pullSpecHom pullSpecInlOp pullSpecInlR)
open Computational.Proofs.WordRAM.Form1.AutoV3.TotalPhase (TotalGenOKCF compFinishPC_desSerOKG_at
  compFinishPC_touched_where_at compInitPC_desSerOK_at compInitPC_touched_where_at
  desSerOKG_totalGenOKCF_halts_wireIso)
open Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds (adapterBaseMP)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis (Hop1WidthCore cliNatTSS
  hop1ActiveAns_finite hop1DomPred hop1KindMatchDomPred hop1WidthCore_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile (encode_bhCli_sigma_eq
  hop1KindMatchQBufOK)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst (CliHop1PhaseWitness Hop1StepRelCanon
  adapterBridgeCompatJR adapterCompileIfaceR adapterSampCodeR adapterWireIsoR e2eBhAdapterCodecSat
  e2eBhAdapterIfaceR hop1ActiveTag hop1EMF hop1EMF_extBounds_193 hop1EMF_extOKOn hop1ExtraTbl
  hop1KFuel1 hop1OnlyBhQBufOK hop1PureOpOK pureAdapterRedOf withAdapterCodecSat)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker (bhGoodAns
  eqOnAnsPred_simMPrimAdv_of_restrictHonest hop1HonestW isQueryBoundP_cliGameAdversaryReassoc_counts)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal (cliHop1QueryCodeTotal
  cliHop1QueryCodeTotal_canonOn_inst cliHop1QueryCodeTotal_okOnHT_inst
  cliHop1QueryCodeTotal_totalOn_inst cliHop1QueryCodecSpecTotal)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1TightDesc (cliHop1QueryCodeTotal_lQ_eq
  cliHop1QueryCodeTotal_queryW_27 e2eTagL hop1E2ETagLen hop1EMF_extWOp_27 hop1EMF_opLen_le
  hop1OpLen hop1OpW hop1TagLen tightExprLen)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched (cliHandlePC
  cliHandlePC_touched_where_at cliHandle_dsStep_strong_at cliRespPairSer cliRespPairSer_tS_le
  compileComp_hop1_okAt_onOHT compileComp_hop1_okOnHT compilePhase_compOKGHT_of_genOKCFHT
  compilePhase_compOKGHT_of_genOKCHT hop1WireShortAns shortAnsNonemptyAt_hop1_uncond
  touched_wireIso)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (M_id_on M_opk_on M_send_on M_spk_on)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (bhAnsBudgetTight deqOnAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (bhQueryDesLen bhQueryTD
  bhQueryTD_mono bhRespPairSer_len_le boolLayA boolLayA_layEnc boolLayA_layMaxK boolLayA_layOK
  boolLayA_noList boolLayA_phaseDesLen boolSerA boolSerA_bits boolSerA_time compFinishPC
  compHandlePC compHandlePC_size_wide compInitPC sp_boolSerA sp_unitSerA unitLayA unitLayA_layMaxK
  unitLayA_noList unitLayA_phaseDesLen unitSerA)
open Computational.Proofs.WordRAM.Form1.Composition.CompPlainProg (PlainExt PlainGen QueryCountsOK
  compileComp_concreteExtCodeC_counts plainExt_compFullEMFInst plainExt_loopBase
  plainGen_atomicSampCodeR)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (codeQueryNS keyIndChalSer
  keyIndRespDesCode nwSerCodeS qSeg1S zeroLenGuardBlk)
open Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight (PlainProg isPlainInstr
  plainProg_append plainProg_cons plainProg_counts_zero progHaltCount progHaltCount_append
  progMacroCount progMacroCount_append progQueryCount progQueryCount_append)
open Computational.Proofs.WordRAM.Form1.Composition.CompTightCompilerBounds (compQW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
  (concreteCompileComp_okAtOn_on gen_of_concreteOn_ops)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
  (answersIn_restrictHonest_comp phaseOKG_mono_rel)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compFullEMFInst)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compNatFB compNatHB
  compNat_inOK compNat_layoutOK_of_req_le two_pow_28_le_sessionIOBound)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp compBaseMFTbl compFullEMF
  compFullTbl compOpSizeCap compUnInl)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkTwoKind (allGameQueries_of_allQueriesFit
  simulateQ_unifBridge_id withKindFuels_compileRedB_kernel_eq_twoKind)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstStats (advQH_sum_le_length
  advHaltSitesAux_length_eq_progHaltCount advQuerySitesAux_length_eq_progQueryCount
  relocTransducer1BitsTight_eq)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocTransducer1BitsTight)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)
open Computational.Proofs.WordRAM.Form1.KindFuel (le_stepFuel phaseOKG_mono stepFuel_cons
  withKindFuels)
open Computational.Proofs.WordRAM.Form1.KindHandle (phaseOKG_of_genOKCF)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (wideSum_le_of_smallP)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (restrictHonest)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advHaltSitesAux advQuerySitesAux)
open Computational.Proofs.WordRAM.Native.DesSlope (layConst laySlope ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (natFinishPC_size_wide natInitPC_size_wide)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInv2Kind NatInvAt NatWidthAt hp2Kind
  hp2Kind_mono hp2Kind_step_nonzero hp2Kind_step_zero hp2Kind_zero natDesSerOK_finishVR_at)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT wireBridgeT_toQueryImpl)
open Computational.Proofs.WordRAM.Session.WireTransport (eval_transport)

/-! ## §1. Tight Per-Op Instruction Lengths & `N = 2 ^ 27` Wide-Bit Bounds for Keygen Ops -/

section TightKeygenOpBounds

private def hop1KeygenOpLen : AtomicPureOp → ℕ
  | .pbytesToBytes _ | .bytesToPbytes _ | .bytesWiden _ _ => 13
  | .pu32ToU32 | .u32ToPu32 => 16
  | .u32Add | .u32Sub | .u8ToNat => 48
  | .u32BeBytes => 51
  | .bv256ToBytes32 => 71
  | .spqrParsePreamble => 274
  | .bytesTakeK _ _ | .bytesDrop _ | .bytesCat _ _ => 87
  | .bytesLit m v => 14 + (AtomicPureOp.bytesLit m v).opSize
  | o => hop1OpLen o

private def hop1KeygenOpW : AtomicPureOp → ℕ
  | .pbytesToBytes _ | .bytesToPbytes _ | .bytesWiden _ _ => 0
  | .pu32ToU32 | .u32ToPu32 | .u32Add | .u32Sub | .u8ToNat | .u32BeBytes => 16
  | .bv256ToBytes32 => 88
  | .spqrParsePreamble => 0
  | .bytesTakeK _ _ | .bytesDrop _ | .bytesCat _ _ => 386
  | .bytesLit m v => 10 + 54 * (AtomicPureOp.bytesLit m v).opSize
  | o => hop1OpW o

private theorem hop1Keygen_fullTbl_eq_compMFTbl (ℓ w : ℕ) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ X25519Pt) o) (h : compMFTbl ℓ X25519Pt w o = some io) :
    compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) o = some io := by
  simp only [compFullTbl, compBaseMFTbl, InlineTbl.orElse, h]

private theorem hop1Keygen_orL {S₀ : Sig} {O : Ops S₀} {t₁ t₂ : InlineTbl O} {o : O.Op}
    {io : InlineOp O o} (h : t₁ o = some io) : (t₁.orElse t₂) o = some io := by
  simp only [InlineTbl.orElse, h]

private theorem hop1Keygen_orR {S₀ : Sig} {O : Ops S₀} {t₁ t₂ : InlineTbl O} {o : O.Op}
    {io : InlineOp O o} (h1 : t₁ o = none) (h2 : t₂ o = some io) :
    (t₁.orElse t₂) o = some io := by
  simp only [InlineTbl.orElse, h1, h2]

private theorem hop1Keygen_sub_len_and_genW (ℓ w N : ℕ) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hN511 : 511 ≤ N) (hwN : w ≤ N)
    (hFallbackOp : ∀ o,
      (∀ la, (hop1EMF ℓ w).opLen o la ≤ la + hop1OpLen o) ∧
      (∀ ga la ra La, GenW N ga la ra La →
        GenW N ((hop1EMF ℓ w).op o ga la) ((hop1EMF ℓ w).opLen o la)
          ((hop1EMF ℓ w).opReq o ra) (hop1OpW o + La)))
    (o : AtomicPureOp) :
    (∀ la, (hop1EMF ℓ w).opLen o la ≤ la + hop1KeygenOpLen o) ∧
    (∀ ga la ra La, GenW N ga la ra La →
      GenW N ((hop1EMF ℓ w).op o ga la) ((hop1EMF ℓ w).opLen o la)
        ((hop1EMF ℓ w).opReq o ra) (hop1KeygenOpW o + La)) := by
  have hN15 : 15 ≤ N := by omega
  let Goal : Prop :=
    (∀ la, (hop1EMF ℓ w).opLen o la ≤ la + hop1KeygenOpLen o) ∧
    (∀ ga la ra La, GenW N ga la ra La →
      GenW N ((hop1EMF ℓ w).op o ga la) ((hop1EMF ℓ w).opLen o la)
        ((hop1EMF ℓ w).opReq o ra) (hop1KeygenOpW o + La))
  have hMFTbl0 : ∀ (io : InlineOp (atomicPureOps ℓ X25519Pt) o),
      compMFTbl0 ℓ X25519Pt w o = some io →
      compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) o = some io := fun io h =>
    hop1Keygen_fullTbl_eq_compMFTbl ℓ w o io (by simp only [compMFTbl, InlineTbl.orElse, h])
  have hWord : ∀ (_ : 13 ≤ hop1KeygenOpLen o) (hSub : ∃ io, atomicWordTbl ℓ X25519Pt w o = some io)
      (h0 : compBlobEqTbl ℓ X25519Pt w o = none), Goal := by
    intro hL ⟨io, hSub⟩ h0
    have hT0 : compMFTbl0 ℓ X25519Pt w o = some io := by
      simp only [compMFTbl0, atomicL1bTbl, InlineTbl.orElse, h0, hSub]
    dsimp only [Goal, hop1EMF, compFullEMF, inlineE,
      Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
    rw [hMFTbl0 io hT0]
    exact ⟨fun la => (atomicWordTbl_len_le ℓ X25519Pt w o io hSub la).trans (by omega),
      fun ga la ra La hA => genW_mono_L
        (atomicWordTbl_genW ℓ X25519Pt w hN15 o io hSub ga la ra La hA) (by omega)⟩
  have hScalar : ∀ (_ : 16 ≤ hop1KeygenOpLen o) (_ : 16 ≤ hop1KeygenOpW o)
      (hSub : ∃ io, atomicScalarTbl ℓ X25519Pt o = some io)
      (h0 : compBlobEqTbl ℓ X25519Pt w o = none) (h1 : atomicWordTbl ℓ X25519Pt w o = none), Goal := by
    intro hL hW ⟨io, hSub⟩ h0 h1
    have hT0 : compMFTbl0 ℓ X25519Pt w o = some io := by
      simp only [compMFTbl0, atomicL1bTbl, InlineTbl.orElse, h0, h1, hSub]
    dsimp only [Goal, hop1EMF, compFullEMF, inlineE,
      Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
    rw [hMFTbl0 io hT0]
    exact ⟨fun la => (atomicScalarTbl_len_le ℓ X25519Pt o io hSub la).trans (by omega),
      fun ga la ra La hA => genW_mono_L
        (atomicScalarTbl_genW ℓ X25519Pt hN15 o io hSub ga la ra La hA) (by omega)⟩
  have hTbl0 : ∀ (_ : 48 ≤ hop1KeygenOpLen o) (_ : 16 ≤ hop1KeygenOpW o)
      (hT0 : ∃ io, compMFTbl0 ℓ X25519Pt w o = some io), Goal := by
    intro hL hW ⟨io, hT0⟩
    dsimp only [Goal, hop1EMF, compFullEMF, inlineE,
      Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
    rw [hMFTbl0 io hT0]
    have hb := compMFTbl0_bnd ℓ X25519Pt w hw hN15 hwN
    exact ⟨fun la => (hb.len_le o io hT0 la).trans (by omega),
      fun ga la ra La hA => genW_mono_L (hb.genW o io hT0 ga la ra La hA) (by omega)⟩
  cases o with
  | pbytesToBytes _ | bytesToPbytes _ | bytesWiden _ _ =>
      exact hWord (by simp [hop1KeygenOpLen]) ⟨_, rfl⟩ rfl
  | pu32ToU32 | u32ToPu32 =>
      exact hScalar (by simp [hop1KeygenOpLen]) (by simp [hop1KeygenOpW]) ⟨_, rfl⟩ rfl rfl
  | u32Add | u32Sub | u8ToNat =>
      exact hTbl0 (by simp [hop1KeygenOpLen]) (by simp [hop1KeygenOpW]) ⟨_, rfl⟩
  | u32BeBytes =>
      cases hSub : atomicBeConvTbl ℓ X25519Pt w .u32BeBytes with
      | none => simp [atomicBeConvTbl] at hSub
      | some io =>
        have hFull := hop1Keygen_fullTbl_eq_compMFTbl ℓ w _ _
          (hop1Keygen_orR (by simp [InlineTbl.orElse, compMFTbl0, compLitAllTbl]; rfl)
            (hop1Keygen_orL (hop1Keygen_orR rfl (hop1Keygen_orR rfl (hop1Keygen_orL hSub)))))
        dsimp only [hop1EMF, compFullEMF, inlineE,
          Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
        rw [hFull]
        have hb := atomicBeConvTbl_bnd16 ℓ X25519Pt w hN15 (compSz ℓ X25519Pt w)
        exact ⟨fun la => hb.len_le _ _ hSub la,
          fun ga la ra La hA => genW_mono_L (hb.genW _ _ hSub ga la ra La hA)
            (by dsimp only [hop1KeygenOpW]; omega)⟩
  | bv256ToBytes32 =>
      cases hSub : atomicConvTbl ℓ X25519Pt w .bv256ToBytes32 with
      | none => simp [atomicConvTbl] at hSub
      | some io =>
        have hFull := hop1Keygen_fullTbl_eq_compMFTbl ℓ w _ _
          (hop1Keygen_orR (by simp [InlineTbl.orElse, compMFTbl0, compLitAllTbl]; rfl)
            (hop1Keygen_orL (hop1Keygen_orR rfl (hop1Keygen_orL hSub))))
        dsimp only [hop1EMF, compFullEMF, inlineE,
          Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
        rw [hFull]
        have hb := atomicConvTbl_bnd ℓ X25519Pt w (by omega) hN15 hwN (compSz ℓ X25519Pt w)
        exact ⟨fun la => hb.len_le _ _ hSub la,
          fun ga la ra La hA => genW_mono_L (hb.genW _ _ hSub ga la ra La hA)
            (by dsimp only [hop1KeygenOpW]; omega)⟩
  | spqrParsePreamble =>
      cases hSub : atomicSpqrPreambleTbl ℓ X25519Pt w .spqrParsePreamble with
      | none => simp [atomicSpqrPreambleTbl] at hSub
      | some io =>
        have hFull := hop1Keygen_fullTbl_eq_compMFTbl ℓ w _ _
          (hop1Keygen_orR (by simp [InlineTbl.orElse, compMFTbl0, compLitAllTbl]; rfl)
            (hop1Keygen_orL (hop1Keygen_orR rfl (hop1Keygen_orR rfl (hop1Keygen_orR rfl
              (hop1Keygen_orR rfl (hop1Keygen_orR rfl (hop1Keygen_orR rfl (hop1Keygen_orR rfl
                (hop1Keygen_orR rfl (hop1Keygen_orR rfl (hop1Keygen_orL hSub))))))))))))
        dsimp only [hop1EMF, compFullEMF, inlineE,
          Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
        rw [hFull]
        have hb := atomicSpqrPreambleTbl_bnd0 ℓ X25519Pt w hN15 hwN (compSz ℓ X25519Pt w)
          (fun _ => le_rfl)
        exact ⟨fun la => hb.len_le _ _ hSub la,
          fun ga la ra La hA => genW_mono_L (hb.genW _ _ hSub ga la ra La hA)
            (by dsimp only [hop1KeygenOpW]; omega)⟩
  | bytesTakeK n k =>
      cases hSub : atomicBytesTbl ℓ X25519Pt w (.bytesTakeK n k) with
      | none => simp [atomicBytesTbl] at hSub
      | some io =>
        have hFull : compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) (.bytesTakeK n k) = some io :=
          hop1Keygen_fullTbl_eq_compMFTbl ℓ w _ _
            (hop1Keygen_orR (by simp [InlineTbl.orElse, compMFTbl0, compLitAllTbl]; rfl)
              (hop1Keygen_orR rfl (hop1Keygen_orL hSub)))
        dsimp only [hop1EMF, compFullEMF, inlineE, Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
        rw [hFull]
        have hb := atomicBytesTbl_bnd ℓ X25519Pt w hN15 hwN (compSz ℓ X25519Pt w) (compSz_bytes_ge ℓ X25519Pt w)
        have hEqIo : io = Computational.Proofs.WordRAM.Compile.InlineBytesOps.takeOp w
            (Computational.Proofs.WordRAM.Compile.InlineBytesOps.bytesTakeKSpec ℓ X25519Pt n k) := by
          simp [atomicBytesTbl] at hSub
          exact hSub.symm
        subst hEqIo
        have hbk : bits (capK w (k : ℕ)) ≤ 192 := (bits_capK_le_w (by omega)).trans hw192
        exact ⟨fun la => hb.len_le _ _ hSub la, fun ga la ra La hA => genW_mono_L
          (genW_take hN15 hwN _ ga la ra La hA)
          (by dsimp only [hop1KeygenOpW, Computational.Proofs.WordRAM.Compile.InlineBytesOps.bytesTakeKSpec]; omega)⟩
  | bytesDrop n =>
      cases hSub : atomicBytesTbl ℓ X25519Pt w (.bytesDrop n) with
      | none => simp [atomicBytesTbl] at hSub
      | some io =>
        have hFull : compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) (.bytesDrop n) = some io :=
          hop1Keygen_fullTbl_eq_compMFTbl ℓ w _ _
            (hop1Keygen_orR (by simp [InlineTbl.orElse, compMFTbl0, compLitAllTbl]; rfl)
              (hop1Keygen_orR rfl (hop1Keygen_orL hSub)))
        dsimp only [hop1EMF, compFullEMF, inlineE, Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
        rw [hFull]
        have hb := atomicBytesTbl_bnd ℓ X25519Pt w hN15 hwN (compSz ℓ X25519Pt w) (compSz_bytes_ge ℓ X25519Pt w)
        have hEqIo : io = Computational.Proofs.WordRAM.Compile.InlineBytesOps.dropOp w
            (Computational.Proofs.WordRAM.Compile.InlineBytesOps.bytesDropSpec ℓ X25519Pt n) := by
          simp [atomicBytesTbl] at hSub
          exact hSub.symm
        subst hEqIo
        exact ⟨fun la => hb.len_le _ _ hSub la, fun ga la ra La hA => genW_mono_L
          (genW_drop hN15 hwN ga la ra La hA) (by dsimp only [hop1KeygenOpW]; omega)⟩
  | bytesCat m n =>
      cases hSub : atomicBytesTbl ℓ X25519Pt w (.bytesCat m n) with
      | none => simp [atomicBytesTbl] at hSub
      | some io =>
        have hFull : compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) (.bytesCat m n) = some io :=
          hop1Keygen_fullTbl_eq_compMFTbl ℓ w _ _
            (hop1Keygen_orR (by simp [InlineTbl.orElse, compMFTbl0, compLitAllTbl]; rfl)
              (hop1Keygen_orR rfl (hop1Keygen_orL hSub)))
        dsimp only [hop1EMF, compFullEMF, inlineE, Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
        rw [hFull]
        have hb := atomicBytesTbl_bnd ℓ X25519Pt w hN15 hwN (compSz ℓ X25519Pt w) (compSz_bytes_ge ℓ X25519Pt w)
        have hEqIo : io = Computational.Proofs.WordRAM.Compile.InlineBytesOps.catOp w
            (Computational.Proofs.WordRAM.Compile.InlineBytesOps.bytesCatSpec ℓ X25519Pt m n) := by
          simp [atomicBytesTbl] at hSub
          exact hSub.symm
        subst hEqIo
        exact ⟨fun la => hb.len_le _ _ hSub la, fun ga la ra La hA => genW_mono_L
          (genW_cat hN15 hwN ga la ra La hA) (by dsimp only [hop1KeygenOpW]; omega)⟩
  | bytesLit m v =>
      dsimp only [hop1EMF, compFullEMF, inlineE,
        Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
      have hLit : ∀ cap (io : InlineOp (atomicPureOps ℓ X25519Pt) (.bytesLit m v)),
          atomicLitTbl ℓ X25519Pt w cap (.bytesLit m v) = some io →
          compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) (.bytesLit m v) = some io →
          (∀ la, (hop1EMF ℓ w).opLen (.bytesLit m v) la ≤ la + hop1KeygenOpLen (.bytesLit m v)) ∧
          (∀ ga la ra La, GenW N ga la ra La →
            GenW N ((hop1EMF ℓ w).op (.bytesLit m v) ga la)
              ((hop1EMF ℓ w).opLen (.bytesLit m v) la)
              ((hop1EMF ℓ w).opReq (.bytesLit m v) ra)
              (hop1KeygenOpW (.bytesLit m v) + La)) := by
        intro cap io hSub hFull
        dsimp only [hop1EMF, compFullEMF, inlineE,
          Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE]
        rw [hFull]
        have hb := Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.atomicLitTbl_opSize_bounds
          ℓ X25519Pt w cap hw hN15 (.bytesLit m v) io hSub
        have hsz : (atomicPureOps ℓ X25519Pt).opSize (.bytesLit m v) =
            (AtomicPureOp.bytesLit m v).opSize := rfl
        exact ⟨fun la => by have := hb.2.1 la; dsimp only [hop1KeygenOpLen]; omega,
          fun ga la ra La hA => genW_mono_L (hb.2.2 ga la ra La hA)
            (by dsimp only [hop1KeygenOpW]; omega)⟩
      have h0 : compMFTbl0 ℓ X25519Pt w (.bytesLit m v) = none := rfl
      cases h1 : atomicLitTbl ℓ X25519Pt w compLitK (.bytesLit m v) with
      | some io =>
        exact hLit compLitK io h1 (hop1Keygen_fullTbl_eq_compMFTbl ℓ w _ _
          (hop1Keygen_orL (hop1Keygen_orR h0 (hop1Keygen_orL h1))))
      | none =>
        have hMF : compMFTbl ℓ X25519Pt w (.bytesLit m v) = none := by
          simp only [compMFTbl, compLitAllTbl, compMFTblX, InlineTbl.orElse, h0, h1]
          rfl
        cases h2 : atomicLitTbl ℓ X25519Pt w compOpSizeCap (.bytesLit m v) with
        | some io =>
          exact hLit compOpSizeCap io h2 (by simp only [compFullTbl, compBaseMFTbl, InlineTbl.orElse, hMF, h2])
        | none =>
          have hFull : compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w) (.bytesLit m v) = none := by
            simp only [compFullTbl, compBaseMFTbl, InlineTbl.orElse, hMF, h2, hop1ExtraTbl,
              reduceCtorEq, ↓reduceDIte]
          rw [hFull]
          have hLoopW := loopBase_extWOp (atomicPureOps ℓ X25519Pt) (N := N) hN15 hop1KeygenOpW
          exact ⟨fun la => by show la ≤ la + (14 + (AtomicPureOp.bytesLit m v).opSize); omega,
            fun ga la ra La hA => hLoopW.op (.bytesLit m v) ga la ra La hA⟩
  | _ => exact hFallbackOp _

private theorem hop1EMF_keygen_opLen_and_extWOp_27 (ℓ w : ℕ) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hℓ : ℓ < 10 ^ 6) :
    (∀ o la, (hop1EMF ℓ w).opLen o la ≤ la + hop1KeygenOpLen o) ∧
    ExtWOp (2 ^ 27) hop1KeygenOpW (hop1EMF ℓ w) := by
  have h9ell193 : 9 * ℓ + 2 ≤ 2 ^ 193 := by omega
  have hEW27 := hop1EMF_extWOp_27 ℓ w hw hw192 hℓ
  have hSub := hop1Keygen_sub_len_and_genW ℓ w (2 ^ 27) hw hw192 (by norm_num)
    (hw192.trans (by norm_num))
    (fun o' => ⟨hop1EMF_opLen_le ℓ w hw hw192 h9ell193 o', hEW27.op o'⟩)
  have hLoopW := loopBase_extWOp (atomicPureOps ℓ X25519Pt) (N := 2 ^ 27) (by norm_num) hop1KeygenOpW
  exact ⟨fun o la => (hSub o).1 la,
    ⟨hLoopW.findB, hLoopW.anyB, hLoopW.mapB, hLoopW.foldrB, fun o => (hSub o).2⟩⟩

end TightKeygenOpBounds

/-! ## §2. `.sample`-Aware Tight Lengths, `N = 2 ^ 27` Wide-Bit Bounds, & Static Evaluation -/

section TightSampAndEval

private def tightCompLenSamp {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (opL : O.Op → ℕ) (tagL : I.Tag → ℕ) (sampL : ℕ) :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Comp O I Γ t → ℕ
  | _, _, .ret e => tightExprLen opL e
  | _, _, .bind c k =>
      tightCompLenSamp opL tagL sampL c + tightCompLenSamp opL tagL sampL k + 6
  | _, _, .ite b c d =>
      tightExprLen opL b + tightCompLenSamp opL tagL sampL c + tightCompLenSamp opL tagL sampL d + 6
  | _, _, .caseOpt e n s =>
      tightExprLen opL e + tightCompLenSamp opL tagL sampL n + tightCompLenSamp opL tagL sampL s + 21
  | _, _, .caseSum e l r =>
      tightExprLen opL e + tightCompLenSamp opL tagL sampL l + tightCompLenSamp opL tagL sampL r + 39
  | _, _, .sample _ e => tightExprLen opL e + sampL
  | _, _, .query g e => tightExprLen opL e + tagL g
  | _, _, .iter _ e b => tightExprLen opL e + tightCompLenSamp opL tagL sampL b + 28
  | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
      tightExprLen opL e + tightCompLenSamp opL tagL sampL b + 52
  | _, _, .consumeFirstM _ l p mk =>
      tightExprLen opL l + tightCompLenSamp opL tagL sampL p + tightExprLen opL mk + 104
  | _, _, .foldM _ l z f =>
      tightExprLen opL l + tightExprLen opL z + tightCompLenSamp opL tagL sampL f + 47

private def compSampCount {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} : {Γ : List (Ty S₀)} → {t : Ty S₀} → Comp O I Γ t → ℕ
  | _, _, .ret _ | _, _, .query _ _ => 0
  | _, _, .sample _ _ => 1
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      compSampCount c + compSampCount k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b
  | _, _, .mapM _ _ b | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      compSampCount b

private def tightCompLenSampSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (opL : O.Op → ℕ) (tagL : I.Tag → ℕ) (sampL : ℕ) : AstCostSpec S O I where
  cVar := 6; cUnit := 4; cBool := 4; cNat := fun _ => 4; cOp := opL
  cNot := 8; cFst := 9; cSnd := 9; cInl := 16; cInr := 16; cSome := 16; cLen := 5; cTconst := 13
  cNone := 4; cNil := 11; cMulK := fun _ => 8; cDivK := fun _ => 8; cModK := fun _ => 8
  cAdd := 10; cSub := 10; cLt := 11; cEqN := 15; cAnd := 10; cPair := 18; cCons := 28; cTake := 19
  cTget := 26; cLetE := 6; cAppendL := fun _ => 37; cFindB := fun _ => 49; cAnyB := fun _ => 52
  cMapB := fun _ => 52; cIte := 6; cCaseOpt := 21; cCaseSum := 39; cTset := 52; cFoldrB := fun _ => 38
  cRet := 0; cBind := 6; cCIte := 6; cCCaseOpt := 21; cCCaseSum := 39
  cSample := fun _ => sampL; cQuery := tagL
  cIter := fun _ => 28; cFindM := fun _ => 52; cAnyM := fun _ => 52; cMapM := fun _ => 52
  cConsumeFirstM := fun _ => 104; cFoldM := fun _ => 47

private theorem astExprM_tightCompLenSampSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (opL : O.Op → ℕ) (tagL : I.Tag → ℕ) (sampL : ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      astExprM (tightCompLenSampSpec I opL tagL sampL) e = tightExprLen opL e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a | _, _, .mulK _ a | _, _, .divK _ a
  | _, _, .modK _ a => by
      dsimp only [astExprM, tightExprLen]
      rw [astExprM_tightCompLenSampSpec I opL tagL sampL a]
      dsimp only [tightCompLenSampSpec]
      omega
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      dsimp only [astExprM, tightExprLen]
      rw [astExprM_tightCompLenSampSpec I opL tagL sampL a,
        astExprM_tightCompLenSampSpec I opL tagL sampL b]
      dsimp only [tightCompLenSampSpec]
      omega
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => by
      dsimp only [astExprM, tightExprLen]
      rw [astExprM_tightCompLenSampSpec I opL tagL sampL c,
        astExprM_tightCompLenSampSpec I opL tagL sampL a,
        astExprM_tightCompLenSampSpec I opL tagL sampL b]
      dsimp only [tightCompLenSampSpec]
      omega

private theorem astCompM_tightCompLenSampSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (opL : O.Op → ℕ) (tagL : I.Tag → ℕ) (sampL : ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      astCompM (tightCompLenSampSpec I opL tagL sampL) c = tightCompLenSamp opL tagL sampL c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => by
      dsimp only [astCompM, tightCompLenSamp]
      rw [astExprM_tightCompLenSampSpec I opL tagL sampL e]
      dsimp only [tightCompLenSampSpec]
      omega
  | _, _, .bind c k => by
      dsimp only [astCompM, tightCompLenSamp]
      rw [astCompM_tightCompLenSampSpec I opL tagL sampL c,
        astCompM_tightCompLenSampSpec I opL tagL sampL k]
      dsimp only [tightCompLenSampSpec]
      omega
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [astCompM, tightCompLenSamp]
      rw [astExprM_tightCompLenSampSpec I opL tagL sampL b,
        astCompM_tightCompLenSampSpec I opL tagL sampL c,
        astCompM_tightCompLenSampSpec I opL tagL sampL d]
      dsimp only [tightCompLenSampSpec]
      omega
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [astCompM, tightCompLenSamp]
      rw [astExprM_tightCompLenSampSpec I opL tagL sampL e,
        astCompM_tightCompLenSampSpec I opL tagL sampL b]
      dsimp only [tightCompLenSampSpec]
      omega
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [astCompM, tightCompLenSamp]
      rw [astExprM_tightCompLenSampSpec I opL tagL sampL l,
        astCompM_tightCompLenSampSpec I opL tagL sampL p,
        astExprM_tightCompLenSampSpec I opL tagL sampL mk]
      dsimp only [tightCompLenSampSpec]
      omega
  | _, _, .foldM _ l z f => by
      dsimp only [astCompM, tightCompLenSamp]
      rw [astExprM_tightCompLenSampSpec I opL tagL sampL l,
        astExprM_tightCompLenSampSpec I opL tagL sampL z,
        astCompM_tightCompLenSampSpec I opL tagL sampL f]
      dsimp only [tightCompLenSampSpec]
      omega

private theorem exprLen_hop1EMF_keygen_le {ℓ w : ℕ} (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hℓ : ℓ < 10 ^ 6) :
    ∀ {Γ : List (Ty (atomicSig ℓ X25519Pt))} {t : Ty (atomicSig ℓ X25519Pt)}
      (e : Expr (atomicPureOps ℓ X25519Pt) Γ t),
      exprLen (hop1EMF ℓ w) e ≤ tightExprLen hop1KeygenOpLen e := by
  have hop := (hop1EMF_keygen_opLen_and_extWOp_27 ℓ w hw hw192 hℓ).1
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact le_rfl
  | op o a ih =>
    have := hop o (exprLen (hop1EMF ℓ w) a)
    dsimp only [exprLen, tightExprLen]
    omega
  | findB _ _ _ ih1 ih2 =>
    dsimp only [tightExprLen]
    change exprLen (hop1EMF ℓ w) _ + exprLen (hop1EMF ℓ w) _ + 49 ≤ _
    omega
  | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 =>
    dsimp only [tightExprLen]
    change exprLen (hop1EMF ℓ w) _ + exprLen (hop1EMF ℓ w) _ + 52 ≤ _
    omega
  | foldrB _ _ _ _ ih1 ih2 ih3 =>
    dsimp only [tightExprLen]
    change exprLen (hop1EMF ℓ w) _ + exprLen (hop1EMF ℓ w) _ + exprLen (hop1EMF ℓ w) _ + 38 ≤ _
    omega
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | tget _ _ ih1 ih2 | letE _ _ ih1 ih2
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | tset _ _ _ ih1 ih2 ih3 =>
    dsimp only [exprLen, tightExprLen]
    omega

private theorem compLen_hop1Keygen_le {S : Setup} {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) :
    let hw0 := hwPos hwWin
    let sc := adapterSampCodeR S ℓ w hw0
    let qc := cliHop1QueryCodeTotal S ℓ w hw0 (hwFour hwWin) (18 * ℓ + 2 ^ 26)
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) sc qc
    ∀ {Γ : List (Ty (atomicSig ℓ X25519Pt))} {t : Ty (atomicSig ℓ X25519Pt)}
      (cm : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w hw0) Γ t),
      QueriesIn (@hop1ActiveTag S ℓ w hw0) cm →
      compLen E EC cm ≤ tightCompLenSamp hop1KeygenOpLen hop1TagLen 81 cm := by
  intro hw0 sc qc E EC
  have hE : ∀ {Γ' t'} (e : Expr (atomicPureOps ℓ X25519Pt) Γ' t'),
      exprLen E e ≤ tightExprLen hop1KeygenOpLen e :=
    fun e => exprLen_hop1EMF_keygen_le hwWin.1 hwWin.2 hℓ e
  have hscL : SampL 75 sc := atomicSampCodeR_L (by have := hwWin.1; omega) le_rfl rfl
  intro Γ t cm hQ
  induction cm with
  | ret e => exact hE e
  | bind c k ihc ihk =>
    have := ihc hQ.1
    have := ihk hQ.2
    change compLen E EC c + compLen E EC k + 6 ≤ _
    dsimp only [tightCompLenSamp]
    omega
  | ite b c d ihc ihd =>
    have := hE b
    have := ihc hQ.1
    have := ihd hQ.2
    change exprLen E b + 4 + (compLen E EC d + 2 + compLen E EC c) ≤ _
    dsimp only [tightCompLenSamp]
    omega
  | caseOpt e n s ihn ihs =>
    have := hE e
    have := ihn hQ.1
    have := ihs hQ.2
    change exprLen E e + 4 + (compLen E EC n + 2 + (9 + compLen E EC s + 6)) ≤ _
    dsimp only [tightCompLenSamp]
    omega
  | caseSum e l r ihl ihr =>
    have := hE e
    have := ihl hQ.1
    have := ihr hQ.2
    change exprLen E e + 7 + (9 + compLen E EC l + 6 + 2 + (9 + compLen E EC r + 6)) ≤ _
    dsimp only [tightCompLenSamp]
    omega
  | sample s e =>
    have := hE e
    have := hscL.len_le s
    change exprLen E e + sc.lS s + 6 ≤ tightExprLen hop1KeygenOpLen e + 81
    omega
  | query g e =>
    have := hE e
    have hq := cliHop1QueryCodeTotal_lQ_eq S ℓ w hw0 (hwFour hwWin) (18 * ℓ + 2 ^ 26) g hQ
    change exprLen E e + (cliHop1QueryCodeTotal S ℓ w hw0 (hwFour hwWin) (18 * ℓ + 2 ^ 26)).lQ g + 6 ≤
      tightExprLen hop1KeygenOpLen e + hop1TagLen g
    omega
  | iter _ e b ih =>
    have := hE e
    have := ih hQ
    change exprLen E e + compLen E EC b + 28 ≤ _
    dsimp only [tightCompLenSamp]
    omega
  | findM K e b ih =>
    have := hE e
    have := ih hQ
    show findMLen K (exprLen E e) (compLen E EC b) ≤ _
    unfold findMLen
    dsimp only [tightCompLenSamp]
    omega
  | anyM K e b ih =>
    have := hE e
    have := ih hQ
    show anyMLen K (exprLen E e) (compLen E EC b) ≤ _
    unfold anyMLen
    dsimp only [tightCompLenSamp]
    omega
  | mapM _ e b ih =>
    have := hE e
    have := ih hQ
    change exprLen E e + compLen E EC b + 52 ≤ _
    dsimp only [tightCompLenSamp]
    omega
  | consumeFirstM K l p mk ih =>
    have := hE l
    have := hE mk
    have := ih hQ
    have := consumeFirstMLen_le (C := 104) (by decide) K (exprLen E l) (compLen E EC p) (exprLen E mk)
    change Computational.Proofs.WordRAM.Compile.CompConsumeFirst.consumeFirstMLen K
        (exprLen E l) (compLen E EC p) (exprLen E mk) ≤ _
    dsimp only [tightCompLenSamp]
    omega
  | foldM _ l z f ih =>
    have := hE l
    have := hE z
    have := ih hQ
    change exprLen E l + exprLen E z + compLen E EC f + 47 ≤ _
    dsimp only [tightCompLenSamp]
    omega

private theorem genW_codePrim_L {N : ℕ} (hN : 15 ≤ N) {gE gP : Gen} {lE rE La lP rP Lp : ℕ}
    (hE : GenW N gE lE rE La) (hP : GenW N gP lP rP Lp) :
    GenW N (codePrim gE lE gP) (lE + lP + 6) (max 3 (max (rE + 1) (rP + 2))) (La + Lp) := by
  intro offs dst o ho hd hl
  obtain ⟨h1, h2⟩ := hE offs (dst + 1) o ho (by omega) (by omega)
  obtain ⟨h3, h4⟩ := hP ((dst + 1) :: offs) (dst + 2) (o + lE)
    (offs_cons (by omega) ho) (by omega) (by omega)
  have eF := wideSum_of_smallP hN
    (sp_copyFin (N := N) (k := dst + 2) (dst := dst) (by omega) (by omega))
  simp only [codePrim, List.length_append, wideSum_append, eF, copyFin_length]
  exact ⟨by omega, by omega⟩

private def dummySampCodeKeygen {S : Sig} {ι : Type} {T : OracleSpec ι} (I : Iface S T) :
    SampCode I where
  gS _ _ dst _ := storeSlot Computational.Proofs.WordRAM.Compile.Phase.regX
    Computational.Proofs.WordRAM.Compile.QueryG.regD dst
  lS _ := 3; rS _ := 1; XS _ _ := 0

private theorem dummySampCodeKeygen_W {S : Sig} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    {N : ℕ} : SampW N (dummySampCodeKeygen I) where
  primW _ _ _ _ _ hd _ := ⟨rfl, sp_storeSlot_regX (by omega)⟩

private theorem compileComp_genW_op_samp {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {N w sampW : ℕ} {opW : O.Op → ℕ}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (hN : 15 ≤ N) (hw : w ≤ N) (hE : ExtWOp N opW E) (hQ : QueryW N qc)
    (hSW : ∀ s, GenW N (sc.gS s) (sc.lS s) (sc.rS s) sampW) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      GenW N (compileComp w E (concreteExtCodeC sc qc) cm)
        (compLen E (concreteExtCodeC sc qc) cm)
        (compReq E (concreteExtCodeC sc qc) cm)
        (compLitW cm + compOpW opW cm + sampW * compSampCount cm) := by
  have hC := concreteExtCodeC_extWC (O := O) (dummySampCodeKeygen I) qc hN
    (dummySampCodeKeygen_W I) hQ
  intro Γ t cm
  induction cm with
  | ret e =>
      exact genW_mono_L (compileExpr_genW_op E hN hw hE e)
        (by simp only [compLitW, compOpW, compSampCount]; omega)
  | bind _ _ ihc ihk =>
      exact genW_mono_L (genW_let hN ihc ihk)
        (by simp only [compLitW, compOpW, compSampCount, Nat.mul_add]; omega)
  | ite b _ _ ihc ihd =>
      exact genW_mono_L (hC.ite _ _ _ _ _ _ _ _ _ _ _ _ (compileExpr_genW_op E hN hw hE b) ihc ihd)
        (by simp only [compLitW, compOpW, compSampCount, Nat.mul_add]; omega)
  | caseOpt e _ _ ihn ihs =>
      exact genW_mono_L (hC.caseOpt _ _ _ _ _ _ _ _ _ _ _ _ (compileExpr_genW_op E hN hw hE e) ihn ihs)
        (by simp only [compLitW, compOpW, compSampCount, Nat.mul_add]; omega)
  | caseSum e _ _ ihl ihr =>
      exact genW_mono_L (hC.caseSum _ _ _ _ _ _ _ _ _ _ _ _ (compileExpr_genW_op E hN hw hE e) ihl ihr)
        (by simp only [compLitW, compOpW, compSampCount, Nat.mul_add]; omega)
  | sample s e =>
      exact genW_mono_L (genW_codePrim_L hN (compileExpr_genW_op E hN hw hE e) (hSW s))
        (by simp only [compLitW, compOpW, compSampCount]; omega)
  | query g e =>
      exact genW_mono_L (hC.query g _ _ _ _ (compileExpr_genW_op E hN hw hE e))
        (by simp only [compLitW, compOpW, compSampCount]; omega)
  | iter n e _ ih =>
      exact genW_mono_L (hC.iter n _ _ _ _ _ _ _ _ (compileExpr_genW_op E hN hw hE e) ih)
        (by simp only [compLitW, compOpW, compSampCount]; omega)
  | findM K l _ ih =>
      exact genW_mono_L (hC.findM K _ _ _ _ _ _ _ _ (compileExpr_genW_op E hN hw hE l) ih)
        (by simp only [compLitW, compOpW, compSampCount]; omega)
  | anyM K l _ ih =>
      exact genW_mono_L (hC.anyM K _ _ _ _ _ _ _ _ (compileExpr_genW_op E hN hw hE l) ih)
        (by simp only [compLitW, compOpW, compSampCount]; omega)
  | mapM K l _ ih =>
      exact genW_mono_L (hC.mapM K _ _ _ _ _ _ _ _ (compileExpr_genW_op E hN hw hE l) ih)
        (by simp only [compLitW, compOpW, compSampCount]; omega)
  | consumeFirstM K l _ mk ih =>
      exact genW_mono_L (hC.consumeFirstM K _ _ _ _ _ _ _ _ _ _ _ _
        (compileExpr_genW_op E hN hw hE l) ih (compileExpr_genW_op E hN hw hE mk))
        (by simp only [compLitW, compOpW, compSampCount]; omega)
  | foldM K l z _ ih =>
      exact genW_mono_L (hC.foldM K _ _ _ _ _ _ _ _ _ _ _ _
        (compileExpr_genW_op E hN hw hE l) (compileExpr_genW_op E hN hw hE z) ih)
        (by simp only [compLitW, compOpW, compSampCount]; omega)

private theorem genW_adapterSampCodeR_27 (S : Setup) {ℓ w : ℕ} (hwWin : RAMWordWindow w) :
    let hw0 := hwPos hwWin
    let sc := adapterSampCodeR S ℓ w hw0
    ∀ s, GenW (2 ^ 27) (sc.gS s) (sc.lS s) (sc.rS s) 29250 := by
  intro hw0 sc s offs dst o ho hd hl
  have hCap : wordCap w ≤ 2 ^ 193 := by
    unfold wordCap
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hwWin.2
    have : (2 : ℕ) ^ 192 ≤ 2 ^ 193 := by norm_num
    omega
  have hW193 : SampW (2 ^ 193) sc := atomicSampCodeR_W hw0 (by norm_num) hCap (by norm_num) rfl
  have hL75 : SampL 75 sc := atomicSampCodeR_L (by have := hwWin.1; omega) le_rfl rfl
  have h27_193 : (2 : ℕ) ^ 27 ≤ 2 ^ 193 := by norm_num
  obtain ⟨hlen, hsp⟩ := hW193.primW s offs dst o (fun k hk => (ho k hk).trans h27_193)
    (hd.trans h27_193) (hl.trans h27_193)
  have hws := wideSum_le_of_smallP (N₀ := 2 ^ 27) (by norm_num : 15 ≤ (2 : ℕ) ^ 193) hsp
  have h193 : natFieldBits (2 ^ 193) = 390 := by simpa using natFieldBits_two_pow 193
  have hsl : sc.lS s ≤ 75 := by
    have := hL75.len_le s
    omega
  exact ⟨hlen, by rw [hlen, h193] at hws; omega⟩

private def e2eKeygenOpL (ℓ : ℕ) : (e2eAdapterOps ℓ x25519DecT x25519EncT).Op → ℕ
  | .inl o => hop1KeygenOpLen (ιPureOp o)
  | .inr _ => 0

private def e2eKeygenOpW (ℓ : ℕ) : (e2eAdapterOps ℓ x25519DecT x25519EncT).Op → ℕ
  | .inl o => hop1KeygenOpW (ιPureOp o)
  | .inr _ => 0

private def trivIface (S₀ : Sig) : Iface S₀ (OracleSpec.emptySpec.{0}) where
  fwdU _ := pure ⟨0, Nat.succ_pos _⟩
  uCost := 0
  Tag := Empty; dom := Empty.elim; cod := Empty.elim
  enc := fun e => nomatch e; dec := fun e => nomatch e; qCost := Empty.elim
  smp := _root_.ReductionDsl.Samplers.empty

private theorem astExprM_rename_kg {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (sp : AstCostSpec S₀ O I) :
    ∀ {Γ Δ : List (Ty S₀)} (ρ : ∀ {t}, _root_.ReductionDsl.Var Γ t → _root_.ReductionDsl.Var Δ t)
      {t : Ty S₀} (e : Expr O Γ t), astExprM sp (e.rename ρ) = astExprM sp e
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _
  | _, _, _, _, .nat _ | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, ρ, _, .op _ a | _, _, ρ, _, .not a | _, _, ρ, _, .fst a | _, _, ρ, _, .snd a
  | _, _, ρ, _, .inl a | _, _, ρ, _, .inr a | _, _, ρ, _, .some a | _, _, ρ, _, .len a
  | _, _, ρ, _, .tconst a | _, _, ρ, _, .mulK _ a | _, _, ρ, _, .divK _ a
  | _, _, ρ, _, .modK _ a => by
    dsimp only [Expr.rename, astExprM]
    rw [astExprM_rename_kg sp ρ a]
  | _, _, ρ, _, .add a b | _, _, ρ, _, .sub a b | _, _, ρ, _, .lt a b | _, _, ρ, _, .eqN a b
  | _, _, ρ, _, .and a b | _, _, ρ, _, .pair a b | _, _, ρ, _, .cons a b | _, _, ρ, _, .take a b
  | _, _, ρ, _, .tget a b | _, _, ρ, _, .appendL _ a b => by
      dsimp only [Expr.rename, astExprM]
      rw [astExprM_rename_kg sp ρ a, astExprM_rename_kg sp ρ b]
  | _, _, ρ, _, .letE a b | _, _, ρ, _, .findB _ a b | _, _, ρ, _, .anyB _ a b
  | _, _, ρ, _, .mapB _ a b => by
      dsimp only [Expr.rename, astExprM]
      rw [astExprM_rename_kg sp ρ a, astExprM_rename_kg sp _ b]
  | _, _, ρ, _, .ite c a b | _, _, ρ, _, .tset c a b => by
      dsimp only [Expr.rename, astExprM]
      rw [astExprM_rename_kg sp ρ c, astExprM_rename_kg sp ρ a, astExprM_rename_kg sp ρ b]
  | _, _, ρ, _, .caseOpt e n s => by
      dsimp only [Expr.rename, astExprM]
      rw [astExprM_rename_kg sp ρ e, astExprM_rename_kg sp ρ n, astExprM_rename_kg sp _ s]
  | _, _, ρ, _, .caseSum e l r => by
      dsimp only [Expr.rename, astExprM]
      rw [astExprM_rename_kg sp ρ e, astExprM_rename_kg sp _ l, astExprM_rename_kg sp _ r]
  | _, _, ρ, _, .foldrB _ e init step => by
      dsimp only [Expr.rename, astExprM]
      rw [astExprM_rename_kg sp ρ e, astExprM_rename_kg sp ρ init, astExprM_rename_kg sp _ step]

private theorem tightExprLen_rename_eq {S₀ : Sig} {O : Ops S₀} (opL : O.Op → ℕ)
    {Γ Δ : List (Ty S₀)} (ρ : ∀ {t}, _root_.ReductionDsl.Var Γ t → _root_.ReductionDsl.Var Δ t)
    {t : Ty S₀} (e : Expr O Γ t) : tightExprLen opL (e.rename ρ) = tightExprLen opL e := by
  have h1 := astExprM_tightCompLenSampSpec (trivIface.{0} S₀) opL (fun _ => 0) 0 (e.rename ρ)
  have h2 := astExprM_tightCompLenSampSpec (trivIface.{0} S₀) opL (fun _ => 0) 0 e
  rw [← h1, ← h2]
  exact astExprM_rename_kg _ ρ e

private theorem exprOpW_rename_eq {S₀ : Sig} {O : Ops S₀} (opW : O.Op → ℕ)
    {Γ Δ : List (Ty S₀)} (ρ : ∀ {t}, _root_.ReductionDsl.Var Γ t → _root_.ReductionDsl.Var Δ t)
    {t : Ty S₀} (e : Expr O Γ t) : exprOpW opW (e.rename ρ) = exprOpW opW e := by
  have h1 := astExprM_compOpWSpec (trivIface.{0} S₀) opW (e.rename ρ)
  have h2 := astExprM_compOpWSpec (trivIface.{0} S₀) opW e
  rw [← h1, ← h2]
  exact astExprM_rename_kg _ ρ e

private theorem exprLitW_rename_eq {S₀ : Sig} {O : Ops S₀}
    {Γ Δ : List (Ty S₀)} (ρ : ∀ {t}, _root_.ReductionDsl.Var Γ t → _root_.ReductionDsl.Var Δ t)
    {t : Ty S₀} (e : Expr O Γ t) : exprLitW (e.rename ρ) = exprLitW e := by
  have h1 := astExprM_compLitWSpec (trivIface.{0} S₀) (e.rename ρ)
  have h2 := astExprM_compLitWSpec (trivIface.{0} S₀) e
  rw [← h1, ← h2]
  exact astExprM_rename_kg _ ρ e

private theorem e2eTagL_bounds_local (S : Setup) (ℓ : ℕ) :
    e2eTagL S ℓ .ki = 10800 ∧ e2eTagL S ℓ .ctl = 862 ∧ e2eTagL S ℓ .tr = 393 ∧
    e2eTagL S ℓ .ch = 433 ∧ e2eTagL S ℓ .dl ≤ 594 ∧ e2eTagL S ℓ .ij ≤ 594 ∧
    e2eTagL S ℓ .cr = 196 := by
  have hki : (adapterIfaceHom S ℓ X25519Pt).fTag .ki = .ki := by
    have h := (adapterIfaceHom S ℓ X25519Pt).qCod_eq .ki
    cases hg : (adapterIfaceHom S ℓ X25519Pt).fTag .ki <;> rw [hg] at h
    all_goals simp [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapTy] at h
  have hctl : (adapterIfaceHom S ℓ X25519Pt).fTag .ctl = .ctl := by
    have h := (adapterIfaceHom S ℓ X25519Pt).qCod_eq .ctl
    cases hg : (adapterIfaceHom S ℓ X25519Pt).fTag .ctl <;> rw [hg] at h
    all_goals simp [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapTy] at h
  have htr : (adapterIfaceHom S ℓ X25519Pt).fTag .tr = .tr := by
    have hc := (adapterIfaceHom S ℓ X25519Pt).qCod_eq .tr
    have hd := (adapterIfaceHom S ℓ X25519Pt).qDom_eq .tr
    cases hg : (adapterIfaceHom S ℓ X25519Pt).fTag .tr <;> rw [hg] at hc hd
    case ch => simp [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapTy] at hd
    all_goals simp [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapTy,
      Computational.Proofs.E2E.Dsl.AtomicLiftDefs.ιSort] at hc
  have hch : (adapterIfaceHom S ℓ X25519Pt).fTag .ch = .ch := by
    have hc := (adapterIfaceHom S ℓ X25519Pt).qCod_eq .ch
    have hd := (adapterIfaceHom S ℓ X25519Pt).qDom_eq .ch
    cases hg : (adapterIfaceHom S ℓ X25519Pt).fTag .ch <;> rw [hg] at hc hd
    case tr => simp [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapTy] at hd
    all_goals simp [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapTy,
      Computational.Proofs.E2E.Dsl.AtomicLiftDefs.ιSort] at hc
  have hdl : e2eTagL S ℓ .dl ≤ 594 := by
    have hc := (adapterIfaceHom S ℓ X25519Pt).qCod_eq .dl
    dsimp only [e2eTagL, Function.comp_apply]
    cases hg : (adapterIfaceHom S ℓ X25519Pt).fTag .dl <;> rw [hg] at hc
    case dl => decide
    case ij => decide
    all_goals simp [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapTy] at hc
  have hij : e2eTagL S ℓ .ij ≤ 594 := by
    have hc := (adapterIfaceHom S ℓ X25519Pt).qCod_eq .ij
    dsimp only [e2eTagL, Function.comp_apply]
    cases hg : (adapterIfaceHom S ℓ X25519Pt).fTag .ij <;> rw [hg] at hc
    case dl => decide
    case ij => decide
    all_goals simp [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapTy] at hc
  have hcr : (adapterIfaceHom S ℓ X25519Pt).fTag .cr = .cr := by
    have h := (adapterIfaceHom S ℓ X25519Pt).qCod_eq .cr
    cases hg : (adapterIfaceHom S ℓ X25519Pt).fTag .cr <;> rw [hg] at h
    all_goals simp [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapTy,
      Computational.Proofs.E2E.Dsl.AtomicLiftDefs.ιSort] at h
  exact ⟨by simp [e2eTagL, hki, hop1E2ETagLen], by simp [e2eTagL, hctl, hop1E2ETagLen],
    by simp [e2eTagL, htr, hop1E2ETagLen], by simp [e2eTagL, hch, hop1E2ETagLen],
    hdl, hij, by simp [e2eTagL, hcr, hop1E2ETagLen]⟩

private theorem keygen_translateKeyIndQDown_tight (S : Setup) (ℓ : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (kq : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.keyIndQT S)) :
    tightExprLen (e2eKeygenOpL ℓ) (translateKeyIndQDownExpr kq) ≤ tightExprLen (e2eKeygenOpL ℓ) kq + 5500 ∧
    exprOpW (e2eKeygenOpW ℓ) (translateKeyIndQDownExpr kq) ≤ exprOpW (e2eKeygenOpW ℓ) kq + 22000 ∧
    exprLitW (translateKeyIndQDownExpr kq) = exprLitW kq := by
  simp only [translateKeyIndQDownExpr, shiftBundleDownExpr, shiftHdrDownExpr, shiftPu32DownExpr,
    adapterPureOp, tightExprLen, exprOpW, exprLitW, e2eKeygenOpL, e2eKeygenOpW, ιPureOp,
    hop1KeygenOpLen, hop1KeygenOpW, hop1OpLen, hop1OpW, Expr.v0]
  exact ⟨by omega, by omega, by omega⟩

private theorem keygen_translateKeyIndRUp_tight (ℓ : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (kr : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ CryptoVerification.E2E.Costed.keyIndRT) :
    tightExprLen (e2eKeygenOpL ℓ) (translateKeyIndRUpExpr kr) ≤ tightExprLen (e2eKeygenOpL ℓ) kr + 11500 ∧
    exprOpW (e2eKeygenOpW ℓ) (translateKeyIndRUpExpr kr) ≤ exprOpW (e2eKeygenOpW ℓ) kr + 42000 ∧
    exprLitW (translateKeyIndRUpExpr kr) ≤ exprLitW kr + 1500 := by
  have hbits : bits 0 = 1 ∧ bits 1 = 1 ∧ bits 3 = 2 ∧ bits 8 = 4 ∧
      bits 31 = 5 ∧ bits 32 = 6 ∧ bits 64 = 7 := by decide
  simp only [translateKeyIndRUpExpr, clampScalar25519Expr, byteAt32ToNatExpr, natToByte1Expr,
    byte1ToNatE, shiftBundleUpExpr, shiftHdrUpExpr, shiftPu32UpExpr, adapterPureOp, tightExprLen,
    exprOpW, exprLitW, e2eKeygenOpL, e2eKeygenOpW, ιPureOp, hop1KeygenOpLen, hop1KeygenOpW,
    hop1OpLen, hop1OpW, AtomicPureOp.opSize, List.length_cons, List.length_nil,
    hbits.1, hbits.2.1, hbits.2.2.1, hbits.2.2.2.1, hbits.2.2.2.2.1, hbits.2.2.2.2.2.1,
    hbits.2.2.2.2.2.2, Expr.v0, Expr.v1]
  exact ⟨by omega, by omega, by omega⟩

private theorem keygen_stepBaseMirror_tight (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (drvMirrorKeygenTy S ℓ))
    (kq : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.keyIndQT S))
    (kr : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ CryptoVerification.E2E.Costed.keyIndRT) :
    tightExprLen (e2eKeygenOpL ℓ) (stepBaseMirrorKeygenNonInitExpr S b drv kq kr) ≤
      tightExprLen (e2eKeygenOpL ℓ) drv + tightExprLen (e2eKeygenOpL ℓ) kq +
        tightExprLen (e2eKeygenOpL ℓ) kr + 4000 ∧
    exprOpW (e2eKeygenOpW ℓ) (stepBaseMirrorKeygenNonInitExpr S b drv kq kr) =
      exprOpW (e2eKeygenOpW ℓ) drv + exprOpW (e2eKeygenOpW ℓ) kq + exprOpW (e2eKeygenOpW ℓ) kr ∧
    exprLitW (stepBaseMirrorKeygenNonInitExpr S b drv kq kr) ≤
      exprLitW drv + exprLitW kq + exprLitW kr +
        2 * bits (M_spk_on S b) + 2 * bits (M_opk_on S b) + 4 * bits (M_send_on S b) + 20 := by
  simp only [stepBaseMirrorKeygenNonInitExpr, tightExprLen, exprOpW, exprLitW,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
  exact ⟨by omega, by omega, by omega⟩

private theorem keygen_guardPromote_tight (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    {Γ₀ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ₀ (drvMirrorKeygenTy S ℓ))
    (sid : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ₀ (CryptoVerification.E2E.Costed.sidT S)) :
    tightExprLen (e2eKeygenOpL ℓ) (guardPromoteKeygenExpr S b drv sid) ≤
      tightExprLen (e2eKeygenOpL ℓ) drv + tightExprLen (e2eKeygenOpL ℓ) sid + 8500 ∧
    exprOpW (e2eKeygenOpW ℓ) (guardPromoteKeygenExpr S b drv sid) ≤
      exprOpW (e2eKeygenOpW ℓ) drv + exprOpW (e2eKeygenOpW ℓ) sid + 20000 ∧
    exprLitW (guardPromoteKeygenExpr S b drv sid) ≤
      exprLitW drv + exprLitW sid +
        6 * bits (M_id_on S b) + 2 * bits (M_spk_on S b) + 2 * bits (M_opk_on S b) +
        2 * bits (M_send_on S b) + 120 := by
  simp only [guardPromoteKeygenExpr, sidEqExpr, initRegIdExpr, sidInitPrinExpr,
    shiftHdrUpExpr, shiftPu32UpExpr, adapterPureOp,
    tightExprLen_rename_eq, exprOpW_rename_eq, exprLitW_rename_eq,
    tightExprLen, exprOpW, exprLitW,
    e2eKeygenOpL, e2eKeygenOpW, ιPureOp, hop1KeygenOpLen, hop1KeygenOpW, hop1OpLen, hop1OpW,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]
  exact ⟨by omega, by omega, by omega⟩

private theorem cliAdapterHop1KeygenProg_tight_bounds {S : Setup} (hS : SetupFits32 S) (ℓ : ℕ)
    (b : QueryBudget) {qStart : ℕ} (hq192 : qStart < 2 ^ 192) :
    let R_prog := cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT
    tightCompLenSamp (e2eKeygenOpL ℓ) (e2eTagL S ℓ) 81 R_prog.init ≤ 300 ∧
    tightCompLenSamp (e2eKeygenOpL ℓ) (e2eTagL S ℓ) 81 R_prog.handle ≤ 140000 ∧
    tightCompLenSamp (e2eKeygenOpL ℓ) (e2eTagL S ℓ) 81 R_prog.finish ≤ 50 ∧
    compOpW (e2eKeygenOpW ℓ) R_prog.init + compOpW (e2eKeygenOpW ℓ) R_prog.handle +
      compOpW (e2eKeygenOpW ℓ) R_prog.finish ≤ 220000 ∧
    compLitW R_prog.init + compLitW R_prog.handle + compLitW R_prog.finish ≤ 15000 ∧
    compSampCount R_prog.init = 0 ∧ compSampCount R_prog.handle = 1 ∧
    compSampCount R_prog.finish = 0 := by
  intro R_prog
  obtain ⟨htKi, htCtl, htTr, htCh, htDl, htIj, htCr⟩ := e2eTagL_bounds_local S ℓ
  obtain ⟨hId, hRecv, hOpk, _, hSOpk, hSNo⟩ := hS
  have hSpkTot : S.N_spk_tot ≤ 2 ^ 64 :=
    le_trans (Nat.mul_le_mul hId hRecv) (by norm_num)
  have hOpkTot : S.N_opk_tot ≤ 2 ^ 96 :=
    le_trans (Nat.mul_le_mul hSpkTot hOpk) (by norm_num)
  have hSendTot : S.N_send_tot ≤ 2 ^ 65 := by
    unfold Setup.N_send_tot Setup.N_send_opk_tot Setup.N_send_no_opk_tot
    rw [← Nat.mul_add]
    exact le_trans (Nat.mul_le_mul hId (Nat.add_le_add hSOpk hSNo)) (by norm_num)
  have hbPow : ∀ k, bits (2 ^ k) = k + 1 := fun k => by rw [bits, Nat.log_pow (by decide : 1 < 2)]
  have hbId : bits (M_id_on S b) ≤ 33 :=
    (Computational.Proofs.ReductionDsl.SizeBudgetBridge.bits_mono
      (le_trans (Nat.min_le_right _ _) hId)).trans (by rw [hbPow])
  have hbSpk : bits (M_spk_on S b) ≤ 65 :=
    (Computational.Proofs.ReductionDsl.SizeBudgetBridge.bits_mono
      (le_trans (Nat.min_le_right _ _) hSpkTot)).trans (by rw [hbPow])
  have hbOpk : bits (M_opk_on S b) ≤ 97 :=
    (Computational.Proofs.ReductionDsl.SizeBudgetBridge.bits_mono
      (le_trans (Nat.min_le_right _ _) hOpkTot)).trans (by rw [hbPow])
  have hbSend : bits (M_send_on S b) ≤ 66 :=
    (Computational.Proofs.ReductionDsl.SizeBudgetBridge.bits_mono
      (le_trans (Nat.min_le_right _ _) hSendTot)).trans (by rw [hbPow])
  have hbq : bits qStart ≤ 192 := by
    by_cases h0 : qStart = 0
    · subst h0
      decide
    · unfold bits
      have := (Nat.log_lt_iff_lt_pow (by decide) h0).mpr hq192
      omega
  have hb0 : bits 0 = 1 := by decide
  have hbCap : bits stdinCapBytes = 21 := by
    unfold stdinCapBytes bits
    rw [show (1 <<< 20 : ℕ) = 2 ^ 20 by norm_num, Nat.log_pow (by decide : 1 < 2)]
  have hKiCtl :
      tightCompLenSamp (e2eKeygenOpL ℓ) (e2eTagL S ℓ) 81 (cliAdapterKiOrCtlArmHop1Keygen S ℓ b x25519DecT x25519EncT) ≤
        86500 ∧
      compOpW (e2eKeygenOpW ℓ) (cliAdapterKiOrCtlArmHop1Keygen S ℓ b x25519DecT x25519EncT) ≤ 175000 ∧
      compLitW (cliAdapterKiOrCtlArmHop1Keygen S ℓ b x25519DecT x25519EncT) ≤ 6000 ∧
      compSampCount (cliAdapterKiOrCtlArmHop1Keygen S ℓ b x25519DecT x25519EncT) = 1 := by
    have hbK : bits 1 = 1 ∧ bits 2 = 2 ∧ bits 3 = 2 ∧ bits 256 = 9 := by decide
    let stTy := Computational.Proofs.LibsignalCli.Keygen.Hop1FixA.cliAdapterKeygenStateTy S ℓ
    let qTy := (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q
    let baseΓ : List (Ty (e2eSig ℓ)) :=
      [.sum (CryptoVerification.E2E.Costed.keyIndQT S) (CryptoVerification.E2E.Costed.sidT S), stTy, qTy]
    let krTail2 : Ty (e2eSig ℓ) :=
      .sum (CryptoVerification.E2E.Costed.PB 32)
        (.sum (.prod (CryptoVerification.E2E.Costed.PB 32) (CryptoVerification.E2E.Costed.PB 32))
          (.sum CryptoVerification.E2E.Costed.bundleT (.sum CryptoVerification.E2E.Costed.hdrT
            (.sum (.prod CryptoVerification.E2E.Costed.drKeyT CryptoVerification.E2E.Costed.hdrT)
              (.sum .unit (.sum CryptoVerification.E2E.Costed.drKeyT
                (.sum CryptoVerification.E2E.Costed.dhSecretsT (CryptoVerification.E2E.Costed.PB 32))))))))
    let krTail1 : Ty (e2eSig ℓ) :=
      .sum (.prod (CryptoVerification.E2E.Costed.PB 32) (CryptoVerification.E2E.Costed.PB 32)) krTail2
    let kqTail1 : Ty (e2eSig ℓ) :=
      .sum (CryptoVerification.E2E.Costed.FinT S.N_id)
      (.sum (.prod (CryptoVerification.E2E.Costed.FinT S.N_id) (CryptoVerification.E2E.Costed.FinT S.N_recv))
      (.sum (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
          (.prod (CryptoVerification.E2E.Costed.FinT S.N_recv) (CryptoVerification.E2E.Costed.FinT S.N_opk)))
      (.sum (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
          (.prod (CryptoVerification.E2E.Costed.FinT S.N_send_opk) CryptoVerification.E2E.Costed.bundleT))
      (.sum (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
          (.prod (CryptoVerification.E2E.Costed.FinT S.N_send_no_opk) CryptoVerification.E2E.Costed.bundleT))
      (.sum (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
          (.prod (CryptoVerification.E2E.Costed.FinT S.N_recv)
            (.prod (CryptoVerification.E2E.Costed.FinT S.N_opk) CryptoVerification.E2E.Costed.hdrT)))
      (.sum (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
          (.prod (CryptoVerification.E2E.Costed.FinT S.N_recv)
            (.prod (CryptoVerification.E2E.Costed.FinT S.N_no_opk) CryptoVerification.E2E.Costed.hdrT)))
      (.sum (CryptoVerification.E2E.Costed.sidT S) (.sum (CryptoVerification.E2E.Costed.PB 192)
      (.sum .unit (.sum (CryptoVerification.E2E.Costed.sidT S) (.sum (CryptoVerification.E2E.Costed.PB 32)
            (.prod (CryptoVerification.E2E.Costed.FinT S.N_id) (CryptoVerification.E2E.Costed.FinT S.N_recv)))))))))))))
    let Γkq := kqTail1 :: CryptoVerification.E2E.Costed.keyIndQT S :: baseΓ
    have hr1 := keygen_translateKeyIndRUp_tight ℓ (Γ := krTail2 :: krTail1 :: CryptoVerification.E2E.Costed.keyIndRT ::
      CryptoVerification.E2E.Costed.FinT S.N_id :: CryptoVerification.E2E.Costed.keyIndQT S :: baseΓ) .v2
    have hq1 := keygen_translateKeyIndQDown_tight S ℓ (Γ := Γkq) (.inr .v0)
    have hr2 := keygen_translateKeyIndRUp_tight ℓ (Γ := CryptoVerification.E2E.Costed.keyIndRT :: Γkq) .v0
    have hq2 := keygen_translateKeyIndQDown_tight S ℓ (Γ := CryptoVerification.E2E.Costed.keyIndRT :: Γkq) (.inr .v1)
    have hm := keygen_stepBaseMirror_tight S ℓ b (Γ := CryptoVerification.E2E.Costed.keyIndRT :: Γkq)
      (.snd (.snd .v4)) (translateKeyIndQDownExpr (.inr .v1)) .v0
    have hg := keygen_guardPromote_tight S ℓ b (Γ₀ :=
      .nat :: .opt .nat :: CryptoVerification.E2E.Costed.sidT S :: baseΓ)
      (.snd (.snd .v4)) .v2
    simp only [cliAdapterKiOrCtlArmHop1Keygen, isRoQueryExpr, isUninitGenOpkExpr, cliQuery,
      bv256LowU32Expr, byteAt32ToNatExpr, byte1ToNatE, adapterPureOp,
      Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface, e2eAdapterIface,
      tightExprLen_rename_eq, exprOpW_rename_eq, exprLitW_rename_eq, tightCompLenSamp, tightExprLen,
      compOpW, exprOpW, compLitW, exprLitW, compSampCount, e2eKeygenOpL, e2eKeygenOpW, ιPureOp,
      hop1KeygenOpLen, hop1KeygenOpW, hop1OpLen, hop1OpW, AtomicPureOp.opSize, List.length_cons,
      List.length_nil, hb0, hbK.1, hbK.2.1, hbK.2.2.1, hbK.2.2.2, htKi, htCtl,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5] at hr1 hq1 hr2 hq2 hm hg ⊢
    exact ⟨by omega, by omega, by omega, trivial⟩
  have hTr : tightCompLenSamp (e2eKeygenOpL ℓ) (e2eTagL S ℓ) 81 (cliAdapterTrArmKeygen S ℓ x25519DecT x25519EncT) ≤
    3000 ∧
      compOpW (e2eKeygenOpW ℓ) (cliAdapterTrArmKeygen S ℓ x25519DecT x25519EncT) ≤ 1200 ∧
      compLitW (cliAdapterTrArmKeygen S ℓ x25519DecT x25519EncT) ≤ 100 ∧
      compSampCount (cliAdapterTrArmKeygen S ℓ x25519DecT x25519EncT) = 0 := by
    simp only [cliAdapterTrArmKeygen, cliQuery,
      Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface, e2eAdapterIface,
      adapterNoneSmRespExpr, adapterPureOp, tightCompLenSamp, tightExprLen, compOpW, exprOpW,
      compLitW, exprLitW, compSampCount, e2eKeygenOpL, e2eKeygenOpW, ιPureOp, hop1KeygenOpLen,
      hop1KeygenOpW, hop1OpLen, hop1OpW, htTr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
    exact ⟨by omega, by omega, by omega, trivial⟩
  have hCh : tightCompLenSamp (e2eKeygenOpL ℓ) (e2eTagL S ℓ) 81 (cliAdapterChArmKeygen S ℓ x25519DecT x25519EncT) ≤
    3000 ∧
      compOpW (e2eKeygenOpW ℓ) (cliAdapterChArmKeygen S ℓ x25519DecT x25519EncT) ≤ 1200 ∧
      compLitW (cliAdapterChArmKeygen S ℓ x25519DecT x25519EncT) ≤ 100 ∧
      compSampCount (cliAdapterChArmKeygen S ℓ x25519DecT x25519EncT) = 0 := by
    simp only [cliAdapterChArmKeygen, cliQuery,
      Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface, e2eAdapterIface,
      adapterNoneSmRespExpr, adapterPureOp, tightCompLenSamp, tightExprLen, compOpW, exprOpW,
      compLitW, exprLitW, compSampCount, e2eKeygenOpL, e2eKeygenOpW, ιPureOp, hop1KeygenOpLen,
      hop1KeygenOpW, hop1OpLen, hop1OpW, htCh, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v5, Expr.v6]
    exact ⟨by omega, by omega, by omega, trivial⟩
  have hDl : tightCompLenSamp (e2eKeygenOpL ℓ) (e2eTagL S ℓ) 81 (cliAdapterDlArmKeygen S ℓ x25519DecT x25519EncT) ≤
    15000 ∧
      compOpW (e2eKeygenOpW ℓ) (cliAdapterDlArmKeygen S ℓ x25519DecT x25519EncT) ≤ 13000 ∧
      compLitW (cliAdapterDlArmKeygen S ℓ x25519DecT x25519EncT) ≤ 1000 ∧
      compSampCount (cliAdapterDlArmKeygen S ℓ x25519DecT x25519EncT) = 0 := by
    simp only [cliAdapterDlArmKeygen, cliBobUpdateStateKeygenExpr, cliAliceUpdateStateKeygenExpr,
      isEmptyBytesExpr, cliQuery, Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface,
      e2eAdapterIface, adapterNoneSmRespExpr, adapterPureOp, Expr.rename, tightCompLenSamp, tightExprLen,
      compOpW, exprOpW, compLitW, exprLitW, compSampCount, e2eKeygenOpL, e2eKeygenOpW, ιPureOp,
      hop1KeygenOpLen, hop1KeygenOpW, hop1OpLen, hop1OpW, hb0,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
    exact ⟨by omega, by omega, by omega, trivial⟩
  have hIj : tightCompLenSamp (e2eKeygenOpL ℓ) (e2eTagL S ℓ) 81 (cliAdapterIjArmKeygen S ℓ x25519DecT x25519EncT) ≤
    25000 ∧
      compOpW (e2eKeygenOpW ℓ) (cliAdapterIjArmKeygen S ℓ x25519DecT x25519EncT) ≤ 12000 ∧
      compLitW (cliAdapterIjArmKeygen S ℓ x25519DecT x25519EncT) ≤ 1500 ∧
      compSampCount (cliAdapterIjArmKeygen S ℓ x25519DecT x25519EncT) = 0 := by
    simp only [cliAdapterIjArmKeygen, cliAliceUpdateStateKeygenExpr, isEmptyBytesExpr, capOkBytesExpr,
      cliQuery, Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface, e2eAdapterIface,
      adapterNoneSmRespExpr, adapterPureOp, tightCompLenSamp, tightExprLen, compOpW, exprOpW,
      compLitW, exprLitW, compSampCount, e2eKeygenOpL, e2eKeygenOpW, ιPureOp, hop1KeygenOpLen,
      hop1KeygenOpW, hop1OpLen, hop1OpW, hb0, hbCap,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
    exact ⟨by omega, by omega, by omega, trivial⟩
  have hSm : tightCompLenSamp (e2eKeygenOpL ℓ) (e2eTagL S ℓ) 81 (cliAdapterSmDispatchKeygen S ℓ x25519DecT x25519EncT) ≤
    52000 ∧
      compOpW (e2eKeygenOpW ℓ) (cliAdapterSmDispatchKeygen S ℓ x25519DecT x25519EncT) ≤ 28000 ∧
      compLitW (cliAdapterSmDispatchKeygen S ℓ x25519DecT x25519EncT) ≤ 3000 ∧
      compSampCount (cliAdapterSmDispatchKeygen S ℓ x25519DecT x25519EncT) = 0 := by
    simp only [cliAdapterSmDispatchKeygen, adapterCrArm, adapterNoneSmRespExpr, adapterPureOp,
      tightCompLenSamp, tightExprLen, compOpW, exprOpW, compLitW, exprLitW, compSampCount,
      e2eKeygenOpL, e2eKeygenOpW, ιPureOp, hop1KeygenOpLen, hop1KeygenOpW, hop1OpLen, hop1OpW,
      htCr, Expr.v0, Expr.v1, Expr.v2, Expr.v4, Expr.v5]
    exact ⟨by omega, by omega, by omega, by omega⟩
  simp only [R_prog, cliAdapterHop1KeygenProg, cliAdapterHop1KeygenHandle, adapterNoneSmRespExpr,
    tightCompLenSamp, tightExprLen, compOpW, exprOpW, compLitW, exprLitW, compSampCount,
    Expr.v0, Expr.v1]
  exact ⟨by omega, by omega, by omega, by omega, by omega, trivial, by omega, trivial⟩

end TightSampAndEval

/-! ## §2b. Universal `.sample`-Aware `AstCostSpec` Transport, `PlainProg`, & Tight `compQW` -/

section TightTransportAndReloc

private def pullSpecWithOpQSamp {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {To : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T To)
    (tbl : OpQTbl O To) (sp : AstCostSpec S O (withOpQ I Emb tbl (noStbl I))) :
    AstCostSpec S O I :=
  { sp with cSample := fun s => sp.cSample s, cQuery := fun g => sp.cQuery (.inr (.inr g)) }

private theorem astExprM_pullWithOpQSamp {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {To : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T To)
    (tbl : OpQTbl O To) (sp : AstCostSpec S O (withOpQ I Emb tbl (noStbl I))) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      astExprM sp e = astExprM (pullSpecWithOpQSamp I Emb tbl sp) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a | _, _, .mulK _ a | _, _, .divK _ a
  | _, _, .modK _ a => by
    dsimp only [astExprM]
    rw [astExprM_pullWithOpQSamp I Emb tbl sp a]
    rfl
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      dsimp only [astExprM]
      rw [astExprM_pullWithOpQSamp I Emb tbl sp a, astExprM_pullWithOpQSamp I Emb tbl sp b]
      rfl
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => by
      dsimp only [astExprM]
      rw [astExprM_pullWithOpQSamp I Emb tbl sp c, astExprM_pullWithOpQSamp I Emb tbl sp a,
        astExprM_pullWithOpQSamp I Emb tbl sp b]; rfl

private theorem astCompM_liftC_of_untabled_noStbl {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {To : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T To)
    (tbl : OpQTbl O To) (sp : AstCostSpec S O (withOpQ I Emb tbl (noStbl I))) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), CompOps (fun o => tbl o = none) c →
      astCompM sp (liftC I Emb tbl (noStbl I) c) = astCompM (pullSpecWithOpQSamp I Emb tbl sp) c
  | _, _, .ret e, ho => by
      simp only [liftC, liftE_eq_ret_of_exprOps Emb tbl (noStbl I) e ho, astCompM]
      rw [astExprM_pullWithOpQSamp I Emb tbl sp e]
      rfl
  | _, _, .sample s e, ho => by
      have hs : (noStbl (T' := To) I s).isSome = false := rfl
      simp only [liftC, hs, qFree_of_exprOps tbl e ho, Bool.false_eq_true, ↓reduceIte, astCompM]
      exact congrArg (sp.cSample s + ·) (astExprM_pullWithOpQSamp I Emb tbl sp e)
  | _, _, .query g e, ho => by
      simp only [liftC, qFree_of_exprOps tbl e ho, ↓reduceIte, astCompM]
      exact congrArg (sp.cQuery _ + ·) (astExprM_pullWithOpQSamp I Emb tbl sp e)
  | _, _, .bind c k, ho => by
      dsimp only [liftC, astCompM]
      rw [astCompM_liftC_of_untabled_noStbl I Emb tbl sp c ho.1,
        astCompM_liftC_of_untabled_noStbl I Emb tbl sp k ho.2]; rfl
  | _, _, .ite b c d, ho | _, _, .caseOpt b c d, ho | _, _, .caseSum b c d, ho => by
      simp only [liftC, qFree_of_exprOps tbl b ho.1, ↓reduceIte, astCompM]
      rw [astExprM_pullWithOpQSamp I Emb tbl sp b,
        astCompM_liftC_of_untabled_noStbl I Emb tbl sp c ho.2.1,
        astCompM_liftC_of_untabled_noStbl I Emb tbl sp d ho.2.2]; rfl
  | _, _, .iter _ e b, ho | _, _, .findM _ e b, ho | _, _, .anyM _ e b, ho
  | _, _, .mapM _ e b, ho => by
      simp only [liftC, qFree_of_exprOps tbl e ho.1, ↓reduceIte, astCompM]
      rw [astExprM_pullWithOpQSamp I Emb tbl sp e,
        astCompM_liftC_of_untabled_noStbl I Emb tbl sp b ho.2]; rfl
  | _, _, .consumeFirstM _ l p mk, ho => by
      simp only [liftC, qFree_of_exprOps tbl l ho.1, qFree_of_exprOps tbl mk ho.2.2,
        Bool.and_self, ↓reduceIte, astCompM]
      rw [astExprM_pullWithOpQSamp I Emb tbl sp l,
        astCompM_liftC_of_untabled_noStbl I Emb tbl sp p ho.2.1,
        astExprM_pullWithOpQSamp I Emb tbl sp mk]; rfl
  | _, _, .foldM _ l z f, ho => by
      simp only [liftC, qFree_of_exprOps tbl l ho.1, qFree_of_exprOps tbl z ho.2.1,
        Bool.and_self, ↓reduceIte, astCompM]
      rw [astExprM_pullWithOpQSamp I Emb tbl sp l, astExprM_pullWithOpQSamp I Emb tbl sp z,
        astCompM_liftC_of_untabled_noStbl I Emb tbl sp f ho.2.2]; rfl

private theorem astExprM_congr_ops_kg {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {P : O.Op → Prop} (sp : AstCostSpec S O I)
    (fOp : O.Op → ℕ) (fSamp : I.smp.Samp → ℕ) (fQ : I.Tag → ℕ)
    (hOp : ∀ o, P o → fOp o = sp.cOp o) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), ExprOps P e →
      astExprM { sp with cOp := fOp, cSample := fSamp, cQuery := fQ } e = astExprM sp e
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .op o a, he => by
      dsimp only [astExprM]
      rw [hOp o he.1, astExprM_congr_ops_kg sp fOp fSamp fQ hOp a he.2]
  | _, _, .not a, he | _, _, .fst a, he | _, _, .snd a, he | _, _, .inl a, he | _, _, .inr a, he
  | _, _, .some a, he | _, _, .len a, he | _, _, .tconst a, he | _, _, .mulK _ a, he
  | _, _, .divK _ a, he | _, _, .modK _ a, he => by
      dsimp only [astExprM]
      rw [astExprM_congr_ops_kg sp fOp fSamp fQ hOp a he]
  | _, _, .add a b, he | _, _, .sub a b, he | _, _, .lt a b, he | _, _, .eqN a b, he
  | _, _, .and a b, he | _, _, .pair a b, he | _, _, .cons a b, he | _, _, .take a b, he
  | _, _, .tget a b, he | _, _, .letE a b, he | _, _, .appendL _ a b, he
  | _, _, .findB _ a b, he | _, _, .anyB _ a b, he | _, _, .mapB _ a b, he => by
      dsimp only [astExprM]
      rw [astExprM_congr_ops_kg sp fOp fSamp fQ hOp a he.1,
        astExprM_congr_ops_kg sp fOp fSamp fQ hOp b he.2]
  | _, _, .ite c a b, he | _, _, .caseOpt c a b, he | _, _, .caseSum c a b, he
  | _, _, .tset c a b, he | _, _, .foldrB _ c a b, he => by
      dsimp only [astExprM]
      rw [astExprM_congr_ops_kg sp fOp fSamp fQ hOp c he.1,
        astExprM_congr_ops_kg sp fOp fSamp fQ hOp a he.2.1,
        astExprM_congr_ops_kg sp fOp fSamp fQ hOp b he.2.2]

private theorem astCompM_congr_ops_samp_q {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {P : O.Op → Prop} {sp₁ sp₂ : AstCostSpec S O I}
    (hRest : sp₁ = { sp₂ with cOp := sp₁.cOp, cSample := sp₁.cSample, cQuery := sp₁.cQuery })
    (hOp : ∀ o, P o → sp₁.cOp o = sp₂.cOp o) (hS : ∀ s, sp₁.cSample s = sp₂.cSample s)
    (hQ : ∀ g, sp₁.cQuery g = sp₂.cQuery g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), CompOps P c →
      astCompM sp₁ c = astCompM sp₂ c := by
  rw [hRest]
  intro Γ t c
  induction c with
  | ret e =>
    intro ho
    dsimp only [astCompM]
    rw [astExprM_congr_ops_kg _ _ _ _ hOp e ho]
  | sample s e =>
    intro ho
    dsimp only [astCompM]
    rw [hS s, astExprM_congr_ops_kg _ _ _ _ hOp e ho]
  | query g e =>
    intro ho
    dsimp only [astCompM]
    rw [hQ g, astExprM_congr_ops_kg _ _ _ _ hOp e ho]
  | bind _ _ ih1 ih2 =>
    intro ho
    dsimp only [astCompM]
    rw [ih1 ho.1, ih2 ho.2]
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
      intro ho
      dsimp only [astCompM]
      rw [astExprM_congr_ops_kg _ _ _ _ hOp b ho.1, ih1 ho.2.1, ih2 ho.2.2]
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      intro ho
      dsimp only [astCompM]
      rw [astExprM_congr_ops_kg _ _ _ _ hOp e ho.1, ih ho.2]
  | consumeFirstM _ l _ mk ih =>
      intro ho
      dsimp only [astCompM]
      rw [astExprM_congr_ops_kg _ _ _ _ hOp l ho.1, ih ho.2.1,
        astExprM_congr_ops_kg _ _ _ _ hOp mk ho.2.2]
  | foldM _ l z _ ih =>
      intro ho
      dsimp only [astCompM]
      rw [astExprM_congr_ops_kg _ _ _ _ hOp l ho.1, astExprM_congr_ops_kg _ _ _ _ hOp z ho.2.1,
        ih ho.2.2]

private def compSampCountSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T) :
    AstCostSpec S O I where
  cSample := fun _ => 1

private theorem astExprM_zero_spec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (cS : I.smp.Samp → ℕ) (cQ : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      astExprM ({ ({} : AstCostSpec S O I) with cSample := cS, cQuery := cQ }) e = 0 := by
  intro Γ t e
  induction e <;> simp [astExprM, *]

private theorem astCompM_compSampCountSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      astCompM (compSampCountSpec (O := O) I) c = compSampCount c := by
  have he0 : ∀ {Γ t} (e : Expr O Γ t), astExprM (compSampCountSpec (O := O) I) e = 0 :=
    astExprM_zero_spec I (fun _ => 1) (fun _ => 0)
  intro Γ t c
  induction c <;> (simp only [astCompM, compSampCount, *]; (try rw [he0]); (try rw [he0]); simp [compSampCountSpec])

private def compQWSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (qW : I.Tag → ℕ) : AstCostSpec S O I where
  cQuery := qW

private theorem astCompM_compQWSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (qW : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      astCompM (compQWSpec (O := O) I qW) c = compQW qW c := by
  have he0 : ∀ {Γ t} (e : Expr O Γ t), astExprM (compQWSpec (O := O) I qW) e = 0 :=
    astExprM_zero_spec I (fun _ => 0) qW
  intro Γ t c
  induction c <;> (simp only [astCompM, compQW, *]; (try rw [he0]); (try rw [he0]); simp [compQWSpec])

private def unReSampSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (f : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn I)
    (sp : AstCostSpec S O (Computational.Proofs.WordRAM.Compile.ReSamp.reSampI I f)) :
    AstCostSpec S O I where
  cVar := sp.cVar; cUnit := sp.cUnit; cBool := sp.cBool; cNat := sp.cNat; cOp := sp.cOp
  cNot := sp.cNot; cFst := sp.cFst; cSnd := sp.cSnd; cInl := sp.cInl; cInr := sp.cInr
  cSome := sp.cSome; cLen := sp.cLen; cTconst := sp.cTconst; cNone := sp.cNone; cNil := sp.cNil
  cMulK := sp.cMulK; cDivK := sp.cDivK; cModK := sp.cModK; cAdd := sp.cAdd; cSub := sp.cSub
  cLt := sp.cLt; cEqN := sp.cEqN; cAnd := sp.cAnd; cPair := sp.cPair; cCons := sp.cCons
  cTake := sp.cTake; cTget := sp.cTget; cLetE := sp.cLetE; cAppendL := sp.cAppendL
  cFindB := sp.cFindB; cAnyB := sp.cAnyB; cMapB := sp.cMapB; cIte := sp.cIte
  cCaseOpt := sp.cCaseOpt; cCaseSum := sp.cCaseSum; cTset := sp.cTset; cFoldrB := sp.cFoldrB
  cRet := sp.cRet; cBind := sp.cBind; cCIte := sp.cCIte; cCCaseOpt := sp.cCCaseOpt
  cCCaseSum := sp.cCCaseSum; cSample := sp.cSample; cQuery := sp.cQuery; cIter := sp.cIter
  cFindM := sp.cFindM; cAnyM := sp.cAnyM; cMapM := sp.cMapM; cConsumeFirstM := sp.cConsumeFirstM
  cFoldM := sp.cFoldM

private theorem adapterChainKeygen_astCompM_eq (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    (R_prog : Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.CliToModelAdapterProgHonest
      S ℓ x25519DecT x25519EncT)
    (hOp :
      let R_at := mapCostedReduction (adapterOpsHom ℓ x25519DecT x25519EncT)
        (adapterIfaceHom S ℓ X25519Pt)
        (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterCodecHom S ℓ X25519Pt) R_prog
      CompOps IsInlOp R_at.init ∧ CompOps IsInlOp R_at.handle ∧ CompOps IsInlOp R_at.finish)
    (hOpP :
      CompOps (Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis.IsPureLeftOp ℓ) R_prog.init ∧
      CompOps (Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis.IsPureLeftOp ℓ) R_prog.handle ∧
      CompOps (Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis.IsPureLeftOp ℓ) R_prog.finish)
    (sp : AstCostSpec (atomicSig ℓ X25519Pt) (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w hw0))
    (sp0 : AstCostSpec (e2eSig ℓ) (e2eAdapterOps ℓ x25519DecT x25519EncT)
      (e2eAdapterIface S ℓ BHDRCtlQuery.startDR))
    (hRest : sp0 = { pullSpecHom (adapterOpsHom ℓ x25519DecT x25519EncT)
        (adapterIfaceHom S ℓ X25519Pt)
        (unReSampSpec (I := e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0)
          (pullSpecWithOpQSamp (e2eBhAdapterIfaceR S ℓ X25519Pt w hw0)
            (modelE ℓ X25519Pt (BhG S ℓ)) (modelAdapterTbl (BhG S ℓ) (adapterBaseMP ℓ))
            (pullSpecInlR (withOpQ (e2eBhAdapterIfaceR S ℓ X25519Pt w hw0)
              (modelE ℓ X25519Pt (BhG S ℓ)) (modelAdapterTbl (BhG S ℓ) (adapterBaseMP ℓ))
              (noStbl (e2eBhAdapterIfaceR S ℓ X25519Pt w hw0)))
              (adapterRest ℓ X25519Pt (BhG S ℓ)) (pullSpecInlOp sp)))) with
      cOp := sp0.cOp, cSample := sp0.cSample, cQuery := sp0.cQuery })
    (hOpEq : ∀ o, sp0.cOp (.inl o) = sp.cOp (ιPureOp o))
    (hSEq : ∀ s, sp0.cSample s = sp.cSample ((adapterIfaceHom S ℓ X25519Pt).fSamp s))
    (hQEq : ∀ g, sp0.cQuery g = sp.cQuery (.inl (.inr (.inr ((adapterIfaceHom S ℓ X25519Pt).fTag g))))) :
    let R_at := mapCostedReduction (adapterOpsHom ℓ x25519DecT x25519EncT)
      (adapterIfaceHom S ℓ X25519Pt)
      (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterCodecHom S ℓ X25519Pt) R_prog
    let P_sat := withAdapterCodecSat w (pureAdapterRedOf S ℓ (adapterBaseMP ℓ) w hw0 R_at)
    astCompM sp P_sat.init = astCompM sp0 R_prog.init ∧
    astCompM sp P_sat.handle = astCompM sp0 R_prog.handle ∧
    astCompM sp P_sat.finish = astCompM sp0 R_prog.finish := by
  intro R_at P_sat
  let I_r := e2eBhAdapterIfaceR S ℓ X25519Pt w hw0
  let Emb := modelE ℓ X25519Pt (BhG S ℓ)
  let Tbl := modelAdapterTbl (BhG S ℓ) (adapterBaseMP ℓ)
  let spAtR := pullSpecWithOpQSamp I_r Emb Tbl
    (pullSpecInlR (withOpQ I_r Emb Tbl (noStbl I_r)) (adapterRest ℓ X25519Pt (BhG S ℓ))
      (pullSpecInlOp (O₂ := _root_.ReductionDsl.atomicCurveCheckOps ℓ x25519DecT x25519EncT) sp))
  let spAt := unReSampSpec (I := e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0) spAtR
  have hStep : ∀ {Γ t} (c : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT)
      (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) Γ t)
      (hInl : CompOps IsInlOp (mapComp (adapterOpsHom ℓ x25519DecT x25519EncT)
        (adapterIfaceHom S ℓ X25519Pt) c))
      (hOpProg : CompOps (Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis.IsPureLeftOp ℓ) c)
      (hUn : CompOps IsInlOp (Comp.inlR (withOpQ I_r Emb Tbl (noStbl I_r))
        (adapterRest ℓ X25519Pt (BhG S ℓ))
        (liftC I_r Emb Tbl (noStbl I_r) (reSampC (I := e2eBhAdapterIface S ℓ X25519Pt)
          (atomicSampFn ℓ X25519Pt w hw0)
          (mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt) c))))),
      astCompM sp (compUnInl _ hUn) = astCompM sp0 c := by
    intro Γ t c hInl hOpProg hUn
    let c1 := mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt) c
    let c2 := reSampC (I := e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0) c1
    let c3 := liftC I_r Emb Tbl (noStbl I_r) c2
    have hReOp : CompOps IsInlOp c2 :=
      (Computational.Proofs.WordRAM.Compile.ReSamp.compOps_reSampC _ _ _).2 hInl
    have hNone : CompOps (fun o => Tbl o = none) c2 :=
      compOps_mono (fun o ho => by rcases o with _ | _ <;> [rfl; exact nomatch ho]) _ hReOp
    have h1 := astCompM_compUnInl sp _ hUn
    have h2 := astCompM_inlR (withOpQ I_r Emb Tbl (noStbl I_r)) (adapterRest ℓ X25519Pt (BhG S ℓ))
      (pullSpecInlOp (O₂ := _root_.ReductionDsl.atomicCurveCheckOps ℓ x25519DecT x25519EncT) sp) c3
    have h3 := astCompM_liftC_of_untabled_noStbl I_r Emb Tbl
      (pullSpecInlR (withOpQ I_r Emb Tbl (noStbl I_r)) (adapterRest ℓ X25519Pt (BhG S ℓ))
        (pullSpecInlOp (O₂ := _root_.ReductionDsl.atomicCurveCheckOps ℓ x25519DecT x25519EncT) sp)) c2 hNone
    have h4 := astCompM_reSampC spAt (atomicSampFn ℓ X25519Pt w hw0) c1
    have h5 := astCompM_mapComp (adapterOpsHom ℓ x25519DecT x25519EncT)
      (adapterIfaceHom S ℓ X25519Pt) spAt c
    have h6 : astCompM (pullSpecHom (adapterOpsHom ℓ x25519DecT x25519EncT)
        (adapterIfaceHom S ℓ X25519Pt) spAt) c = astCompM sp0 c :=
      (astCompM_congr_ops_samp_q hRest
        (fun o ho => by rcases o with o₁ | o₂; exact hOpEq o₁; exact nomatch ho)
        hSEq hQEq c hOpProg).symm
    exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))
  have hAtH : R_at.handle = mapComp (adapterOpsHom ℓ x25519DecT x25519EncT)
      (adapterIfaceHom S ℓ X25519Pt) R_prog.handle := by
    dsimp only [R_at, mapCostedReduction]
    exact castCompCtx_eq_self _ _ _
  refine ⟨hStep R_prog.init hOp.1 hOpP.1 _, ?_, hStep R_prog.finish hOp.2.2 hOpP.2.2 _⟩
  show astCompM sp (compUnInl _ _) = astCompM sp0 R_prog.handle
  dsimp only [Computational.Proofs.WordRAM.Session.LiftCompileJ.liftRestRed,
    Computational.Proofs.WordRAM.Compile.ReSamp.reSampR]
  generalize_proofs hUnH
  revert hUnH
  rw [hAtH]
  intro hUnH
  exact hStep R_prog.handle (by rw [← hAtH]; exact hOp.2.1) hOpP.2.1 hUnH

/-! ### Exact per-tag query/halt weights (`hop1TagQ_kg`) and `QueryCountsOK` -/

private theorem plainProg_app_kg {r : ℕ} {p q : RAMProgram r} (hp : PlainProg p) (hq : PlainProg q) :
    PlainProg (p ++ q) := plainProg_append.mpr ⟨hp, hq⟩

private theorem plainProg_cons_kg {r : ℕ} {i : RAMInstr r} {p : RAMProgram r}
    (hi : isPlainInstr i = true) (hp : PlainProg p) : PlainProg (i :: p) :=
  plainProg_cons.mpr ⟨hi, hp⟩

private theorem plainProg_iteC_kg {cnd : _root_.MainSecurity.RAMCond numRegs} {o : ℕ}
    {el th : ℕ → List (RAMInstr numRegs)}
    (hel : ∀ o', PlainProg (el o')) (hth : ∀ o', PlainProg (th o')) :
    PlainProg (Computational.Proofs.WordRAM.Compile.MacroWord.Ser.iteC cnd o el th) :=
  plainProg_cons_kg rfl (plainProg_app_kg (hel _) (plainProg_cons_kg rfl (hth _)))

private theorem plainProg_navCode_kg (π : List Bool) :
    PlainProg (Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navCode π) := by
  unfold Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navCode
    Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navSteps
  refine plainProg_cons_kg rfl ?_
  induction π with
  | nil => rfl
  | cons b tl ih =>
      simp only [List.flatMap_cons]
      exact plainProg_app_kg (by cases b <;> rfl) ih

private theorem plainProg_wrConstSeq_kg (lenR : Fin numRegs) (bs : List Bool) (o : ℕ) :
    PlainProg (Computational.Proofs.WordRAM.Native.SerI.wrConstSeq lenR bs o) := by
  induction bs generalizing o with
  | nil => rfl
  | cons b tl ih =>
      unfold Computational.Proofs.WordRAM.Native.SerI.wrConstSeq
      exact plainProg_app_kg (by cases b <;> rfl) (ih _)

private theorem plainProg_nserPrefixed_kg {S : Sig} {w : ℕ}
    {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs} {t : Ty S} {π : List Bool}
    (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (A : Computational.Proofs.WordRAM.Native.SerI.NSerI w enc lenR t π)
    (hA : ∀ o, PlainProg (A.code o)) (o : ℕ) :
    PlainProg ((Computational.Proofs.WordRAM.Native.SerI.nserPrefixed h13 pre A).code o) :=
  plainProg_app_kg (plainProg_wrConstSeq_kg lenR pre o) (hA _)

private theorem plainProg_nserBranch_kg {S : Sig} {w : ℕ}
    {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs} {t u : Ty S} {π : List Bool}
    (h13 : 13 ≤ lenR.val)
    (A : Computational.Proofs.WordRAM.Native.SerI.NSerI w enc lenR t (π ++ [true]))
    (B : Computational.Proofs.WordRAM.Native.SerI.NSerI w enc lenR u (π ++ [true]))
    (hA : ∀ o, PlainProg (A.code o)) (hB : ∀ o, PlainProg (B.code o)) (o : ℕ) :
    PlainProg ((Computational.Proofs.WordRAM.Native.PqPhaseLaySer.nserBranch h13 A B).code o) :=
  plainProg_app_kg (plainProg_navCode_kg π) (plainProg_cons_kg rfl (plainProg_iteC_kg hB hA))

private theorem plainProg_sessFlatSer_kg {S : Sig} [_root_.ReductionDsl.SigCodec S] {w : ℕ}
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (ht : Computational.Proofs.WordRAM.Native.SessQuerySer.tyFlat t = true)
      (π : List Bool) (o : ℕ),
      PlainProg ((Computational.Proofs.WordRAM.Native.SessQuerySer.flatSer (w := w) h13 t ht π).code o) := by
  intro t
  induction t with
  | base _ | bool | nat =>
    intro _ π _
    exact plainProg_app_kg (plainProg_navCode_kg π) (plainProg_cons_kg rfl rfl)
  | unit =>
    intro _ _ _
    rfl
  | opt t iht =>
      intro ht π _
      exact plainProg_app_kg (plainProg_navCode_kg π) (plainProg_iteC_kg
        (fun _ => plainProg_app_kg rfl (iht ht (π ++ [false]) _)) (fun _ => rfl))
  | prod t u iht ihu =>
      intro ht π o
      exact plainProg_app_kg (iht (Bool.and_eq_true_iff.1 ht).1 (π ++ [false]) o)
        (ihu (Bool.and_eq_true_iff.1 ht).2 (π ++ [true]) _)
  | sum t u iht ihu =>
      intro ht π _
      exact plainProg_app_kg (plainProg_navCode_kg π) (plainProg_cons_kg rfl (plainProg_iteC_kg
        (fun _ => plainProg_app_kg rfl (ihu (Bool.and_eq_true_iff.1 ht).2 (π ++ [true]) _))
        (fun _ => plainProg_app_kg rfl (iht (Bool.and_eq_true_iff.1 ht).1 (π ++ [true]) _))))
  | list _ | tbl _ =>
    intro ht _ _
    exact Bool.noConfusion ht

private theorem plainProg_sidChalSer_kg {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (S : Setup) (w : ℕ)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre π : List Bool) (o : ℕ) :
    PlainProg ((Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.sidChalSer
      (ℓ := ℓ) (Pt := Pt) S w h13 pre π).code o) := by
  unfold Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.sidChalSer
  repeat
    refine plainProg_nserBranch_kg h13 _ _
      (plainProg_nserPrefixed_kg h13 _ _ (plainProg_sessFlatSer_kg h13 _ _ _)) (fun _ => ?_) _
  exact plainProg_nserPrefixed_kg h13 _ _ (plainProg_sessFlatSer_kg h13 _ _ _) _

private theorem plainProg_keyIndChalSer_kg {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (S : Setup) (w : ℕ)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (o : ℕ) :
    PlainProg ((keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w h13 pre).code o) := by
  unfold keyIndChalSer
  repeat (
    refine plainProg_nserBranch_kg h13 _ _ (fun _ => ?_) (fun _ => ?_) _
    · first
      | exact plainProg_nserPrefixed_kg h13 _ _ (plainProg_sessFlatSer_kg h13 _ _ _) _
      | exact plainProg_sidChalSer_kg S w h13 _ _ _)
  exact plainProg_nserPrefixed_kg h13 _ _ (plainProg_sessFlatSer_kg h13 _ _ _) _

private theorem plainProg_ofNSerI_kg {S₀ : Sig} {w : ℕ}
    {enc : (b : S₀.Base) → S₀.den b → List Bool} {lenR : Fin numRegs} {t : Ty S₀} {π : List Bool}
    (A : Computational.Proofs.WordRAM.Native.SerI.NSerI w enc lenR t π)
    (hA : ∀ o, PlainProg (A.code o)) (o : ℕ) :
    PlainProg ((Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.NSerS.ofNSerI A).code o) :=
  hA o

private theorem plainProg_nserNat_kg {S : Sig} {w : ℕ}
    {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (π : List Bool) (o : ℕ) :
    PlainProg ((Computational.Proofs.WordRAM.Native.SerI.nserNat (S := S) (w := w) (enc := enc)
      h13 π).code o) := by
  unfold Computational.Proofs.WordRAM.Native.SerI.nserNat
  exact plainProg_app_kg (plainProg_navCode_kg π) (plainProg_cons_kg rfl rfl)

private theorem plainProg_cliSessIdxSer_kg {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ)
    (gS : _root_.ReductionDsl.E2ESessionTag) (o : ℕ) :
    PlainProg ((Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched.cliSessIdxSer
      (ℓ := ℓ) (Pt := Pt) w gS).code o) := by
  unfold Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched.cliSessIdxSer
    Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.nsersProd
  exact plainProg_app_kg
    (plainProg_ofNSerI_kg _ (plainProg_nserPrefixed_kg _ _ _ (plainProg_nserNat_kg _ _)) _)
    (plainProg_ofNSerI_kg _ (plainProg_nserPrefixed_kg _ _ _ (plainProg_sessFlatSer_kg _ _ _ _)) _)

private theorem plainProg_cpFrame_kg (fr : Computational.Proofs.WordRAM.Native.Layout.Frame) (o : ℕ) :
    PlainProg (Computational.Proofs.WordRAM.Native.Code.cpFrame fr o) := by
  induction fr generalizing o with
  | fixed _ | listFixed _ => rfl
  | seq _ _ ihf ihg =>
      unfold Computational.Proofs.WordRAM.Native.Code.cpFrame
      exact plainProg_app_kg (ihf o) (ihg _)

private theorem plainProg_ndes_kg {S : Sig} (w : ℕ)
    (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w)
    {t : Ty S} (L : Computational.Proofs.WordRAM.Native.Layout.Lay t)
    (hL : Computational.Proofs.WordRAM.Native.Des.LayW w L) (o : ℕ) :
    PlainProg ((Computational.Proofs.WordRAM.Native.Des.ndes w enc hw L hL).code o) := by
  refine Computational.Proofs.WordRAM.Native.Layout.Lay.rec
    (motive_1 := fun _ L => ∀ hL o,
      PlainProg ((Computational.Proofs.WordRAM.Native.Des.ndes w enc hw L hL).code o))
    (motive_2 := fun _ T => ∀ hT o,
      PlainProg ((Computational.Proofs.WordRAM.Native.Des.ntag w enc hw T hT).code o))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ fr _ _ => by
      dsimp only [Computational.Proofs.WordRAM.Native.Des.ndes,
        Computational.Proofs.WordRAM.Native.DesI.ndesBase, Computational.Proofs.WordRAM.Native.Code.rdBase]
      exact plainProg_app_kg (plainProg_cons_kg rfl (plainProg_app_kg (plainProg_cpFrame_kg fr _) rfl)) rfl)
    (fun _ ih hL _ => by
      dsimp only [Computational.Proofs.WordRAM.Native.Des.ndes,
        Computational.Proofs.WordRAM.Native.DesComb.ndesOpt, Computational.Proofs.WordRAM.Native.DesComb.ndesOptCode]
      exact plainProg_app_kg rfl (plainProg_iteC_kg
        (fun _ => plainProg_app_kg rfl (plainProg_app_kg (ih hL _) rfl)) (fun _ => rfl)))
    (fun _ _ ihL ihM hLM _ => by
      dsimp only [Computational.Proofs.WordRAM.Native.Des.ndes,
        Computational.Proofs.WordRAM.Native.DesComb.ndesSum, Computational.Proofs.WordRAM.Native.DesComb.ndesSumCode]
      exact plainProg_app_kg rfl (plainProg_iteC_kg
        (fun _ => plainProg_app_kg rfl (plainProg_app_kg (ihM hLM.2 _) rfl))
        (fun _ => plainProg_app_kg rfl (plainProg_app_kg (ihL hLM.1 _) rfl))))
    (fun _ _ ihL ihM hLM _ => by
      dsimp only [Computational.Proofs.WordRAM.Native.Des.ndes, Computational.Proofs.WordRAM.Native.DesComb.ndesProd]
      exact plainProg_app_kg rfl (plainProg_app_kg (ihL hLM.1 _)
        (plainProg_app_kg rfl (plainProg_app_kg (ihM hLM.2 _) rfl))))
    (fun _ ih hL _ => by
      dsimp only [Computational.Proofs.WordRAM.Native.Des.ndes,
        Computational.Proofs.WordRAM.Native.DesList.ndesList, Computational.Proofs.WordRAM.Native.DesList.ndesListCode]
      exact plainProg_app_kg rfl (plainProg_app_kg rfl (plainProg_cons_kg rfl
        (plainProg_app_kg rfl (plainProg_app_kg (ih hL _)
          (plainProg_app_kg rfl (plainProg_app_kg rfl (plainProg_cons_kg rfl rfl))))))))
    (fun _ ihT hT _ => by
      dsimp only [Computational.Proofs.WordRAM.Native.Des.ndes,
        Computational.Proofs.WordRAM.Native.DesTag.ndesTag, Computational.Proofs.WordRAM.Native.DesTag.ndesTagCode]
      exact plainProg_app_kg rfl (plainProg_app_kg rfl (ihT hT.2 _)))
    (fun _ ihL hL o => ihL hL o)
    (fun _ _ ihL ihT hLT _ => by
      dsimp only [Computational.Proofs.WordRAM.Native.Des.ntag,
        Computational.Proofs.WordRAM.Native.DesTag.ntagCons, Computational.Proofs.WordRAM.Native.DesTag.ntagConsCode]
      exact plainProg_iteC_kg
        (fun _ => plainProg_app_kg rfl (plainProg_app_kg (ihT hLT.2 _) rfl))
        (fun _ => plainProg_app_kg rfl (plainProg_app_kg (ihL hLT.1 _) rfl)))
    L hL o

private theorem plainProg_nwCode_kg {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} {L : Computational.Proofs.WordRAM.Native.Layout.Lay t}
    (D : Computational.Proofs.WordRAM.Native.DesI.NDesI w enc L)
    (inp off dstR : Fin numRegs) (o : ℕ) (hD : ∀ o', PlainProg (D.code o')) :
    PlainProg (Computational.Proofs.WordRAM.Native.DesFOKN.nwCode D inp off dstR o) := by
  unfold Computational.Proofs.WordRAM.Native.DesFOKN.nwCode
  exact plainProg_app_kg rfl (plainProg_app_kg (hD _) rfl)

private theorem plainProg_sLayKDesCode_kg (ℓ kPt w : ℕ) (Pt : Type) [BitCodec Pt] (hw : 0 < w)
    (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (o : ℕ) :
    PlainProg (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.sLayKDesCode
      ℓ kPt w Pt hw t h o) :=
  plainProg_nwCode_kg _ _ _ _ _ (plainProg_ndes_kg w _ hw _ _)

private theorem plainProg_keyIndRespDesCode_kg (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w)
    (o : ℕ) : PlainProg (keyIndRespDesCode ℓ w Pt hw4 o) :=
  plainProg_nwCode_kg _ _ _ _ _ (plainProg_ndes_kg w _ _ _ _)

private theorem plainProg_optBaseTailDesCode_kg (w o : ℕ) :
    PlainProg (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.optBaseTailDesCode w o) := by
  unfold Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.optBaseTailDesCode
  exact plainProg_app_kg rfl (plainProg_iteC_kg (fun _ => rfl) (fun _ => rfl))

private theorem plainProg_ctlClampDesCode_kg (ℓ w : ℕ) (hw0 : 0 < w) (o : ℕ) :
    PlainProg (Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal.ctlClampDesCode ℓ w hw0 o) := by
  unfold Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal.ctlClampDesCode
  exact plainProg_app_kg rfl
    (plainProg_iteC_kg (plainProg_sLayKDesCode_kg ℓ _ w X25519Pt hw0 _ _) (fun _ => rfl))

private theorem plainProg_rrClampDesCode_kg (ℓ w : ℕ) (hw0 : 0 < w) (o : ℕ) :
    PlainProg (Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal.rrClampDesCode ℓ w hw0 o) := by
  unfold Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal.rrClampDesCode
    Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal.rrCheckBody0
    Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal.rrSomeArm0
    Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal.rrAcceptedArm0
    Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal.rrInnerIte0
    Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal.rrChkNat0
  exact plainProg_app_kg
    (plainProg_app_kg (plainProg_app_kg (plainProg_app_kg rfl rfl)
      (plainProg_iteC_kg (fun _ => plainProg_app_kg rfl (plainProg_iteC_kg (fun _ =>
        plainProg_app_kg (plainProg_app_kg (plainProg_app_kg rfl rfl) rfl)
          (plainProg_iteC_kg (fun _ => plainProg_app_kg (plainProg_app_kg (plainProg_app_kg rfl rfl) rfl)
            (plainProg_iteC_kg (fun _ => rfl) (fun _ => rfl))) (fun _ => rfl))) (fun _ => rfl)))
        (fun _ => rfl))) rfl)
    (plainProg_iteC_kg (plainProg_sLayKDesCode_kg ℓ _ w X25519Pt hw0 _ _) (fun _ => rfl))

private theorem counts_codeQueryNS_zero_le_kg {stk lS lG : ℕ}
    {serC desC : ℕ → List (RAMInstr numRegs)} {cap : ℕ}
    (hS : ∀ o, PlainProg (serC o)) (hD : ∀ o, PlainProg (desC o))
    {offs : Computational.Proofs.WordRAM.Compile.Interface.Slots} {dst o : ℕ} :
    progQueryCount (codeQueryNS stk serC (zeroLenGuardBlk cap) desC lS lG offs dst o) ≤ 1 ∧
    progHaltCount (codeQueryNS stk serC (zeroLenGuardBlk cap) desC lS lG offs dst o) ≤ 1 ∧
    progMacroCount (codeQueryNS stk serC (zeroLenGuardBlk cap) desC lS lG offs dst o) ≤ 1 := by
  obtain ⟨s1, s2, s3⟩ := plainProg_counts_zero (hS (o + 6))
  obtain ⟨d1, d2, d3⟩ := plainProg_counts_zero (hD (o + 6 + lS + 1 + lG + 4))
  have hG : progQueryCount (zeroLenGuardBlk cap (o + 6 + lS + 1)) = 0 ∧
      progHaltCount (zeroLenGuardBlk cap (o + 6 + lS + 1)) = 1 ∧
      progMacroCount (zeroLenGuardBlk cap (o + 6 + lS + 1)) = 0 := ⟨rfl, rfl, rfl⟩
  obtain ⟨p1, p2, p3⟩ := plainProg_counts_zero (p := qSeg1S stk (offs.headD 0)) rfl
  obtain ⟨q1, q2, q3⟩ := plainProg_counts_zero (p := Computational.Proofs.WordRAM.Compile.QueryGN.qSeg3N) rfl
  obtain ⟨r1, r2, r3⟩ := plainProg_counts_zero (p := storeSlot
    Computational.Proofs.WordRAM.Compile.Phase.regX
    Computational.Proofs.WordRAM.Compile.QueryG.regD dst) rfl
  have hQ1 : ∀ a b c d : Fin numRegs,
      progQueryCount [RAMInstr.query (r := numRegs) a b c d] = 1 ∧
      progHaltCount [RAMInstr.query (r := numRegs) a b c d] = 0 ∧
      progMacroCount [RAMInstr.query (r := numRegs) a b c d] = 0 := fun _ _ _ _ => ⟨rfl, rfl, rfl⟩
  simp only [codeQueryNS, progQueryCount_append, progHaltCount_append, progMacroCount_append, hQ1]
  omega

private def hop1TagQ_kg {S : Setup} {ℓ w : ℕ} {hw0 : 0 < w} :
    (adapterCompileIfaceR S ℓ w hw0).Tag → ℕ
  | .inl (.inr (.inr _)) => 1
  | _ => 0

private theorem queryCountsOK_cliHop1QueryCodeTotal_tight_kg (S : Setup) (ℓ w : ℕ)
    (hw0 : 0 < w) (hw4 : 4 ≤ w) (capS : ℕ) :
    QueryCountsOK (cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS)
      (@hop1TagQ_kg S ℓ w hw0) (@hop1TagQ_kg S ℓ w hw0) (@hop1TagQ_kg S ℓ w hw0) := by
  have hNwS : ∀ {S' : Sig} {enc : (b : S'.Base) → S'.den b → List Bool} {lenR : Fin numRegs}
      {stk : ℕ} {t : Ty S'} (S0 : Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.NSerS w enc lenR stk t [])
      (src : Fin numRegs) (o : ℕ), (∀ o', PlainProg (S0.code o')) → PlainProg (nwSerCodeS S0 src o) :=
    fun _ _ _ hS => plainProg_app_kg rfl (plainProg_app_kg (hS _) rfl)
  have hAll : ∀ g offs dst o,
      progQueryCount ((cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS).gQ g offs dst o) ≤ hop1TagQ_kg g ∧
      progHaltCount ((cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS).gQ g offs dst o) ≤ hop1TagQ_kg g ∧
      progMacroCount ((cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS).gQ g offs dst o) ≤ hop1TagQ_kg g := by
    intro g offs dst o
    rcases g with (⟨_, _⟩ | (s | g0)) | _
    · dsimp only [cliHop1QueryCodeTotal, hop1TagQ_kg]
      obtain ⟨h1, h2, h3⟩ := plainProg_counts_zero (p := storeSlot
        Computational.Proofs.WordRAM.Compile.Phase.regX
        Computational.Proofs.WordRAM.Compile.QueryG.regD dst) rfl
      omega
    · exact nomatch s
    · cases g0 with
      | ki =>
          dsimp only [cliHop1QueryCodeTotal, hop1TagQ_kg]
          exact counts_codeQueryNS_zero_le_kg
            (fun o' => hNwS _ _ o' (plainProg_ofNSerI_kg _ (plainProg_keyIndChalSer_kg (ℓ := ℓ) (Pt := X25519Pt) S w
              Computational.Proofs.WordRAM.Native.SessQuerySer.regQ_ge13 [true, false, false])))
            (plainProg_keyIndRespDesCode_kg ℓ w X25519Pt hw4) (offs := offs) (dst := dst) (o := o)
      | ctl =>
          dsimp only [cliHop1QueryCodeTotal, hop1TagQ_kg]
          exact counts_codeQueryNS_zero_le_kg
            (fun o' => hNwS _ _ o' (plainProg_ofNSerI_kg _ (plainProg_sidChalSer_kg (ℓ := ℓ) (Pt := X25519Pt) S w
              Computational.Proofs.WordRAM.Native.SessQuerySer.regQ_ge13 [true, false, true] [])))
            (plainProg_ctlClampDesCode_kg ℓ w hw0) (offs := offs) (dst := dst) (o := o)
      | tr | ch =>
          dsimp only [cliHop1QueryCodeTotal, hop1TagQ_kg]
          exact counts_codeQueryNS_zero_le_kg
            (fun o' => hNwS _ _ o' (plainProg_cliSessIdxSer_kg (Pt := X25519Pt) w _))
            (plainProg_sLayKDesCode_kg ℓ _ w X25519Pt hw0 _ _) (offs := offs) (dst := dst) (o := o)
      | dl | ij =>
          dsimp only [cliHop1QueryCodeTotal, hop1TagQ_kg]
          exact counts_codeQueryNS_zero_le_kg
            (fun o' => hNwS _ _ o' (plainProg_cliSessIdxSer_kg (Pt := X25519Pt) w _))
            (plainProg_rrClampDesCode_kg ℓ w hw0) (offs := offs) (dst := dst) (o := o)
      | cr =>
          dsimp only [cliHop1QueryCodeTotal, hop1TagQ_kg]
          exact counts_codeQueryNS_zero_le_kg
            (fun o' => hNwS _ _ o' (plainProg_cliSessIdxSer_kg (Pt := X25519Pt) w _))
            (plainProg_optBaseTailDesCode_kg w) (offs := offs) (dst := dst) (o := o)
    · dsimp only [cliHop1QueryCodeTotal, hop1TagQ_kg]
      obtain ⟨h1, h2, h3⟩ := plainProg_counts_zero (p := storeSlot
        Computational.Proofs.WordRAM.Compile.Phase.regX
        Computational.Proofs.WordRAM.Compile.QueryG.regD dst) rfl
      omega
  exact ⟨fun g offs dst o => (hAll g offs dst o).1,
    fun g offs dst o => (hAll g offs dst o).2.1,
    fun g offs dst o => (hAll g offs dst o).2.2⟩

private theorem plainExt_hop1EMF_kg (ℓ w : ℕ) (hWin : RAMWordWindow w) :
    PlainExt (hop1EMF ℓ w) := by
  have hFull := plainExt_compFullEMFInst ℓ X25519Pt w hWin
  have hLoop := plainExt_loopBase (atomicPureOps ℓ X25519Pt)
  refine ⟨hFull.findB, hFull.anyB, hFull.mapB, hFull.foldrB, fun o ga la hga => ?_⟩
  by_cases ho : o = .spqrStateSplit
  · subst ho
    change PlainGen (Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE
      (Computational.Proofs.WordRAM.Compile.LoopBaseExt.loopBase (atomicPureOps ℓ X25519Pt))
      (compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w)) |>.op .spqrStateSplit ga la)
    dsimp only [Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE, compFullTbl,
      InlineTbl.orElse, hop1ExtraTbl]
    cases hB : (compBaseMFTbl ℓ X25519Pt w) .spqrStateSplit with
    | none =>
      simp only [reduceCtorEq, ↓reduceDIte]
      exact hLoop.op .spqrStateSplit ga la hga
    | some io =>
        have hF := hFull.op .spqrStateSplit ga la hga
        dsimp only [compFullEMFInst, compFullEMF, inlineE,
          Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE, compFullTbl,
          InlineTbl.orElse] at hF
        rwa [hB] at hF
  · have hEqOp : hop1ExtraTbl ℓ X25519Pt w o =
        Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit.compExtraTblInst
          ℓ X25519Pt w hWin o := by
      rw [Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit.compExtraTblInst_eq_orElse]
      cases o with
      | spqrStateSplit => exact absurd rfl ho
      | _ => simp [hop1ExtraTbl, InlineTbl.orElse,
          Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit.atomicSpqrStateSplitTbl,
          Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord.atomicEncodeSessionRecordTbl]
    have hF := hFull.op o ga la hga
    dsimp only [hop1EMF, compFullEMFInst, compFullEMF, inlineE,
      Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE, compFullTbl,
      InlineTbl.orElse] at hF ⊢
    rwa [hEqOp]

private theorem compilePhase_len_and_bits16_le_27_samp {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {w sampW : ℕ} {opW : O.Op → ℕ}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (hw : w ≤ 2 ^ 27) (hEW : ExtWOp (2 ^ 27) opW E) (hQW : QueryW (2 ^ 27) qc)
    (hSW : ∀ s, GenW (2 ^ 27) (sc.gS s) (sc.lS s) (sc.rS s) sampW)
    (pc : PhaseCode) {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t)
    {cP cL Wpc : ℕ}
    (hLenP : pc.pre.length + pc.suf.length ≤ cP)
    (hWideP : wideSum (2 ^ 27) pc.pre + wideSum (2 ^ 27) pc.suf ≤ Wpc)
    (hOffs : ∀ k ∈ pc.offs, k ≤ 2 ^ 27)
    (hd : pc.dst + compReq E (concreteExtCodeC sc qc) cm ≤ 2 ^ 27)
    (hcL : compLen E (concreteExtCodeC sc qc) cm ≤ cL)
    (hl : cP + cL + 1 ≤ 2 ^ 27) :
    (compilePhase w E (concreteExtCodeC sc qc) pc cm).length ≤ cP + cL + 1 ∧
    ramProgramBits (compilePhase w E (concreteExtCodeC sc qc) pc cm) ≤
      70 + 102 * (cP + cL + 1) + Wpc + compLitW cm + compOpW opW cm +
        sampW * compSampCount cm := by
  have h15 : 15 ≤ (2 : ℕ) ^ 27 := by norm_num
  obtain ⟨h1, h2⟩ := compileComp_genW_op_samp E sc qc h15 hw hEW hQW hSW cm
    pc.offs pc.dst pc.pre.length hOffs hd (by omega)
  have hlen : (compilePhase w E (concreteExtCodeC sc qc) pc cm).length ≤ cP + cL + 1 := by
    rw [compilePhase_length, h1]
    omega
  have hh : wideBits (2 ^ 27) (RAMInstr.halt pc.ptr pc.len) = 0 := by
    have hp : pc.ptr.val < 16 := by simpa [numRegs] using pc.ptr.isLt
    have hq : pc.len.val < 16 := by simpa [numRegs] using pc.len.isLt
    dsimp only [wideBits, fmax]
    exact ite_eq_left_iff.2 fun h => absurd (max_le (le_trans (Nat.le_of_lt hp) (by norm_num))
      (le_trans (Nat.le_of_lt hq) (by norm_num))) h
  have hwide : wideSum (2 ^ 27) (compilePhase w E (concreteExtCodeC sc qc) pc cm) ≤
      Wpc + compLitW cm + compOpW opW cm + sampW * compSampCount cm := by
    simp only [compilePhase, phaseProg, wideSum_append, wideSum_cons, hh,
      show wideSum (2 ^ 27) ([] : List (RAMInstr numRegs)) = 0 from rfl]
    omega
  have hprog := ramProgramBits16_le h15 (hlen.trans hl)
  have h27 : natFieldBits (2 ^ 27) = 58 := by simpa using natFieldBits_two_pow 27
  rw [h27] at hprog
  have hmul : 102 * (compilePhase w E (concreteExtCodeC sc qc) pc cm).length ≤ 102 * (cP + cL + 1) :=
    Nat.mul_le_mul_left 102 hlen
  exact ⟨hlen, by omega⟩

end TightTransportAndReloc

/-! ## §3. `.sample`-Aware Abstract Stage-1 Compiler & Flat-Link Bundle (`AbstractKeygenStage1`) -/

section AbstractKeygenStage1

private abbrev KgPSatTy (S : Setup) (ℓ w : ℕ) (hwWin : RAMWordWindow w) :=
  CostedReduction (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin))
    (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool

private noncomputable abbrev kgEC (S : Setup) (ℓ w : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) :=
  concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin))
    (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc

private abbrev kgAnsW (S : Setup) (ℓ : ℕ) :=
  ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
    (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)

private noncomputable def cliHop1KeygenRC_of (S : Setup) (ℓ qep kFuel0 w n : ℕ)
    (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (P_sat : KgPSatTy S ℓ w hwWin) : RedCode where
  init :=
    let E := hop1EMF ℓ w
    let EC := kgEC S ℓ w hwWin hℓ
    let nIO := sessionIOBound ℓ qep n
    compInitPC ℓ w X25519Pt (hwPos hwWin) (compNatFB nIO) (compNatHB nIO)
      (3 + compReq E EC P_sat.init) 50000 (compLen E EC P_sat.init) (w + 25) 10 3
  step :=
    let E := hop1EMF ℓ w
    let EC := kgEC S ℓ w hwWin hℓ
    let nIO := sessionIOBound ℓ qep n
    cliHandlePC S ℓ w X25519Pt (hwFour hwWin) (compNatFB nIO) (3 + compReq E EC P_sat.handle)
      (kFuel0 + hop1KFuel1 nIO) (compLen E EC P_sat.handle) (bhQueryTD w n) (cliNatTSS ℓ) 3
  fin :=
    let E := hop1EMF ℓ w
    let EC := kgEC S ℓ w hwWin hℓ
    let nIO := sessionIOBound ℓ qep n
    compFinishPC ℓ w X25519Pt (hwPos hwWin) (compNatFB nIO) (3 + compReq E EC P_sat.finish)
      5000 (compLen E EC P_sat.finish) (w + 50) 23 3

private def cliHop1KeygenFS (S : Setup) (ℓ kFuel0 nIO : ℕ) (gq : (BhCliGA S ℓ).Domain) : ℕ :=
  if (bhQueryKind gq).val = 0 then kFuel0 else hop1KFuel1 nIO

private noncomputable def cliHop1KeygenTransducerOf (S : Setup) (ℓ qep kFuel0 w n : ℕ)
    (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (P_sat : KgPSatTy S ℓ w hwWin) :
    OracleRAMTransducer :=
  withKindFuels
    (compileRedB 35 w (hop1EMF ℓ w) (kgEC S ℓ w hwWin hℓ) P_sat
      (cliHop1KeygenRC_of S ℓ qep kFuel0 w n hwWin hℓ P_sat))
    [kFuel0, hop1KFuel1 (sessionIOBound ℓ qep n)]

private noncomputable def cliHop1KeygenPhaseWitnessOf (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (kFuel0 w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : KgPSatTy S ℓ w hwWin) (Reach : ℕ → P_sat.σ.denote → Prop) :
    CliHop1PhaseWitness S ℓ P_sat.σ (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q where
  rc := cliHop1KeygenRC_of S ℓ qep kFuel0 w n hwWin hℓ P_sat
  InvN :=
    let nIO := sessionIOBound ℓ qep n
    let counts := bhKindCounts b qStart (∑ k ∈ Finset.range qStart, qs k)
    let HB := compNatHB nIO
    let Δ_init := (w + 25) + (35 * P_sat.init.cost + 50000)
    let Δ₁ := hop1KFuel1 nIO
    let Δ_fin := (w + 50) + (35 * P_sat.finish.cost + 5000)
    let Hm := hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0) (counts 1) + Δ_fin
    fun _m rem snap s =>
      NatInv2Kind w (aEnc ℓ X25519Pt) HB Δ_init kFuel0 Δ₁
        (counts 0 - rem 0) (counts 1 - rem 1) Hm P_sat.σ snap s
  Reach := Reach
  XI := exactX (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A (hop1EMF ℓ w) (kgEC S ℓ w hwWin hℓ) P_sat.init
  XS := exactX (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A (hop1EMF ℓ w) (kgEC S ℓ w hwWin hℓ) P_sat.handle
  XF := exactX (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A (hop1EMF ℓ w) (kgEC S ℓ w hwWin hℓ) P_sat.finish
  fS := cliHop1KeygenFS S ℓ kFuel0 (sessionIOBound ℓ qep n)
  S_mem :=
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    ramTime (cliAdapterStepCostMin S ℓ b qStart qDR) (b.q_total + qStart + qDR) (sessionIOBound ℓ qep n)

private def Hop1KeygenAbstractSpec (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR kFuel0 cI cH cF w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : KgPSatTy S ℓ w hwWin) (Reach : ℕ → P_sat.σ.denote → Prop) : Prop :=
  let hw0 := hwPos hwWin
  let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
  let J := adapterCompileIfaceR S ℓ w hw0
  let eW := adapterWireIsoR S ℓ w hw0
  let E := hop1EMF ℓ w
  let EC := kgEC S ℓ w hwWin hℓ
  let ansW := kgAnsW S ℓ
  let qTot := b.q_total + qStart + qDR
  let nIO := sessionIOBound ℓ qep n
  (RedOps (hop1PureOpOK ℓ) P_sat ∧
    compNodes P_sat.init + compNodes P_sat.handle + compNodes P_sat.finish ≤ 100000 ∧
    P_sat.size ≤ 50000 ∧ RedQueriesIn (@hop1ActiveTag S ℓ w hw0) P_sat) ∧
  (P_sat.init.cost = cI ∧ P_sat.finish.cost = cF ∧ cI ≤ 24 ∧ cF ≤ 4 ∧
    kFuel0 = 16384 * cH + 600 * (nIO + 1) ∧
    (cI + cF) + bhKindCounts b qStart qDR 0 * cH + bhKindCounts b qStart qDR 1 * 200 ≤
      2 * cliAdapterStepCostMin S ℓ b qStart qDR ∧
    TotalGenOKCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) w (@sEnc (atomicSig ℓ X25519Pt) _)
      qcSpec.A (compileComp w E EC P_sat.init) (compLen E EC P_sat.init) (compReq E EC P_sat.init)
      (fun ρ => 35 * P_sat.init.cost + exactX qcSpec.A E EC P_sat.init ρ) P_sat.init 0 ∧
    TotalGenOKCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) w (@sEnc (atomicSig ℓ X25519Pt) _)
      qcSpec.A (compileComp w E EC P_sat.handle) (compLen E EC P_sat.handle) (compReq E EC P_sat.handle)
      (fun ρ => 35 * costAtS P_sat.handle ρ + exactX qcSpec.A E EC P_sat.handle ρ) P_sat.handle 1 ∧
    TotalGenOKCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) w (@sEnc (atomicSig ℓ X25519Pt) _)
      qcSpec.A (compileComp w E EC P_sat.finish) (compLen E EC P_sat.finish) (compReq E EC P_sat.finish)
      (fun ρ => 35 * P_sat.finish.cost + exactX qcSpec.A E EC P_sat.finish ρ) P_sat.finish 0) ∧
  (CompXB qcSpec.A E EC P_sat.init (exactX qcSpec.A E EC P_sat.init) ∧
    exactX qcSpec.A E EC P_sat.init (.cons () .nil) ≤ 50000 ∧
    CompXB qcSpec.A E EC P_sat.handle (exactX qcSpec.A E EC P_sat.handle) ∧
    CompXB qcSpec.A E EC P_sat.finish (exactX qcSpec.A E EC P_sat.finish) ∧
    (∀ s bOut, exactX qcSpec.A E EC P_sat.finish (.cons s (.cons bOut .nil)) ≤ 5000)) ∧
  ((∀ v ∈ gsupp J qcSpec.A (wireEval P_sat.init (.cons () .nil)), Reach qTot v.2) ∧
    (∀ m s, m < qTot → Reach (m + 1) s →
      ∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
        ∀ v ∈ gsupp J qcSpec.A (wireEval P_sat.handle
            (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))), Reach m v.2)) ∧
  (compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A P_sat.init (.cons () .nil) ∧
    (∀ m s (gq : (BhCliGA S ℓ).Domain), m < qTot → Reach (m + 1) s →
      (BitCodec.encode gq).length ≤ n →
      compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A P_sat.handle
        (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))) ∧
    (∀ m s bOut, m ≤ qTot → Reach m s →
      compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A P_sat.finish (.cons s (.cons bOut .nil)))) ∧
  (WireQDom J qcSpec.A (hop1DomPred S ℓ w nIO hw0) (wireEval P_sat.init (.cons () .nil)) ∧
    (∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → (BitCodec.encode gq).length ≤ n →
      WireQDom J qcSpec.A (hop1KindMatchDomPred S ℓ w nIO hw0 (bhQueryKind gq))
        (wireEval P_sat.handle (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)))) ∧
    (∀ s bOut, WireQDom J qcSpec.A (hop1DomPred S ℓ w nIO hw0)
      (wireEval P_sat.finish (.cons s (.cons bOut .nil))))) ∧
  ((∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → (BitCodec.encode gq).length ≤ n →
      ∀ v ∈ gsupp J qcSpec.A (wireEval P_sat.handle
          (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
        (@BitCodec.encode ((BhCliGA S ℓ).Range gq) (_root_.MainSecurity.OracleRangeCodec.codec gq)
          ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1)).length ≤ 18 * ℓ + 2 ^ 26 + 2 ^ 23) ∧
    (∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → (BitCodec.encode gq).length ≤ n →
      ∀ v ∈ gsupp J qcSpec.A (wireEval P_sat.handle
          (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
        (@BitCodec.encode ((BhCliGA S ℓ).Range gq) (_root_.MainSecurity.OracleRangeCodec.codec gq)
          ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1)).length ≤ cliGameAnsBudget S ℓ qep gq) ∧
    (∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → bhQueryKind gq = 0 →
      (BitCodec.encode gq).length ≤ n →
      let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
      (bhQueryTD w n + 5) + (35 * costAtS P_sat.handle ρ + exactX qcSpec.A E EC P_sat.handle ρ) +
        (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤ kFuel0) ∧
    (∀ s (gq : (BhCliGA S ℓ).Domain), bhQueryKind gq = 1 → (BitCodec.encode gq).length ≤ n →
      let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
      (bhQueryTD w n + 5) + (35 * costAtS P_sat.handle ρ + exactX qcSpec.A E EC P_sat.handle ρ) +
        (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤ hop1KFuel1 nIO))

private theorem cliHop1KeygenRC_of_req_and_layout (S : Setup) (ℓ qep kFuel0 w n : ℕ)
    (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (P_sat : KgPSatTy S ℓ w hwWin)
    (hNodes : compNodes P_sat.init + compNodes P_sat.handle + compNodes P_sat.finish ≤ 100000) :
    let E := hop1EMF ℓ w
    let EC := kgEC S ℓ w hwWin hℓ
    let nIO := sessionIOBound ℓ qep n
    let rc := cliHop1KeygenRC_of S ℓ qep kFuel0 w n hwWin hℓ P_sat
    compReq E EC P_sat.init ≤ 7 * compNodes P_sat.init ∧
    compReq E EC P_sat.handle ≤ 7 * compNodes P_sat.handle ∧
    compReq E EC P_sat.finish ≤ 7 * compNodes P_sat.finish ∧
    LayoutOK (compNatFB nIO) (compNatHB nIO) 3 rc.init.room ∧
    LayoutOK (compNatFB nIO) (compNatHB nIO) 3 rc.step.room ∧
    LayoutOK (compNatFB nIO) (compNatHB nIO) 3 rc.fin.room := by
  intro E EC nIO rc
  have h9ell : 9 * ℓ + 2 ≤ 2 ^ 193 := by
    have : 9 * 10 ^ 6 + 2 ≤ (2 : ℕ) ^ 193 := by norm_num
    omega
  obtain ⟨hER, _, _⟩ := hop1EMF_extBounds_193 ℓ w hwWin.1 hwWin.2 h9ell
  have hscR : SampR 7 (adapterSampCodeR S ℓ w (hwPos hwWin)) := atomicSampCodeR_R (hwPos hwWin) (by decide) rfl
  have hReq : ∀ {Γ t} (cm : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin)) Γ t),
      compReq E EC cm ≤ 7 * compNodes cm :=
    compReq_concreteExtCodeC_le_nodes E (adapterSampCodeR S ℓ w (hwPos hwWin))
      (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc (le_refl 7) hER hscR
      (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc_r
  have rI := hReq P_sat.init
  have rS := hReq P_sat.handle
  have rF := hReq P_sat.finish
  have hRI : rc.init.room = 3 + compReq E EC P_sat.init := rfl
  have hRS : rc.step.room = 3 + compReq E EC P_sat.handle := rfl
  have hRF : rc.fin.room = 3 + compReq E EC P_sat.finish := rfl
  exact ⟨rI, rS, rF,
    compNat_layoutOK_of_req_le nIO 3 _ (by decide) (by decide) (by rw [hRI]; omega),
    compNat_layoutOK_of_req_le nIO 3 _ (by decide) (by decide) (by rw [hRS]; omega),
    compNat_layoutOK_of_req_le nIO 3 _ (by decide) (by decide) (by rw [hRF]; omega)⟩

private theorem cliHop1KeygenRC_of_caps27 (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR kFuel0 w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    (P_sat : KgPSatTy S ℓ w hwWin)
    (hNodes : compNodes P_sat.init + compNodes P_sat.handle + compNodes P_sat.finish ≤ 100000)
    (hlI : compLen (hop1EMF ℓ w) (kgEC S ℓ w hwWin hℓ) P_sat.init ≤ 2 ^ 24)
    (hlH : compLen (hop1EMF ℓ w) (kgEC S ℓ w hwWin hℓ) P_sat.handle ≤ 2 ^ 24)
    (hlF : compLen (hop1EMF ℓ w) (kgEC S ℓ w hwWin hℓ) P_sat.finish ≤ 2 ^ 24) :
    let E := hop1EMF ℓ w
    let EC := kgEC S ℓ w hwWin hℓ
    let rc := cliHop1KeygenRC_of S ℓ qep kFuel0 w n hwWin hℓ P_sat
    (rc.init.pre.length + rc.init.suf.length ≤ 39 ∧
      wideSum (2 ^ 27) rc.init.pre + wideSum (2 ^ 27) rc.init.suf ≤ 780 ∧
      (∀ k ∈ rc.init.offs, k ≤ 2 ^ 27) ∧ rc.init.dst + compReq E EC P_sat.init ≤ 2 ^ 27) ∧
    (rc.step.pre.length + rc.step.suf.length ≤ 15266 ∧
      wideSum (2 ^ 27) rc.step.pre + wideSum (2 ^ 27) rc.step.suf ≤ 390 ∧
      (∀ k ∈ rc.step.offs, k ≤ 2 ^ 27) ∧ rc.step.dst + compReq E EC P_sat.handle ≤ 2 ^ 27) ∧
    (rc.fin.pre.length + rc.fin.suf.length ≤ 63 ∧
      wideSum (2 ^ 27) rc.fin.pre + wideSum (2 ^ 27) rc.fin.suf ≤ 390 ∧
      (∀ k ∈ rc.fin.offs, k ≤ 2 ^ 27) ∧ rc.fin.dst + compReq E EC P_sat.finish ≤ 2 ^ 27) := by
  intro E EC rc
  have hw0 := hwPos hwWin
  have h15 : 15 ≤ (2 : ℕ) ^ 27 := by norm_num
  have h512 : 512 ≤ (2 : ℕ) ^ 27 := by norm_num
  have hw27 : w ≤ 2 ^ 27 := hwWin.2.trans (by norm_num)
  have nIO_lt : sessionIOBound ℓ qep n < 2 ^ 192 :=
    lt_of_lt_of_le hWC.2.2 (Nat.pow_le_pow_right (by decide) (by have := hwWin.2; omega))
  have hFB193 : compNatFB (sessionIOBound ℓ qep n) ≤ 2 ^ 193 := by
    dsimp only [compNatFB]
    have : (8 : ℕ) < 2 ^ 192 := by norm_num
    have : (2 : ℕ) ^ 192 + 2 ^ 192 = 2 ^ 193 := by norm_num
    omega
  have hHB193 : compNatHB (sessionIOBound ℓ qep n) ≤ 2 ^ 193 := by
    dsimp only [compNatHB]
    have : (756000016 : ℕ) < 2 ^ 192 := by norm_num
    have : (2 : ℕ) ^ 192 + 2 ^ 192 = 2 ^ 193 := by norm_num
    omega
  have hUL : (unitSerA (ℓ := ℓ) (Pt := X25519Pt) w []).len = 0 := rfl
  have hBL : (boolSerA (ℓ := ℓ) (Pt := X25519Pt) w []).len = 13 := rfl
  have hbhLen : bhQueryDesLen = 9034 := rfl
  have hlI' : compLen E EC P_sat.init ≤ 2 ^ 24 := hlI
  have hlH' : compLen E EC P_sat.handle ≤ 2 ^ 24 := hlH
  have hlF' : compLen E EC P_sat.finish ≤ 2 ^ 24 := hlF
  obtain ⟨rI, rS, rF, _, _, _⟩ := cliHop1KeygenRC_of_req_and_layout S ℓ qep kFuel0 w n hwWin hℓ P_sat hNodes
  have rI' : compReq E EC P_sat.init ≤ 7 * compNodes P_sat.init := rI
  have rS' : compReq E EC P_sat.handle ≤ 7 * compNodes P_sat.handle := rS
  have rF' : compReq E EC P_sat.finish ≤ 7 * compNodes P_sat.finish := rF
  have hInitPC := natInitPC_size_wide (S := atomicSig ℓ X25519Pt) (N₀ := 2 ^ 27)
    (enc := aEnc ℓ X25519Pt) hw0 h15 hw27
    (compNatFB (sessionIOBound ℓ qep n)) (compNatHB (sessionIOBound ℓ qep n))
    (3 + compReq E EC P_sat.init) 50000 (compLen E EC P_sat.init) (w + 25) 10
    (unitLayA (ℓ := ℓ) (Pt := X25519Pt)) trivial unitLayA_noList
    (by rw [unitLayA_layMaxK]; exact Nat.zero_le _)
    (unitSerA (ℓ := ℓ) (Pt := X25519Pt) w []) (dst := 3) (by norm_num)
    (fun o _ => sp_unitSerA [] o)
    (by rw [unitLayA_phaseDesLen, hUL]; omega)
  rw [unitLayA_phaseDesLen, hUL] at hInitPC
  have hFinPC := natFinishPC_size_wide (S := atomicSig ℓ X25519Pt) (N₀ := 2 ^ 27)
    (enc := aEnc ℓ X25519Pt) hw0 h15 hw27 (compNatFB (sessionIOBound ℓ qep n))
    (3 + compReq E EC P_sat.finish) 5000 (compLen E EC P_sat.finish) (w + 50) 23
    (boolLayA (ℓ := ℓ) (Pt := X25519Pt)) trivial boolLayA_noList
    (by rw [boolLayA_layMaxK]; norm_num)
    (boolSerA (ℓ := ℓ) (Pt := X25519Pt) w []) (dst := 3) (by norm_num)
    (fun o ho => sp_boolSerA [] o ho)
    (by rw [boolLayA_phaseDesLen, hBL]; omega)
  rw [boolLayA_phaseDesLen, hBL] at hFinPC
  have hsL := bhRespPairSer_len_le S ℓ w X25519Pt (π := []) (by simp)
  have hStepPC := compHandlePC_size_wide S ℓ w (2 ^ 27) X25519Pt (hwFour hwWin) h512 hw27
    (compNatFB (sessionIOBound ℓ qep n)) (3 + compReq E EC P_sat.handle)
    (kFuel0 + hop1KFuel1 (sessionIOBound ℓ qep n)) (compLen E EC P_sat.handle)
    (bhQueryTD w n) (cliNatTSS ℓ) (dst := 3) (by norm_num)
    (by rw [hbhLen]; omega)
  have hrcI : rc.init = Computational.Proofs.WordRAM.Native.PqPhaseCodec.natInitPC hw0
      (compNatFB (sessionIOBound ℓ qep n)) (compNatHB (sessionIOBound ℓ qep n))
      (3 + compReq E EC P_sat.init) 50000 (compLen E EC P_sat.init) (w + 25) 10
      (unitLayA (ℓ := ℓ) (Pt := X25519Pt)) trivial (unitSerA (ℓ := ℓ) (Pt := X25519Pt) w) 3 := rfl
  have hrcS : rc.step = compHandlePC S ℓ w X25519Pt (hwFour hwWin)
      (compNatFB (sessionIOBound ℓ qep n)) (3 + compReq E EC P_sat.handle)
      (kFuel0 + hop1KFuel1 (sessionIOBound ℓ qep n)) (compLen E EC P_sat.handle)
      (bhQueryTD w n) (cliNatTSS ℓ) 3 := rfl
  have hrcF : rc.fin = Computational.Proofs.WordRAM.Native.PqPhaseCodec.natFinishPC hw0
      (compNatFB (sessionIOBound ℓ qep n)) (3 + compReq E EC P_sat.finish) 5000
      (compLen E EC P_sat.finish) (w + 50) 23
      (boolLayA (ℓ := ℓ) (Pt := X25519Pt)) trivial (boolSerA (ℓ := ℓ) (Pt := X25519Pt) w) 3 := rfl
  have hStepLen : rc.step.pre.length + rc.step.suf.length ≤ 15266 := by
    rw [hrcS]
    simp only [compHandlePC, List.length_append,
      Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.bhQueryDesCode_length,
      Computational.Proofs.WordRAM.Compile.Phase.stStoreCode,
      Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.pairQLoadCode_length,
      Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.natSerSufS_length,
      List.length_cons, List.length_nil]
    omega
  have hConst390 : ∀ (r : Fin numRegs) {v : ℕ}, v ≤ 2 ^ 193 → wideBits (2 ^ 27) (RAMInstr.const r v) ≤ 390 := by
    intro r v hv
    have hr : r.val < 16 := by simpa [numRegs] using r.isLt
    have h16 : 16 ≤ 2 ^ 193 := by norm_num
    have hfm : fmax (RAMInstr.const r v) ≤ 2 ^ 193 := by
      dsimp only [fmax]
      omega
    have h193 : natFieldBits (2 ^ 193) = 390 := by simpa using natFieldBits_two_pow 193
    exact (wideBits_le _ _).trans ((natFieldBits_mono hfm).trans (by omega))
  have hHBw := hConst390 Computational.Proofs.WordRAM.Compile.Interface.regHp hHB193
  have hFBw := hConst390 Computational.Proofs.WordRAM.Compile.Interface.regFp hFB193
  have h8ell : wideBits (2 ^ 27) (RAMInstr.const Computational.Proofs.WordRAM.Compile.MacroWord.Nav.rN (8 * ℓ)) =
    0 := by
    have hr : Computational.Proofs.WordRAM.Compile.MacroWord.Nav.rN.val < 16 :=
      Computational.Proofs.WordRAM.Compile.MacroWord.Nav.rN.isLt
    dsimp only [wideBits, fmax]
    exact ite_eq_left_iff.2 fun h => absurd (max_le (by omega) (by omega)) h
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨hStepLen, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [hrcI]
    have := hInitPC.1
    omega
  · rw [hrcI, hInitPC.2.1]
    omega
  · rw [hrcI]
    exact fun k hk => (hInitPC.2.2 k hk).trans (by norm_num)
  · change 3 + compReq E EC P_sat.init ≤ 2 ^ 27
    omega
  · rw [hrcS, hStepPC.2.1, h8ell]
    omega
  · rw [hrcS]
    exact fun k hk => (hStepPC.2.2.1 k hk).trans (by norm_num)
  · change 3 + compReq E EC P_sat.handle ≤ 2 ^ 27
    omega
  · rw [hrcF]
    have := hFinPC.1
    omega
  · rw [hrcF, hFinPC.2.1]
    omega
  · rw [hrcF]
    exact fun k hk => (hFinPC.2.2 k hk).trans (by norm_num)
  · change 3 + compReq E EC P_sat.finish ≤ 2 ^ 27
    omega

private theorem abstract_keygen_reloc_and_lens_le (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR kFuel0 w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR) (P_sat : KgPSatTy S ℓ w hwWin)
    (hNodes : compNodes P_sat.init + compNodes P_sat.handle + compNodes P_sat.finish ≤ 100000)
    (hU : RedQueriesIn (@hop1ActiveTag S ℓ w (hwPos hwWin)) P_sat)
    (hTlI : tightCompLenSamp hop1KeygenOpLen hop1TagLen 81 P_sat.init ≤ 300)
    (hTlH : tightCompLenSamp hop1KeygenOpLen hop1TagLen 81 P_sat.handle ≤ 140000)
    (hTlF : tightCompLenSamp hop1KeygenOpLen hop1TagLen 81 P_sat.finish ≤ 50)
    (hOpW : compOpW (O := atomicPureOps ℓ X25519Pt) hop1KeygenOpW P_sat.init +
      compOpW (O := atomicPureOps ℓ X25519Pt) hop1KeygenOpW P_sat.handle +
      compOpW (O := atomicPureOps ℓ X25519Pt) hop1KeygenOpW P_sat.finish ≤ 220000)
    (hLitW : compLitW P_sat.init + compLitW P_sat.handle + compLitW P_sat.finish ≤ 15000)
    (hSampI : compSampCount P_sat.init = 0) (hSampH : compSampCount P_sat.handle = 1)
    (hSampF : compSampCount P_sat.finish = 0)
    (hQWI : compQW (@hop1TagQ_kg S ℓ w (hwPos hwWin)) P_sat.init = 0)
    (hQWH : compQW (@hop1TagQ_kg S ℓ w (hwPos hwWin)) P_sat.handle ≤ 50)
    (hQWF : compQW (@hop1TagQ_kg S ℓ w (hwPos hwWin)) P_sat.finish = 0) :
    let R := cliHop1KeygenTransducerOf S ℓ qep kFuel0 w n hwWin hℓ P_sat
    relocTransducer1BitsTight R ≤ 162000000 ∧
    R.initP.length ≤ 340 ∧ R.handleP.length ≤ 155267 ∧ R.finishP.length ≤ 114 := by
  intro R
  let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
  let E := hop1EMF ℓ w
  let sc := adapterSampCodeR S ℓ w (hwPos hwWin)
  let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) sc qcSpec.qc
  let rc := cliHop1KeygenRC_of S ℓ qep kFuel0 w n hwWin hℓ P_sat
  have hLenI := (compLen_hop1Keygen_le hwWin hℓ P_sat.init hU.init).trans hTlI
  have hLenH := (compLen_hop1Keygen_le hwWin hℓ P_sat.handle hU.handle).trans hTlH
  have hLenF := (compLen_hop1Keygen_le hwWin hℓ P_sat.finish hU.finish).trans hTlF
  obtain ⟨⟨hILP, hIWP, hIO, hID⟩, ⟨hSLP, hSWP, hSO, hSD⟩, ⟨hFLP, hFWP, hFO, hFD⟩⟩ :=
    cliHop1KeygenRC_of_caps27 S ℓ qep b qStart qDR kFuel0 w n hwWin hℓ hWC P_sat hNodes
      (hLenI.trans (by norm_num)) (hLenH.trans (by norm_num)) (hLenF.trans (by norm_num))
  change rc.init.pre.length + rc.init.suf.length ≤ 39 at hILP
  change wideSum (2 ^ 27) rc.init.pre + wideSum (2 ^ 27) rc.init.suf ≤ 780 at hIWP
  change rc.step.pre.length + rc.step.suf.length ≤ 15266 at hSLP
  change wideSum (2 ^ 27) rc.step.pre + wideSum (2 ^ 27) rc.step.suf ≤ 390 at hSWP
  change rc.fin.pre.length + rc.fin.suf.length ≤ 63 at hFLP
  change wideSum (2 ^ 27) rc.fin.pre + wideSum (2 ^ 27) rc.fin.suf ≤ 390 at hFWP
  have hw27 : w ≤ 2 ^ 27 := hwWin.2.trans (by norm_num)
  have hEW := (hop1EMF_keygen_opLen_and_extWOp_27 ℓ w hwWin.1 hwWin.2 hℓ).2
  have hQW := cliHop1QueryCodeTotal_queryW_27 S hwWin hℓ
  have hSW := genW_adapterSampCodeR_27 (S := S) (ℓ := ℓ) hwWin
  obtain ⟨hLI, hBI⟩ := compilePhase_len_and_bits16_le_27_samp E sc qcSpec.qc hw27 hEW hQW hSW
    rc.init P_sat.init hILP hIWP hIO hID hLenI (by norm_num)
  obtain ⟨hLH, hBH⟩ := compilePhase_len_and_bits16_le_27_samp E sc qcSpec.qc hw27 hEW hQW hSW
    rc.step P_sat.handle hSLP hSWP hSO hSD hLenH (by norm_num)
  obtain ⟨hLF, hBF⟩ := compilePhase_len_and_bits16_le_27_samp E sc qcSpec.qc hw27 hEW hQW hSW
    rc.fin P_sat.finish hFLP hFWP hFO hFD hLenF (by norm_num)
  have hDescEq : R.descBits = ramProgramBits (compilePhase w E EC rc.init P_sat.init) +
      ramProgramBits (compilePhase w E EC rc.step P_sat.handle) +
      ramProgramBits (compilePhase w E EC rc.fin P_sat.finish) := rfl
  have hE := plainExt_hop1EMF_kg ℓ w hwWin
  have hS_gen : ∀ s, PlainGen (sc.gS s) := fun s => plainGen_atomicSampCodeR (hwPos hwWin) rfl s
  have hQ_ok := queryCountsOK_cliHop1QueryCodeTotal_tight_kg S ℓ w (hwPos hwWin) (hwFour hwWin) (18 * ℓ + 2 ^ 26)
  obtain ⟨cQI, cHI, _⟩ := compileComp_concreteExtCodeC_counts w E hE sc hS_gen qcSpec.qc
    _ _ _ hQ_ok P_sat.init rc.init.offs rc.init.dst rc.init.pre.length
  obtain ⟨cQH, cHH, _⟩ := compileComp_concreteExtCodeC_counts w E hE sc hS_gen qcSpec.qc
    _ _ _ hQ_ok P_sat.handle rc.step.offs rc.step.dst rc.step.pre.length
  obtain ⟨cQF, cHF, _⟩ := compileComp_concreteExtCodeC_counts w E hE sc hS_gen qcSpec.qc
    _ _ _ hQ_ok P_sat.finish rc.fin.offs rc.fin.dst rc.fin.pre.length
  have hPhaseQH : ∀ {Γ t} (pc : PhaseCode)
      (cm : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hwWin)) Γ t),
      4929 * progQueryCount (compilePhase w E EC pc cm) +
        1409 * progHaltCount (compilePhase w E EC pc cm) ≤
      4929 * (pc.pre.length + pc.suf.length) +
        4929 * progQueryCount (compileComp w E EC cm pc.offs pc.dst pc.pre.length) +
        1409 * progHaltCount (compileComp w E EC cm pc.offs pc.dst pc.pre.length) + 1409 := by
    intro Γ t pc cm
    unfold compilePhase phaseProg
    have hPre := advQH_sum_le_length 0 pc.pre
    have hSuf := advQH_sum_le_length 0 pc.suf
    rw [advQuerySitesAux_length_eq_progQueryCount, advHaltSitesAux_length_eq_progHaltCount] at hPre hSuf
    simp only [progQueryCount_append, progHaltCount_append]
    have : progQueryCount [RAMInstr.halt (r := numRegs) pc.ptr pc.len] = 0 := rfl
    have : progHaltCount [RAMInstr.halt (r := numRegs) pc.ptr pc.len] = 1 := rfl
    omega
  have hPI := hPhaseQH rc.init P_sat.init
  have hPH := hPhaseQH rc.step P_sat.handle
  have hPF := hPhaseQH rc.fin P_sat.finish
  have hRel := relocTransducer1BitsTight_eq R
  rw [advQuerySitesAux_length_eq_progQueryCount, advQuerySitesAux_length_eq_progQueryCount,
    advQuerySitesAux_length_eq_progQueryCount, advHaltSitesAux_length_eq_progHaltCount,
    advHaltSitesAux_length_eq_progHaltCount, advHaltSitesAux_length_eq_progHaltCount] at hRel
  have hLI' : R.initP.length ≤ 340 := hLI
  have hLH' : R.handleP.length ≤ 155267 := hLH
  have hLF' : R.finishP.length ≤ 114 := hLF
  have hDesc : R.descBits ≤ 16200000 := by
    rw [hDescEq]
    dsimp only [EC]
    omega
  have hPI' : 4929 * progQueryCount R.initP + 1409 * progHaltCount R.initP ≤
      4929 * 39 + 1409 := by
    change 4929 * progQueryCount (compilePhase w E EC rc.init P_sat.init) +
      1409 * progHaltCount (compilePhase w E EC rc.init P_sat.init) ≤ _
    dsimp only [EC] at hPI ⊢
    omega
  have hPH' : 4929 * progQueryCount R.handleP + 1409 * progHaltCount R.handleP ≤
      4929 * 15266 + 4929 * 50 + 1409 * 50 + 1409 := by
    change 4929 * progQueryCount (compilePhase w E EC rc.step P_sat.handle) +
      1409 * progHaltCount (compilePhase w E EC rc.step P_sat.handle) ≤ _
    dsimp only [EC] at hPH ⊢
    omega
  have hPF' : 4929 * progQueryCount R.finishP + 1409 * progHaltCount R.finishP ≤
      4929 * 63 + 1409 := by
    change 4929 * progQueryCount (compilePhase w E EC rc.fin P_sat.finish) +
      1409 * progHaltCount (compilePhase w E EC rc.fin P_sat.finish) ≤ _
    dsimp only [EC] at hPF ⊢
    omega
  exact ⟨by omega, hLI', hLH', hLF'⟩

private theorem cliHop1KeygenHm_of_add_tSS_le_ramTime (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR kFuel0 cI cH cF w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : KgPSatTy S ℓ w hwWin) (cIEq : P_sat.init.cost = cI) (cFEq : P_sat.finish.cost = cF)
    (hcI24 : cI ≤ 24) (hcF4 : cF ≤ 4)
    (hk0Eq : kFuel0 = 16384 * cH + 600 * (sessionIOBound ℓ qep n + 1))
    (hSplit : (cI + cF) + bhKindCounts b qStart qDR 0 * cH + bhKindCounts b qStart qDR 1 * 200 ≤
      2 * cliAdapterStepCostMin S ℓ b qStart qDR) :
    let nIO := sessionIOBound ℓ qep n
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let Δ_init := (w + 25) + (35 * P_sat.init.cost + 50000)
    let Δ_fin := (w + 50) + (35 * P_sat.finish.cost + 5000)
    hp2Kind (compNatHB nIO) Δ_init kFuel0 (hop1KFuel1 nIO) (counts 0) (counts 1) + Δ_fin +
      cliNatTSS ℓ ≤ ramTime (cliAdapterStepCostMin S ℓ b qStart qDR) qTot nIO := by
  intro nIO qTot counts Δ_init Δ_fin
  have htss : cliNatTSS ℓ < 6000000000 := by
    unfold cliNatTSS
    omega
  have hnIO : 276824064 ≤ nIO := by
    have := two_pow_28_le_sessionIOBound ℓ qep n
    norm_num at this
    exact this
  have hc0 : counts 0 ≤ qTot := by
    dsimp [counts, bhKindCounts, qTot]
    omega
  have hc1 : counts 1 ≤ qTot := by
    dsimp [counts, bhKindCounts, qTot]
    omega
  have hIO : (counts 0 * 600 + counts 1 * 380) * (nIO + 1) ≤ 1024 * (qTot * (nIO + 1)) := by
    calc (counts 0 * 600 + counts 1 * 380) * (nIO + 1)
        ≤ (1024 * qTot) * (nIO + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = 1024 * (qTot * (nIO + 1)) := by ring
  dsimp only [hp2Kind, compNatHB, Δ_init, hop1KFuel1, Δ_fin, ramTime, ramTimeK, ramQueryIOK, ramTime0]
  rw [hk0Eq, cIEq, cFEq]
  have hLHS : ((nIO + 756000016) + ((w + 25) + (35 * cI + 50000)) +
      counts 0 * (16384 * cH + 600 * (nIO + 1)) +
      counts 1 * (16384 * 200 + 380 * (nIO + 1)) +
      ((w + 50) + (35 * cF + 5000))) + cliNatTSS ℓ =
      16384 * (counts 0 * cH + counts 1 * 200) +
      ((nIO + 756000016) + ((w + 25) + (35 * cI + 50000)) +
        ((w + 50) + (35 * cF + 5000)) + cliNatTSS ℓ) +
      (counts 0 * 600 + counts 1 * 380) * (nIO + 1) := by ring
  have hRHS : 65536 * cliAdapterStepCostMin S ℓ b qStart qDR + 1024 * ((qTot + 1) * (nIO + 1)) + 1024 =
      65536 * cliAdapterStepCostMin S ℓ b qStart qDR + 1024 * (nIO + 1) +
        1024 * (qTot * (nIO + 1)) + 1024 := by ring
  rw [hLHS, hRHS]
  change (cI + cF) + counts 0 * cH + counts 1 * 200 ≤ 2 * cliAdapterStepCostMin S ℓ b qStart qDR at hSplit
  have := hwWin.2
  omega

private theorem cliHop1Keygen_of_tInit_add_tFin_le (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR kFuel0 cI cF w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : KgPSatTy S ℓ w hwWin) (cIEq : P_sat.init.cost = cI) (cFEq : P_sat.finish.cost = cF) :
    let rc := cliHop1KeygenRC_of S ℓ qep kFuel0 w n hwWin hℓ P_sat
    let nIO := sessionIOBound ℓ qep n
    let qTot := b.q_total + qStart + qDR
    phaseFuel 35 rc.init P_sat.init + phaseFuel 35 rc.fin P_sat.finish ≤
      16384 * (cI + cF) + ((qTot + 1) * (nIO + 1) + 1024) := by
  intro rc nIO qTot
  have hnIO : 276824064 ≤ nIO := by
    have := two_pow_28_le_sessionIOBound ℓ qep n
    norm_num at this
    exact this
  have hqn : nIO + 1 ≤ (qTot + 1) * (nIO + 1) :=
    Nat.le_mul_of_pos_left (nIO + 1) (Nat.succ_pos qTot)
  have htI : rc.init.tPre ≤ 300 ∧ rc.init.tSuf ≤ 50 := by
    dsimp only [rc, cliHop1KeygenRC_of, compInitPC, Computational.Proofs.WordRAM.Native.PqPhaseCodec.natInitPC]
    have := hwWin.2
    omega
  have htF : rc.fin.tPre ≤ 300 ∧ rc.fin.tSuf ≤ 60 := by
    dsimp only [rc, cliHop1KeygenRC_of, compFinishPC, Computational.Proofs.WordRAM.Native.PqPhaseCodec.natFinishPC]
    have := hwWin.2
    omega
  have hxI : rc.init.xMax = 50000 := rfl
  have hxF : rc.fin.xMax = 5000 := rfl
  unfold phaseFuel
  rw [hxI, hxF, cIEq, cFEq]
  omega

private theorem xMax_le_phaseFuel_arith_kg (tPre c xMax tSuf : ℕ) :
    xMax ≤ tPre + (35 * c + xMax) + tSuf + 1 := by omega

private theorem cliHop1KeygenFS_le_tStep_kg {S : Setup} {ℓ kFuel0 nIO tStep : ℕ}
    (gq : (BhCliGA S ℓ).Domain) (h : kFuel0 + hop1KFuel1 nIO ≤ tStep) :
    cliHop1KeygenFS S ℓ kFuel0 nIO gq ≤ tStep := by
  rcases Fin.exists_fin_two.mp ⟨bhQueryKind gq, rfl⟩ with hk | hk <;>
    · unfold cliHop1KeygenFS
      rw [hk]
      simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero]
      omega

private theorem cliHop1KeygenFS_le_getD_io_kg {S : Setup} {ℓ w kFuel0 nIO tStep : ℕ}
    (gq : (BhCliGA S ℓ).Domain) :
    cliHop1KeygenFS S ℓ kFuel0 nIO gq ≤
      [kFuel0, hop1KFuel1 nIO].getD ((adapterWire S ℓ).game.kind gq) tStep +
        runnerIOK * (((adapterWire S ℓ).game.encQ gq).length / w + 1) := by
  have hKindEq : (adapterWire S ℓ).game.kind gq = (bhQueryKind gq).val := rfl
  rw [hKindEq]
  rcases Fin.exists_fin_two.mp ⟨bhQueryKind gq, rfl⟩ with hk | hk <;>
    · unfold cliHop1KeygenFS
      rw [hk]
      exact Nat.le_add_right _ _

private theorem cliHop1KeygenFS_le_stepFuel_of (S : Setup) (ℓ qep kFuel0 w n : ℕ)
    (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (P_sat : KgPSatTy S ℓ w hwWin)
    (gq : (BhCliGA S ℓ).Domain) :
    let rc := cliHop1KeygenRC_of S ℓ qep kFuel0 w n hwWin hℓ P_sat
    let ks := [kFuel0, hop1KFuel1 (sessionIOBound ℓ qep n)]
    cliHop1KeygenFS S ℓ kFuel0 (sessionIOBound ℓ qep n) gq ≤
      stepFuel w (phaseFuel 35 rc.step P_sat.handle) ks (adapterWire S ℓ).game gq := by
  intro rc ks
  exact le_stepFuel
    (cliHop1KeygenFS_le_tStep_kg gq
      (xMax_le_phaseFuel_arith_kg rc.step.tPre P_sat.handle.cost (kFuel0 +
        hop1KFuel1 (sessionIOBound ℓ qep n)) rc.step.tSuf))
    (cliHop1KeygenFS_le_getD_io_kg gq)

private theorem compFinishPC_desSerOKG_bits_at_kg {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw : 0 < w) (M : RAMMacros) (A : AnsPred I)
    (FB HB dst room hp_cur Hm xMax lB tB tD tS : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, .bool] .bool) {s : σ.denote} {b : Bool} {snap : RAMSnapshot numRegs}
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ Hm) (htD : w + 50 ≤ tD) (htS : 23 ≤ tS)
    (hinv : NatInvAt w (aEnc ℓ Pt) HB hp_cur Hm σ snap s)
    (hin : InOK w HB ((nativeWire false).encode b)) :
    DesSerOKG I w M (aEnc ℓ Pt) A
      (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst)
      (phaseProg (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst) body) lB tB
      snap ((nativeWire false).encode b) cm (.cons s (.cons b .nil) : Env [σ, .bool]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Bool) => p.1 = BitCodec.encode o) := by
  have hbs1 : ((nativeWire false).encode b).length = 1 := by cases b <;> rfl
  exact desSerOKG_of_V (natDesSerOK_finishVR_at hw M (aEnc ℓ Pt) FB HB dst room hp_cur Hm xMax
    lB tB tD tS (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial rfl (boolSerA (ℓ := ℓ) (Pt := Pt) w [])
    body hlB (fun bs' o => bs' = BitCodec.encode o) (fun _ => True) _ (fun _ _ => trivial) hW hL hΔ
    (fun o _ => by rw [boolSerA_time]; omega) (fun o _ => boolSerA_bits w [] o)
    snap s hinv _ hin (boolLayA_layEnc b).symm (boolLayA_layOK b) trivial
    (by rw [hbs1]; simp [boolLayA, ndesSlopeTD, laySlope, layConst]; omega))

private theorem ramPhaseHaltsStepAt_of_haltsAt_kg {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w T Q B Sp : ℕ} {ansW : spec.Domain → ℕ}
    {p p' : RAMProgram numRegs} {post : List Bool → RAMSnapshot numRegs → Prop}
    {snap : RAMSnapshot numRegs} {bs : List Bool} (hw : 0 < w)
    (hNE : Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsNonemptyAt spec ansW)
    (hp : p = p') (hB : B = Sp)
    (hHalts : Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.RAMPhaseHaltsAt
      spec w RAMMacros.none p T Q B ansW
      (fun out snap' => (∀ a ∈ snap'.touched, a < B) ∧ post out snap') snap bs)
    (hTch : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt spec ansW)
        (ramRunPhase (spec := spec) w RAMMacros.none p' T snap bs) →
      ∀ a ∈ c_end.touched, a < B) :
    RAMPhaseHaltsStepAt spec w p' T Q Sp ansW (fun s => ∀ a ∈ s, a < B) post snap bs := by
  subst hp
  subst hB
  obtain ⟨c₀, hload₀, hrun₀⟩ := ramPhaseHaltsAt_to_ramPhaseHaltsStepAt spec hw hNE le_rfl hHalts hTch
  exact ⟨c₀, hload₀, ramRunHaltsAt_mono_post spec (fun _ _ ⟨⟨_, hpost⟩, _⟩ => hpost) hrun₀⟩

private theorem tB_le_of_phase_bud_kg {tD x tSuf f : ℕ} (h : (tD + 5) + x + tSuf + 1 ≤ f) :
    tD + x ≤ f := by omega

private theorem step_hp2Kind_bounds_kg {S : Setup} {ℓ kFuel0 nIO tB : ℕ} {counts rem : Fin 2 → ℕ}
    {gq : (BhCliGA S ℓ).Domain} (HB Δ_init Δ_fin : ℕ)
    (hremPos : 0 < rem (bhQueryKind gq)) (hremLe : ∀ k, rem k ≤ counts k)
    (htB : tB ≤ cliHop1KeygenFS S ℓ kFuel0 nIO gq) :
    let Δ₁ := hop1KFuel1 nIO
    let Hm := hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0) (counts 1) + Δ_fin
    let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
    hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0 - rem 0) (counts 1 - rem 1) + tB ≤
      hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0 - rem' 0) (counts 1 - rem' 1) ∧
    hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0 - rem' 0) (counts 1 - rem' 1) ≤ Hm := by
  intro Δ₁ Hm rem'
  rcases Fin.exists_fin_two.mp ⟨bhQueryKind gq, rfl⟩ with hk | hk
  · have hpos0 : 0 < rem 0 := hk ▸ hremPos
    have hle0 := hremLe 0
    have hc0' : counts 0 - rem' 0 = (counts 0 - rem 0) + 1 := by
      dsimp only [rem']
      rw [hk, Function.update_self]
      omega
    have hc1' : counts 1 - rem' 1 = counts 1 - rem 1 := by
      dsimp only [rem']
      rw [hk, Function.update_of_ne (by decide)]
    have hfs0 : cliHop1KeygenFS S ℓ kFuel0 nIO gq = kFuel0 := by
      unfold cliHop1KeygenFS
      rw [show (bhQueryKind gq).val = 0 by rw [hk]; rfl]
      rfl
    exact ⟨by rw [hc0', hc1', ← hp2Kind_step_zero]; omega,
      le_trans (hp2Kind_mono (Nat.sub_le _ _) (Nat.sub_le _ _)) (Nat.le_add_right _ _)⟩
  · have hpos1 : 0 < rem 1 := hk ▸ hremPos
    have hle1 := hremLe 1
    have hc0' : counts 0 - rem' 0 = counts 0 - rem 0 := by
      dsimp only [rem']
      rw [hk, Function.update_of_ne (by decide)]
    have hc1' : counts 1 - rem' 1 = (counts 1 - rem 1) + 1 := by
      dsimp only [rem']
      rw [hk, Function.update_self]
      omega
    have hfs1 : cliHop1KeygenFS S ℓ kFuel0 nIO gq = Δ₁ := by
      unfold cliHop1KeygenFS
      rw [show (bhQueryKind gq).val = 1 by rw [hk]; rfl]
      rfl
    exact ⟨by rw [hc0', hc1', ← hp2Kind_step_nonzero]; omega,
      le_trans (hp2Kind_mono (Nat.sub_le _ _) (Nat.sub_le _ _)) (Nat.le_add_right _ _)⟩

private theorem ramPhaseHaltsStepAt_mono_mem_kg {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S_mem : ℕ} {ansB : W.Domain → ℕ} {p : RAMProgram r}
    {memOK : Finset ℕ → Prop} {Post₁ Post₂ : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {inp : List Bool}
    (hImp : ∀ out sn, memOK sn.touched → Post₁ out sn → Post₂ out sn)
    (h : RAMPhaseHaltsStepAt W w p T Q S_mem ansB memOK Post₁ snap inp) :
    RAMPhaseHaltsStepAt W w p T Q S_mem ansB memOK Post₂ snap inp := by
  obtain ⟨c₀, hLoad, hRun⟩ := h
  refine ⟨c₀, hLoad, ?_⟩
  have go : ∀ (fuel : ℕ) {c : RAMCfg r},
      ramRunHaltsAt W w p T Q S_mem ansB memOK Post₁ fuel c →
      ramRunHaltsAt W w p T Q S_mem ansB memOK Post₂ fuel c := by
    intro fuel
    induction fuel with
    | zero =>
      intro _ hf
      nomatch hf
    | succ fuel ih =>
        intro c ⟨ht, hq, hs, hm, hpre, hnext⟩
        refine ⟨ht, hq, hs, hm, hpre, fun st hst => ?_⟩
        cases st with
        | fault => exact hnext .fault hst
        | halt out c' =>
          obtain ⟨ht', hq', hs', hm', hp'⟩ := hnext (.halt out c') hst
          exact ⟨ht', hq', hs', hm', hImp out _ hm' hp'⟩
        | next c' => exact ih (hnext (.next c') hst)
  exact go T hRun

private theorem pack_flatStage1_invL_kg (S : Setup) (ℓ qep qTot c1_exec w n S_mem : ℕ)
    (counts : Fin 2 → ℕ) (R₁ : OracleRAMTransducer)
    (pI pH pF : RAMProgram numRegs) (tI tS tF : ℕ) (ks : List ℕ)
    (hR : R₁.r = numRegs) (hPI : R₁.initP = hR ▸ pI) (hTI : R₁.tInit = tI)
    (hPH : R₁.handleP = hR ▸ pH) (hTS : R₁.tStep = tS) (hTK : R₁.tStepK = ks)
    (hPF : R₁.finishP = hR ▸ pF) (hTF : R₁.tFin = tF)
    (InvS : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → Prop)
    (hI :
      let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
      let ansW := kgAnsW S ℓ
      let nIO := sessionIOBound ℓ qep n
      let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < ramTime c1_exec qTot nIO
      RAMPhaseHaltsStepAt W w pI tI 0 S_mem ansW memOK (fun _ snap₀ => InvS qTot counts snap₀)
        (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
      RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) pI tI ansW
        (RAMSnapshot.empty numRegs) (BitCodec.encode ()))
    (hS :
      let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
      let ansW := kgAnsW S ℓ
      let nIO := sessionIOBound ℓ qep n
      let ws := adapterWire S ℓ
      let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < ramTime c1_exec qTot nIO
      ∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (gq : (BhCliGA S ℓ).Domain),
        m < qTot → 0 < rem (bhQueryKind gq) → (∀ k, rem k ≤ counts k) → memOK snap.touched →
        InvS (m + 1) rem snap → (BitCodec.encode gq).length ≤ n →
        let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
        let tH := stepFuel w tS ks ws.game gq
        RAMPhaseHaltsStepAt W w pH tH 1 S_mem ansW memOK
          (fun out snap' => out.length ≤ cliGameAnsBudget S ℓ qep gq ∧
            BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
            InvS m rem' snap') snap (BitCodec.encode gq) ∧
        RAMPhaseCanonQueriesWhere W w (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq))
          pH tH ansW snap (BitCodec.encode gq))
    (hF :
      let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
      let ansW := kgAnsW S ℓ
      let nIO := sessionIOBound ℓ qep n
      let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < ramTime c1_exec qTot nIO
      ∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (bOut : Bool),
        m ≤ qTot → (∀ k, rem k ≤ counts k) → memOK snap.touched → InvS m rem snap →
        RAMPhaseHaltsStepAt W w pF tF 0 S_mem ansW memOK
          (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail))
          snap (BitCodec.encode bOut) ∧
        RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) pF tF ansW snap (BitCodec.encode bOut)) :
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let ansW := kgAnsW S ℓ
    let nIO := sessionIOBound ℓ qep n
    let ws := adapterWire S ℓ
    let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < ramTime c1_exec qTot nIO
    ∃ (InvL : ℕ → (Fin 2 → ℕ) → RAMSnapshot R₁.r → Prop),
      (RAMPhaseHaltsStepAt W w R₁.initP R₁.tInit 0 S_mem ansW memOK
        (fun _ snap₀ => InvL qTot counts snap₀) (RAMSnapshot.empty R₁.r) (BitCodec.encode ()) ∧
       RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) R₁.initP R₁.tInit ansW
        (RAMSnapshot.empty R₁.r) (BitCodec.encode ())) ∧
      (∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R₁.r) (gq : (BhCliGA S ℓ).Domain),
        InvL (m + 1) rem snap → 0 < rem (bhQueryKind gq) → (BitCodec.encode gq).length ≤ n →
        let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
        let tH := stepFuel w R₁.tStep R₁.tStepK ws.game gq
        RAMPhaseHaltsStepAt W w R₁.handleP tH 1 S_mem ansW memOK
          (fun out snap' => out.length ≤ cliGameAnsBudget S ℓ qep gq ∧
            BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
            InvL m rem' snap') snap (BitCodec.encode gq) ∧
        RAMPhaseCanonQueriesWhere W w (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq))
          R₁.handleP tH ansW snap (BitCodec.encode gq)) ∧
      (∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R₁.r) (bOut : Bool),
        InvL m rem snap →
        RAMPhaseHaltsStepAt W w R₁.finishP R₁.tFin 0 S_mem ansW memOK
          (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail))
          snap (BitCodec.encode bOut) ∧
        RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) R₁.finishP R₁.tFin ansW
          snap (BitCodec.encode bOut)) := by
  rcases R₁ with ⟨rR, initP, handleP, finishP, tInit, tStep, tFin, tStepK⟩
  dsimp only at hR hPI hTI hPH hTS hTK hPF hTF
  subst hR hPI hTI hPH hTS hTK hPF hTF
  intro W ansW nIO ws memOK
  have hRemUpd : ∀ (rem : Fin 2 → ℕ) (gq : (BhCliGA S ℓ).Domain), (∀ k, rem k ≤ counts k) →
      ∀ k, Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1) k ≤ counts k := by
    intro rem gq hrem k
    by_cases heq : bhQueryKind gq = k
    · subst heq
      rw [Function.update_self]
      exact le_trans (Nat.sub_le _ _) (hrem _)
    · rw [Function.update_of_ne (Ne.symm heq)]
      exact hrem k
  let InvL : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → Prop :=
    fun m rem snap => m ≤ qTot ∧ (∀ k, rem k ≤ counts k) ∧ memOK snap.touched ∧ InvS m rem snap
  refine ⟨InvL, ⟨ramPhaseHaltsStepAt_mono_mem_kg (fun _ _ hm hp => ⟨le_rfl, fun _ => le_rfl, hm, hp⟩) hI.1, hI.2⟩,
    ?_, fun m rem snap bOut ⟨hqLe, hrem, hTch, hInv⟩ => hF m rem snap bOut hqLe hrem hTch hInv⟩
  intro m rem snap gq ⟨hqLe, hrem, hTch, hInv⟩ hpos hlen
  obtain ⟨hSH, hCH⟩ := hS m rem snap gq (Nat.lt_of_succ_le hqLe) hpos hrem hTch hInv hlen
  exact ⟨ramPhaseHaltsStepAt_mono_mem_kg (fun _ _ hm ⟨h1, h2, hp⟩ =>
    ⟨h1, h2, Nat.le_of_succ_le hqLe, hRemUpd rem gq hrem, hm, hp⟩) hSH, hCH⟩

private theorem n_le_sessionIOBound_kg (ℓ qep n : ℕ) : n ≤ sessionIOBound ℓ qep n := by
  unfold sessionIOBound sessionGameAnsBound
  omega

private theorem list_getD_two_zero_kg (a b d : ℕ) : ([a, b] : List ℕ).getD (0 : Fin 2).val d = a := rfl
private theorem list_getD_two_one_kg (a b d : ℕ) : ([a, b] : List ℕ).getD (1 : Fin 2).val d = b := rfl
private theorem vec2_zero_kg (a b : ℕ) : (![a, b] : Fin 2 → ℕ) 0 = a := rfl
private theorem vec2_one_kg (a b : ℕ) : (![a, b] : Fin 2 → ℕ) 1 = b := rfl

private theorem stepFuel_bounds_of_twoKind_kg (S : Setup) (ℓ qep kFuel0 w n : ℕ)
    (R₁ : OracleRAMTransducer) (hTK : R₁.tStepK = [kFuel0, hop1KFuel1 (sessionIOBound ℓ qep n)]) :
    let nIO := sessionIOBound ℓ qep n
    let ws := adapterWire S ℓ
    let stepMax : Fin 2 → ℕ := ![kFuel0 + ramKindIO w nIO, hop1KFuel1 nIO + ramKindIO w nIO]
    (∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
      stepFuel w R₁.tStep R₁.tStepK ws.game gq ≤ R₁.tStepK.getD (bhQueryKind gq).val 0 + ramKindIO w n) ∧
    (∀ k : Fin 2, R₁.tStepK.getD k.val 0 + ramKindIO w n ≤ stepMax k) ∧
    (∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
      stepFuel w R₁.tStep R₁.tStepK ws.game gq ≤ stepMax (bhQueryKind gq)) := by
  intro nIO ws stepMax
  have h1 : ∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
      stepFuel w R₁.tStep R₁.tStepK ws.game gq ≤ R₁.tStepK.getD (bhQueryKind gq).val 0 + ramKindIO w n := by
    intro gq hlen
    rw [hTK, stepFuel_cons]
    refine (min_le_right _ _).trans ?_
    have hKindEq : ws.game.kind gq = (bhQueryKind gq).val := rfl
    have hEncEq : ws.game.encQ gq = BitCodec.encode gq := rfl
    rw [hKindEq, hEncEq]
    have hio : runnerIOK * ((BitCodec.encode gq).length / w + 1) ≤ ramKindIO w n :=
      Nat.mul_le_mul_left runnerIOK (Nat.add_le_add_right (Nat.div_le_div_right hlen) 1)
    rcases Fin.exists_fin_two.mp ⟨bhQueryKind gq, rfl⟩ with hk | hk
    · rw [hk, list_getD_two_zero_kg, list_getD_two_zero_kg]
      exact Nat.add_le_add_left hio kFuel0
    · rw [hk, list_getD_two_one_kg, list_getD_two_one_kg]
      exact Nat.add_le_add_left hio (hop1KFuel1 nIO)
  have h2 : ∀ k : Fin 2, R₁.tStepK.getD k.val 0 + ramKindIO w n ≤ stepMax k := by
    intro k
    rw [hTK]
    have hio : ramKindIO w n ≤ ramKindIO w nIO :=
      Nat.mul_le_mul_left runnerIOK (Nat.add_le_add_right (Nat.div_le_div_right (n_le_sessionIOBound_kg ℓ qep n)) 1)
    rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
    · dsimp only [stepMax]
      rw [list_getD_two_zero_kg, vec2_zero_kg]
      exact Nat.add_le_add_left hio kFuel0
    · dsimp only [stepMax]
      rw [list_getD_two_one_kg, vec2_one_kg]
      exact Nat.add_le_add_left hio (hop1KFuel1 nIO)
  exact ⟨h1, h2, fun gq hlen => (h1 gq hlen).trans (h2 _)⟩

private theorem handle_canon_of_pc_kg {S : Setup} {ℓ qep w : ℕ} {hwWin : RAMWordWindow w}
    {hℓ : ℓ < 10 ^ 6} {P_sat : KgPSatTy S ℓ w hwWin}
    (pc : PhaseCode) {nIO tH : ℕ} {snap : RAMSnapshot numRegs} {s : P_sat.σ.denote}
    {gq : (BhCliGA S ℓ).Domain} {XS : Env [P_sat.σ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q] → ℕ}
    {Inv : RAMSnapshot numRegs → P_sat.σ.denote → Prop}
    (hCanS :
      let hw0 := hwPos hwWin
      let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
      let J := adapterCompileIfaceR S ℓ w hw0
      let eW := adapterWireIsoR S ℓ w hw0
      let E := hop1EMF ℓ w
      let EC := kgEC S ℓ w hwWin hℓ
      let ansW := kgAnsW S ℓ
      GenCanonCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ))
        (hop1KindMatchDomPred S ℓ w nIO hw0 (bhQueryKind gq))
        (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq)) w (@sEnc (atomicSig ℓ X25519Pt) _)
        qcSpec.A (compileComp w E EC P_sat.handle) (compLen E EC P_sat.handle)
        (compReq E EC P_sat.handle)
        (fun ρ => 35 * costAtS P_sat.handle ρ + exactX qcSpec.A E EC P_sat.handle ρ) P_sat.handle)
    (hroomS : compReq (hop1EMF ℓ w) (kgEC S ℓ w hwWin hℓ) P_sat.handle ≤ pc.room)
    (hFB :
      let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
      let E := hop1EMF ℓ w
      let EC := kgEC S ℓ w hwWin hℓ
      let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
      35 * costAtS P_sat.handle ρ + exactX qcSpec.A E EC P_sat.handle ρ ≤
      35 * costAtS P_sat.handle ρ + XS ρ)
    (hFitsS_s : compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _)
      (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A P_sat.handle
      (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)))
    (hQDom : WireQDom (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
      (hop1KindMatchDomPred S ℓ w nIO (hwPos hwWin) (bhQueryKind gq))
      (wireEval P_sat.handle (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))))
    (hDsS :
      let hw0 := hwPos hwWin
      let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
      let J := adapterCompileIfaceR S ℓ w hw0
      let E := hop1EMF ℓ w
      let EC := kgEC S ℓ w hwWin hℓ
      let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
      DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A pc
        (compilePhase w E EC pc P_sat.handle) (compLen E EC P_sat.handle)
        (35 * costAtS P_sat.handle ρ + XS ρ) snap (BitCodec.encode gq) P_sat.handle ρ id
        (Hop1StepRelCanon S ℓ w (cliGameAnsBudget S ℓ qep gq) hw0 P_sat gq Inv)) :
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
      (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq))
      (compilePhase w (hop1EMF ℓ w) (kgEC S ℓ w hwWin hℓ) pc P_sat.handle) tH (kgAnsW S ℓ)
      snap (BitCodec.encode gq) :=
  ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso (adapterWireIsoR S ℓ w (hwPos hwWin))
    (kgAnsW S ℓ) w (@sEnc (atomicSig ℓ X25519Pt) _) (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
    (hop1KindMatchDomPred S ℓ w nIO (hwPos hwWin) (bhQueryKind gq))
    (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq)) pc P_sat.handle hCanS hroomS _ tH snap
    (BitCodec.encode gq) _ hFB id _ hFitsS_s hQDom hDsS

section PhaseBundle

variable (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (kFuel0 cI cH cF w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
  (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart (∑ k ∈ Finset.range qStart, qs k))
  (hFitsRam : Fits w (ramTime
    (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
    (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n)))
  (P_sat : KgPSatTy S ℓ w hwWin) (Reach : ℕ → P_sat.σ.denote → Prop)
  (H : Hop1KeygenAbstractSpec S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) kFuel0 cI cH cF
    w n hwWin hℓ P_sat Reach)

include hWC hFitsRam H

omit hWC in
private theorem abstract_cliHop1Keygen_dsInit :
    let hw0 := hwPos hwWin
    let J := adapterCompileIfaceR S ℓ w hw0
    let E := hop1EMF ℓ w
    let EC := kgEC S ℓ w hwWin hℓ
    let W0 := cliHop1KeygenPhaseWitnessOf S ℓ qep b qStart qs kFuel0 w n hwWin hℓ P_sat Reach
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let ws := adapterWire S ℓ
    DesSerOK J w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) W0.rc.init
      (compilePhase w E EC W0.rc.init P_sat.init)
      (compLen E EC P_sat.init) (35 * P_sat.init.cost + W0.rc.init.xMax)
      (RAMSnapshot.empty numRegs) (ws.cIn.encode ()) (.prod .unit P_sat.σ)
      (.cons () .nil : Env [.unit]) id
      (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ W0.InvN qTot counts p.2 q.2) := by
  intro hw0 J E EC W0 qDR qTot counts ws
  have ⟨⟨_, hNodes, _, _⟩, ⟨cIEq, cFEq, hcI24, hcF4, hk0Eq, hSplit, hTotI, _, _⟩, _⟩ := H
  let nIO := sessionIOBound ℓ qep n
  let FB := compNatFB nIO
  let HB := compNatHB nIO
  let Δ_init := (w + 25) + (35 * P_sat.init.cost + 50000)
  let Δ₁ := hop1KFuel1 nIO
  let Δ_fin := (w + 50) + (35 * P_sat.finish.cost + 5000)
  let Hm := hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0) (counts 1) + Δ_fin
  obtain ⟨_, _, _, hLayI, _, _⟩ := cliHop1KeygenRC_of_req_and_layout S ℓ qep kFuel0 w n hwWin hℓ P_sat hNodes
  have hHmB := cliHop1KeygenHm_of_add_tSS_le_ramTime S ℓ qep b qStart qDR kFuel0 cI cH cF w n
    hwWin hℓ P_sat cIEq cFEq hcI24 hcF4 hk0Eq hSplit
  have hW_SI : NatWidthAt w Hm 10 :=
    ⟨hw0, fits_mono hFitsRam ((Nat.add_le_add_left (by unfold cliNatTSS; omega) Hm).trans hHmB)⟩
  let pcI := compInitPC ℓ w X25519Pt hw0 FB HB (3 + compReq E EC P_sat.init) 50000
    (compLen E EC P_sat.init) (w + 25) 10 3
  have hHp1 : HB + Δ_init ≤ hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0 - counts 0) (counts 1 - counts 1) := by
    rw [Nat.sub_self, Nat.sub_self, hp2Kind_zero]
  have hHp2 : hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0 - counts 0) (counts 1 - counts 1) ≤ Hm := by
    rw [Nat.sub_self, Nat.sub_self]
    exact (hp2Kind_mono (Nat.zero_le _) (Nat.zero_le _)).trans (Nat.le_add_right _ _)
  exact desSerOK_congr_pc_prog P_sat.init (sEnc_eq_aEnc ℓ X25519Pt).symm (rfl : pcI = W0.rc.init)
    (compInitPC_desSerOK_at hw0 RAMMacros.none FB HB 3 _ _ Hm 50000
      (compLen E EC P_sat.init) (35 * P_sat.init.cost + 50000) (w + 25) 10 _
      (hTotI.1 pcI.offs pcI.dst pcI.pre.length) ws.cIn ws.cAIn rfl rfl hW_SI hLayI hHp1 hHp2 le_rfl le_rfl)

private theorem abstract_cliHop1Keygen_stepCore :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let J := adapterCompileIfaceR S ℓ w hw0
    let E := hop1EMF ℓ w
    let EC := kgEC S ℓ w hwWin hℓ
    let W0 := cliHop1KeygenPhaseWitnessOf S ℓ qep b qStart qs kFuel0 w n hwWin hℓ P_sat Reach
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let ws := adapterWire S ℓ
    ∀ m rem gq snap s, m < qTot → 0 < rem (bhQueryKind gq) →
      (∀ k, rem k ≤ counts k) → (BitCodec.encode gq).length ≤ n →
      W0.InvN (m + 1) rem snap s → W0.Reach (m + 1) s →
      let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
      W0.rc.step.tPre + (35 * costAtS P_sat.handle ρ + W0.XS ρ) + W0.rc.step.tSuf + 1 ≤ W0.fS gq ∧
      DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A W0.rc.step
        (compilePhase w E EC W0.rc.step P_sat.handle) (compLen E EC P_sat.handle)
        (35 * costAtS P_sat.handle ρ + W0.XS ρ) snap (ws.game.encQ gq) P_sat.handle ρ id
        (Hop1StepRelCanon S ℓ w (cliGameAnsBudget S ℓ qep gq) hw0 P_sat gq
          (W0.InvN m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)))) := by
  intro hw0 qcSpec J E EC W0 qDR qTot counts ws m rem gq snap s _ hremPos hremLe hlen hInv hReach ρ
  have ⟨⟨_, hNodes, _, _⟩, ⟨cIEq, cFEq, hcI24, hcF4, hk0Eq, hSplit, _, hTotS, _⟩, _, _, _, _,
    ⟨hRespBits, hRespAns, hKind0, hKind1⟩⟩ := H
  let hw4 := hwFour hwWin
  let nIO := sessionIOBound ℓ qep n
  let FB := compNatFB nIO
  let HB := compNatHB nIO
  let Δ_init := (w + 25) + (35 * P_sat.init.cost + 50000)
  let Δ₁ := hop1KFuel1 nIO
  let Δ_fin := (w + 50) + (35 * P_sat.finish.cost + 5000)
  let Hm := hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0) (counts 1) + Δ_fin
  have hBud : W0.rc.step.tPre + (35 * costAtS P_sat.handle ρ + W0.XS ρ) + W0.rc.step.tSuf + 1 ≤ W0.fS gq := by
    rcases Fin.exists_fin_two.mp ⟨bhQueryKind gq, rfl⟩ with hk | hk
    · dsimp only [W0, cliHop1KeygenPhaseWitnessOf, cliHop1KeygenFS]
      rw [show (bhQueryKind gq).val = 0 by rw [hk]; rfl]
      exact hKind0 (m + 1) s gq hReach hk hlen
    · dsimp only [W0, cliHop1KeygenPhaseWitnessOf, cliHop1KeygenFS]
      rw [show (bhQueryKind gq).val = 1 by rw [hk]; rfl]
      exact hKind1 s gq hk hlen
  refine ⟨hBud, ?_⟩
  obtain ⟨_, _, _, _, hLayS, _⟩ := cliHop1KeygenRC_of_req_and_layout S ℓ qep kFuel0 w n hwWin hℓ P_sat hNodes
  let roomS := 3 + compReq E EC P_sat.handle
  have hLayS' : LayoutOK FB HB 3 roomS := hLayS
  have hHmB := cliHop1KeygenHm_of_add_tSS_le_ramTime S ℓ qep b qStart qDR kFuel0 cI cH cF w n
    hwWin hℓ P_sat cIEq cFEq hcI24 hcF4 hk0Eq hSplit
  have hW_SS : NatWidthAt w Hm (cliNatTSS ℓ) := ⟨hw0, fits_mono hFitsRam hHmB⟩
  have hFitsNIO : Fits w nIO :=
    lt_of_lt_of_le hWC.2.2 (Nat.pow_le_pow_right (by decide) (Nat.sub_le w 20))
  let pcS := cliHandlePC S ℓ w X25519Pt hw4 FB roomS (kFuel0 + Δ₁)
    (compLen E EC P_sat.handle) (bhQueryTD w n) (cliNatTSS ℓ) 3
  let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
  let hp_cur := hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0 - rem 0) (counts 1 - rem 1)
  let hp_next := hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0 - rem' 0) (counts 1 - rem' 1)
  have hBud0 : (bhQueryTD w n + 5) + (35 * costAtS P_sat.handle ρ + W0.XS ρ) +
      (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤ cliHop1KeygenFS S ℓ kFuel0 nIO gq := hBud
  have hStepHp := step_hp2Kind_bounds_kg HB Δ_init Δ_fin hremPos hremLe (tB_le_of_phase_bud_kg hBud0)
  have hRespTS : ∀ v ∈ gsupp J qcSpec.A (wireEval P_sat.handle ρ),
      2 + 3 + (5 + (cliRespPairSer S ℓ w X25519Pt []).time ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq, v.1) + 5) ≤
        cliNatTSS ℓ := fun v hv =>
    (cliRespPairSer_tS_le S ℓ w X25519Pt gq v.1).trans
      (Nat.add_le_add (Nat.mul_le_mul_left 64 (hRespBits (m + 1) s gq hReach hlen v hv)) (by decide))
  have hinGq : InOK w HB ((cliBhGame S ℓ).encQ gq) :=
    compNat_inOK hw0 hFitsNIO (hlen.trans (by unfold nIO sessionIOBound sessionGameAnsBound; omega))
  have hDs0 := desSerOKG_congr_pc_prog P_sat.handle (sEnc_eq_aEnc ℓ X25519Pt).symm (rfl : pcS = W0.rc.step)
    (cliHandle_dsStep_strong_at hw4 RAMMacros.none qcSpec.A FB HB 3 roomS hp_cur hp_next Hm (kFuel0 + Δ₁)
      (compLen E EC P_sat.handle) (35 * costAtS P_sat.handle ρ + W0.XS ρ) (bhQueryTD w n) (cliNatTSS ℓ) _
      (hTotS.1 pcS.offs pcS.dst pcS.pre.length) P_sat.handle hRespTS hW_SS hLayS' hStepHp.1 hStepHp.2
      hInv hinGq (bhQueryTD_mono hlen))
  refine desSerOKG_mono_rel hDs0 fun p v hv ⟨⟨hBitsEq, hDecEq⟩, hInv'⟩ => ?_
  have hAnsLe := hRespAns (m + 1) s gq hReach hlen v hv
  refine ⟨?_, hDecEq, by rw [hBitsEq]; exact hAnsLe, hInv'⟩
  rw [show ws.game.decR gq p.1 = (e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1 from hDecEq,
    show p.1 = _ from hBitsEq]
  exact encode_bhCli_sigma_eq gq ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1)

private theorem abstract_cliHop1Keygen_dsFin :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let J := adapterCompileIfaceR S ℓ w hw0
    let E := hop1EMF ℓ w
    let EC := kgEC S ℓ w hwWin hℓ
    let W0 := cliHop1KeygenPhaseWitnessOf S ℓ qep b qStart qs kFuel0 w n hwWin hℓ P_sat Reach
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let ws := adapterWire S ℓ
    ∀ m rem snap s (bOut : Bool), m ≤ qTot → (∀ k, rem k ≤ counts k) → W0.InvN m rem snap s → W0.Reach m s →
      DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A W0.rc.fin
        (compilePhase w E EC W0.rc.fin P_sat.finish) (compLen E EC P_sat.finish)
        (35 * P_sat.finish.cost + W0.rc.fin.xMax) snap (ws.cAOut.encode bOut)
        P_sat.finish (.cons s (.cons bOut .nil)) id (fun p o => ws.cOut.decodeOut p.1 = o) := by
  intro hw0 qcSpec J E EC W0 qDR qTot counts ws m rem snap s bOut _ _ hInv _
  have ⟨⟨_, hNodes, _, _⟩, ⟨cIEq, cFEq, hcI24, hcF4, hk0Eq, hSplit, _, _, hTotF⟩, _⟩ := H
  let nIO := sessionIOBound ℓ qep n
  let FB := compNatFB nIO
  let HB := compNatHB nIO
  let Δ_init := (w + 25) + (35 * P_sat.init.cost + 50000)
  let Δ₁ := hop1KFuel1 nIO
  let Δ_fin := (w + 50) + (35 * P_sat.finish.cost + 5000)
  let Hm := hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0) (counts 1) + Δ_fin
  obtain ⟨_, _, _, _, _, hLayF⟩ := cliHop1KeygenRC_of_req_and_layout S ℓ qep kFuel0 w n hwWin hℓ P_sat hNodes
  have hHmB := cliHop1KeygenHm_of_add_tSS_le_ramTime S ℓ qep b qStart qDR kFuel0 cI cH cF w n
    hwWin hℓ P_sat cIEq cFEq hcI24 hcF4 hk0Eq hSplit
  have hW_SF : NatWidthAt w Hm 23 :=
    ⟨hw0, fits_mono hFitsRam ((Nat.add_le_add_left (by unfold cliNatTSS; omega) Hm).trans hHmB)⟩
  have hFitsNIO : Fits w nIO :=
    lt_of_lt_of_le hWC.2.2 (Nat.pow_le_pow_right (by decide) (Nat.sub_le w 20))
  let pcF := compFinishPC ℓ w X25519Pt hw0 FB (3 + compReq E EC P_sat.finish) 5000
    (compLen E EC P_sat.finish) (w + 50) 23 3
  have hHpFin : hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0 - rem 0) (counts 1 - rem 1) + Δ_fin ≤ Hm :=
    Nat.add_le_add_right (hp2Kind_mono (Nat.sub_le _ _) (Nat.sub_le _ _)) Δ_fin
  have hinB : InOK w HB (ws.cAOut.encode bOut) := compNat_inOK hw0 hFitsNIO
    ((le_of_eq (by cases bOut <;> rfl)).trans ((by norm_num : 1 ≤ 2 ^ 28 + 2 ^ 23).trans
      (two_pow_28_le_sessionIOBound ℓ qep n)))
  exact desSerOKG_congr_pc_prog P_sat.finish (sEnc_eq_aEnc ℓ X25519Pt).symm (rfl : pcF = W0.rc.fin)
    (compFinishPC_desSerOKG_at hw0 RAMMacros.none qcSpec.A FB HB 3 _ _ Hm 5000
      (compLen E EC P_sat.finish) (35 * P_sat.finish.cost + 5000) (w + 50) 23 _
      (hTotF.1 pcF.offs pcF.dst pcF.pre.length) P_sat.finish ws.cAOut ws.cOut rfl rfl
      hW_SF hLayF hHpFin le_rfl le_rfl hInv hinB)

omit hWC in
private theorem abstract_cliHop1Keygen_init_halts_canon :
    let E := hop1EMF ℓ w
    let EC := kgEC S ℓ w hwWin hℓ
    let W0 := cliHop1KeygenPhaseWitnessOf S ℓ qep b qStart qs kFuel0 w n hwWin hℓ P_sat Reach
    let rc := cliHop1KeygenRC_of S ℓ qep kFuel0 w n hwWin hℓ P_sat
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let pI := compilePhase w E EC rc.init P_sat.init
    let tI := phaseFuel 35 rc.init P_sat.init
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let ansW := kgAnsW S ℓ
    RAMPhaseHaltsStepAt W w pI tI 0 W0.S_mem ansW
      (fun touched => ∀ a ∈ touched, a < ramTime c_exec qTot nIO)
      (fun _ snap₀ => ∃ s₀, W0.InvN qTot counts snap₀ s₀ ∧ W0.Reach qTot s₀)
      (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
    RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) pI tI ansW
      (RAMSnapshot.empty numRegs) (BitCodec.encode ()) := by
  intro E EC W0 rc nIO qDR qTot counts c_exec pI tI W ansW
  have ⟨⟨hOps, hNodes, _, hU⟩, ⟨cIEq, cFEq, hcI24, hcF4, hk0Eq, hSplit, hTotI, _, _⟩,
    ⟨hXbI, hXbILe, _, _, _⟩, ⟨hReachI, _⟩, ⟨hFitsI, _, _⟩, ⟨hQDomI, _, _⟩, _⟩ := H
  let hw0 := hwPos hwWin
  let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
  let J := adapterCompileIfaceR S ℓ w hw0
  let eW := adapterWireIsoR S ℓ w hw0
  let sc := adapterSampCodeR S ℓ w hw0
  let ws := adapterWire S ℓ
  let FB := compNatFB nIO
  let HB := compNatHB nIO
  let Δ_init := (w + 25) + (35 * P_sat.init.cost + 50000)
  let Δ₁ := hop1KFuel1 nIO
  let Δ_fin := (w + 50) + (35 * P_sat.finish.cost + 5000)
  let Hm := hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0) (counts 1) + Δ_fin
  obtain ⟨_, _, _, hLayI, _, _⟩ := cliHop1KeygenRC_of_req_and_layout S ℓ qep kFuel0 w n hwWin hℓ P_sat hNodes
  have hHmB := cliHop1KeygenHm_of_add_tSS_le_ramTime S ℓ qep b qStart qDR kFuel0 cI cH cF w n
    hwWin hℓ P_sat cIEq cFEq hcI24 hcF4 hk0Eq hSplit
  have hW_SI : NatWidthAt w Hm 10 :=
    ⟨hw0, fits_mono hFitsRam ((Nat.add_le_add_left (by unfold cliNatTSS; omega) Hm).trans hHmB)⟩
  have hCanI := concreteCompileComp_canonOn_on E sc qcSpec.qc
    (hop1EMF_extOKOn ℓ w 35 hwWin.1 (by norm_num))
    (atomicSampCodeR_ok35' (O := atomicPureOps ℓ X25519Pt) (I := J)
      (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) qcSpec.A hwWin.1 rfl)
    (cliHop1QueryCodeTotal_canonOn_inst S ℓ w hwWin hℓ (B_cost := 35)
      (hop1DomPred S ℓ w nIO hw0) (hop1OnlyBhQBufOK S ℓ nIO) (fun _ _ _ h => h))
    (le_refl 35) (by have := hwWin.2; omega) hXbI hOps.1 hU.init
  have hDsI := abstract_cliHop1Keygen_dsInit S ℓ qep b qStart qs kFuel0 cI cH cF w n hwWin hℓ hFitsRam P_sat Reach H
  let pcI := compInitPC ℓ w X25519Pt hw0 FB HB (3 + compReq E EC P_sat.init) 50000
    (compLen E EC P_sat.init) (w + 25) 10 3
  have hroomI : compReq E EC P_sat.init ≤ W0.rc.init.room := Nat.le_add_left _ 3
  obtain ⟨hlBI, _, htimeI, hokI⟩ := compilePhase_compOKGHT_of_genOKCHT pcI
    (compileComp_hop1_okOnHT hwWin RAMMacros.none (hop1WireShortAns S ℓ w hw0) qcSpec.A qcSpec.qc
      (cliHop1QueryCodeTotal_okOnHT_inst S ℓ w hwWin hℓ (B_cost := 35)) hXbI hOps.1 hU.init)
    (Nat.le_add_left _ 3)
  have hTchI_wire : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ))
        (ramRunPhase (spec := wireSpec J) w RAMMacros.none pI tI (RAMSnapshot.empty numRegs) (BitCodec.encode ())) →
      ∀ a ∈ c_end.touched, a < ramTime c_exec qTot nIO :=
    touched_where_congr_pc_prog P_sat.init (rfl : pcI = W0.rc.init)
      (compInitPC_touched_where_at (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) hw0 RAMMacros.none
        qcSpec.A FB HB 3 _ (hp2Kind HB Δ_init kFuel0 Δ₁ 0 0) Hm 50000
        (compLen E EC P_sat.init) (35 * P_sat.init.cost + 50000) (w + 25) 10
        ((Nat.add_le_add_left (by unfold cliNatTSS; omega) Hm).trans hHmB)
        _ hlBI P_sat.init hW_SI hLayI (by rw [hp2Kind_zero])
        ((hp2Kind_mono (Nat.zero_le _) (Nat.zero_le _)).trans (Nat.le_add_right _ _))
        le_rfl le_rfl (BitCodec.encode ()) rfl
        (le_trans (htimeI (.cons () .nil)) (Nat.add_le_add_left hXbILe _))
        (compFitsW_congr_enc P_sat.init (sEnc_eq_aEnc ℓ X25519Pt) hFitsI) hokI tI)
  have hHaltI := desSerOKG_totalGenOKCF_halts_wireIso eW ansW w (@sEnc (atomicSig ℓ X25519Pt) _)
    qcSpec.A W0.rc.init P_sat.init hTotI hroomI (35 * P_sat.init.cost + W0.rc.init.xMax) tI
    (RAMSnapshot.empty numRegs) (BitCodec.encode ()) (.cons () .nil) (Nat.add_le_add_left hXbILe _)
    le_rfl le_rfl id (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ W0.InvN qTot counts p.2 q.2)
    hFitsI (desSerOKG_of_desSerOK hDsI) hTchI_wire
    (fun _ snap₀ => ∃ s₀, W0.InvN qTot counts snap₀ s₀ ∧ W0.Reach qTot s₀)
    (fun _ _ v hv hRel => ⟨v.2, hRel.2, hReachI v hv⟩)
  exact ⟨ramPhaseHaltsStepAt_of_haltsAt_kg W hw0 (shortAnsNonemptyAt_hop1_uncond S ℓ) rfl rfl hHaltI
      (fun h => touched_wireIso eW ansW (fun hW0 => hTchI_wire hW0) h),
    ramPhaseCanonQueriesWhere_of_desSerOK_wireIso eW ansW w (@sEnc (atomicSig ℓ X25519Pt) _)
      qcSpec.A (hop1DomPred S ℓ w nIO hw0) (hop1OnlyBhQBufOK S ℓ nIO) W0.rc.init P_sat.init hCanI
      hroomI (35 * P_sat.init.cost + W0.rc.init.xMax) tI (RAMSnapshot.empty numRegs)
      (BitCodec.encode ()) (.cons () .nil) (Nat.add_le_add_left hXbILe _) id
      (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ W0.InvN qTot counts p.2 q.2) hFitsI hQDomI hDsI⟩

private theorem abstract_cliHop1Keygen_handle_halts_canon_flat :
    let E := hop1EMF ℓ w
    let EC := kgEC S ℓ w hwWin hℓ
    let W0 := cliHop1KeygenPhaseWitnessOf S ℓ qep b qStart qs kFuel0 w n hwWin hℓ P_sat Reach
    let rc := cliHop1KeygenRC_of S ℓ qep kFuel0 w n hwWin hℓ P_sat
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let ks := [kFuel0, hop1KFuel1 nIO]
    let pH := compilePhase w E EC rc.step P_sat.handle
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let ansW := kgAnsW S ℓ
    let ws := adapterWire S ℓ
    ∀ m rem snap s (gq : (BhCliGA S ℓ).Domain),
      m < qTot → 0 < rem (bhQueryKind gq) → (∀ k, rem k ≤ counts k) →
      (∀ a ∈ snap.touched, a < ramTime c_exec qTot nIO) →
      W0.InvN (m + 1) rem snap s → W0.Reach (m + 1) s → (BitCodec.encode gq).length ≤ n →
      let tH := stepFuel w (phaseFuel 35 rc.step P_sat.handle) ks ws.game gq
      RAMPhaseHaltsStepAt W w pH tH 1 W0.S_mem ansW
        (fun touched => ∀ a ∈ touched, a < ramTime c_exec qTot nIO)
        (fun out snap' => out.length ≤ cliGameAnsBudget S ℓ qep gq ∧
          BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
          ∃ s', W0.InvN m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) snap' s' ∧ W0.Reach m s')
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere W w (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq)) pH tH ansW
        snap (BitCodec.encode gq) := by
  intro E EC W0 rc nIO qDR qTot counts c_exec ks pH W ansW ws m rem snap s gq hm hremPos hremLe
    hsnapTch hInv hReach hlen tH
  have ⟨⟨hOps, hNodes, _, hU⟩, ⟨cIEq, cFEq, hcI24, hcF4, hk0Eq, hSplit, _, hTotS, _⟩,
    ⟨_, _, hXbS, _, _⟩, ⟨_, hReachS⟩, ⟨_, hFitsS, _⟩, ⟨_, hQDomK, _⟩, ⟨hRespBits, _, _, _⟩⟩ := H
  let hw0 := hwPos hwWin
  let hw4 := hwFour hwWin
  let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
  let J := adapterCompileIfaceR S ℓ w hw0
  let eW := adapterWireIsoR S ℓ w hw0
  let sc := adapterSampCodeR S ℓ w hw0
  let FB := compNatFB nIO
  let HB := compNatHB nIO
  let Δ_init := (w + 25) + (35 * P_sat.init.cost + 50000)
  let Δ₁ := hop1KFuel1 nIO
  let Δ_fin := (w + 50) + (35 * P_sat.finish.cost + 5000)
  let Hm := hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0) (counts 1) + Δ_fin
  let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
  obtain ⟨_, _, _, _, hLayS, _⟩ := cliHop1KeygenRC_of_req_and_layout S ℓ qep kFuel0 w n hwWin hℓ P_sat hNodes
  let roomS := 3 + compReq E EC P_sat.handle
  have hLayS' : LayoutOK FB HB 3 roomS := hLayS
  have hHmB := cliHop1KeygenHm_of_add_tSS_le_ramTime S ℓ qep b qStart qDR kFuel0 cI cH cF w n
    hwWin hℓ P_sat cIEq cFEq hcI24 hcF4 hk0Eq hSplit
  have hW_SS : NatWidthAt w Hm (cliNatTSS ℓ) := ⟨hw0, fits_mono hFitsRam hHmB⟩
  have hFitsNIO : Fits w nIO :=
    lt_of_lt_of_le hWC.2.2 (Nat.pow_le_pow_right (by decide) (Nat.sub_le w 20))
  have hFitsS_s := hFitsS m s gq hm hReach hlen
  obtain ⟨hBud, hDsS⟩ := abstract_cliHop1Keygen_stepCore S ℓ qep b qStart qs kFuel0 cI cH cF w n
    hwWin hℓ hWC hFitsRam P_sat Reach H m rem gq snap s hm hremPos hremLe hlen hInv hReach
  have hFuelS := hBud.trans (cliHop1KeygenFS_le_stepFuel_of S ℓ qep kFuel0 w n hwWin hℓ P_sat gq)
  let pcS := cliHandlePC S ℓ w X25519Pt hw4 FB roomS (kFuel0 + Δ₁)
    (compLen E EC P_sat.handle) (bhQueryTD w n) (cliNatTSS ℓ) 3
  have hroomS : compReq E EC P_sat.handle ≤ W0.rc.step.room := Nat.le_add_left _ 3
  obtain ⟨hlBS, _, htimeS, hokS⟩ := compilePhase_compOKGHT_of_genOKCFHT pcS
    (compileComp_hop1_okAt_onOHT hwWin RAMMacros.none (hop1WireShortAns S ℓ w hw0) qcSpec.A qcSpec.qc
      (cliHop1QueryCodeTotal_okOnHT_inst S ℓ w hwWin hℓ (B_cost := 35)) hXbS hOps.2.1 hU.handle)
    (Nat.le_add_left _ 3)
  let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
  let hp_cur := hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0 - rem 0) (counts 1 - rem 1)
  let hp_next := hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0 - rem' 0) (counts 1 - rem' 1)
  have hBud0 : (bhQueryTD w n + 5) + (35 * costAtS P_sat.handle ρ + W0.XS ρ) +
      (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤ cliHop1KeygenFS S ℓ kFuel0 nIO gq := hBud
  have hStepHp := step_hp2Kind_bounds_kg HB Δ_init Δ_fin hremPos hremLe (tB_le_of_phase_bud_kg hBud0)
  have hRespTS : ∀ v ∈ gsupp J qcSpec.A (wireEval P_sat.handle ρ),
      2 + 3 + (5 + (cliRespPairSer S ℓ w X25519Pt []).time ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq, v.1) + 5) ≤
        cliNatTSS ℓ := fun v hv =>
    (cliRespPairSer_tS_le S ℓ w X25519Pt gq v.1).trans
      (Nat.add_le_add (Nat.mul_le_mul_left 64 (hRespBits (m + 1) s gq hReach hlen v hv)) (by decide))
  have hinGq : InOK w HB ((cliBhGame S ℓ).encQ gq) :=
    compNat_inOK hw0 hFitsNIO (hlen.trans (by unfold nIO sessionIOBound sessionGameAnsBound; omega))
  have hTchS_wire : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ))
        (ramRunPhase (spec := wireSpec J) w RAMMacros.none pH tH snap (BitCodec.encode gq)) →
      ∀ a ∈ c_end.touched, a < ramTime c_exec qTot nIO :=
    touched_where_congr_pc_prog P_sat.handle (rfl : pcS = W0.rc.step)
      (cliHandlePC_touched_where_at (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) hw4 RAMMacros.none
        qcSpec.A FB HB 3 roomS hp_cur hp_next Hm (kFuel0 + Δ₁) (compLen E EC P_sat.handle)
        (35 * costAtS P_sat.handle ρ + W0.XS ρ) (bhQueryTD w n) (cliNatTSS ℓ) hHmB _ hlBS
        P_sat.handle gq hRespTS hW_SS hLayS' hStepHp.1 hStepHp.2 snap hsnapTch hInv hinGq
        (bhQueryTD_mono hlen) (htimeS ρ) (compFitsW_congr_enc P_sat.handle (sEnc_eq_aEnc ℓ X25519Pt) hFitsS_s)
        hokS tH)
  have hHaltS := desSerOKG_totalGenOKCF_halts_wireIso eW ansW w (@sEnc (atomicSig ℓ X25519Pt) _)
    qcSpec.A W0.rc.step P_sat.handle hTotS hroomS (35 * costAtS P_sat.handle ρ + W0.XS ρ) tH
    snap (BitCodec.encode gq) ρ le_rfl hFuelS le_rfl id
    (Hop1StepRelCanon S ℓ w (cliGameAnsBudget S ℓ qep gq) hw0 P_sat gq (W0.InvN m rem'))
    hFitsS_s hDsS hTchS_wire
    (fun out snap' => out.length ≤ cliGameAnsBudget S ℓ qep gq ∧
      BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
      ∃ s', W0.InvN m rem' snap' s' ∧ W0.Reach m s')
    (fun _ _ v hv hRel => ⟨hRel.2.2.1, hRel.1, v.2, hRel.2.2.2, hReachS m s hm hReach gq hlen v hv⟩)
  have hEC : asmExtCodeC (O := atomicPureOps ℓ X25519Pt) sc qcSpec.qc concreteCompMapCfmCode = EC := rfl
  have hqcCanK := cliHop1QueryCodeTotal_canonOn_inst S ℓ w hwWin hℓ (B_cost := 35)
    (hop1KindMatchDomPred S ℓ w nIO hw0 (bhQueryKind gq))
    (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq))
    (fun _ _ _ ⟨hlenX, bq, hkq, hbs⟩ => ⟨bq, hkq, by rw [hbs, List.length_cons] at hlenX; omega,
      by rw [hbs, List.length_cons], hbs⟩)
  have hCanSK := genCanonCF_congr_EC P_sat.handle hEC
    (asmCompileComp_canonAtOn_on E sc qcSpec.qc concreteCompMapCfmCode
      (hop1EMF_extOKOn ℓ w 35 hwWin.1 (by norm_num))
      (atomicSampCodeR_ok35' (O := atomicPureOps ℓ X25519Pt) (I := J)
        (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) qcSpec.A hwWin.1 rfl)
      hqcCanK (concreteLoopCanonOK sc qcSpec.qc (le_refl 35)) (by decide)
      (by have := hwWin.2; omega) (compXB_congr_EC P_sat.handle hEC.symm hXbS) hOps.2.1 hU.handle)
  refine ⟨ramPhaseHaltsStepAt_of_haltsAt_kg W hw0 (shortAnsNonemptyAt_hop1_uncond S ℓ) rfl rfl hHaltS
      (fun h => touched_wireIso eW ansW (fun hW0 => hTchS_wire hW0) h), ?_⟩
  generalize (tH : ℕ) = fuelH
  have hpH : pH = compilePhase w E EC W0.rc.step P_sat.handle :=
    congrArg (fun rc' => compilePhase w E EC rc'.step P_sat.handle) (rfl : rc = W0.rc)
  rw [hpH]
  exact handle_canon_of_pc_kg (qep := qep) (XS := W0.XS) (Inv := W0.InvN m rem')
    W0.rc.step hCanSK hroomS le_rfl hFitsS_s (hQDomK (m + 1) s gq hReach hlen) hDsS

private theorem abstract_cliHop1Keygen_finish_halts_canon :
    let E := hop1EMF ℓ w
    let EC := kgEC S ℓ w hwWin hℓ
    let W0 := cliHop1KeygenPhaseWitnessOf S ℓ qep b qStart qs kFuel0 w n hwWin hℓ P_sat Reach
    let rc := cliHop1KeygenRC_of S ℓ qep kFuel0 w n hwWin hℓ P_sat
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let pF := compilePhase w E EC rc.fin P_sat.finish
    let tF := phaseFuel 35 rc.fin P_sat.finish
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let ansW := kgAnsW S ℓ
    ∀ m rem snap s (bOut : Bool), m ≤ qTot → (∀ k, rem k ≤ counts k) →
      (∀ a ∈ snap.touched, a < ramTime c_exec qTot nIO) → W0.InvN m rem snap s → W0.Reach m s →
      RAMPhaseHaltsStepAt W w pF tF 0 W0.S_mem ansW
        (fun touched => ∀ a ∈ touched, a < ramTime c_exec qTot nIO)
        (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail))
        snap (BitCodec.encode bOut) ∧
      RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) pF tF ansW snap (BitCodec.encode bOut) := by
  intro E EC W0 rc nIO qDR qTot counts c_exec pF tF W ansW m rem snap s bOut hm hremLe hsnapTch hInv hReach
  have ⟨⟨hOps, hNodes, _, hU⟩, ⟨cIEq, cFEq, hcI24, hcF4, hk0Eq, hSplit, _, _, hTotF⟩,
    ⟨_, _, _, hXbF, hXbFLe⟩, _, ⟨_, _, hFitsF⟩, ⟨_, _, hQDomF⟩, _⟩ := H
  let hw0 := hwPos hwWin
  let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
  let J := adapterCompileIfaceR S ℓ w hw0
  let eW := adapterWireIsoR S ℓ w hw0
  let sc := adapterSampCodeR S ℓ w hw0
  let ws := adapterWire S ℓ
  let FB := compNatFB nIO
  let HB := compNatHB nIO
  let Δ_init := (w + 25) + (35 * P_sat.init.cost + 50000)
  let Δ₁ := hop1KFuel1 nIO
  let Δ_fin := (w + 50) + (35 * P_sat.finish.cost + 5000)
  let Hm := hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0) (counts 1) + Δ_fin
  obtain ⟨_, _, _, _, _, hLayF⟩ := cliHop1KeygenRC_of_req_and_layout S ℓ qep kFuel0 w n hwWin hℓ P_sat hNodes
  have hHmB := cliHop1KeygenHm_of_add_tSS_le_ramTime S ℓ qep b qStart qDR kFuel0 cI cH cF w n
    hwWin hℓ P_sat cIEq cFEq hcI24 hcF4 hk0Eq hSplit
  have hW_SF : NatWidthAt w Hm 23 :=
    ⟨hw0, fits_mono hFitsRam ((Nat.add_le_add_left (by unfold cliNatTSS; omega) Hm).trans hHmB)⟩
  have hFitsNIO : Fits w nIO :=
    lt_of_lt_of_le hWC.2.2 (Nat.pow_le_pow_right (by decide) (Nat.sub_le w 20))
  have hFitsF_s := hFitsF m s bOut hm hReach
  have hCanF := concreteCompileComp_canonOn_on E sc qcSpec.qc
    (hop1EMF_extOKOn ℓ w 35 hwWin.1 (by norm_num))
    (atomicSampCodeR_ok35' (O := atomicPureOps ℓ X25519Pt) (I := J)
      (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) qcSpec.A hwWin.1 rfl)
    (cliHop1QueryCodeTotal_canonOn_inst S ℓ w hwWin hℓ (B_cost := 35)
      (hop1DomPred S ℓ w nIO hw0) (hop1OnlyBhQBufOK S ℓ nIO) (fun _ _ _ h => h))
    (le_refl 35) (by have := hwWin.2; omega) hXbF hOps.2.2 hU.finish
  have hDsF := abstract_cliHop1Keygen_dsFin S ℓ qep b qStart qs kFuel0 cI cH cF w n hwWin hℓ hWC
    hFitsRam P_sat Reach H m rem snap s bOut hm hremLe hInv hReach
  let pcF := compFinishPC ℓ w X25519Pt hw0 FB (3 + compReq E EC P_sat.finish) 5000
    (compLen E EC P_sat.finish) (w + 50) 23 3
  have hroomF : compReq E EC P_sat.finish ≤ W0.rc.fin.room := Nat.le_add_left _ 3
  obtain ⟨hlBF, _, htimeF, hokF⟩ := compilePhase_compOKGHT_of_genOKCHT pcF
    (compileComp_hop1_okOnHT hwWin RAMMacros.none (hop1WireShortAns S ℓ w hw0) qcSpec.A qcSpec.qc
      (cliHop1QueryCodeTotal_okOnHT_inst S ℓ w hwWin hℓ (B_cost := 35)) hXbF hOps.2.2 hU.finish)
    (Nat.le_add_left _ 3)
  have hHpFin : hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0 - rem 0) (counts 1 - rem 1) + Δ_fin ≤ Hm :=
    Nat.add_le_add_right (hp2Kind_mono (Nat.sub_le _ _) (Nat.sub_le _ _)) Δ_fin
  have hinB : InOK w HB (BitCodec.encode bOut) := compNat_inOK hw0 hFitsNIO
    ((le_of_eq (by cases bOut <;> rfl)).trans ((by norm_num : 1 ≤ 2 ^ 28 + 2 ^ 23).trans
      (two_pow_28_le_sessionIOBound ℓ qep n)))
  have hTchF_wire : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ))
        (ramRunPhase (spec := wireSpec J) w RAMMacros.none pF tF snap (BitCodec.encode bOut)) →
      ∀ a ∈ c_end.touched, a < ramTime c_exec qTot nIO :=
    touched_where_congr_pc_prog P_sat.finish (rfl : pcF = W0.rc.fin)
      (compFinishPC_touched_where_at (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) hw0 RAMMacros.none
        qcSpec.A FB HB 3 (3 + compReq E EC P_sat.finish)
        (hp2Kind HB Δ_init kFuel0 Δ₁ (counts 0 - rem 0) (counts 1 - rem 1)) Hm 5000
        (compLen E EC P_sat.finish) (35 * P_sat.finish.cost + 5000) (w + 50) 23
        ((Nat.add_le_add_left (by unfold cliNatTSS; omega) Hm).trans hHmB)
        _ hlBF P_sat.finish hW_SF hLayF hHpFin le_rfl le_rfl snap hsnapTch hInv (BitCodec.encode bOut)
        rfl hinB (le_trans (htimeF (.cons s (.cons bOut .nil))) (Nat.add_le_add_left (hXbFLe s bOut) _))
        (compFitsW_congr_enc P_sat.finish (sEnc_eq_aEnc ℓ X25519Pt) hFitsF_s) hokF tF)
  have hDsF_bits := desSerOKG_congr_pc_prog P_sat.finish (sEnc_eq_aEnc ℓ X25519Pt).symm (rfl : pcF = W0.rc.fin)
    (compFinishPC_desSerOKG_bits_at_kg hw0 RAMMacros.none qcSpec.A FB HB 3 _ _ Hm 5000
      (compLen E EC P_sat.finish) (35 * P_sat.finish.cost + 5000) (w + 50) 23 _ hlBF P_sat.finish
      hW_SF hLayF hHpFin le_rfl le_rfl hInv hinB)
  have hHaltF := desSerOKG_totalGenOKCF_halts_wireIso eW ansW w (@sEnc (atomicSig ℓ X25519Pt) _)
    qcSpec.A W0.rc.fin P_sat.finish hTotF hroomF (35 * P_sat.finish.cost + W0.rc.fin.xMax) tF
    snap (BitCodec.encode bOut) (.cons s (.cons bOut .nil)) (Nat.add_le_add_left (hXbFLe s bOut) _)
    le_rfl le_rfl id (fun p o => p.1 = BitCodec.encode o) hFitsF_s hDsF_bits hTchF_wire
    (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail))
    (fun out _ v _ hRel => ⟨v, [], by change out = BitCodec.encode v at hRel; rw [hRel]; cases v <;> rfl⟩)
  exact ⟨ramPhaseHaltsStepAt_of_haltsAt_kg W hw0 (shortAnsNonemptyAt_hop1_uncond S ℓ) rfl rfl hHaltF
      (fun h => touched_wireIso eW ansW (fun hW0 => hTchF_wire hW0) h),
    ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso eW ansW w (@sEnc (atomicSig ℓ X25519Pt) _)
      qcSpec.A (hop1DomPred S ℓ w nIO hw0) (hop1OnlyBhQBufOK S ℓ nIO) W0.rc.fin P_sat.finish hCanF
      hroomF (35 * P_sat.finish.cost + W0.rc.fin.xMax) tF snap (BitCodec.encode bOut)
      (.cons s (.cons bOut .nil)) (Nat.add_le_add_left (hXbFLe s bOut) _) id
      (fun p o => ws.cOut.decodeOut p.1 = o) hFitsF_s (hQDomF s bOut) hDsF⟩

private theorem abstract_cliHop1Keygen_deqOnAnsPred
    (B_A : CliGameAdversary S ℓ (BitVec 512) → OracleComp (unifSpec + BhG S ℓ) Bool)
    (hDeqSat : ∀ (MP : ModelPrimBundle ℓ X25519Pt) (A : CliGameAdversary S ℓ (BitVec 512)),
      deqOnAnsPred (spec := BhG S ℓ) (bhGoodAns w S ℓ) (B_A A)
        (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
          (P_sat.eval (fun _ => cliGameAdversaryReassoc A) ())))
    (A : CliGameAdversary S ℓ (BitVec 512)) (hA : CliGameAdversaryPerInstanceBounded A b qStart qs)
    (hFitA : AllQueriesFit n (cliGameAdversaryReassoc A))
    (X : UnreachedPqxdhPrimitives) (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams)) :
    let qTot := b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k
    let R₁ := cliHop1KeygenTransducerOf S ℓ qep kFuel0 w n hwWin hℓ P_sat
    let MP := cliModelPrimsA ℓ (modelPrims X realPEParams)
    deqOnAnsPred (spec := BhG S ℓ) (bhGoodAns w S ℓ) (B_A A)
      (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
        (R₁.evalKernel w RAMMacros.none (adapterWire S ℓ) (fun _ => cliGameAdversaryReassoc A) () qTot)) := by
  intro qTot R₁ MP
  let hw0 := hwPos hwWin
  let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
  let E := hop1EMF ℓ w
  let nIO := sessionIOBound ℓ qep n
  let J := adapterCompileIfaceR S ℓ w hw0
  let eW := adapterWireIsoR S ℓ w hw0
  let sc := adapterSampCodeR S ℓ w hw0
  let ws := adapterWire S ℓ
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let counts := bhKindCounts b qStart qDR
  let W0 := cliHop1KeygenPhaseWitnessOf S ℓ qep b qStart qs kFuel0 w n hwWin hℓ P_sat Reach
  have ⟨⟨hOps, _, _, hU⟩, _, ⟨hXbI, hXbILe, hXbS, hXbF, hXbFLe⟩, ⟨hReachI, hReachS⟩,
    ⟨hFitsI, hFitsS, hFitsF⟩, _, _⟩ := H
  have hwB : 23 * w + 30 ≤ 128 * 35 := by
    have := hwWin.2
    omega
  have hExtOn := hop1EMF_extOKOn ℓ w 35 hwWin.1 (by norm_num)
  have hSampOK := atomicSampCodeR_ok35' (O := atomicPureOps ℓ X25519Pt) (I := J)
    (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) qcSpec.A hwWin.1 rfl
  have hGen := gen_of_concreteOn_ops E sc qcSpec.qc (@hop1ActiveTag S ℓ w hw0) P_sat
    hExtOn hSampOK qcSpec.qc_ok hOps hU (le_refl 35) hwB
  have genStep := concreteCompileComp_okAtOn_on E sc qcSpec.qc (@hop1ActiveTag S ℓ w hw0)
    hExtOn hSampOK qcSpec.qc_ok (le_refl 35) hwB hXbS hOps.2.1 hU.handle
  have hDsI := abstract_cliHop1Keygen_dsInit S ℓ qep b qStart qs kFuel0 cI cH cF w n hwWin hℓ hFitsRam P_sat Reach H
  have hDsS_all := abstract_cliHop1Keygen_stepCore S ℓ qep b qStart qs kFuel0 cI cH cF w n hwWin hℓ hWC hFitsRam
    P_sat Reach H
  have hDsF_all := abstract_cliHop1Keygen_dsFin S ℓ qep b qStart qs kFuel0 cI cH cF w n hwWin hℓ hWC hFitsRam
    P_sat Reach H
  have hInitOK : PhaseOK w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A
      R₁.initP R₁.tInit (RAMSnapshot.empty numRegs) (ws.cIn.encode ()) P_sat.init (.cons () .nil) id
      (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ W0.InvN qTot counts p.2 q.2) :=
    phaseOK_of_genOKC (hGen.init hXbI) W0.rc.init (Nat.le_add_left _ 3) _ _ _ hXbILe _ _ hDsI hFitsI
  have hStepOK : ∀ m rem gq snap s, m < qTot → 0 < rem (bhQueryKind gq) →
      (∀ k, rem k ≤ counts k) → (BitCodec.encode gq).length ≤ n →
      W0.InvN (m + 1) rem snap s → W0.Reach (m + 1) s →
      PhaseOKG w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A
        R₁.handleP (W0.fS gq) snap (ws.game.encQ gq) P_sat.handle
        (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)) id
        (fun p v => ws.game.decR gq p.1 = (e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1 ∧
          W0.InvN m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) p.2 v.2) := by
    intro m rem gq snap s hm hpos hrem hgq hI hR
    obtain ⟨hfle, hds⟩ := hDsS_all m rem gq snap s hm hpos hrem hgq hI hR
    exact phaseOKG_mono_rel (fun _ _ h => ⟨h.2.1, h.2.2.2⟩)
      (phaseOKG_mono w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A _ hfle _ _ _ _ _ _
        (phaseOKG_of_genOKCF genStep W0.rc.step (Nat.le_add_left _ 3) snap (ws.game.encQ gq) _ _
          le_rfl id _ hds (hFitsS m s gq hm hR hgq)))
  have hFinOK : ∀ m rem snap s bOut, m ≤ qTot → (∀ k, rem k ≤ counts k) →
      W0.InvN m rem snap s → W0.Reach m s →
      PhaseOKG w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A R₁.finishP R₁.tFin
        snap (ws.cAOut.encode bOut) P_sat.finish (.cons s (.cons bOut .nil)) id
        (fun p o => ws.cOut.decodeOut p.1 = o) :=
    fun m rem snap s bOut hm hrem hI hR =>
      phaseOKG_of_genOKC (hGen.finish hXbF) W0.rc.fin (Nat.le_add_left _ 3) _ _ _ (hXbFLe s bOut) _ _
        (hDsF_all m rem snap s bOut hm hrem hI hR) (hFitsF m s bOut hm hR)
  obtain ⟨hQTotA, hKindA⟩ := isQueryBoundP_cliGameAdversaryReassoc_counts S ℓ b qStart qs A hA
  have hIsRight : IsQueryBoundP (cliGameAdversaryReassoc A) (fun q => q.isRight = true) qTot := by
    convert hQTotA using 2
    rename_i q
    rcases q with _ | _ <;> rfl
  have hK := withKindFuels_compileRedB_kernel_eq_twoKind P_sat W0.rc [kFuel0, hop1KFuel1 nIO]
    (ws.withBridge (wireBridgeT J)) bhQueryKind counts W0.InvN W0.Reach () qTot W0.fS
    (fun gq _ => cliHop1KeygenFS_le_stepFuel_of S ℓ qep kFuel0 w n hwWin hℓ P_sat gq)
    hReachI hReachS hInitOK hStepOK hFinOK (fun _ => cliGameAdversaryReassoc A)
    (fun _ => hIsRight) (fun _ => hKindA) (fun _ => allGameQueries_of_allQueriesFit hFitA)
  let honestW' := fun (q : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain) a =>
    hop1HonestW w S ℓ q a ∧ ShortAnsAt (MPrimGA ℓ X25519Pt + BhGA S ℓ) (kgAnsW S ℓ) q a
  have hImplBridge : eW.impl = wireBridge J := funext fun q => by
    have hbc := adapterBridgeCompatJR S ℓ w hw0 q
    dsimp only [ws, adapterWire] at hbc
    rwa [simulateQ_unifBridge_id] at hbc
  have hAnsOpt : AnswersInOpt (liftImpl (restrictHonest honestW') ∘ₛ wireBridge J) qcSpec.A := by
    rw [show liftImpl (restrictHonest honestW') ∘ₛ wireBridge J =
        liftImpl (restrictHonest honestW' ∘ₛ eW.impl) by
      rw [← hImplBridge]; funext q; simp [QueryImpl.compose, liftImpl, simulateQ_liftImpl]]
    exact answersInOpt_liftImpl _ qcSpec.A
      (answersIn_restrictHonest_comp eW honestW' qcSpec.A fun g x a ha => qcSpec.honest_to_A g x a ha.1)
  have hOptEq := transducer_eval_eq_opt_of_kernel P_sat R₁ w RAMMacros.none
    (ws.withBridge (wireBridgeT J)) (wireBridgeT_toQueryImpl J) qcSpec.A
    (fun _ => cliGameAdversaryReassoc A) () qTot hK (liftImpl (restrictHonest honestW')) hAnsOpt
  have hEvalEq : R₁.eval w RAMMacros.none (ws.withBridge (wireBridgeT J))
        (fun _ => cliGameAdversaryReassoc A) () qTot =
      R₁.evalKernel w RAMMacros.none ws (fun _ => cliGameAdversaryReassoc A) () qTot := by
    rw [← eval_transport eW R₁ w RAMMacros.none ws (wireBridgeT J)
      (fun _ => cliGameAdversaryReassoc A) () qTot fun q => by
        rw [adapterBridgeCompatJR S ℓ w hw0 q, wireBridgeT_toQueryImpl]]
    unfold OracleRAMTransducer.eval
    exact simulateQ_unifBridge_id _ _
  rw [hEvalEq, simulateQ_liftImpl, simulateQ_liftImpl] at hOptEq
  exact (hDeqSat MP A).trans (deqOnAnsPred.of_eqOnAnsPred
    (eqOnAnsPred_simMPrimAdv_of_restrictHonest S ℓ (modelPrims X realPEParams) hP
      (modelPrims_spqrOutBounded X realPEParams) (optionT_lift_inj false hOptEq).symm))

private theorem abstract_cliHop1Keygen_flatStage1_bundle
    (B_A : CliGameAdversary S ℓ (BitVec 512) → OracleComp (unifSpec + BhG S ℓ) Bool)
    (hTlI : tightCompLenSamp hop1KeygenOpLen hop1TagLen 81 P_sat.init ≤ 300)
    (hTlH : tightCompLenSamp hop1KeygenOpLen hop1TagLen 81 P_sat.handle ≤ 140000)
    (hTlF : tightCompLenSamp hop1KeygenOpLen hop1TagLen 81 P_sat.finish ≤ 50)
    (hOpW : compOpW (O := atomicPureOps ℓ X25519Pt) hop1KeygenOpW P_sat.init +
      compOpW (O := atomicPureOps ℓ X25519Pt) hop1KeygenOpW P_sat.handle +
      compOpW (O := atomicPureOps ℓ X25519Pt) hop1KeygenOpW P_sat.finish ≤ 220000)
    (hLitW : compLitW P_sat.init + compLitW P_sat.handle + compLitW P_sat.finish ≤ 15000)
    (hSampI : compSampCount P_sat.init = 0) (hSampH : compSampCount P_sat.handle = 1)
    (hSampF : compSampCount P_sat.finish = 0)
    (hQWI : compQW (@hop1TagQ_kg S ℓ w (hwPos hwWin)) P_sat.init = 0)
    (hQWH : compQW (@hop1TagQ_kg S ℓ w (hwPos hwWin)) P_sat.handle ≤ 50)
    (hQWF : compQW (@hop1TagQ_kg S ℓ w (hwPos hwWin)) P_sat.finish = 0)
    (hTimeLe :
      let nIO := sessionIOBound ℓ qep n
      let qDR := ∑ k ∈ Finset.range qStart, qs k
      let qTot := b.q_total + qStart + qDR
      let counts := bhKindCounts b qStart qDR
      let R₁ := cliHop1KeygenTransducerOf S ℓ qep kFuel0 w n hwWin hℓ P_sat
      let stepMax : Fin 2 → ℕ := ![kFuel0 + ramKindIO w nIO, hop1KFuel1 nIO + ramKindIO w nIO]
      R₁.tInit + (∑ k : Fin 2, counts k * stepMax k) + R₁.tFin ≤
        ramTime (cliAdapterStepCostMin S ℓ b qStart qDR) qTot nIO)
    (hDeqSat : ∀ (MP : ModelPrimBundle ℓ X25519Pt) (A : CliGameAdversary S ℓ (BitVec 512)),
      deqOnAnsPred (spec := BhG S ℓ) (bhGoodAns w S ℓ) (B_A A)
        (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
          (P_sat.eval (fun _ => cliGameAdversaryReassoc A) ()))) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let nIO := sessionIOBound ℓ qep n
    let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let counts := bhKindCounts b qStart qDR
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let ansW := kgAnsW S ℓ
    let ws := adapterWire S ℓ
    let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < ramTime c1_exec qTot nIO
    ∃ (R₁ : OracleRAMTransducer) (S_mem : ℕ) (stepMax : Fin 2 → ℕ),
      R₁.r ≤ 256 ∧ relocTransducer1BitsTight R₁ ≤ 162000000 ∧
      R₁.initP.length ≤ 340 ∧ R₁.handleP.length ≤ 155267 ∧ R₁.finishP.length ≤ 114 ∧
      R₁.tInit + (∑ k : Fin 2, counts k * stepMax k) + R₁.tFin ≤ ramTime c1_exec qTot nIO ∧
      (∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
        stepFuel w R₁.tStep R₁.tStepK ws.game gq ≤ R₁.tStepK.getD (bhQueryKind gq).val 0 + ramKindIO w n) ∧
      (∀ k : Fin 2, R₁.tStepK.getD k.val 0 + ramKindIO w n ≤ stepMax k) ∧
      (∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
        stepFuel w R₁.tStep R₁.tStepK ws.game gq ≤ stepMax (bhQueryKind gq)) ∧
      (∃ (InvL : ℕ → (Fin 2 → ℕ) → RAMSnapshot R₁.r → Prop),
        (RAMPhaseHaltsStepAt W w R₁.initP R₁.tInit 0 S_mem ansW memOK
          (fun _ snap₀ => InvL qTot counts snap₀) (RAMSnapshot.empty R₁.r) (BitCodec.encode ()) ∧
         RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) R₁.initP R₁.tInit ansW
          (RAMSnapshot.empty R₁.r) (BitCodec.encode ())) ∧
        (∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R₁.r) (gq : (BhCliGA S ℓ).Domain),
          InvL (m + 1) rem snap → 0 < rem (bhQueryKind gq) → (BitCodec.encode gq).length ≤ n →
          let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
          let tH := stepFuel w R₁.tStep R₁.tStepK ws.game gq
          RAMPhaseHaltsStepAt W w R₁.handleP tH 1 S_mem ansW memOK
            (fun out snap' => out.length ≤ cliGameAnsBudget S ℓ qep gq ∧
              BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
              InvL m rem' snap') snap (BitCodec.encode gq) ∧
          RAMPhaseCanonQueriesWhere W w (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq))
            R₁.handleP tH ansW snap (BitCodec.encode gq)) ∧
        (∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R₁.r) (bOut : Bool),
          InvL m rem snap →
          RAMPhaseHaltsStepAt W w R₁.finishP R₁.tFin 0 S_mem ansW memOK
            (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail))
            snap (BitCodec.encode bOut) ∧
          RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) R₁.finishP R₁.tFin ansW
            snap (BitCodec.encode bOut))) ∧
      ∀ (A : CliGameAdversary S ℓ (BitVec 512)),
        CliGameAdversaryPerInstanceBounded A b qStart qs → AllQueriesFit n (cliGameAdversaryReassoc A) →
        ∀ (X : UnreachedPqxdhPrimitives), CryptoWellFormedPrimitivesδ (modelPrims X realPEParams) →
          let MP := cliModelPrimsA ℓ (modelPrims X realPEParams)
          deqOnAnsPred (spec := BhG S ℓ) (bhGoodAns w S ℓ) (B_A A)
            (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
              (R₁.evalKernel w RAMMacros.none ws (fun _ => cliGameAdversaryReassoc A) () qTot)) := by
  intro qDR qTot nIO c1_exec counts W ansW ws memOK
  let E := hop1EMF ℓ w
  let EC := kgEC S ℓ w hwWin hℓ
  let W0 := cliHop1KeygenPhaseWitnessOf S ℓ qep b qStart qs kFuel0 w n hwWin hℓ P_sat Reach
  let rc := cliHop1KeygenRC_of S ℓ qep kFuel0 w n hwWin hℓ P_sat
  let R₁ := cliHop1KeygenTransducerOf S ℓ qep kFuel0 w n hwWin hℓ P_sat
  let stepMax : Fin 2 → ℕ := ![kFuel0 + ramKindIO w nIO, hop1KFuel1 nIO + ramKindIO w nIO]
  have ⟨⟨_, hNodes, _, hU⟩, _, _, _, _, _, _⟩ := H
  obtain ⟨hReloc, hLI, hLH, hLF⟩ := abstract_keygen_reloc_and_lens_le S ℓ qep b qStart qDR kFuel0 w n
    hwWin hℓ hWC P_sat hNodes hU hTlI hTlH hTlF hOpW hLitW hSampI hSampH hSampF hQWI hQWH hQWF
  obtain ⟨hSF1, hSF2, hSF3⟩ := stepFuel_bounds_of_twoKind_kg S ℓ qep kFuel0 w n R₁ rfl
  have hHaltI := abstract_cliHop1Keygen_init_halts_canon S ℓ qep b qStart qs kFuel0 cI cH cF w n hwWin hℓ
    hFitsRam P_sat Reach H
  have hHaltS := abstract_cliHop1Keygen_handle_halts_canon_flat S ℓ qep b qStart qs kFuel0 cI cH cF w n hwWin
    hℓ hWC hFitsRam P_sat Reach H
  have hHaltF := abstract_cliHop1Keygen_finish_halts_canon S ℓ qep b qStart qs kFuel0 cI cH cF w n hwWin hℓ hWC
    hFitsRam P_sat Reach H
  have hInvPack := pack_flatStage1_invL_kg S ℓ qep qTot c1_exec w n W0.S_mem counts R₁
    (compilePhase w E EC rc.init P_sat.init) (compilePhase w E EC rc.step P_sat.handle)
    (compilePhase w E EC rc.fin P_sat.finish)
    (phaseFuel 35 rc.init P_sat.init) (phaseFuel 35 rc.step P_sat.handle) (phaseFuel 35 rc.fin P_sat.finish)
    [kFuel0, hop1KFuel1 nIO] rfl rfl rfl rfl rfl rfl rfl rfl
    (fun m rem snap => ∃ s, W0.InvN m rem snap s ∧ W0.Reach m s) hHaltI
    (fun m rem snap gq hm hpos hrem hTch ⟨s, hI, hR⟩ hlen => hHaltS m rem snap s gq hm hpos hrem hTch hI hR hlen)
    (fun m rem snap bOut hm hrem hTch ⟨s, hI, hR⟩ => hHaltF m rem snap s bOut hm hrem hTch hI hR)
  exact ⟨R₁, W0.S_mem, stepMax, by show numRegs ≤ 256; unfold numRegs; decide, hReloc, hLI, hLH, hLF,
    hTimeLe, hSF1, hSF2, hSF3, hInvPack,
    fun A hA hFitA X hP => abstract_cliHop1Keygen_deqOnAnsPred S ℓ qep b qStart qs kFuel0 cI cH cF
      w n hwWin hℓ hWC hFitsRam P_sat Reach H B_A hDeqSat A hA hFitA X hP⟩

end PhaseBundle

end AbstractKeygenStage1

/-! ## §4. Concrete `cliAdapterHop1KeygenPureSat` Stage-1 Flat-Link Bundle (`ConcreteKeygenStage1`) -/

private theorem hop1Keygen_totalGenOKCF_abstract (S : Setup) (ℓ w : ℕ)
    (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (P_sat : KgPSatTy S ℓ w hwWin)
    (hOps : RedOps (hop1PureOpOK ℓ) P_sat)
    (hU : RedQueriesIn (@hop1ActiveTag S ℓ w (hwPos hwWin)) P_sat)
    (hSimpI : Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift.SimpleCompWithSamp P_sat.init)
    (hSimpH : Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift.SimpleCompWithSamp P_sat.handle)
    (hSimpF : Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift.SimpleCompWithSamp P_sat.finish)
    (hQI : P_sat.init.queries (fun _ => 1) (fun _ => 0) = 0)
    (hQH : P_sat.handle.queries (fun _ => 1) (fun _ => 0) = 1)
    (hQF : P_sat.finish.queries (fun _ => 1) (fun _ => 0) = 0) :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let J := adapterCompileIfaceR S ℓ w hw0
    let eW := adapterWireIsoR S ℓ w hw0
    let E := hop1EMF ℓ w
    let EC := kgEC S ℓ w hwWin hℓ
    let ansW := kgAnsW S ℓ
    TotalGenOKCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) w (@sEnc (atomicSig ℓ X25519Pt) _)
      qcSpec.A (compileComp w E EC P_sat.init) (compLen E EC P_sat.init) (compReq E EC P_sat.init)
      (fun ρ => 35 * P_sat.init.cost + exactX qcSpec.A E EC P_sat.init ρ) P_sat.init 0 ∧
    TotalGenOKCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) w (@sEnc (atomicSig ℓ X25519Pt) _)
      qcSpec.A (compileComp w E EC P_sat.handle) (compLen E EC P_sat.handle) (compReq E EC P_sat.handle)
      (fun ρ => 35 * costAtS P_sat.handle ρ + exactX qcSpec.A E EC P_sat.handle ρ) P_sat.handle 1 ∧
    TotalGenOKCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) w (@sEnc (atomicSig ℓ X25519Pt) _)
      qcSpec.A (compileComp w E EC P_sat.finish) (compLen E EC P_sat.finish) (compReq E EC P_sat.finish)
      (fun ρ => 35 * P_sat.finish.cost + exactX qcSpec.A E EC P_sat.finish ρ) P_sat.finish 0 ∧
    CompXB qcSpec.A E EC P_sat.init (exactX qcSpec.A E EC P_sat.init) ∧
    CompXB qcSpec.A E EC P_sat.handle (exactX qcSpec.A E EC P_sat.handle) ∧
    CompXB qcSpec.A E EC P_sat.finish (exactX qcSpec.A E EC P_sat.finish) := by
  intro hw0 qcSpec J eW E EC ansW
  have hEC : asmExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
      concreteCompMapCfmCode = EC := rfl
  have hExtOn := hop1EMF_extOKOn ℓ w 35 hwWin.1 (by norm_num)
  have hwB : 23 * w + 30 ≤ 128 * 35 := by
    have := hwWin.2
    omega
  have hSampOK := atomicSampCodeR_ok35' (O := atomicPureOps ℓ X25519Pt) (I := J)
    (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) qcSpec.A hwWin.1 rfl
  have hQTot := cliHop1QueryCodeTotal_totalOn_inst S ℓ w hwWin hℓ (B_cost := 35)
  have hFin := hop1ActiveAns_finite hwWin
    (Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal.cliHop1AnsPred_bounds S ℓ w hw0)
  have hXbI := Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit.compXB_exactX_on
    qcSpec.A E EC hFin P_sat.init hU.init
  have hXbS := Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit.compXB_exactX_on
    qcSpec.A E EC hFin P_sat.handle hU.handle
  have hXbF := Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit.compXB_exactX_on
    qcSpec.A E EC hFin P_sat.finish hU.finish
  have hTotCongr : ∀ {Γ t} (cm : Comp (atomicPureOps ℓ X25519Pt) J Γ t) {F : Env Γ → ℕ} {Q₁ Q₂ : ℕ}
      {EC₁ EC₂ : ExtCodeC (atomicPureOps ℓ X25519Pt) J} (_ : EC₁ = EC₂) (_ : Q₁ = Q₂),
      TotalGenOKCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) w (@sEnc (atomicSig ℓ X25519Pt) _)
        qcSpec.A (compileComp w E EC₁ cm) (compLen E EC₁ cm) (compReq E EC₁ cm) F cm Q₁ →
      TotalGenOKCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) w (@sEnc (atomicSig ℓ X25519Pt) _)
        qcSpec.A (compileComp w E EC₂ cm) (compLen E EC₂ cm) (compReq E EC₂ cm) F cm Q₂ := by
    intro _ _ _ _ _ _ _ _ h1 h2 h
    subst h1
    subst h2
    exact h
  exact ⟨hTotCongr P_sat.init hEC hQI
      (simpleCompWithSamp_totalGenOKCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) (@hop1ActiveTag S ℓ w hw0)
        E (adapterSampCodeR S ℓ w hw0) qcSpec.qc hExtOn (by decide) hwB hSampOK hQTot hSimpI
        (compXB_congr_EC P_sat.init hEC.symm hXbI) hOps.1 hU.init).1,
    hTotCongr P_sat.handle hEC hQH
      (simpleCompWithSamp_totalGenOKCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) (@hop1ActiveTag S ℓ w hw0)
        E (adapterSampCodeR S ℓ w hw0) qcSpec.qc hExtOn (by decide) hwB hSampOK hQTot hSimpH
        (compXB_congr_EC P_sat.handle hEC.symm hXbS) hOps.2.1 hU.handle).2,
    hTotCongr P_sat.finish hEC hQF
      (simpleCompWithSamp_totalGenOKCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) (@hop1ActiveTag S ℓ w hw0)
        E (adapterSampCodeR S ℓ w hw0) qcSpec.qc hExtOn (by decide) hwB hSampOK hQTot hSimpF
        (compXB_congr_EC P_sat.finish hEC.symm hXbF) hOps.2.2 hU.finish).1,
    hXbI, hXbS, hXbF⟩

private theorem adapterChainKeygen_five_metrics_abstract (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    (R_prog : Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.CliToModelAdapterProgHonest
      S ℓ x25519DecT x25519EncT)
    (hAtOp : RedOps IsInlOp (mapCostedReduction (adapterOpsHom ℓ x25519DecT x25519EncT)
      (adapterIfaceHom S ℓ X25519Pt)
      (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterCodecHom S ℓ X25519Pt) R_prog))
    (hOpP :
      CompOps (Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis.IsPureLeftOp ℓ) R_prog.init ∧
      CompOps (Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis.IsPureLeftOp ℓ) R_prog.handle ∧
      CompOps (Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis.IsPureLeftOp ℓ) R_prog.finish) :
    let R_at := mapCostedReduction (adapterOpsHom ℓ x25519DecT x25519EncT)
      (adapterIfaceHom S ℓ X25519Pt)
      (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterCodecHom S ℓ X25519Pt) R_prog
    let P_sat := withAdapterCodecSat w (pureAdapterRedOf S ℓ (adapterBaseMP ℓ) w hw0 R_at)
    (tightCompLenSamp hop1KeygenOpLen hop1TagLen 81 P_sat.init =
      tightCompLenSamp (e2eKeygenOpL ℓ) (e2eTagL S ℓ) 81 R_prog.init ∧
     tightCompLenSamp hop1KeygenOpLen hop1TagLen 81 P_sat.handle =
      tightCompLenSamp (e2eKeygenOpL ℓ) (e2eTagL S ℓ) 81 R_prog.handle ∧
     tightCompLenSamp hop1KeygenOpLen hop1TagLen 81 P_sat.finish =
      tightCompLenSamp (e2eKeygenOpL ℓ) (e2eTagL S ℓ) 81 R_prog.finish) ∧
    (compOpW hop1KeygenOpW P_sat.init = compOpW (e2eKeygenOpW ℓ) R_prog.init ∧
     compOpW hop1KeygenOpW P_sat.handle = compOpW (e2eKeygenOpW ℓ) R_prog.handle ∧
     compOpW hop1KeygenOpW P_sat.finish = compOpW (e2eKeygenOpW ℓ) R_prog.finish) ∧
    (compLitW P_sat.init = compLitW R_prog.init ∧
     compLitW P_sat.handle = compLitW R_prog.handle ∧
     compLitW P_sat.finish = compLitW R_prog.finish) ∧
    (compSampCount P_sat.init = compSampCount R_prog.init ∧
     compSampCount P_sat.handle = compSampCount R_prog.handle ∧
     compSampCount P_sat.finish = compSampCount R_prog.finish) ∧
    (compQW (@hop1TagQ_kg S ℓ w hw0) P_sat.init = compQW (fun _ => 1) R_prog.init ∧
     compQW (@hop1TagQ_kg S ℓ w hw0) P_sat.handle = compQW (fun _ => 1) R_prog.handle ∧
     compQW (@hop1TagQ_kg S ℓ w hw0) P_sat.finish = compQW (fun _ => 1) R_prog.finish) := by
  have hTr := adapterChainKeygen_astCompM_eq S ℓ w hw0 R_prog hAtOp hOpP
  have hTL := hTr (tightCompLenSampSpec (adapterCompileIfaceR S ℓ w hw0) hop1KeygenOpLen hop1TagLen 81)
    (tightCompLenSampSpec (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) (e2eKeygenOpL ℓ) (e2eTagL S ℓ) 81)
    rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hOW := hTr (compOpWSpec (adapterCompileIfaceR S ℓ w hw0) hop1KeygenOpW)
    (compOpWSpec (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) (e2eKeygenOpW ℓ))
    rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hLW := hTr (compLitWSpec (adapterCompileIfaceR S ℓ w hw0))
    (compLitWSpec (e2eAdapterIface S ℓ BHDRCtlQuery.startDR))
    rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hSC := hTr (compSampCountSpec (adapterCompileIfaceR S ℓ w hw0))
    (compSampCountSpec (e2eAdapterIface S ℓ BHDRCtlQuery.startDR))
    rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hQW := hTr (compQWSpec (adapterCompileIfaceR S ℓ w hw0) (@hop1TagQ_kg S ℓ w hw0))
    (compQWSpec (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) (fun _ => 1))
    rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  simp only [astCompM_tightCompLenSampSpec, astCompM_compOpWSpec, astCompM_compLitWSpec,
    astCompM_compSampCountSpec, astCompM_compQWSpec] at hTL hOW hLW hSC hQW
  exact ⟨hTL, hOW, hLW, hSC, hQW⟩

private theorem pSatKeygen_tight_qw_and_static_kg {S : Setup} (hS : SetupFits32 S) (ℓ : ℕ)
    (b : QueryBudget) (qStart w : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq192 : qStart < 2 ^ 192) :
    let hw0 := hwPos hwWin
    let P_sat := cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0
    let R_prog := cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let J := adapterCompileIfaceR S ℓ w hw0
    let eW := adapterWireIsoR S ℓ w hw0
    let E := hop1EMF ℓ w
    let EC := kgEC S ℓ w hwWin hℓ
    let ansW := kgAnsW S ℓ
    (RedOps (hop1PureOpOK ℓ) P_sat ∧
      compNodes P_sat.init + compNodes P_sat.handle + compNodes P_sat.finish ≤ 100000 ∧
      P_sat.size ≤ 50000 ∧ RedQueriesIn (@hop1ActiveTag S ℓ w hw0) P_sat) ∧
    (P_sat.init.cost = R_prog.init.cost ∧ P_sat.finish.cost = R_prog.finish.cost ∧
      R_prog.init.cost ≤ 24 ∧ R_prog.finish.cost ≤ 4 ∧
      TotalGenOKCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) w (@sEnc (atomicSig ℓ X25519Pt) _)
        qcSpec.A (compileComp w E EC P_sat.init) (compLen E EC P_sat.init) (compReq E EC P_sat.init)
        (fun ρ => 35 * P_sat.init.cost + exactX qcSpec.A E EC P_sat.init ρ) P_sat.init 0 ∧
      TotalGenOKCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) w (@sEnc (atomicSig ℓ X25519Pt) _)
        qcSpec.A (compileComp w E EC P_sat.handle) (compLen E EC P_sat.handle) (compReq E EC P_sat.handle)
        (fun ρ => 35 * costAtS P_sat.handle ρ + exactX qcSpec.A E EC P_sat.handle ρ) P_sat.handle 1 ∧
      TotalGenOKCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) w (@sEnc (atomicSig ℓ X25519Pt) _)
        qcSpec.A (compileComp w E EC P_sat.finish) (compLen E EC P_sat.finish) (compReq E EC P_sat.finish)
        (fun ρ => 35 * P_sat.finish.cost + exactX qcSpec.A E EC P_sat.finish ρ) P_sat.finish 0) ∧
    (CompXB qcSpec.A E EC P_sat.init (exactX qcSpec.A E EC P_sat.init) ∧
      CompXB qcSpec.A E EC P_sat.handle (exactX qcSpec.A E EC P_sat.handle) ∧
      CompXB qcSpec.A E EC P_sat.finish (exactX qcSpec.A E EC P_sat.finish)) ∧
    (tightCompLenSamp hop1KeygenOpLen hop1TagLen 81 P_sat.init ≤ 300 ∧
      tightCompLenSamp hop1KeygenOpLen hop1TagLen 81 P_sat.handle ≤ 140000 ∧
      tightCompLenSamp hop1KeygenOpLen hop1TagLen 81 P_sat.finish ≤ 50 ∧
      compOpW hop1KeygenOpW P_sat.init + compOpW hop1KeygenOpW P_sat.handle +
        compOpW hop1KeygenOpW P_sat.finish ≤ 220000 ∧
      compLitW P_sat.init + compLitW P_sat.handle + compLitW P_sat.finish ≤ 15000 ∧
      compSampCount P_sat.init = 0 ∧ compSampCount P_sat.handle = 1 ∧ compSampCount P_sat.finish = 0 ∧
      compQW (@hop1TagQ_kg S ℓ w hw0) P_sat.init = 0 ∧
      compQW (@hop1TagQ_kg S ℓ w hw0) P_sat.handle ≤ 50 ∧
      compQW (@hop1TagQ_kg S ℓ w hw0) P_sat.finish = 0) := by
  intro hw0 P_sat R_prog qcSpec J eW E EC ansW
  obtain ⟨hOps, hNodes, hSz⟩ := cliAdapterHop1KeygenPureSat_static_bounds hS ℓ b hw0 hq192
  have hU := cliAdapterHop1KeygenPureSat_queriesIn_active S ℓ b qStart w hw0
  obtain ⟨cIEq, _, cFEq, _, _, _, _⟩ := cliAdapterHop1KeygenPureSat_exact_metrics S ℓ b qStart w hw0
  have hcI24 : R_prog.init.cost ≤ 24 := by
    simp only [R_prog, cliAdapterHop1KeygenProg, Comp.cost, Expr.cost]
    decide
  have hcF4 : R_prog.finish.cost ≤ 4 := by
    simp only [R_prog, cliAdapterHop1KeygenProg, Comp.cost, Expr.cost]
    decide
  have hSimpP := simpleCompWithSamp_cliAdapterHop1KeygenProg S ℓ b qStart
  have hOpsP := compOps_cliAdapterHop1KeygenProg S ℓ b qStart
  have hSimpI : Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift.SimpleCompWithSamp P_sat.init := by
    rw [show P_sat.init = _ from pSatKeygen_init_eq_fullLiftC S ℓ b qStart w hw0]
    exact simpleCompWithSamp_fullLiftC S ℓ w hw0 _ hSimpP.1 hOpsP.1
  have hSimpH : Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift.SimpleCompWithSamp P_sat.handle := by
    rw [show P_sat.handle = _ from pSatKeygen_handle_eq_fullLiftC S ℓ b qStart w hw0]
    exact simpleCompWithSamp_fullLiftC S ℓ w hw0 _ hSimpP.2.1 hOpsP.2.1
  have hSimpF : Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift.SimpleCompWithSamp P_sat.finish := by
    rw [show P_sat.finish = _ from pSatKeygen_finish_eq_fullLiftC S ℓ b qStart w hw0]
    exact simpleCompWithSamp_fullLiftC S ℓ w hw0 _ hSimpP.2.2 hOpsP.2.2
  have hQI : P_sat.init.queries (fun _ => 1) (fun _ => 0) = 0 := by
    rw [show P_sat.init = _ from pSatKeygen_init_eq_fullLiftC S ℓ b qStart w hw0]
    exact (fullLiftC_queries_of_simple S ℓ w hw0 R_prog.init hSimpP.1 hOpsP.1).trans rfl
  have hQH : P_sat.handle.queries (fun _ => 1) (fun _ => 0) = 1 := by
    rw [show P_sat.handle = _ from pSatKeygen_handle_eq_fullLiftC S ℓ b qStart w hw0]
    exact (fullLiftC_queries_of_simple S ℓ w hw0 R_prog.handle hSimpP.2.1 hOpsP.2.1).trans
      (cliAdapterHop1KeygenHandle_queries_eq_one b qStart x25519DecT x25519EncT)
  have hQF : P_sat.finish.queries (fun _ => 1) (fun _ => 0) = 0 := by
    rw [show P_sat.finish = _ from pSatKeygen_finish_eq_fullLiftC S ℓ b qStart w hw0]
    exact (fullLiftC_queries_of_simple S ℓ w hw0 R_prog.finish hSimpP.2.2 hOpsP.2.2).trans rfl
  obtain ⟨hTI, hTS, hTF, hXbI, hXbS, hXbF⟩ :=
    hop1Keygen_totalGenOKCF_abstract S ℓ w hwWin hℓ P_sat hOps hU hSimpI hSimpH hSimpF hQI hQH hQF
  obtain ⟨hTL, hOW, hLW, hSC, hQW⟩ := adapterChainKeygen_five_metrics_abstract S ℓ w hw0 R_prog
    (redOps_isInl_cliAdapterHop1KeygenAtomic S ℓ b qStart) hOpsP
  obtain ⟨hbI, hbH, hbF, hbOpW, hbLitW, hbSI, hbSH, hbSF⟩ :=
    cliAdapterHop1KeygenProg_tight_bounds hS ℓ b hq192
  have hQWH : compQW (fun _ => 1) R_prog.handle ≤ 50 := by
    simp only [R_prog, cliAdapterHop1KeygenProg, cliAdapterHop1KeygenHandle,
      cliAdapterKiOrCtlArmHop1Keygen, cliAdapterSmDispatchKeygen, cliAdapterTrArmKeygen,
      cliAdapterChArmKeygen, cliAdapterDlArmKeygen, cliAdapterIjArmKeygen, adapterCrArm, cliQuery,
      Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface, e2eAdapterIface, compQW]
    omega
  exact ⟨⟨hOps, hNodes, hSz, hU⟩, ⟨cIEq, cFEq, hcI24, hcF4, hTI, hTS, hTF⟩, ⟨hXbI, hXbS, hXbF⟩,
    ⟨hTL.1.trans_le hbI, hTL.2.1.trans_le hbH, hTL.2.2.trans_le hbF,
      by rw [show compOpW hop1KeygenOpW P_sat.init = _ from hOW.1,
             show compOpW hop1KeygenOpW P_sat.handle = _ from hOW.2.1,
             show compOpW hop1KeygenOpW P_sat.finish = _ from hOW.2.2]; exact hbOpW,
      by rw [show compLitW P_sat.init = _ from hLW.1,
             show compLitW P_sat.handle = _ from hLW.2.1,
             show compLitW P_sat.finish = _ from hLW.2.2]; exact hbLitW,
      hSC.1.trans hbSI, hSC.2.1.trans hbSH, hSC.2.2.trans hbSF,
      hQW.1.trans rfl, hQW.2.1.trans_le hQWH, hQW.2.2.trans rfl⟩⟩

public section

section ConcreteKeygenStage1

/-- Weaken kind-preserving `hop1KindMatchQBufOK` canonical query-buffer validity to
`hop1OnlyBhQBufOK` for Clause-1 (`FlatCliModelInstBank3`) and Clause-2 (`FlatCliModelInstAdapt`). -/
theorem hop1KindMatchQBufOK_to_onlyBh (S : Setup) (ℓ nIO : ℕ) (k : Fin 2)
    {r w T : ℕ} {p : RAMProgram r}
    {ansBudget : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain → ℕ}
    {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
      (hop1KindMatchQBufOK S ℓ nIO k) p T ansBudget snap bs) :
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
      (hop1OnlyBhQBufOK S ℓ nIO) p T ansBudget snap bs :=
  ramPhaseCanonQueriesWhere_mono (MPrimGA ℓ X25519Pt + BhGA S ℓ)
    (fun _ _ ⟨bq, _, hlen, hraw, hbs⟩ => ⟨by omega, bq, hbs⟩) h

section

attribute [local irreducible] cliAdapterHop1KeygenPureSat

/-- **Concrete Stage-1 flat-link bundle for `cliAdapterHop1KeygenProg` (`P05d`)**, discharging all
`Hop1PureLift` + tight `N = 2 ^ 27` compilation / relocation (`≤ 162M` bits, `init ≤ 340`,
`handle ≤ 155,267`, `finish ≤ 114`) + time-budget + `deqOnAnsPred` obligations and taking only the
`Hop1PureReach` (`P05b`) and `Hop1PureWireStep` (`P05c`) witnesses as arguments so `P05b`/`P05c`/`P05d`
build in parallel above `Hop1PureLift`. -/
theorem hop1Keygen_flatStage1_bundle_of_reach_wire (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n))
    (Reach : ℕ → (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).σ.denote → Prop)
    (hXbILe :
      exactX (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A (hop1EMF ℓ w)
        (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin))
          (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc)
        (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).init (.cons () .nil) ≤ 50000)
    (hXbFLe :
      ∀ s bOut, exactX (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A (hop1EMF ℓ w)
        (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin))
          (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc)
        (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).finish
        (.cons s (.cons bOut .nil)) ≤ 5000)
    (hReachI :
      ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin))
          (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
          (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).init (.cons () .nil)),
        Reach (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) v.2)
    (hReachS :
      ∀ m s, m < b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k → Reach (m + 1) s →
        ∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
          ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin))
              (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
              (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle
                (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
            Reach m v.2)
    (hFitsI :
      compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _)
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
        (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).init (.cons () .nil))
    (hFitsS :
      ∀ m s (gq : (BhCliGA S ℓ).Domain),
        m < b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k → Reach (m + 1) s →
        (BitCodec.encode gq).length ≤ n →
        compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _)
          (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
          (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle
          (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)))
    (hFitsF :
      ∀ m s bOut, m ≤ b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k → Reach m s →
        compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _)
          (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
          (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).finish
          (.cons s (.cons bOut .nil)))
    (hQDomI :
      WireQDom (adapterCompileIfaceR S ℓ w (hwPos hwWin))
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
        (hop1DomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin))
        (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).init (.cons () .nil)))
    (hQDomS :
      ∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → (BitCodec.encode gq).length ≤ n →
        WireQDom (adapterCompileIfaceR S ℓ w (hwPos hwWin))
          (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
          (hop1KindMatchDomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin) (bhQueryKind gq))
          (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle
            (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))))
    (hQDomF :
      ∀ s bOut, WireQDom (adapterCompileIfaceR S ℓ w (hwPos hwWin))
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
        (hop1DomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin))
        (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).finish
          (.cons s (.cons bOut .nil))))
    (hRespBits :
      ∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → (BitCodec.encode gq).length ≤ n →
        ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin))
            (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
            (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle
              (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
          (@BitCodec.encode ((BhCliGA S ℓ).Range gq)
            (_root_.MainSecurity.OracleRangeCodec.codec gq)
            ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1)).length ≤
            18 * ℓ + 2 ^ 26 + 2 ^ 23)
    (hRespAns :
      ∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → (BitCodec.encode gq).length ≤ n →
        ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin))
            (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
            (wireEval (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle
              (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
          (@BitCodec.encode ((BhCliGA S ℓ).Range gq)
            (_root_.MainSecurity.OracleRangeCodec.codec gq)
            ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1)).length ≤
            cliGameAnsBudget S ℓ qep gq)
    (hKind0 :
      ∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → bhQueryKind gq = 0 →
        (BitCodec.encode gq).length ≤ n →
        let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
        (bhQueryTD w n + 5) +
          (35 * costAtS (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle ρ +
            exactX (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A (hop1EMF ℓ w)
              (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin))
                (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc)
              (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle ρ) +
          (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤
          hop1KeygenKFuel0 S ℓ b qStart (sessionIOBound ℓ qep n))
    (hKind1 :
      ∀ s (gq : (BhCliGA S ℓ).Domain), bhQueryKind gq = 1 →
        (BitCodec.encode gq).length ≤ n →
        let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
        (bhQueryTD w n + 5) +
          (35 * costAtS (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle ρ +
            exactX (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A (hop1EMF ℓ w)
              (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin))
                (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc)
              (cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)).handle ρ) +
          (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤
          hop1KFuel1 (sessionIOBound ℓ qep n)) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let nIO := sessionIOBound ℓ qep n
    let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let counts := bhKindCounts b qStart qDR
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
      (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
    let ws := adapterWire S ℓ
    let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < ramTime c1_exec qTot nIO
    ∃ (R₁ : OracleRAMTransducer) (S_mem : ℕ) (stepMax : Fin 2 → ℕ),
      R₁.r ≤ 256 ∧
      relocTransducer1BitsTight R₁ ≤ 162000000 ∧
      R₁.initP.length ≤ 340 ∧
      R₁.handleP.length ≤ 155267 ∧
      R₁.finishP.length ≤ 114 ∧
      R₁.tInit + (∑ k : Fin 2, counts k * stepMax k) + R₁.tFin ≤ ramTime c1_exec qTot nIO ∧
      (∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
        stepFuel w R₁.tStep R₁.tStepK ws.game gq ≤
          R₁.tStepK.getD (bhQueryKind gq).val 0 + ramKindIO w n) ∧
      (∀ k : Fin 2, R₁.tStepK.getD k.val 0 + ramKindIO w n ≤ stepMax k) ∧
      (∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
        stepFuel w R₁.tStep R₁.tStepK ws.game gq ≤ stepMax (bhQueryKind gq)) ∧
      (∃ (InvL : ℕ → (Fin 2 → ℕ) → RAMSnapshot R₁.r → Prop),
        (RAMPhaseHaltsStepAt W w R₁.initP R₁.tInit 0 S_mem ansW memOK
          (fun _ snap₀ => InvL qTot counts snap₀)
          (RAMSnapshot.empty R₁.r) (BitCodec.encode ()) ∧
         RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) R₁.initP R₁.tInit ansW
          (RAMSnapshot.empty R₁.r) (BitCodec.encode ())) ∧
        (∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R₁.r) (gq : (BhCliGA S ℓ).Domain),
          InvL (m + 1) rem snap →
          0 < rem (bhQueryKind gq) →
          (BitCodec.encode gq).length ≤ n →
          let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
          let tH := stepFuel w R₁.tStep R₁.tStepK ws.game gq
          RAMPhaseHaltsStepAt W w R₁.handleP tH 1 S_mem ansW memOK
            (fun out snap' =>
              out.length ≤ cliGameAnsBudget S ℓ qep gq ∧
              BitCodec.encode gq ++ out =
                BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
              InvL m rem' snap')
            snap (BitCodec.encode gq) ∧
          RAMPhaseCanonQueriesWhere W w (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq))
            R₁.handleP tH ansW snap (BitCodec.encode gq)) ∧
        (∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R₁.r) (bOut : Bool),
          InvL m rem snap →
          RAMPhaseHaltsStepAt W w R₁.finishP R₁.tFin 0 S_mem ansW memOK
            (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail))
            snap (BitCodec.encode bOut) ∧
          RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) R₁.finishP R₁.tFin ansW
            snap (BitCodec.encode bOut))) ∧
      ∀ (A : CliGameAdversary S ℓ (BitVec 512)),
        CliGameAdversaryPerInstanceBounded A b qStart qs →
        AllQueriesFit n (cliGameAdversaryReassoc A) →
        ∀ (X : UnreachedPqxdhPrimitives),
          CryptoWellFormedPrimitivesδ (modelPrims X realPEParams) →
          let MP := cliModelPrimsA ℓ (modelPrims X realPEParams)
          deqOnAnsPred (spec := BhG S ℓ) (bhGoodAns w S ℓ) (cliDslBA_hop1Keygen S ℓ b qStart A)
            (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
              (R₁.evalKernel w RAMMacros.none ws (fun _ => cliGameAdversaryReassoc A) () qTot)) := by
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qTot := b.q_total + qStart + qDR
  let nIO := sessionIOBound ℓ qep n
  have hWC := hop1WidthCore_of_ramWidthOK hwWin hW
  have hFitsRam : Fits w (ramTime (cliAdapterStepCostMin S ℓ b qStart qDR) qTot nIO) := by
    let R := ramTime (cliAdapterStepCostMin S ℓ b qStart qDR) qTot nIO
    have hlt := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (Nat.mul_ne_zero (by omega) (by omega))).mp
      (Nat.lt_of_succ_le hW)
    exact lt_of_le_of_lt (le_trans (by omega : R ≤ 16 * R + nIO + 1) (Nat.le_mul_of_pos_right _ (by omega))) hlt
  have hqSub2 : qStart ≤ 2 ^ (w - 2) := hWC.1
  have hq192 : qStart < 2 ^ 192 :=
    lt_of_le_of_lt hqSub2 (Nat.pow_lt_pow_right (by decide) (by have := hwWin.2; omega))
  obtain ⟨hSub1, ⟨cIEq, cFEq, hcI24, hcF4, hTI, hTS, hTF⟩, ⟨hXbI, hXbS, hXbF⟩,
    ⟨hTlI, hTlH, hTlF, hOpW, hLitW, hSampI, hSampH, hSampF, hQWI, hQWH, hQWF⟩⟩ :=
    pSatKeygen_tight_qw_and_static_kg hS ℓ b qStart w hwWin hℓ hq192
  let kFuel0 := hop1KeygenKFuel0 S ℓ b qStart nIO
  let R_prog := cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT
  let P_sat := cliAdapterHop1KeygenPureSat S ℓ b qStart w (hwPos hwWin)
  have hSpec : Hop1KeygenAbstractSpec S ℓ qep b qStart qDR kFuel0
      R_prog.init.cost R_prog.handle.cost R_prog.finish.cost w n hwWin hℓ P_sat Reach :=
    ⟨hSub1, ⟨cIEq, cFEq, hcI24, hcF4, rfl, hop1Keygen_split_cost_le_two_stepCostMin S ℓ b qStart qDR,
      hTI, hTS, hTF⟩, ⟨hXbI, hXbILe, hXbS, hXbF, hXbFLe⟩, ⟨hReachI, hReachS⟩,
      ⟨hFitsI, hFitsS, hFitsF⟩, ⟨hQDomI, hQDomS, hQDomF⟩, ⟨hRespBits, hRespAns, hKind0, hKind1⟩⟩
  have hTimeLe := (hop1Keygen_stepMax_and_time_bounds S ℓ qep b qStart qDR w n hwWin.1
    (compileRedB 35 w (hop1EMF ℓ w) (kgEC S ℓ w hwWin hℓ) P_sat
      (cliHop1KeygenRC_of S ℓ qep kFuel0 w n hwWin hℓ P_sat))
    (cliHop1Keygen_of_tInit_add_tFin_le S ℓ qep b qStart qDR kFuel0 R_prog.init.cost R_prog.finish.cost
      w n hwWin hℓ P_sat cIEq cFEq)).1
  exact abstract_cliHop1Keygen_flatStage1_bundle S ℓ qep b qStart qs kFuel0
    R_prog.init.cost R_prog.handle.cost R_prog.finish.cost w n hwWin hℓ hWC hFitsRam P_sat Reach
    hSpec (cliDslBA_hop1Keygen S ℓ b qStart)
    hTlI hTlH hTlF hOpW hLitW hSampI hSampH hSampF hQWI hQWH hQWF hTimeLe
    (fun MP A =>
      deqOnAnsPred_cliDslBA_hop1Keygen_pureSat S ℓ b (hwPos hwWin) hqSub2 MP A (bhGoodAns w S ℓ))

end

end ConcreteKeygenStage1

end

end Computational.Proofs.LibsignalCli.Keygen.Hop1TightCompile
