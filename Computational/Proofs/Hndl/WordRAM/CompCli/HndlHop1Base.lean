/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile -- proof-setup: allow-public-import hop1KindMatchQBufOK appears in exported handle_halts_canon_flat theorem
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst -- proof-setup: allow-public-import CliHop1PhaseResidual and cliHop1Transducer appear in exported definitions
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal -- proof-setup: allow-public-import cliHop1QueryCodecSpecTotal appears in exported signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers -- proof-setup: allow-public-import compNatHB appears in exported invariant preservation theorem
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocTransducer1BitsTight appears in exported tight relocation bound
import Computational.Proofs.E2E.Dsl.AtomicLiftDefs
import Computational.Proofs.E2E.Dsl.CliAdapterCosted
import Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CanonLoops
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.Compose
import Computational.Proofs.WordRAM.Compile.DescBits
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineBlobEq
import Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.PqMFDescTight
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.QueryGN
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.AutoV3.TotalPhase
import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1TightDesc
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched
import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
import Computational.Proofs.WordRAM.Form1.Composition.CompPlainProg
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight
import Computational.Proofs.WordRAM.Form1.Composition.CompTightCompilerBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstStats
import Computational.Proofs.WordRAM.Form1.GenOKCAt
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.PhaseOKHalts
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Native.Code
import Computational.Proofs.WordRAM.Native.Des
import Computational.Proofs.WordRAM.Native.DesSlope
import Computational.Proofs.WordRAM.Native.DesTag
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqPhaseCodecAt
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.WireTransport
import ProofLib.Solvers

/-!
# Additive Transparent-Invariant Base Residual for the Hop-1 CLI Adapter (`HndlHop1Base`)

Constructs `hndlHop1BaseResidual : CliHop1PhaseResidual ...` read-only from existing
`CliHop1Inst`/`CliHop1Analysis`/`CliHop1QueryTotal`/`CliHop1Touched` theorems and exports
`hndlHop1Base_sMem_eq`, `hndlHop1Base_invN_preserved_of_lowMem`,
`hndlHop1Base_handle_halts_canon_flat`, tightened `< ramTime - qStart` halting/canonicality,
and `hndlHop1Base_relocBitsTight_le` (`≤ 126,500,000`).
-/

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Base

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMCfg RAMCond RAMInstr RAMMacros
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow
  ShortAnsAt ansBudgetSum natFieldBits nativeWire ramProgramBits ramQueryIOK
  ramRunPhase ramTime ramTime0 ramTimeK stepFuel)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open CryptoVerification.E2E (bhKindCounts bhQueryKind cliGameSmSpec)
open CryptoVerification.E2E.Abstract (BhCliGA BhGA MPrimGA cliAdapterStepCostMin mprimAnsBudget
  sessionGameAnsBound sessionIOBound)
open CryptoVerification.E2E.RAM (BhCliG BhG adapterWire cliBhGame)
open _root_.ReductionDsl (Comp CostedReduction Env Expr Iface Ops Sig SigCodec Ty atomicAdapterOps
  atomicPureOps atomicSig)
open Computational.Proofs.E2E.Dsl.AtomicLiftDefs (IfaceHom OpsHom adapterCodecHom adapterIfaceHom
  adapterOpsHom castComp castCompCtx mapComp mapCostedReduction)
open Computational.Proofs.E2E.Dsl.CliAdapterCosted (cliAdapterChArm cliAdapterDlArm cliAdapterIjArm
  cliAdapterTrArm cliToModelAdapterProg finish_cost_cliToModelAdapterProg
  init_cost_cliToModelAdapterProg)
open Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs (cliQuery)
open Computational.Proofs.E2E.Dsl.TablesHonest (adapterCrArm)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl RestQ SampQTbl TEmbed guardQ liftC liftE
  withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (adapterRest)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelAdapterTbl modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CanonLoops (concreteCompileComp_canonOn_on
  concreteLoopCanonOK)
open Computational.Proofs.WordRAM.Compile.CanonQueries (GenCanonCF WireQDom
  asmCompileComp_canonAtOn_on ramPhaseCanonQueriesWhere_mono
  ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso ramPhaseCanonQueriesWhere_of_desSerOK_wireIso)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes fmax wideBits wideBits_le
  wideSum wideSum_append wideSum_cons)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (PCCaps)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExtWOp RedOps compOpW)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (desSerOKG_of_V)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK PhaseCode RedCode compilePhase
  compilePhase_length phaseFuel phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG compileRedB desSerOKG_of_desSerOK)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.DescBits (natFieldBits_mono natFieldBits_two_pow)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryW SampCode SampL SampR
  compReq_concreteExtCodeC_le_nodes concreteCompMapCfmCode concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE)
open Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord (atomicEncodeSessionRecordTbl)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl withInlineE)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred FrameDiscipline Slots gsupp
  numRegs regFp regHp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono navCode navSteps rN)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (InOK LayoutOK regX stStoreCode)
open Computational.Proofs.WordRAM.Compile.PhaseSim (ramLoad_pc)
open Computational.Proofs.WordRAM.Compile.PqMFDescTight (ramProgramBits16_le)
open Computational.Proofs.WordRAM.Compile.Prims (Repr_stable storeSlot)
open Computational.Proofs.WordRAM.Compile.QueryG (regD)
open Computational.Proofs.WordRAM.Compile.QueryGN (qSeg3N)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (ramPhaseHaltsAt_to_ramPhaseHaltsStepAt
  ramRunHaltsAt_mono_post)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_L atomicSampCodeR_R
  atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Form1.AutoV3.TotalPhase (TotalGenOKCF compFinishPC_desSerOKG_at
  compFinishPC_touched_where_at compInitPC_desSerOK_at compInitPC_touched_where_at
  desSerOKG_totalGenOKCF_halts_wireIso simpleComp_totalGenOKCF)
open Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds (adapterBaseMP)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis (Hop1Reach Hop1WidthCore cliNatTSS
  hop1DomPred hop1KindMatchDomPred hop1Reach_init hop1Reach_step hop1WidthCore_of_ramWidthOK
  hop1_compFitsW_finish hop1_compFitsW_handle hop1_compFitsW_init hop1_compXB_finish
  hop1_compXB_handle hop1_compXB_init hop1_exactX_finish_le hop1_exactX_init_le hop1_resp_bits_le
  hop1_resp_bits_le_ansBound hop1_step_budget_kind0 hop1_step_budget_kind1 hop1_wireQDom_finish
  hop1_wireQDom_handle hop1_wireQDom_handle_kindMatch hop1_wireQDom_init)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile (cliAdapterHop1PureSat_simple_and_queries
  hop1KindMatchQBufOK)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst (CliHop1PhaseResidual
  CliHop1PhaseResidualOKOf CliHop1PhaseWitness Hop1StepRelCanon NoSamples adapterCompileIfaceR
  adapterSampCodeR adapterWireIsoR cliAdapterHop1PureSat cliAdapterHop1PureSat_exact_metrics
  cliAdapterHop1PureSat_queriesIn_active cliAdapterHop1PureSat_static_bounds cliHop1Transducer
  e2eBhAdapterCodecSat e2eBhAdapterIfaceR hop1ActiveTag hop1EMF hop1EMF_extBounds_193 hop1EMF_extOKOn
  hop1ExtraTbl hop1KFuel0 hop1KFuel1 hop1OnlyBhQBufOK hop1PureOpOK
  hop1_split_cost_le_two_stepCostMin pureAdapterRedOf qStart_and_width_bounds withAdapterCodecSat)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal (SimpleComp cliHop1AnsPred_bounds
  cliHop1QueryCodeTotal cliHop1QueryCodeTotal_canonOn_inst cliHop1QueryCodeTotal_okOnHT_inst
  cliHop1QueryCodeTotal_totalOn_inst cliHop1QueryCodeTotal_xq_bounds cliHop1QueryCodecSpecTotal
  rrAcceptedArm0 rrCheckBody0 rrChkNat0 rrInnerIte0 rrSomeArm0)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1TightDesc (cliAdapterHop1Prog_tight_bounds
  cliAdapterHop1PureSat_tight_eq cliHop1QueryCodeTotal_queryW_27 compLen_hop1_le
  compileComp_genW_op_noSamples hop1EMF_extWOp_27 hop1OpLen hop1OpW hop1TagLen tightCompLen)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched (cliHandlePC
  cliHandlePC_touched_where_at cliHandle_dsStep_strong_at cliRespPairSer cliRespPairSer_tS_le
  cliSessIdxSer compileComp_hop1_okAt_onOHT compileComp_hop1_okOnHT
  compilePhase_compOKGHT_of_genOKCFHT compilePhase_compOKGHT_of_genOKCHT hop1WireShortAns
  shortAnsNonemptyAt_hop1_uncond touched_wireIso)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (cliAdapterHop1Handle cliAdapterHop1Prog
  cliAdapterKiOrCtlArmHop1 cliAdapterSmDispatch)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (bhAnsBudgetTight)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (bhQueryDesCode_length
  bhQueryDesLen bhQueryTD bhQueryTD_mono bhRespPairSer_len_le boolLayA boolLayA_layEnc
  boolLayA_layMaxK boolLayA_layOK boolLayA_noList boolLayA_phaseDesLen boolSerA boolSerA_bits
  boolSerA_time compFinishPC compHandlePC compHandlePC_size_wide compInitPC natSerSufS_length
  pairQLoadCode_length pcCaps_of_bhPhase_wide sp_boolSerA sp_unitSerA supportAnsAt_eq_supportWhere
  unitLayA unitLayA_layMaxK unitLayA_noList unitLayA_phaseDesLen unitSerA)
open Computational.Proofs.WordRAM.Form1.Composition.CompPlainProg (PlainExt PlainGen QueryCountsOK
  compileComp_concreteExtCodeC_counts plainExt_compFullEMFInst plainExt_loopBase
  plainGen_atomicSampCodeR)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (NSerS codeQueryNS keyIndChalSer
  nwSerCodeS nsersProd optBaseTailDesCode qSeg1S sLayKDesCode sidChalSer zeroLenGuardBlk)
open Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight (PlainProg isPlainInstr
  plainProg_append plainProg_cons plainProg_counts_zero progHaltCount progHaltCount_append
  progMacroCount progMacroCount_append progQueryCount progQueryCount_append)
open Computational.Proofs.WordRAM.Form1.Composition.CompTightCompilerBounds (compQW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (
  compLen_concreteExtCodeC_le_nodes_size_on)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compExtraTblInst
  compExtraTblInst_eq_orElse compFullEMFInst)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compNatFB compNatHB
  compNat_inOK compNat_layoutOK_of_req_le two_pow_28_le_sessionIOBound)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp compBaseMFTbl compFullEMF
  compFullTbl compUnInl)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstStats (
  advHaltSitesAux_length_eq_progHaltCount advQH_sum_le_length
  advQuerySitesAux_length_eq_progQueryCount relocTransducer1BitsTight_eq)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocTransducer1BitsTight)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)
open Computational.Proofs.WordRAM.Form1.KindFuel (le_stepFuel withKindFuels)
open Computational.Proofs.WordRAM.Form1.PhaseFromSpec (haltCfg)
open Computational.Proofs.WordRAM.Form1.PhaseOKHalts (phase3_sim_halts)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (shortAnsAt_wireIso_iff
  supportWhere_wireIso_subset)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (RAMPhaseHaltsAt)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (implWhere supportWhere
  supportWhere_eq_support_simulateQ)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec blockAt_append)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso ramRunPhase_transport)
open Computational.Proofs.WordRAM.Native.Code (cpFrame)
open Computational.Proofs.WordRAM.Native.Des (LayW TagW ndes ntag)
open Computational.Proofs.WordRAM.Native.DesSlope (layConst laySlope ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.DesTag (ntagCons ntagConsCode)
open Computational.Proofs.WordRAM.Native.Layout (Frame Lay TagLay)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (natFinishPC natFinishPC_size_wide natInitPC
  natInitPC_size_wide pcCaps_of_init_wide pcCaps_of_step_wide)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInv2Kind NatInvAt NatWidthAt hp2Kind
  hp2Kind_mono hp2Kind_step_nonzero hp2Kind_step_zero hp2Kind_zero natDesSerOK_finishVR_at)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (nserBranch)
open Computational.Proofs.WordRAM.Native.SerI (NSerI nserNat nserPrefixed wrConstSeq)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer regQ_ge13 sEnc_eq_aEnc tyFlat)

/-! ## §1. Concrete `RedCode`, `PCCaps`, `LayoutOK`, and Heap Ceiling -/

section ConcreteRC

private abbrev AEnc (ℓ : ℕ) := aEnc ℓ X25519Pt
private abbrev SEnc (ℓ : ℕ) := @sEnc (atomicSig ℓ X25519Pt) _
private noncomputable abbrev Hop1J (S : Setup) (ℓ w : ℕ) (hwWin : RAMWordWindow w) :=
  adapterCompileIfaceR S ℓ w (hwPos hwWin)
private noncomputable abbrev Hop1EW (S : Setup) (ℓ w : ℕ) (hwWin : RAMWordWindow w) :=
  adapterWireIsoR S ℓ w (hwPos hwWin)
private noncomputable abbrev Hop1QC (S : Setup) (ℓ w : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) :=
  cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
private abbrev Hop1Codec (S : Setup) (ℓ w : ℕ) := e2eBhAdapterCodecSat S ℓ X25519Pt w
private abbrev Hop1W (S : Setup) (ℓ : ℕ) := MPrimGA ℓ X25519Pt + BhGA S ℓ
private abbrev Hop1AnsW (S : Setup) (ℓ : ℕ) :=
  ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ) (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
private abbrev hop1QDR (qStart : ℕ) (qs : ℕ → ℕ) := ∑ k ∈ Finset.range qStart, qs k
private abbrev hop1StepEnv (S : Setup) (ℓ w : ℕ) {σ : Ty (atomicSig ℓ X25519Pt)}
    (s : σ.denote) (gq : (BhCliGA S ℓ).Domain) : Env [σ, (Hop1Codec S ℓ w).Q] :=
  .cons s (.cons ((Hop1Codec S ℓ w).qenc gq) .nil)

private abbrev Hop1Red (S : Setup) (ℓ w : ℕ) (hwWin : RAMWordWindow w) :=
  CostedReduction (atomicPureOps ℓ X25519Pt) (Hop1J S ℓ w hwWin)
    (BhCliG S ℓ) (Hop1Codec S ℓ w) .unit .unit .bool .bool

private noncomputable abbrev hop1EC (S : Setup) (ℓ w : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) :=
  concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin))
    (Hop1QC S ℓ w hwWin hℓ).qc

private noncomputable def baseRC_of (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : Hop1Red S ℓ w hwWin) : RedCode where
  init :=
    let E := hop1EMF ℓ w; let EC := hop1EC S ℓ w hwWin hℓ; let nIO := sessionIOBound ℓ qep n
    compInitPC ℓ w X25519Pt (hwPos hwWin) (compNatFB nIO) (compNatHB nIO)
      (3 + compReq E EC P_sat.init) 50000 (compLen E EC P_sat.init) (w + 25) 10 3
  step :=
    let E := hop1EMF ℓ w; let EC := hop1EC S ℓ w hwWin hℓ; let nIO := sessionIOBound ℓ qep n
    cliHandlePC S ℓ w X25519Pt (hwFour hwWin) (compNatFB nIO) (3 + compReq E EC P_sat.handle)
      (hop1KFuel0 S ℓ b qStart nIO + hop1KFuel1 nIO) (compLen E EC P_sat.handle)
      (bhQueryTD w n) (cliNatTSS ℓ) 3
  fin :=
    let E := hop1EMF ℓ w; let EC := hop1EC S ℓ w hwWin hℓ; let nIO := sessionIOBound ℓ qep n
    compFinishPC ℓ w X25519Pt (hwPos hwWin) (compNatFB nIO)
      (3 + compReq E EC P_sat.finish) 5000 (compLen E EC P_sat.finish) (w + 50) 23 3

private theorem hop1_fb_hb_193 {w ℓ qep n qTot qStart qDR : ℕ}
    (hw192 : w ≤ 192) (hWC : Hop1WidthCore w ℓ qep n qTot qStart qDR) :
    compNatFB (sessionIOBound ℓ qep n) ≤ 2 ^ 193 ∧ compNatHB (sessionIOBound ℓ qep n) ≤ 2 ^ 193 := by
  have hnIO : sessionIOBound ℓ qep n < 2 ^ 192 :=
    lt_of_lt_of_le hWC.2.2 (Nat.pow_le_pow_right (by decide) (by omega))
  dsimp only [compNatFB, compNatHB]
  have h1 : (756000016 : ℕ) < 2 ^ 192 := by norm_num
  have h2 : (2 : ℕ) ^ 192 + 2 ^ 192 = 2 ^ 193 := by norm_num
  exact ⟨by omega, by omega⟩

private theorem baseRC_size_wide (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart w n N₀ : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : Hop1Red S ℓ w hwWin) (h512 : 512 ≤ N₀) (hwN : w ≤ N₀)
    (hlI : compLen (hop1EMF ℓ w) (hop1EC S ℓ w hwWin hℓ) P_sat.init + 20000 ≤ N₀)
    (hlS : compLen (hop1EMF ℓ w) (hop1EC S ℓ w hwWin hℓ) P_sat.handle + 20000 ≤ N₀)
    (hlF : compLen (hop1EMF ℓ w) (hop1EC S ℓ w hwWin hℓ) P_sat.finish + 20000 ≤ N₀) :
    let E := hop1EMF ℓ w; let EC := hop1EC S ℓ w hwWin hℓ
    let nIO := sessionIOBound ℓ qep n; let rc := baseRC_of S ℓ qep b qStart w n hwWin hℓ P_sat
    (compReq E EC P_sat.init ≤ 7 * compNodes P_sat.init ∧
      compReq E EC P_sat.handle ≤ 7 * compNodes P_sat.handle ∧
      compReq E EC P_sat.finish ≤ 7 * compNodes P_sat.finish) ∧
    (rc.init.pre.length + rc.init.suf.length ≤ 39 ∧
      wideSum N₀ rc.init.pre + wideSum N₀ rc.init.suf =
        wideBits N₀ (.const regHp (compNatHB nIO)) + wideBits N₀ (.const regFp (compNatFB nIO)) ∧
      ∀ k ∈ rc.init.offs, k ≤ 2) ∧
    (rc.step.pre.length + rc.step.suf.length ≤ 15266 ∧
      wideSum N₀ rc.step.pre + wideSum N₀ rc.step.suf =
        3 * wideBits N₀ (.const rN (8 * ℓ)) + wideBits N₀ (.const regFp (compNatFB nIO)) ∧
      ∀ k ∈ rc.step.offs, k ≤ 2) ∧
    (rc.fin.pre.length + rc.fin.suf.length ≤ 63 ∧
      wideSum N₀ rc.fin.pre + wideSum N₀ rc.fin.suf = wideBits N₀ (.const regFp (compNatFB nIO)) ∧
      ∀ k ∈ rc.fin.offs, k ≤ 2) := by
  intro E EC nIO rc
  change compLen E EC P_sat.init + 20000 ≤ N₀ at hlI
  change compLen E EC P_sat.handle + 20000 ≤ N₀ at hlS
  change compLen E EC P_sat.finish + 20000 ≤ N₀ at hlF
  have hw0 := hwPos hwWin
  have h15 : 15 ≤ N₀ := by omega
  have h3 : 3 ≤ N₀ := by omega
  have h9ell : 9 * ℓ + 2 ≤ 2 ^ 193 := le_trans (by omega : 9 * ℓ + 2 ≤ 9000002) (by norm_num)
  obtain ⟨hER, _, _⟩ := hop1EMF_extBounds_193 ℓ w hwWin.1 hwWin.2 h9ell
  have hscR : SampR 7 (adapterSampCodeR S ℓ w hw0) := atomicSampCodeR_R hw0 (by decide) rfl
  have hR := fun {Γ t} (cm : Comp _ _ Γ t) =>
    compReq_concreteExtCodeC_le_nodes E (adapterSampCodeR S ℓ w hw0)
      (Hop1QC S ℓ w hwWin hℓ).qc le_rfl hER hscR (Hop1QC S ℓ w hwWin hℓ).qc_r cm
  have hUnitLen : (unitSerA (ℓ := ℓ) (Pt := X25519Pt) w []).len = 0 := rfl
  have hBoolLen : (boolSerA (ℓ := ℓ) (Pt := X25519Pt) w []).len = 13 := rfl
  have hsL := bhRespPairSer_len_le S ℓ w X25519Pt (π := []) (by simp)
  have hbhLen : bhQueryDesLen = 9034 := rfl
  have hszI := natInitPC_size_wide (S := atomicSig ℓ X25519Pt) (N₀ := N₀) (enc := AEnc ℓ)
    hw0 h15 hwN (compNatFB nIO) (compNatHB nIO) (3 + compReq E EC P_sat.init) 50000
    (compLen E EC P_sat.init) (w + 25) 10 (unitLayA (ℓ := ℓ) (Pt := X25519Pt)) trivial unitLayA_noList
    (by rw [unitLayA_layMaxK]; exact Nat.zero_le _) (unitSerA (ℓ := ℓ) (Pt := X25519Pt) w []) h3
    (fun o _ => sp_unitSerA [] o) (by rw [unitLayA_phaseDesLen, hUnitLen]; omega)
  have hszF := natFinishPC_size_wide (S := atomicSig ℓ X25519Pt) (N₀ := N₀) (enc := AEnc ℓ)
    hw0 h15 hwN (compNatFB nIO) (3 + compReq E EC P_sat.finish) 5000 (compLen E EC P_sat.finish)
    (w + 50) 23 (boolLayA (ℓ := ℓ) (Pt := X25519Pt)) trivial boolLayA_noList
    (by rw [boolLayA_layMaxK]; omega) (boolSerA (ℓ := ℓ) (Pt := X25519Pt) w []) h3
    (fun o ho => sp_boolSerA [] o ho) (by rw [boolLayA_phaseDesLen, hBoolLen]; omega)
  have hszS := compHandlePC_size_wide S ℓ w N₀ X25519Pt (hwFour hwWin) h512 hwN (compNatFB nIO)
    (3 + compReq E EC P_sat.handle) (hop1KFuel0 S ℓ b qStart nIO + hop1KFuel1 nIO)
    (compLen E EC P_sat.handle) (bhQueryTD w n) (cliNatTSS ℓ) h3 (by rw [hbhLen]; omega)
  rw [unitLayA_phaseDesLen, hUnitLen] at hszI
  rw [boolLayA_phaseDesLen, hBoolLen] at hszF
  have hStepLen : rc.step.pre.length + rc.step.suf.length ≤ 15266 := by
    change (compHandlePC S ℓ w X25519Pt (hwFour hwWin) (compNatFB nIO) (3 + compReq E EC P_sat.handle)
        (hop1KFuel0 S ℓ b qStart nIO + hop1KFuel1 nIO) (compLen E EC P_sat.handle) (bhQueryTD w n) (cliNatTSS ℓ) 3).pre.length +
      (compHandlePC S ℓ w X25519Pt (hwFour hwWin) (compNatFB nIO) (3 + compReq E EC P_sat.handle)
        (hop1KFuel0 S ℓ b qStart nIO + hop1KFuel1 nIO) (compLen E EC P_sat.handle) (bhQueryTD w n) (cliNatTSS ℓ) 3).suf.length ≤ 15266
    simp only [compHandlePC, List.length_append, bhQueryDesCode_length, stStoreCode, pairQLoadCode_length,
      natSerSufS_length, List.length_cons, List.length_nil]
    omega
  have hrcI : rc.init = natInitPC hw0 (compNatFB nIO) (compNatHB nIO) (3 + compReq E EC P_sat.init) 50000
      (compLen E EC P_sat.init) (w + 25) 10 (unitLayA (ℓ := ℓ) (Pt := X25519Pt)) trivial
      (unitSerA (ℓ := ℓ) (Pt := X25519Pt) w []) 3 := rfl
  have hrcF : rc.fin = natFinishPC hw0 (compNatFB nIO) (3 + compReq E EC P_sat.finish) 5000
      (compLen E EC P_sat.finish) (w + 50) 23 (boolLayA (ℓ := ℓ) (Pt := X25519Pt)) trivial
      (boolSerA (ℓ := ℓ) (Pt := X25519Pt) w []) 3 := rfl
  exact ⟨⟨hR P_sat.init, hR P_sat.handle, hR P_sat.finish⟩,
    ⟨by rw [hrcI]; have := hszI.1; omega, hszI.2.1, hszI.2.2⟩,
    ⟨hStepLen, hszS.2.1, hszS.2.2.1⟩,
    ⟨by rw [hrcF]; have := hszF.1; omega, hszF.2.1, hszF.2.2⟩⟩

private theorem baseRC_of_pccaps_and_layout (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR) (P_sat : Hop1Red S ℓ w hwWin)
    (hNodes : compNodes P_sat.init + compNodes P_sat.handle + compNodes P_sat.finish ≤ 100000)
    (hSz : P_sat.size ≤ 50000) (hU : RedQueriesIn (@hop1ActiveTag S ℓ w (hwPos hwWin)) P_sat) :
    let E := hop1EMF ℓ w; let EC := hop1EC S ℓ w hwWin hℓ; let nIO := sessionIOBound ℓ qep n
    let rc := baseRC_of S ℓ qep b qStart w n hwWin hℓ P_sat
    PCCaps (2 ^ 193) 16384 rc.init ∧ PCCaps (2 ^ 193) 16384 rc.step ∧ PCCaps (2 ^ 193) 16384 rc.fin ∧
    (rc.init.dst + compReq E EC P_sat.init ≤ rc.init.room ∧
      rc.init.dst + compReq E EC P_sat.init ≤ 2 ^ 193) ∧
    (rc.step.dst + compReq E EC P_sat.handle ≤ rc.step.room ∧
      rc.step.dst + compReq E EC P_sat.handle ≤ 2 ^ 193) ∧
    (rc.fin.dst + compReq E EC P_sat.finish ≤ rc.fin.room ∧
      rc.fin.dst + compReq E EC P_sat.finish ≤ 2 ^ 193) ∧
    LayoutOK (compNatFB nIO) (compNatHB nIO) 3 rc.init.room ∧
    LayoutOK (compNatFB nIO) (compNatHB nIO) 3 rc.step.room ∧
    LayoutOK (compNatFB nIO) (compNatHB nIO) 3 rc.fin.room := by
  intro E EC nIO rc
  have hw0 := hwPos hwWin; have hw64 := hwWin.1; have hw192 := hwWin.2
  have h15 : 15 ≤ (2 : ℕ) ^ 193 := by norm_num
  have h2 : 2 ≤ (2 : ℕ) ^ 193 := by norm_num
  have h9ell : 9 * ℓ + 2 ≤ 2 ^ 193 := le_trans (by omega : 9 * ℓ + 2 ≤ 9000002) (by norm_num)
  obtain ⟨hFB193, hHB193⟩ := hop1_fb_hb_193 hw192 hWC
  obtain ⟨_, hEL, _⟩ := hop1EMF_extBounds_193 ℓ w hw64 hw192 h9ell
  have hscL : SampL 16384 (adapterSampCodeR S ℓ w hw0) := atomicSampCodeR_L (by omega) (by norm_num) rfl
  have hL := fun {Γ t} (cm : Comp _ _ Γ t) h =>
    compLen_concreteExtCodeC_le_nodes_size_on E (adapterSampCodeR S ℓ w hw0)
      (Hop1QC S ℓ w hwWin hℓ).qc (by norm_num : 104 ≤ 16384) hEL hscL (Hop1QC S ℓ w hwWin hℓ).qc_l cm h
  have lI : compLen E EC P_sat.init ≤ 16384 * compNodes P_sat.init + P_sat.init.size := hL P_sat.init hU.init
  have lS : compLen E EC P_sat.handle ≤ 16384 * compNodes P_sat.handle + P_sat.handle.size := hL P_sat.handle hU.handle
  have lF : compLen E EC P_sat.finish ≤ 16384 * compNodes P_sat.finish + P_sat.finish.size := hL P_sat.finish hU.finish
  have hSzEq : P_sat.init.size + P_sat.handle.size + P_sat.finish.size = P_sat.size := rfl
  have hBig193 : 16384 * 100000 + 50000 + 20000 ≤ (2 : ℕ) ^ 193 := by norm_num
  obtain ⟨⟨rI, rS, rF⟩, hszI, hszS, hszF⟩ := baseRC_size_wide S ℓ qep b qStart w n (2 ^ 193) hwWin hℓ P_sat
    (by norm_num) (hw192.trans (by norm_num))
    (by change compLen E EC P_sat.init + 20000 ≤ 2 ^ 193; omega)
    (by change compLen E EC P_sat.handle + 20000 ≤ 2 ^ 193; omega)
    (by change compLen E EC P_sat.finish + 20000 ≤ 2 ^ 193; omega)
  change compReq E EC P_sat.init ≤ 7 * compNodes P_sat.init at rI
  change compReq E EC P_sat.handle ≤ 7 * compNodes P_sat.handle at rS
  change compReq E EC P_sat.finish ≤ 7 * compNodes P_sat.finish at rF
  have hCapLay : 3 + 7 * 100000 ≤ 7 * 108000000 := by decide
  have hRL : ∀ {r : ℕ}, r ≤ 7 * 100000 → (3 + r ≤ 3 + r ∧ 3 + r ≤ 2 ^ 193) ∧ LayoutOK (compNatFB nIO) (compNatHB nIO) 3 (3 + r) :=
    fun hr => ⟨⟨le_rfl, by omega⟩, compNat_layoutOK_of_req_le nIO 3 _ (by decide) (by decide) (by omega)⟩
  have hI := hRL (rI.trans (by bound_solve))
  have hS := hRL (rS.trans (by bound_solve))
  have hF := hRL (rF.trans (by bound_solve))
  exact ⟨pcCaps_of_init_wide hHB193 hFB193 (hszI.1.trans (by decide)) hszI.2.1 hszI.2.2 h2,
    pcCaps_of_bhPhase_wide h15 hFB193 (by omega) (hszS.1.trans (by decide)) hszS.2.1 hszS.2.2,
    pcCaps_of_step_wide hFB193 (hszF.1.trans (by decide)) hszF.2.1 hszF.2.2 h2,
    hI.1, hS.1, hF.1, hI.2, hS.2, hF.2⟩

private theorem baseHm_of_add_tSS_add_qStart_le_ramTime (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (P_sat : Hop1Red S ℓ w hwWin)
    (cIEq : P_sat.init.cost = (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).init.cost)
    (cFEq : P_sat.finish.cost = (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).finish.cost) :
    let nIO := sessionIOBound ℓ qep n; let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR; let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let Hm := hp2Kind (compNatHB nIO) ((w + 25) + (35 * P_sat.init.cost + 50000))
      (hop1KFuel0 S ℓ b qStart nIO) (hop1KFuel1 nIO) (counts 0) (counts 1) +
      ((w + 50) + (35 * P_sat.finish.cost + 5000))
    Hm + cliNatTSS ℓ + qStart ≤ ramTime c_exec qTot nIO := by
  intro nIO qTot counts c_exec Hm
  have hcI : P_sat.init.cost ≤ 24 :=
    cIEq.trans_le (init_cost_cliToModelAdapterProg (S := S) (ℓ := ℓ) x25519DecT x25519EncT)
  have hcF : P_sat.finish.cost ≤ 4 :=
    cFEq.trans_le (finish_cost_cliToModelAdapterProg (S := S) (ℓ := ℓ) x25519DecT x25519EncT)
  have htss : cliNatTSS ℓ < 6000000000 := by unfold cliNatTSS; omega
  have hnIO : 276824064 ≤ nIO := by have := two_pow_28_le_sessionIOBound ℓ qep n; omega
  have hc0 : counts 0 ≤ qTot := by dsimp [counts, bhKindCounts, qTot]; omega
  have hc1 : counts 1 ≤ qTot := by dsimp [counts, bhKindCounts, qTot]; omega
  have hSplit := hop1_split_cost_le_two_stepCostMin S ℓ b qStart qDR
  have hw := hwWin.2
  dsimp only [Hm, hp2Kind, compNatHB, hop1KFuel0, hop1KFuel1, ramTime, ramTimeK, ramQueryIOK, ramTime0]
  have hBase : (nIO + 756000016) + ((w + 25) + (35 * P_sat.init.cost + 50000)) +
      ((w + 50) + (35 * P_sat.finish.cost + 5000)) + cliNatTSS ℓ ≤ 1024 * (nIO + 1) := by omega
  have hqS : qStart ≤ qStart * (nIO + 1) := by bound_solve
  have hqMul : (counts 0 * 600 + counts 1 * 380 + qStart) * (nIO + 1) ≤ (1024 * qTot) * (nIO + 1) := by
    bound_solve [qTot]
  have hL : ∀ a b0 b1 h0 n0 d1 d2 q0 : ℕ,
      (((a + b0 * (16384 * h0 + 600 * n0) + b1 * (16384 * 200 + 380 * n0) + d1) + d2) + q0) =
      16384 * (b0 * h0 + b1 * 200) + (a + d1 + d2) + ((b0 * 600 + b1 * 380) * n0 + q0) := fun _ _ _ _ _ _ _ _ => by nat_ring
  have hR : ∀ c0 q0 n0 : ℕ,
      65536 * c0 + 1024 * ((q0 + 1) * n0) + 1024 = 65536 * c0 + 1024 * n0 + (1024 * q0) * n0 + 1024 :=
    fun _ _ _ => by nat_ring
  have hD : (counts 0 * 600 + counts 1 * 380) * (nIO + 1) + qStart * (nIO + 1) =
      (counts 0 * 600 + counts 1 * 380 + qStart) * (nIO + 1) := by nat_ring
  change ((cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).init.cost +
      (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).finish.cost) +
      counts 0 * (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).handle.cost +
      counts 1 * 200 ≤ 2 * c_exec at hSplit
  rw [hL, hR]; omega

private theorem base_of_tInit_add_tFin_le (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (P_sat : Hop1Red S ℓ w hwWin)
    (cIEq : P_sat.init.cost = (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).init.cost)
    (cFEq : P_sat.finish.cost = (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).finish.cost) :
    let R_prog := cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT
    let rc := baseRC_of S ℓ qep b qStart w n hwWin hℓ P_sat
    let nIO := sessionIOBound ℓ qep n; let qTot := b.q_total + qStart + qDR
    phaseFuel 35 rc.init P_sat.init + phaseFuel 35 rc.fin P_sat.finish ≤
      16384 * (R_prog.init.cost + R_prog.finish.cost) + ((qTot + 1) * (nIO + 1) + 1024) := by
  intro R_prog rc nIO qTot
  have hw192 := hwWin.2
  have hnIO : 276824064 ≤ nIO := by have := two_pow_28_le_sessionIOBound ℓ qep n; omega
  have hqn : nIO + 1 ≤ (qTot + 1) * (nIO + 1) := by bound_solve
  have htPI : rc.init.tPre ≤ 300 := by dsimp only [rc, baseRC_of, compInitPC, natInitPC]; omega
  have htSI : rc.init.tSuf ≤ 50 := by dsimp only [rc, baseRC_of, compInitPC, natInitPC]; omega
  have htPF : rc.fin.tPre ≤ 300 := by dsimp only [rc, baseRC_of, compFinishPC, natFinishPC]; omega
  have htSF : rc.fin.tSuf ≤ 60 := by dsimp only [rc, baseRC_of, compFinishPC, natFinishPC]; omega
  have hxI : rc.init.xMax = 50000 := rfl; have hxF : rc.fin.xMax = 5000 := rfl
  unfold phaseFuel; rw [hxI, hxF, cIEq, cFEq]; dsimp only [R_prog]; omega

private def cliHop1FS (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart nIO : ℕ)
    (gq : (BhCliGA S ℓ).Domain) : ℕ :=
  if (bhQueryKind gq).val = 0 then hop1KFuel0 S ℓ b qStart nIO else hop1KFuel1 nIO

private theorem xMax_le_phaseFuel_b (tPre c xM tSuf : ℕ) :
    xM ≤ tPre + (35 * c + xM) + tSuf + 1 := by omega

private theorem cliHop1FS_le_stepFuel_abs {S : Setup} {ℓ w : ℕ} {b : QueryBudget}
    {qStart nIO tStep : ℕ} (gq : (BhCliGA S ℓ).Domain)
    (ht : hop1KFuel0 S ℓ b qStart nIO + hop1KFuel1 nIO ≤ tStep) :
    cliHop1FS S ℓ b qStart nIO gq ≤
      stepFuel w tStep [hop1KFuel0 S ℓ b qStart nIO, hop1KFuel1 nIO] (adapterWire S ℓ).game gq := by
  refine le_stepFuel ?_ ?_
  · unfold cliHop1FS; split_ifs <;> omega
  · have hKindEq : (adapterWire S ℓ).game.kind gq = (bhQueryKind gq).val := rfl
    rw [hKindEq]; unfold cliHop1FS
    rcases Fin.exists_fin_two.mp ⟨bhQueryKind gq, rfl⟩ with hk | hk <;>
      (have hkV : (bhQueryKind gq).val = _ := congrArg Fin.val hk; rw [hkV]; exact Nat.le_add_right _ _)

private theorem cliHop1FS_le_stepFuel_of (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (P_sat : Hop1Red S ℓ w hwWin)
    (gq : (BhCliGA S ℓ).Domain) :
    let rc := baseRC_of S ℓ qep b qStart w n hwWin hℓ P_sat
    let nIO := sessionIOBound ℓ qep n
    cliHop1FS S ℓ b qStart nIO gq ≤
      stepFuel w (phaseFuel 35 rc.step P_sat.handle)
        [hop1KFuel0 S ℓ b qStart nIO, hop1KFuel1 nIO] (adapterWire S ℓ).game gq :=
  let rc := baseRC_of S ℓ qep b qStart w n hwWin hℓ P_sat
  let nIO := sessionIOBound ℓ qep n
  cliHop1FS_le_stepFuel_abs gq
    (xMax_le_phaseFuel_b rc.step.tPre P_sat.handle.cost (hop1KFuel0 S ℓ b qStart nIO + hop1KFuel1 nIO) rc.step.tSuf)

end ConcreteRC

/-! ## §2. `hndlHop1BaseResidual` & Transparent Invariant Preservation -/

section BaseResidual

private theorem desSerOKG_mono_rel {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool} {Ans : AnsPred I}
    {pc : PhaseCode} {p : RAMProgram numRegs} {lB tB : ℕ} {snap : RAMSnapshot numRegs}
    {bs : List Bool} {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {ρ : Env Γ}
    {β : Type} {m : t.denote → β} {Rel₁ Rel₂ : List Bool × RAMSnapshot numRegs → β → Prop}
    (h : DesSerOKG I w M enc Ans pc p lB tB snap bs cm ρ m Rel₁)
    (hImp : ∀ pair v, v ∈ gsupp I Ans (wireEval cm ρ) → Rel₁ pair (m v) → Rel₂ pair (m v)) :
    DesSerOKG I w M enc Ans pc p lB tB snap bs cm ρ m Rel₂ := by
  obtain ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, htP, htS, hP, hpre, hS, hsuf⟩ := h
  exact ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, htP, htS, hP, hpre, hS, fun tm htm v c' hpc hd hv =>
    let ⟨hp1, hp2, hp3, hp4⟩ := hsuf tm htm v c' hpc hd hv; ⟨hp1, hp2, hp3, hImp _ v hv hp4⟩⟩

private theorem compFinishPC_desSerOKG_bits_at {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw : 0 < w) (M : RAMMacros) (A : AnsPred I)
    (FB HB dst room hp_cur Hm xMax lB tB tD tS : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (body : RAMProgram numRegs) (hlB : body.length = lB) (cm : Comp O I [σ, .bool] .bool)
    {s : σ.denote} {b : Bool} {snap : RAMSnapshot numRegs}
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ Hm) (htD : w + 50 ≤ tD) (htS : 23 ≤ tS)
    (hinv : NatInvAt w (aEnc ℓ Pt) HB hp_cur Hm σ snap s)
    (hin : InOK w HB ((nativeWire false).encode b)) :
    DesSerOKG I w M (aEnc ℓ Pt) A (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst)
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

private theorem encode_bhCli_sigma_eq {S : Setup} {ℓ : ℕ}
    (gq : (BhCliGA S ℓ).Domain) (r : (BhCliGA S ℓ).Range gq) :
    BitCodec.encode gq ++ @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec gq) r =
      BitCodec.encode (⟨gq, r⟩ : Σ q' : (BhCliGA S ℓ).Domain, (BhCliGA S ℓ).Range q') := by
  have hSm : ∀ (sq : (cliGameSmSpec ℓ (BitVec 512)).Domain)
      (r' : (cliGameSmSpec ℓ (BitVec 512)).Range sq),
      BitCodec.encode sq ++ @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec sq) r' =
        BitCodec.encode (⟨sq, r'⟩ : Σ q', (cliGameSmSpec ℓ (BitVec 512)).Range q') := by
    intro sq r'
    rcases sq with (((q1 | q2) | q3) | q4) | q5
    · change (false :: false :: false :: false :: BitCodec.encode q1) ++ _ =
        false :: false :: false :: false :: (BitCodec.encode q1 ++ _); simp
    · change (false :: false :: false :: true :: BitCodec.encode q2) ++ _ =
        false :: false :: false :: true :: (BitCodec.encode q2 ++ _); simp
    · change (false :: false :: true :: BitCodec.encode q3) ++ _ =
        false :: false :: true :: (BitCodec.encode q3 ++ _); simp
    · change (false :: true :: BitCodec.encode q4) ++ _ =
        false :: true :: (BitCodec.encode q4 ++ _); simp
    · change (true :: BitCodec.encode q5) ++ _ =
        true :: (BitCodec.encode q5 ++ _); simp
  rcases gq with (kq | cq) | ⟨idx, sq⟩
  · change (false :: false :: BitCodec.encode kq) ++ _ = false :: false :: (BitCodec.encode kq ++ _); simp
  · change (false :: true :: BitCodec.encode cq) ++ _ = false :: true :: (BitCodec.encode cq ++ _); simp
  · change (true :: (BitCodec.encode idx ++ BitCodec.encode sq)) ++ _ =
      true :: (BitCodec.encode idx ++ BitCodec.encode (⟨sq, r⟩ : Σ q', (cliGameSmSpec ℓ (BitVec 512)).Range q'))
    rw [← hSm sq r]; list_solve

private theorem ramPhaseHaltsStepAt_of_haltsAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w T Q B Sp : ℕ} {ansW : spec.Domain → ℕ} {p : RAMProgram numRegs}
    {post : List Bool → RAMSnapshot numRegs → Prop} {snap : RAMSnapshot numRegs} {bs : List Bool}
    (hw : 0 < w) (hNE : ShortAnsNonemptyAt spec ansW)
    (hHalts : RAMPhaseHaltsAt spec w RAMMacros.none p T Q Sp ansW
      (fun out snap' => (∀ a ∈ snap'.touched, a < B) ∧ post out snap') snap bs)
    (hTch : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt spec ansW)
        (ramRunPhase (spec := spec) w RAMMacros.none p T snap bs) →
      ∀ a ∈ c_end.touched, a < B) :
    RAMPhaseHaltsStepAt spec w p T Q Sp ansW (fun s => ∀ a ∈ s, a < B) post snap bs := by
  obtain ⟨c₀, hload₀, hrun₀⟩ := ramPhaseHaltsAt_to_ramPhaseHaltsStepAt spec hw hNE le_rfl hHalts hTch
  exact ⟨c₀, hload₀, ramRunHaltsAt_mono_post spec (fun _ _ ⟨⟨_, hpost⟩, _⟩ => hpost) hrun₀⟩

private theorem desSerOKG_totalGenOKCF_haltPc_wireIso {S₀ : Sig} {O : Ops S₀} {ι₀ : Type}
    {T : OracleSpec ι₀} {I : Iface S₀ T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso (wireSpec I) W) (ansW : W.Domain → ℕ)
    (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool) (Ans : AnsPred I)
    (pc : PhaseCode) {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t)
    {g : Gen} {lB req Q : ℕ} {F_time : Env Γ → ℕ}
    (hTot : TotalGenOKCF (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) w enc Ans g lB req F_time cm Q)
    (hroom : req ≤ pc.room) (tB fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    (ρ : Env Γ) (hFB : F_time ρ ≤ tB) (hFuel : pc.tPre + tB + pc.tSuf + 1 ≤ fuel)
    {β : Type} (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (hfits : compFitsW w enc Ans cm ρ)
    (hDS : DesSerOKG I w RAMMacros.none enc Ans pc
      (phaseProg pc (g pc.offs pc.dst pc.pre.length)) lB tB snap bs cm ρ m Rel) :
    let p := phaseProg pc (g pc.offs pc.dst pc.pre.length)
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ _root_.MainSecurity.supportAnsAt (spec := W) ansW
        (ramRunPhase (spec := W) w RAMMacros.none p fuel snap bs) →
      c_end.pc = p.length - 1 := by
  intro p out c_end hmem
  let P := ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)
  have hmemW : some (out, c_end) ∈ supportWhere (ShortAnsAt W ansW)
      (ramRunPhase (spec := W) w RAMMacros.none p fuel snap bs) := by
    rwa [← supportAnsAt_eq_supportWhere]
  rw [ramRunPhase_transport e] at hmemW
  have ho_sim : some (out, c_end) ∈ support
      (simulateQ (implWhere P) (ramRunPhase (spec := wireSpec I) w RAMMacros.none p fuel snap bs)) := by
    rw [← supportWhere_eq_support_simulateQ]
    exact supportWhere_wireIso_subset e P (ShortAnsAt W ansW) (fun q a => (shortAnsAt_wireIso_iff e ansW q a).1) _ hmemW
  obtain ⟨hl, time, htb, ok⟩ := hTot
  have hlen : (g pc.offs pc.dst pc.pre.length).length = lB := hl _ _ _
  have hblk := blockAt_append pc.pre (g pc.offs pc.dst pc.pre.length) (pc.suf ++ [.halt pc.ptr pc.len])
  have ht : time ρ ≤ tB := (htb ρ).trans hFB
  obtain ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, htP, htS, hP, hpre, hS, hsuf⟩ := hDS
  obtain ⟨Fz, ⟨_, hJ⟩, hnn0, _⟩ := ok p pc.offs pc.dst pc.room pc.pre.length hroom hblk ρ hb
  have hc0 : c0.pc = 0 := ramLoad_pc hload
  have hP1 : (gP c0).pc = pc.pre.length := by
    obtain ⟨⟨hpc, -⟩, -⟩ := hP.post c0 ⟨hc0, rfl⟩ (gP c0) (by simp); simpa using hpc
  have hpreT := Computational.Proofs.WordRAM.Compile.Compose.FramePre.mono_head hpre ht
  have hB1 : BlockSpec (spec := wireSpec I) w RAMMacros.none p pc.pre.length lB
      (fun c => c = gP c0) (fun _ _ => True) (time ρ) (fun _ => Option.map Prod.snd <$> Fz (gP c0)) :=
    (hJ.toBlockSpec.mono (fun c hc => ⟨hc.1, by rw [hc.2]; exact ⟨hpreT, hfits⟩⟩)
      (fun _ _ _ h => ⟨h.1, trivial⟩) le_rfl).congr_f (fun c hc => by rw [hc.2])
  have hexit : ∀ z, some z ∈ support (Fz (gP c0)) → z.2.pc = pc.pre.length + lB ∧
      FrameDiscipline w enc t hb pc.dst pc.room (time ρ) (gP c0) z.1 z.2 ∧ z.1 ∈ gsupp I Ans (wireEval cm ρ) := fun z hz =>
    let hp := hJ.post (gP c0) hP1 ⟨hpreT, hfits⟩ z.1 z.2 hz; ⟨hp.1, hp.2.2⟩
  have hsufz := fun z (hz : some z ∈ support (Fz (gP c0))) =>
    hsuf (time ρ) ht z.1 z.2 (hexit z hz).1 (hexit z hz).2.1 (hexit z hz).2.2
  have hhalt : p[pc.pre.length + lB + pc.suf.length]? = some (.halt pc.ptr pc.len) := by
    simp only [p, phaseProg, List.append_assoc]
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega)]
    simp [hlen, show pc.pre.length + lB + pc.suf.length - pc.pre.length - lB - pc.suf.length = 0 by omega]
  obtain ⟨z, hz, hEq, _⟩ := phase3_sim_halts (implWhere P) w RAMMacros.none p fuel snap bs
    hload hP (Fz (gP c0)) hB1 PreS (fun z hz _ => (hsufz z hz).1) hS pc.ptr pc.len hhalt
    (by omega) (hnn0 (gP c0)) (fun z hz => (hsufz z hz).2.1) (fun z hz => (hsufz z hz).2.2.1)
    (some (out, c_end)) ho_sim
  have hzr := Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset _ _ hz
  have hcEq : c_end = haltCfg w pc.ptr pc.len (gS z.2) := (Prod.mk.inj (Option.some.inj hEq)).2
  have hSpost := (hS.post z.2 ⟨(hexit z hzr).1, (hsufz z hzr).1⟩ (gS z.2) (by simp)).1.1
  have hpLen : p.length = pc.pre.length + lB + pc.suf.length + 1 := by simp [p, phaseProg, hlen]; omega
  rw [hcEq]; change (gS z.2).pc = p.length - 1; omega

private theorem step_hp2Kind_bounds {S : Setup} {ℓ : ℕ} {b : QueryBudget}
    {qStart nIO tB : ℕ} {counts rem : Fin 2 → ℕ} {gq : (BhCliGA S ℓ).Domain}
    (HB Δ_init Δ_fin : ℕ) (hremPos : 0 < rem (bhQueryKind gq))
    (hremLe : ∀ k, rem k ≤ counts k) (htB : tB ≤ cliHop1FS S ℓ b qStart nIO gq) :
    let Δ₀ := hop1KFuel0 S ℓ b qStart nIO; let Δ₁ := hop1KFuel1 nIO
    let Hm := hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0) (counts 1) + Δ_fin
    let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
    hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0 - rem 0) (counts 1 - rem 1) + tB ≤
      hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0 - rem' 0) (counts 1 - rem' 1) ∧
    hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0 - rem' 0) (counts 1 - rem' 1) ≤ Hm := by
  intro Δ₀ Δ₁ Hm rem'
  rcases Fin.exists_fin_two.mp ⟨bhQueryKind gq, rfl⟩ with hk | hk
  · have hpos0 : 0 < rem 0 := hk ▸ hremPos; have hle0 := hremLe 0
    have hc0' : counts 0 - rem' 0 = (counts 0 - rem 0) + 1 := by dsimp [rem']; rw [hk, Function.update_self]; omega
    have hc1' : counts 1 - rem' 1 = counts 1 - rem 1 := by dsimp [rem']; rw [hk, Function.update_of_ne (by decide)]
    have hfs0 : cliHop1FS S ℓ b qStart nIO gq = Δ₀ := by unfold cliHop1FS; rw [show (bhQueryKind gq).val = 0 by rw [hk]; rfl]; rfl
    exact ⟨by rw [hc0', hc1', ← hp2Kind_step_zero]; omega,
      le_trans (hp2Kind_mono (Nat.sub_le _ _) (Nat.sub_le _ _)) (Nat.le_add_right _ _)⟩
  · have hpos1 : 0 < rem 1 := hk ▸ hremPos; have hle1 := hremLe 1
    have hc0' : counts 0 - rem' 0 = counts 0 - rem 0 := by dsimp [rem']; rw [hk, Function.update_of_ne (by decide)]
    have hc1' : counts 1 - rem' 1 = (counts 1 - rem 1) + 1 := by dsimp [rem']; rw [hk, Function.update_self]; omega
    have hfs1 : cliHop1FS S ℓ b qStart nIO gq = Δ₁ := by unfold cliHop1FS; rw [show (bhQueryKind gq).val = 1 by rw [hk]; rfl]; rfl
    exact ⟨by rw [hc0', hc1', ← hp2Kind_step_nonzero]; omega,
      le_trans (hp2Kind_mono (Nat.sub_le _ _) (Nat.sub_le _ _)) (Nat.le_add_right _ _)⟩

private noncomputable def baseWitnessOf (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : Hop1Red S ℓ w hwWin) (Reach : ℕ → P_sat.σ.denote → Prop) :
    CliHop1PhaseWitness S ℓ P_sat.σ (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q where
  rc := baseRC_of S ℓ qep b qStart w n hwWin hℓ P_sat
  InvN :=
    let nIO := sessionIOBound ℓ qep n; let counts := bhKindCounts b qStart (∑ k ∈ Finset.range qStart, qs k)
    let HB := compNatHB nIO; let Δ_init := (w + 25) + (35 * P_sat.init.cost + 50000)
    let Δ₀ := hop1KFuel0 S ℓ b qStart nIO; let Δ₁ := hop1KFuel1 nIO
    let Δ_fin := (w + 50) + (35 * P_sat.finish.cost + 5000)
    let Hm := hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0) (counts 1) + Δ_fin
    fun _ rem snap s => NatInv2Kind w (aEnc ℓ X25519Pt) HB Δ_init Δ₀ Δ₁
      (counts 0 - rem 0) (counts 1 - rem 1) Hm P_sat.σ snap s
  Reach := Reach
  XI := exactX (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A (hop1EMF ℓ w) (hop1EC S ℓ w hwWin hℓ) P_sat.init
  XS := exactX (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A (hop1EMF ℓ w) (hop1EC S ℓ w hwWin hℓ) P_sat.handle
  XF := exactX (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A (hop1EMF ℓ w) (hop1EC S ℓ w hwWin hℓ) P_sat.finish
  fS := cliHop1FS S ℓ b qStart (sessionIOBound ℓ qep n)
  S_mem :=
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    ramTime (cliAdapterStepCostMin S ℓ b qStart qDR) (b.q_total + qStart + qDR) (sessionIOBound ℓ qep n)

private structure BaseCtx where
  S : Setup
  ℓ : ℕ
  qep : ℕ
  b : QueryBudget
  qStart : ℕ
  qs : ℕ → ℕ
  w : ℕ
  n : ℕ
  hwWin : RAMWordWindow w
  hℓ : ℓ < 10 ^ 6

namespace BaseCtx
noncomputable section
variable (C : BaseCtx)

abbrev hw0 : 0 < C.w := hwPos C.hwWin
abbrev qDR : ℕ := hop1QDR C.qStart C.qs
abbrev qTot : ℕ := C.b.q_total + C.qStart + C.qDR
abbrev nIO : ℕ := sessionIOBound C.ℓ C.qep C.n
abbrev nAns : ℕ := sessionGameAnsBound C.ℓ C.qep C.n
abbrev counts : Fin 2 → ℕ := bhKindCounts C.b C.qStart C.qDR
abbrev c_exec : ℕ := cliAdapterStepCostMin C.S C.ℓ C.b C.qStart C.qDR
abbrev FB : ℕ := compNatFB C.nIO
abbrev HB : ℕ := compNatHB C.nIO
abbrev Δ₀ : ℕ := hop1KFuel0 C.S C.ℓ C.b C.qStart C.nIO
abbrev Δ₁ : ℕ := hop1KFuel1 C.nIO
abbrev qcSpec := Hop1QC C.S C.ℓ C.w C.hwWin C.hℓ
abbrev J := Hop1J C.S C.ℓ C.w C.hwWin
abbrev eW := Hop1EW C.S C.ℓ C.w C.hwWin
abbrev E := hop1EMF C.ℓ C.w
abbrev EC := hop1EC C.S C.ℓ C.w C.hwWin C.hℓ
abbrev W := Hop1W C.S C.ℓ
abbrev ansW := Hop1AnsW C.S C.ℓ
abbrev ws := adapterWire C.S C.ℓ
abbrev ks : List ℕ := [C.Δ₀, C.Δ₁]
abbrev ramT : ℕ := ramTime C.c_exec C.qTot C.nIO
abbrev shortAns := ShortAnsAt (wireSpec C.J) (C.ansW ∘ C.eW.toQ)
abbrev domP := hop1DomPred C.S C.ℓ C.w C.nIO C.hw0
abbrev bhQBuf := hop1OnlyBhQBufOK C.S C.ℓ C.nIO
abbrev kmDomP (gq : (BhCliGA C.S C.ℓ).Domain) := hop1KindMatchDomPred C.S C.ℓ C.w C.nIO C.hw0 (bhQueryKind gq)
abbrev kmQBuf (gq : (BhCliGA C.S C.ℓ).Domain) := hop1KindMatchQBufOK C.S C.ℓ C.nIO (bhQueryKind gq)
abbrev cLen {Γ t} (cm : Comp (atomicPureOps C.ℓ X25519Pt) C.J Γ t) := compLen C.E C.EC cm
abbrev cReq {Γ t} (cm : Comp (atomicPureOps C.ℓ X25519Pt) C.J Γ t) := compReq C.E C.EC cm
abbrev cPhase (pc : PhaseCode) {Γ t} (cm : Comp (atomicPureOps C.ℓ X25519Pt) C.J Γ t) := compilePhase C.w C.E C.EC pc cm
abbrev exX {Γ t} (cm : Comp (atomicPureOps C.ℓ X25519Pt) C.J Γ t) := exactX C.qcSpec.A C.E C.EC cm
abbrev remUpd (rem : Fin 2 → ℕ) (gq : (BhCliGA C.S C.ℓ).Domain) :=
  Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
abbrev Δ_init (P_sat : Hop1Red C.S C.ℓ C.w C.hwWin) : ℕ := (C.w + 25) + (35 * P_sat.init.cost + 50000)
abbrev Δ_fin (P_sat : Hop1Red C.S C.ℓ C.w C.hwWin) : ℕ := (C.w + 50) + (35 * P_sat.finish.cost + 5000)
abbrev Hm (P_sat : Hop1Red C.S C.ℓ C.w C.hwWin) : ℕ :=
  hp2Kind C.HB (C.Δ_init P_sat) C.Δ₀ C.Δ₁ (C.counts 0) (C.counts 1) + C.Δ_fin P_sat
abbrev hp (P_sat : Hop1Red C.S C.ℓ C.w C.hwWin) (rem : Fin 2 → ℕ) :=
  hp2Kind C.HB (C.Δ_init P_sat) C.Δ₀ C.Δ₁ (C.counts 0 - rem 0) (C.counts 1 - rem 1)
abbrev envS (P_sat : Hop1Red C.S C.ℓ C.w C.hwWin) (s : P_sat.σ.denote) (gq : (BhCliGA C.S C.ℓ).Domain) :=
  hop1StepEnv C.S C.ℓ C.w s gq
abbrev W0 (P_sat : Hop1Red C.S C.ℓ C.w C.hwWin) (Reach : ℕ → P_sat.σ.denote → Prop) :=
  baseWitnessOf C.S C.ℓ C.qep C.b C.qStart C.qs C.w C.n C.hwWin C.hℓ P_sat Reach

structure Spec (P_sat : Hop1Red C.S C.ℓ C.w C.hwWin) (Reach : ℕ → P_sat.σ.denote → Prop) : Prop where
  hOps : RedOps (hop1PureOpOK C.ℓ) P_sat
  hNodes : compNodes P_sat.init + compNodes P_sat.handle + compNodes P_sat.finish ≤ 100000
  hSz : P_sat.size ≤ 50000
  hU : RedQueriesIn (@hop1ActiveTag C.S C.ℓ C.w C.hw0) P_sat
  sI : SimpleComp P_sat.init
  sH : SimpleComp P_sat.handle
  sF : SimpleComp P_sat.finish
  qI : P_sat.init.queries (fun _ => 1) (fun _ => 0) = 0
  qH : P_sat.handle.queries (fun _ => 1) (fun _ => 0) = 1
  qF : P_sat.finish.queries (fun _ => 1) (fun _ => 0) = 0
  cIEq : P_sat.init.cost = (cliAdapterHop1Prog C.S C.ℓ C.b C.qStart x25519DecT x25519EncT).init.cost
  cFEq : P_sat.finish.cost = (cliAdapterHop1Prog C.S C.ℓ C.b C.qStart x25519DecT x25519EncT).finish.cost
  hXbI : CompXB C.qcSpec.A C.E C.EC P_sat.init (C.exX P_sat.init)
  hXbILe : C.exX P_sat.init (.cons () .nil) ≤ 50000
  hXbS : CompXB C.qcSpec.A C.E C.EC P_sat.handle (C.exX P_sat.handle)
  hXbF : CompXB C.qcSpec.A C.E C.EC P_sat.finish (C.exX P_sat.finish)
  hXbFLe : ∀ s bOut, C.exX P_sat.finish (.cons s (.cons bOut .nil)) ≤ 5000
  hReachI : ∀ v ∈ gsupp C.J C.qcSpec.A (wireEval P_sat.init (.cons () .nil)), Reach C.qTot v.2
  hReachS : ∀ m s, m < C.qTot → Reach (m + 1) s → ∀ gq : (BhCliGA C.S C.ℓ).Domain,
    (BitCodec.encode gq).length ≤ C.n →
    ∀ v ∈ gsupp C.J C.qcSpec.A (wireEval P_sat.handle (C.envS P_sat s gq)), Reach m v.2
  hFitsI : compFitsW C.w (SEnc C.ℓ) C.qcSpec.A P_sat.init (.cons () .nil)
  hFitsS : ∀ m s gq, m < C.qTot → Reach (m + 1) s → (BitCodec.encode gq).length ≤ C.n →
    compFitsW C.w (SEnc C.ℓ) C.qcSpec.A P_sat.handle (C.envS P_sat s gq)
  hFitsF : ∀ m s bOut, m ≤ C.qTot → Reach m s →
    compFitsW C.w (SEnc C.ℓ) C.qcSpec.A P_sat.finish (.cons s (.cons bOut .nil))
  hQDomI : WireQDom C.J C.qcSpec.A C.domP (wireEval P_sat.init (.cons () .nil))
  hQDomS : ∀ m s gq, Reach m s → (BitCodec.encode gq).length ≤ C.n →
    WireQDom C.J C.qcSpec.A C.domP (wireEval P_sat.handle (C.envS P_sat s gq))
  hQDomF : ∀ s bOut, WireQDom C.J C.qcSpec.A C.domP (wireEval P_sat.finish (.cons s (.cons bOut .nil)))
  hRespBits : ∀ m s gq, Reach m s → (BitCodec.encode gq).length ≤ C.n →
    ∀ v ∈ gsupp C.J C.qcSpec.A (wireEval P_sat.handle (C.envS P_sat s gq)),
      (@BitCodec.encode ((BhCliGA C.S C.ℓ).Range gq) (_root_.MainSecurity.OracleRangeCodec.codec gq)
        ((Hop1Codec C.S C.ℓ C.w).rdec gq v.1)).length ≤ 18 * C.ℓ + 2 ^ 26 + 2 ^ 23
  hRespAns : ∀ m s gq, Reach m s → (BitCodec.encode gq).length ≤ C.n →
    ∀ v ∈ gsupp C.J C.qcSpec.A (wireEval P_sat.handle (C.envS P_sat s gq)),
      (@BitCodec.encode ((BhCliGA C.S C.ℓ).Range gq) (_root_.MainSecurity.OracleRangeCodec.codec gq)
        ((Hop1Codec C.S C.ℓ C.w).rdec gq v.1)).length ≤ C.nAns
  hKind0 : ∀ m s gq, Reach m s → bhQueryKind gq = 0 → (BitCodec.encode gq).length ≤ C.n →
    (bhQueryTD C.w C.n + 5) + (35 * costAtS P_sat.handle (C.envS P_sat s gq) + C.exX P_sat.handle (C.envS P_sat s gq)) +
      (14 + (3 + 2 * cliNatTSS C.ℓ)) + 1 ≤ C.Δ₀
  hKind1 : ∀ s gq, bhQueryKind gq = 1 → (BitCodec.encode gq).length ≤ C.n →
    (bhQueryTD C.w C.n + 5) + (35 * costAtS P_sat.handle (C.envS P_sat s gq) + C.exX P_sat.handle (C.envS P_sat s gq)) +
      (14 + (3 + 2 * cliNatTSS C.ℓ)) + 1 ≤ C.Δ₁

theorem fitsNIO (hWC : Hop1WidthCore C.w C.ℓ C.qep C.n C.b.q_total C.qStart C.qDR) : Fits C.w C.nIO :=
  lt_of_lt_of_le hWC.2.2 (Nat.pow_le_pow_right (by decide) (by omega))

theorem inOK_bool (hWC : Hop1WidthCore C.w C.ℓ C.qep C.n C.b.q_total C.qStart C.qDR) (bOut : Bool) :
    InOK C.w C.HB (BitCodec.encode bOut) :=
  compNat_inOK C.hw0 (C.fitsNIO hWC) ((le_of_eq (by cases bOut <;> rfl)).trans
    ((by norm_num : 1 ≤ 2 ^ 28 + 2 ^ 23).trans (two_pow_28_le_sessionIOBound C.ℓ C.qep C.n)))

theorem inOK_gq (hWC : Hop1WidthCore C.w C.ℓ C.qep C.n C.b.q_total C.qStart C.qDR)
    {gq : (BhCliGA C.S C.ℓ).Domain} (hlen : (BitCodec.encode gq).length ≤ C.n) :
    InOK C.w C.HB ((cliBhGame C.S C.ℓ).encQ gq) :=
  compNat_inOK C.hw0 (C.fitsNIO hWC) (hlen.trans (by unfold nIO sessionIOBound sessionGameAnsBound; omega))

section WithRed
variable (P_sat : Hop1Red C.S C.ℓ C.w C.hwWin) (Reach : ℕ → P_sat.σ.denote → Prop)

theorem hmBound (H : C.Spec P_sat Reach) {slack : ℕ} (hSlack : slack ≤ C.qStart) :
    C.Hm P_sat + cliNatTSS C.ℓ ≤ C.ramT - slack := by
  have h := baseHm_of_add_tSS_add_qStart_le_ramTime C.S C.ℓ C.qep C.b C.qStart C.qDR C.w C.n
    C.hwWin C.hℓ P_sat H.cIEq H.cFEq
  change C.Hm P_sat + cliNatTSS C.ℓ + C.qStart ≤ C.ramT at h
  omega

theorem widthAt (hFitsRam : Fits C.w C.ramT) (H : C.Spec P_sat Reach) {k : ℕ} (hk : k ≤ 50000) :
    NatWidthAt C.w (C.Hm P_sat) k :=
  ⟨C.hw0, fits_mono hFitsRam ((Nat.add_le_add_left (hk.trans (Nat.le_add_left 50000 _)) (C.Hm P_sat)).trans
    (C.hmBound P_sat Reach H (Nat.zero_le _)))⟩

abbrev rcCaps (hWC : Hop1WidthCore C.w C.ℓ C.qep C.n C.b.q_total C.qStart C.qDR) (H : C.Spec P_sat Reach) :=
  baseRC_of_pccaps_and_layout C.S C.ℓ C.qep C.b C.qStart C.qDR C.w C.n C.hwWin C.hℓ hWC P_sat H.hNodes H.hSz H.hU

theorem tot_and_canon (H : C.Spec P_sat Reach) :
    TotalGenOKCF C.shortAns C.w (SEnc C.ℓ) C.qcSpec.A (compileComp C.w C.E C.EC P_sat.init)
      (C.cLen P_sat.init) (C.cReq P_sat.init) (fun (ρ : Env [.unit]) => 35 * P_sat.init.cost + C.exX P_sat.init ρ) P_sat.init 0 ∧
    TotalGenOKCF C.shortAns C.w (SEnc C.ℓ) C.qcSpec.A (compileComp C.w C.E C.EC P_sat.handle)
      (C.cLen P_sat.handle) (C.cReq P_sat.handle)
      (fun (ρ : Env [P_sat.σ, (Hop1Codec C.S C.ℓ C.w).Q]) => 35 * costAtS P_sat.handle ρ + C.exX P_sat.handle ρ) P_sat.handle 1 ∧
    TotalGenOKCF C.shortAns C.w (SEnc C.ℓ) C.qcSpec.A (compileComp C.w C.E C.EC P_sat.finish)
      (C.cLen P_sat.finish) (C.cReq P_sat.finish)
      (fun (ρ : Env [P_sat.σ, .bool]) => 35 * P_sat.finish.cost + C.exX P_sat.finish ρ) P_sat.finish 0 ∧
    GenCanonCF C.shortAns C.domP C.bhQBuf C.w (SEnc C.ℓ) C.qcSpec.A (compileComp C.w C.E C.EC P_sat.init)
      (C.cLen P_sat.init) (C.cReq P_sat.init) (fun (ρ : Env [.unit]) => 35 * P_sat.init.cost + C.exX P_sat.init ρ) P_sat.init ∧
    GenCanonCF C.shortAns C.domP C.bhQBuf C.w (SEnc C.ℓ) C.qcSpec.A (compileComp C.w C.E C.EC P_sat.finish)
      (C.cLen P_sat.finish) (C.cReq P_sat.finish)
      (fun (ρ : Env [P_sat.σ, .bool]) => 35 * P_sat.finish.cost + C.exX P_sat.finish ρ) P_sat.finish := by
  let sc := adapterSampCodeR C.S C.ℓ C.w C.hw0
  have hqcTot := cliHop1QueryCodeTotal_totalOn_inst C.S C.ℓ C.w C.hwWin C.hℓ (B_cost := 35)
  have hqcCan := cliHop1QueryCodeTotal_canonOn_inst C.S C.ℓ C.w C.hwWin C.hℓ (B_cost := 35) C.domP C.bhQBuf (fun _ _ _ h => h)
  have hExtOn := hop1EMF_extOKOn C.ℓ C.w 35 C.hwWin.1 (by norm_num)
  have hSampOK := atomicSampCodeR_ok35' (O := atomicPureOps C.ℓ X25519Pt) (I := C.J)
    (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) C.qcSpec.A C.hwWin.1 rfl
  have hwB : 23 * C.w + 30 ≤ 128 * 35 := by have := C.hwWin.2; omega
  exact ⟨H.qI ▸ (simpleComp_totalGenOKCF C.shortAns (@hop1ActiveTag C.S C.ℓ C.w C.hw0)
      C.E sc C.qcSpec.qc hExtOn (by decide) hwB hqcTot H.sI H.hXbI H.hOps.1 H.hU.init).1,
    H.qH ▸ (simpleComp_totalGenOKCF C.shortAns (@hop1ActiveTag C.S C.ℓ C.w C.hw0)
      C.E sc C.qcSpec.qc hExtOn (by decide) hwB hqcTot H.sH H.hXbS H.hOps.2.1 H.hU.handle).2,
    H.qF ▸ (simpleComp_totalGenOKCF C.shortAns (@hop1ActiveTag C.S C.ℓ C.w C.hw0)
      C.E sc C.qcSpec.qc hExtOn (by decide) hwB hqcTot H.sF H.hXbF H.hOps.2.2 H.hU.finish).1,
    concreteCompileComp_canonOn_on C.E sc C.qcSpec.qc hExtOn hSampOK hqcCan le_rfl hwB H.hXbI H.hOps.1 H.hU.init,
    concreteCompileComp_canonOn_on C.E sc C.qcSpec.qc hExtOn hSampOK hqcCan le_rfl hwB H.hXbF H.hOps.2.2 H.hU.finish⟩

section WithSpec
variable (hWC : Hop1WidthCore C.w C.ℓ C.qep C.n C.b.q_total C.qStart C.qDR)
  (hFitsRam : Fits C.w C.ramT) (H : C.Spec P_sat Reach)
include hWC hFitsRam H

theorem dsInit :
    let W0 := C.W0 P_sat Reach
    DesSerOK C.J C.w RAMMacros.none (SEnc C.ℓ) W0.rc.init (C.cPhase W0.rc.init P_sat.init)
      (C.cLen P_sat.init) (35 * P_sat.init.cost + W0.rc.init.xMax) (RAMSnapshot.empty numRegs)
      (C.ws.cIn.encode ()) (.prod .unit P_sat.σ) (.cons () .nil : Env [.unit]) id
      (fun p q => C.ws.cAIn.decodeOut p.1 = q.1 ∧ W0.InvN C.qTot C.counts p.2 q.2) := by
  intro W0
  obtain ⟨_, _, _, _, _, _, hLayI, _, _⟩ := C.rcCaps P_sat Reach hWC H
  obtain ⟨hTotI, _, _, _, _⟩ := C.tot_and_canon P_sat Reach H
  have hHpI : C.HB + C.Δ_init P_sat ≤ C.hp P_sat C.counts ∧ C.hp P_sat C.counts ≤ C.Hm P_sat := by
    dsimp only [hp]; rw [Nat.sub_self, Nat.sub_self, hp2Kind_zero]
    exact ⟨le_rfl, (hp2Kind_zero C.HB (C.Δ_init P_sat) C.Δ₀ C.Δ₁).symm.trans_le
      ((hp2Kind_mono (Nat.zero_le _) (Nat.zero_le _)).trans (Nat.le_add_right _ (C.Δ_fin P_sat)))⟩
  dsimp only [SEnc]; rw [sEnc_eq_aEnc C.ℓ X25519Pt]
  exact compInitPC_desSerOK_at C.hw0 RAMMacros.none C.FB C.HB 3 (3 + C.cReq P_sat.init)
    (C.hp P_sat C.counts) (C.Hm P_sat) 50000 (C.cLen P_sat.init) (35 * P_sat.init.cost + 50000) (C.w + 25) 10 _
    (hTotI.1 W0.rc.init.offs W0.rc.init.dst W0.rc.init.pre.length) C.ws.cIn C.ws.cAIn
    rfl rfl (C.widthAt P_sat Reach hFitsRam H (by decide)) hLayI hHpI.1 hHpI.2 le_rfl le_rfl

theorem stepCore (m : ℕ) (rem : Fin 2 → ℕ) (gq : (BhCliGA C.S C.ℓ).Domain) (snap : RAMSnapshot numRegs) (s : P_sat.σ.denote)
    (_hm : m < C.qTot) (hremPos : 0 < rem (bhQueryKind gq)) (hremLe : ∀ k, rem k ≤ C.counts k)
    (hlen : (BitCodec.encode gq).length ≤ C.n) (hInv : (C.W0 P_sat Reach).InvN (m + 1) rem snap s)
    (hReach : (C.W0 P_sat Reach).Reach (m + 1) s) :
    let W0 := C.W0 P_sat Reach; let ρ := C.envS P_sat s gq
    W0.rc.step.tPre + (35 * costAtS P_sat.handle ρ + W0.XS ρ) + W0.rc.step.tSuf + 1 ≤ W0.fS gq ∧
    DesSerOKG C.J C.w RAMMacros.none (SEnc C.ℓ) C.qcSpec.A W0.rc.step (C.cPhase W0.rc.step P_sat.handle)
      (C.cLen P_sat.handle) (35 * costAtS P_sat.handle ρ + W0.XS ρ) snap (C.ws.game.encQ gq) P_sat.handle ρ id
      (Hop1StepRelCanon C.S C.ℓ C.w C.nAns C.hw0 P_sat gq (W0.InvN m (C.remUpd rem gq))) := by
  intro W0 ρ
  have hBud0 : (bhQueryTD C.w C.n + 5) + (35 * costAtS P_sat.handle ρ + C.exX P_sat.handle ρ) +
      (14 + (3 + 2 * cliNatTSS C.ℓ)) + 1 ≤ cliHop1FS C.S C.ℓ C.b C.qStart C.nIO gq := by
    rcases Fin.exists_fin_two.mp ⟨bhQueryKind gq, rfl⟩ with hk | hk
    · unfold cliHop1FS; rw [show (bhQueryKind gq).val = 0 by rw [hk]; rfl]; exact H.hKind0 (m + 1) s gq hReach hk hlen
    · unfold cliHop1FS; rw [show (bhQueryKind gq).val = 1 by rw [hk]; rfl]; exact H.hKind1 s gq hk hlen
  refine ⟨hBud0, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, hLayS, _⟩ := C.rcCaps P_sat Reach hWC H
  obtain ⟨_, hTotS, _, _, _⟩ := C.tot_and_canon P_sat Reach H
  have hStepHp := step_hp2Kind_bounds C.HB (C.Δ_init P_sat) (C.Δ_fin P_sat) hremPos hremLe
    (by omega : bhQueryTD C.w C.n + (35 * costAtS P_sat.handle ρ + C.exX P_sat.handle ρ) ≤
      cliHop1FS C.S C.ℓ C.b C.qStart C.nIO gq)
  have hRespTS : ∀ v ∈ gsupp C.J C.qcSpec.A (wireEval P_sat.handle ρ),
      2 + 3 + (5 + (cliRespPairSer C.S C.ℓ C.w X25519Pt []).time
        ((Hop1Codec C.S C.ℓ C.w).qenc gq, v.1) + 5) ≤ cliNatTSS C.ℓ := fun v hv =>
    (cliRespPairSer_tS_le C.S C.ℓ C.w X25519Pt gq v.1).trans
      (Nat.add_le_add (Nat.mul_le_mul_left 64 (H.hRespBits (m + 1) s gq hReach hlen v hv)) (by decide))
  have hDs0 : DesSerOKG C.J C.w RAMMacros.none (SEnc C.ℓ) C.qcSpec.A W0.rc.step
      (C.cPhase W0.rc.step P_sat.handle) (C.cLen P_sat.handle)
      (35 * costAtS P_sat.handle ρ + W0.XS ρ) snap (C.ws.game.encQ gq) P_sat.handle ρ id
      (fun p v => (p.1 = @BitCodec.encode ((BhCliG C.S C.ℓ).Range gq) (_root_.MainSecurity.OracleRangeCodec.codec gq)
            ((Hop1Codec C.S C.ℓ C.w).rdec gq v.1) ∧
          (cliBhGame C.S C.ℓ).decR gq p.1 = (Hop1Codec C.S C.ℓ C.w).rdec gq v.1) ∧
        W0.InvN m (C.remUpd rem gq) p.2 v.2) := by
    dsimp only [SEnc]; rw [sEnc_eq_aEnc C.ℓ X25519Pt]
    exact cliHandle_dsStep_strong_at (hwFour C.hwWin) RAMMacros.none C.qcSpec.A C.FB C.HB 3
      (3 + C.cReq P_sat.handle) (C.hp P_sat rem) (C.hp P_sat (C.remUpd rem gq)) (C.Hm P_sat) (C.Δ₀ + C.Δ₁)
      (C.cLen P_sat.handle) (35 * costAtS P_sat.handle ρ + W0.XS ρ) (bhQueryTD C.w C.n)
      (cliNatTSS C.ℓ) _ (hTotS.1 W0.rc.step.offs W0.rc.step.dst W0.rc.step.pre.length)
      P_sat.handle hRespTS ⟨C.hw0, fits_mono hFitsRam (C.hmBound P_sat Reach H (Nat.zero_le _))⟩ hLayS
      hStepHp.1 hStepHp.2 hInv (C.inOK_gq hWC hlen) (bhQueryTD_mono hlen)
  refine desSerOKG_mono_rel hDs0 fun p v hv ⟨⟨hBitsEq, hDecEq⟩, hInv'⟩ =>
    ⟨?_, hDecEq, hBitsEq ▸ H.hRespAns (m + 1) s gq hReach hlen v hv, hInv'⟩
  change BitCodec.encode gq ++ p.1 = BitCodec.encode (⟨gq, (cliBhGame C.S C.ℓ).decR gq p.1⟩ : Σ q', (BhCliGA C.S C.ℓ).Range q')
  rw [hDecEq, hBitsEq]; exact encode_bhCli_sigma_eq gq _

theorem dsFin (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (s : P_sat.σ.denote) (bOut : Bool)
    (_hm : m ≤ C.qTot) (_hrem : ∀ k, rem k ≤ C.counts k) (hInv : (C.W0 P_sat Reach).InvN m rem snap s)
    (_hR : (C.W0 P_sat Reach).Reach m s) :
    let W0 := C.W0 P_sat Reach
    DesSerOKG C.J C.w RAMMacros.none (SEnc C.ℓ) C.qcSpec.A W0.rc.fin (C.cPhase W0.rc.fin P_sat.finish)
      (C.cLen P_sat.finish) (35 * P_sat.finish.cost + W0.rc.fin.xMax) snap (C.ws.cAOut.encode bOut)
      P_sat.finish (.cons s (.cons bOut .nil) : Env [P_sat.σ, .bool]) id (fun p o => C.ws.cOut.decodeOut p.1 = o) := by
  intro W0
  obtain ⟨_, _, _, _, _, _, _, _, hLayF⟩ := C.rcCaps P_sat Reach hWC H
  obtain ⟨_, _, hTotF, _, _⟩ := C.tot_and_canon P_sat Reach H
  have hHpFin : C.hp P_sat rem + C.Δ_fin P_sat ≤ C.Hm P_sat :=
    Nat.add_le_add_right (hp2Kind_mono (Nat.sub_le _ _) (Nat.sub_le _ _)) (C.Δ_fin P_sat)
  dsimp only [SEnc]; rw [sEnc_eq_aEnc C.ℓ X25519Pt]
  exact compFinishPC_desSerOKG_at C.hw0 RAMMacros.none C.qcSpec.A C.FB C.HB 3 (3 + C.cReq P_sat.finish)
    (C.hp P_sat rem) (C.Hm P_sat) 5000 (C.cLen P_sat.finish) (35 * P_sat.finish.cost + 5000) (C.w + 50) 23 _
    (hTotF.1 W0.rc.fin.offs W0.rc.fin.dst W0.rc.fin.pre.length)
    P_sat.finish C.ws.cAOut C.ws.cOut rfl rfl (C.widthAt P_sat Reach hFitsRam H (by decide)) hLayF hHpFin le_rfl le_rfl
    hInv (C.inOK_bool hWC bOut)

theorem init_halts_canon (slack : ℕ) (hSlack : slack ≤ C.qStart) :
    let W0 := C.W0 P_sat Reach; let pI := C.cPhase W0.rc.init P_sat.init; let tI := phaseFuel 35 W0.rc.init P_sat.init
    RAMPhaseHaltsStepAt C.W C.w pI tI 0 W0.S_mem C.ansW (fun touched => ∀ a ∈ touched, a < C.ramT - slack)
      (fun _ snap₀ => ∃ s₀, W0.InvN C.qTot C.counts snap₀ s₀ ∧ W0.Reach C.qTot s₀)
      (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
    RAMPhaseCanonQueriesWhere C.W C.w C.bhQBuf pI tI C.ansW (RAMSnapshot.empty numRegs) (BitCodec.encode ()) := by
  intro W0 pI tI
  obtain ⟨_, _, _, hReqI, _, _, hLayI, _, _⟩ := C.rcCaps P_sat Reach hWC H
  have hHmB := C.hmBound P_sat Reach H hSlack
  have hTSS10 : 10 ≤ cliNatTSS C.ℓ := le_trans (by decide : 10 ≤ 50000) (Nat.le_add_left 50000 _)
  obtain ⟨hTotI, _, _, hCanI, _⟩ := C.tot_and_canon P_sat Reach H
  have hDsI := C.dsInit P_sat Reach hWC hFitsRam H
  have hroomI : C.cReq P_sat.init ≤ W0.rc.init.room := (Nat.le_add_left _ W0.rc.init.dst).trans hReqI.1
  have hGenI_HT := compileComp_hop1_okOnHT C.hwWin RAMMacros.none (hop1WireShortAns C.S C.ℓ C.w C.hw0)
    C.qcSpec.A C.qcSpec.qc (cliHop1QueryCodeTotal_okOnHT_inst C.S C.ℓ C.w C.hwWin C.hℓ (B_cost := 35))
    H.hXbI H.hOps.1 H.hU.init
  obtain ⟨hlBI, _, htimeI, hokI⟩ := compilePhase_compOKGHT_of_genOKCHT W0.rc.init hGenI_HT (Nat.le_add_left _ 3)
  have hHp0 : C.HB + C.Δ_init P_sat ≤ hp2Kind C.HB (C.Δ_init P_sat) C.Δ₀ C.Δ₁ 0 0 ∧
      hp2Kind C.HB (C.Δ_init P_sat) C.Δ₀ C.Δ₁ 0 0 ≤ C.Hm P_sat := by
    rw [hp2Kind_zero]
    exact ⟨le_rfl, (hp2Kind_zero C.HB (C.Δ_init P_sat) C.Δ₀ C.Δ₁).symm.trans_le
      ((hp2Kind_mono (Nat.zero_le _) (Nat.zero_le _)).trans (Nat.le_add_right _ (C.Δ_fin P_sat)))⟩
  have hTchI_wire : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere C.shortAns
        (ramRunPhase (spec := wireSpec C.J) C.w RAMMacros.none pI tI (RAMSnapshot.empty numRegs) (BitCodec.encode ())) →
      ∀ a ∈ c_end.touched, a < C.ramT - slack :=
    compInitPC_touched_where_at C.shortAns C.hw0 RAMMacros.none C.qcSpec.A C.FB C.HB 3 (3 + C.cReq P_sat.init)
      (hp2Kind C.HB (C.Δ_init P_sat) C.Δ₀ C.Δ₁ 0 0) (C.Hm P_sat) 50000 (C.cLen P_sat.init)
      (35 * P_sat.init.cost + 50000) (C.w + 25) 10 ((Nat.add_le_add_left hTSS10 (C.Hm P_sat)).trans hHmB) _ hlBI
      P_sat.init (C.widthAt P_sat Reach hFitsRam H (by decide)) hLayI hHp0.1 hHp0.2 le_rfl le_rfl (BitCodec.encode ()) rfl
      ((htimeI (.cons () .nil)).trans (Nat.add_le_add_left H.hXbILe _))
      ((sEnc_eq_aEnc C.ℓ X25519Pt) ▸ H.hFitsI) hokI tI
  have hHaltI := desSerOKG_totalGenOKCF_halts_wireIso C.eW C.ansW C.w (SEnc C.ℓ) C.qcSpec.A W0.rc.init
    P_sat.init hTotI hroomI (35 * P_sat.init.cost + W0.rc.init.xMax) tI (RAMSnapshot.empty numRegs)
    (BitCodec.encode ()) (.cons () .nil) (Nat.add_le_add_left H.hXbILe _) le_rfl (Nat.sub_le _ _) id
    (fun p q => C.ws.cAIn.decodeOut p.1 = q.1 ∧ W0.InvN C.qTot C.counts p.2 q.2)
    H.hFitsI (desSerOKG_of_desSerOK hDsI) hTchI_wire
    (fun _ snap₀ => ∃ s₀, W0.InvN C.qTot C.counts snap₀ s₀ ∧ W0.Reach C.qTot s₀)
    (fun _ _ v hv hRel => ⟨v.2, hRel.2, H.hReachI v hv⟩)
  exact ⟨ramPhaseHaltsStepAt_of_haltsAt C.W C.hw0 (shortAnsNonemptyAt_hop1_uncond C.S C.ℓ) hHaltI
      (fun h => touched_wireIso C.eW C.ansW (fun hW0 => hTchI_wire hW0) h),
    ramPhaseCanonQueriesWhere_of_desSerOK_wireIso C.eW C.ansW C.w (SEnc C.ℓ) C.qcSpec.A C.domP C.bhQBuf
      W0.rc.init P_sat.init hCanI hroomI (35 * P_sat.init.cost + W0.rc.init.xMax) tI (RAMSnapshot.empty numRegs)
      (BitCodec.encode ()) (.cons () .nil) (Nat.add_le_add_left H.hXbILe _) id
      (fun p q => C.ws.cAIn.decodeOut p.1 = q.1 ∧ W0.InvN C.qTot C.counts p.2 q.2) H.hFitsI H.hQDomI hDsI⟩

end WithSpec

theorem handle_genCanonK (H : C.Spec P_sat Reach) (gq : (BhCliGA C.S C.ℓ).Domain) :
    GenCanonCF C.shortAns (C.kmDomP gq) (C.kmQBuf gq) C.w (SEnc C.ℓ) C.qcSpec.A
      (compileComp C.w C.E C.EC P_sat.handle) (C.cLen P_sat.handle) (C.cReq P_sat.handle)
      (fun (ρ' : Env [P_sat.σ, (Hop1Codec C.S C.ℓ C.w).Q]) => 35 * costAtS P_sat.handle ρ' + C.exX P_sat.handle ρ')
      P_sat.handle := by
  let sc := adapterSampCodeR C.S C.ℓ C.w C.hw0
  have hExtOn := hop1EMF_extOKOn C.ℓ C.w 35 C.hwWin.1 (by norm_num)
  have hSampOK := atomicSampCodeR_ok35' (O := atomicPureOps C.ℓ X25519Pt) (I := C.J)
    (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) C.qcSpec.A C.hwWin.1 rfl
  have hwB : 23 * C.w + 30 ≤ 128 * 35 := by have := C.hwWin.2; omega
  have hqcCanK := cliHop1QueryCodeTotal_canonOn_inst C.S C.ℓ C.w C.hwWin C.hℓ (B_cost := 35)
    (C.kmDomP gq) (C.kmQBuf gq)
    (fun _ _ _ ⟨hlenX, bq, hkq, hbs⟩ => ⟨bq, hkq, by rw [hbs, List.length_cons] at hlenX; omega,
      by rw [hbs, List.length_cons], hbs⟩)
  exact asmCompileComp_canonAtOn_on C.E sc C.qcSpec.qc concreteCompMapCfmCode
    hExtOn hSampOK hqcCanK (concreteLoopCanonOK sc C.qcSpec.qc le_rfl) (by decide) hwB H.hXbS H.hOps.2.1 H.hU.handle

private theorem handle_canonK_of_gen (H : C.Spec P_sat Reach) (m : ℕ) (rem' : Fin 2 → ℕ)
    (snap : RAMSnapshot numRegs) (s : P_sat.σ.denote) (gq : (BhCliGA C.S C.ℓ).Domain) (fuelH : ℕ)
    (hroomS : C.cReq P_sat.handle ≤ (C.W0 P_sat Reach).rc.step.room)
    (hFitsS : compFitsW C.w (SEnc C.ℓ) C.qcSpec.A P_sat.handle (C.envS P_sat s gq))
    (hQDomK : WireQDom C.J C.qcSpec.A (C.kmDomP gq) (wireEval P_sat.handle (C.envS P_sat s gq)))
    (hDsS : DesSerOKG C.J C.w RAMMacros.none (SEnc C.ℓ) C.qcSpec.A (C.W0 P_sat Reach).rc.step
      (C.cPhase (C.W0 P_sat Reach).rc.step P_sat.handle) (C.cLen P_sat.handle)
      (35 * costAtS P_sat.handle (C.envS P_sat s gq) + (C.W0 P_sat Reach).XS (C.envS P_sat s gq))
      snap (C.ws.game.encQ gq) P_sat.handle (C.envS P_sat s gq) id
      (Hop1StepRelCanon C.S C.ℓ C.w C.nAns C.hw0 P_sat gq ((C.W0 P_sat Reach).InvN m rem'))) :
    RAMPhaseCanonQueriesWhere C.W C.w C.bhQBuf (C.cPhase (C.W0 P_sat Reach).rc.step P_sat.handle)
      fuelH C.ansW snap (BitCodec.encode gq) ∧
    RAMPhaseCanonQueriesWhere C.W C.w (C.kmQBuf gq) (C.cPhase (C.W0 P_sat Reach).rc.step P_sat.handle)
      fuelH C.ansW snap (BitCodec.encode gq) :=
  let hCan := ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso C.eW C.ansW C.w (SEnc C.ℓ) C.qcSpec.A
    (C.kmDomP gq) (C.kmQBuf gq) (C.W0 P_sat Reach).rc.step P_sat.handle (C.handle_genCanonK P_sat Reach H gq) hroomS
    (35 * costAtS P_sat.handle (C.envS P_sat s gq) + (C.W0 P_sat Reach).XS (C.envS P_sat s gq)) fuelH snap
    (BitCodec.encode gq) (C.envS P_sat s gq) le_rfl id
    (Hop1StepRelCanon C.S C.ℓ C.w C.nAns C.hw0 P_sat gq ((C.W0 P_sat Reach).InvN m rem')) hFitsS hQDomK hDsS
  ⟨ramPhaseCanonQueriesWhere_mono C.W
      (fun _ _ ⟨bq, _, hL, hRL, hEq⟩ => ⟨hRL.symm ▸ Nat.add_le_add_right hL 1, bq, hEq⟩) hCan,
    hCan⟩

private theorem and4_of_pair {A B C D : Prop} (a : A) (bc : B ∧ C) (d : D) : A ∧ B ∧ C ∧ D :=
  ⟨a, bc.1, bc.2, d⟩

private theorem proj_both_to_ok {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {r w : ℕ}
    {pH : RAMProgram r} {tH S_mem : ℕ} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {P₁ P₂ : List Bool → RAMSnapshot r → Prop}
    {qBuf1 qBuf2 : ℕ → List Bool → Prop} {snap : RAMSnapshot r} {bs : List Bool} {Extra : Prop}
    (hImp : ∀ out snap', P₁ out snap' → P₂ out snap')
    (h : RAMPhaseHaltsStepAt W w pH tH 1 S_mem ansW memOK P₁ snap bs ∧
      RAMPhaseCanonQueriesWhere W w qBuf1 pH tH ansW snap bs ∧
      RAMPhaseCanonQueriesWhere W w qBuf2 pH tH ansW snap bs ∧ Extra) :
    RAMPhaseHaltsStepAt W w pH tH 1 S_mem ansW memOK P₂ snap bs ∧
    RAMPhaseCanonQueriesWhere W w qBuf1 pH tH ansW snap bs :=
  ⟨⟨h.1.choose, h.1.choose_spec.1, ramRunHaltsAt_mono_post W hImp h.1.choose_spec.2⟩, h.2.1⟩

section HandleIrred
variable (hWC : Hop1WidthCore C.w C.ℓ C.qep C.n C.b.q_total C.qStart C.qDR)
  (hFitsRam : Fits C.w C.ramT) (H : C.Spec P_sat Reach)
include hWC hFitsRam H
attribute [local irreducible] wireEval gsupp WireQDom compFitsW

theorem handle_halts_canon_both
    (hQDomK : ∀ m s gq, Reach m s → (BitCodec.encode gq).length ≤ C.n →
      WireQDom C.J C.qcSpec.A (C.kmDomP gq) (wireEval P_sat.handle (C.envS P_sat s gq)))
    (slack : ℕ) (hSlack : slack ≤ C.qStart)
    (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (s : P_sat.σ.denote) (gq : (BhCliGA C.S C.ℓ).Domain)
    (hm : m < C.qTot) (hremPos : 0 < rem (bhQueryKind gq)) (hremLe : ∀ k, rem k ≤ C.counts k)
    (hsnapTch : ∀ a ∈ snap.touched, a < C.ramT - slack)
    (hInv : (C.W0 P_sat Reach).InvN (m + 1) rem snap s) (hReach : (C.W0 P_sat Reach).Reach (m + 1) s)
    (hlen : (BitCodec.encode gq).length ≤ C.n) :
    let W0 := C.W0 P_sat Reach; let pH := C.cPhase W0.rc.step P_sat.handle
    let tH := stepFuel C.w (phaseFuel 35 W0.rc.step P_sat.handle) C.ks C.ws.game gq
    RAMPhaseHaltsStepAt C.W C.w pH tH 1 W0.S_mem C.ansW (fun touched => ∀ a ∈ touched, a < C.ramT - slack)
      (fun out snap' => out.length ≤ C.nAns ∧
        BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, C.ws.game.decR gq out⟩ : Σ q', (BhCliGA C.S C.ℓ).Range q') ∧
        ∃ s', W0.InvN m (C.remUpd rem gq) snap' s' ∧ W0.Reach m s')
      snap (BitCodec.encode gq) ∧
    RAMPhaseCanonQueriesWhere C.W C.w C.bhQBuf pH tH C.ansW snap (BitCodec.encode gq) ∧
    RAMPhaseCanonQueriesWhere C.W C.w (C.kmQBuf gq) pH tH C.ansW snap (BitCodec.encode gq) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ _root_.MainSecurity.supportAnsAt (spec := C.W) C.ansW
        (ramRunPhase (spec := C.W) C.w RAMMacros.none pH tH snap (BitCodec.encode gq)) →
      c_end.pc = pH.length - 1) := by
  intro W0 pH tH
  let ρ := C.envS P_sat s gq; let rem' := C.remUpd rem gq
  obtain ⟨_, _, _, _, hReqS, _, _, hLayS, _⟩ := C.rcCaps P_sat Reach hWC H
  have hHmB := C.hmBound P_sat Reach H hSlack
  have hFitsS_s := H.hFitsS m s gq hm hReach hlen
  obtain ⟨_, hTotS, _, _, _⟩ := C.tot_and_canon P_sat Reach H
  obtain ⟨hBud, hDsS⟩ := C.stepCore P_sat Reach hWC hFitsRam H m rem gq snap s hm hremPos hremLe hlen hInv hReach
  have hFuelS : W0.rc.step.tPre + (35 * costAtS P_sat.handle ρ + W0.XS ρ) + W0.rc.step.tSuf + 1 ≤ tH :=
    hBud.trans (cliHop1FS_le_stepFuel_of C.S C.ℓ C.qep C.b C.qStart C.w C.n C.hwWin C.hℓ P_sat gq)
  have hroomS : C.cReq P_sat.handle ≤ W0.rc.step.room := (Nat.le_add_left _ W0.rc.step.dst).trans hReqS.1
  have hGenS_HT := compileComp_hop1_okAt_onOHT C.hwWin RAMMacros.none (hop1WireShortAns C.S C.ℓ C.w C.hw0)
    C.qcSpec.A C.qcSpec.qc (cliHop1QueryCodeTotal_okOnHT_inst C.S C.ℓ C.w C.hwWin C.hℓ (B_cost := 35))
    H.hXbS H.hOps.2.1 H.hU.handle
  obtain ⟨hlBS, _, htimeS, hokS⟩ := compilePhase_compOKGHT_of_genOKCFHT W0.rc.step hGenS_HT (Nat.le_add_left _ 3)
  have hStepHp := step_hp2Kind_bounds C.HB (C.Δ_init P_sat) (C.Δ_fin P_sat) hremPos hremLe
    (show bhQueryTD C.w C.n + (35 * costAtS P_sat.handle ρ + C.exX P_sat.handle ρ) ≤
      cliHop1FS C.S C.ℓ C.b C.qStart C.nIO gq by
      change (bhQueryTD C.w C.n + 5) + (35 * costAtS P_sat.handle ρ + C.exX P_sat.handle ρ) +
        (14 + (3 + 2 * cliNatTSS C.ℓ)) + 1 ≤ cliHop1FS C.S C.ℓ C.b C.qStart C.nIO gq at hBud
      omega)
  have hRespTS : ∀ v ∈ gsupp C.J C.qcSpec.A (wireEval P_sat.handle ρ),
      2 + 3 + (5 + (cliRespPairSer C.S C.ℓ C.w X25519Pt []).time
        ((Hop1Codec C.S C.ℓ C.w).qenc gq, v.1) + 5) ≤ cliNatTSS C.ℓ := fun v hv =>
    (cliRespPairSer_tS_le C.S C.ℓ C.w X25519Pt gq v.1).trans
      (Nat.add_le_add (Nat.mul_le_mul_left 64 (H.hRespBits (m + 1) s gq hReach hlen v hv)) (by decide))
  have hTchS_wire : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere C.shortAns
        (ramRunPhase (spec := wireSpec C.J) C.w RAMMacros.none pH tH snap (BitCodec.encode gq)) →
      ∀ a ∈ c_end.touched, a < C.ramT - slack :=
    cliHandlePC_touched_where_at C.shortAns (hwFour C.hwWin) RAMMacros.none C.qcSpec.A C.FB C.HB 3
      (3 + C.cReq P_sat.handle) (C.hp P_sat rem) (C.hp P_sat rem') (C.Hm P_sat) (C.Δ₀ + C.Δ₁) (C.cLen P_sat.handle)
      (35 * costAtS P_sat.handle ρ + W0.XS ρ) (bhQueryTD C.w C.n) (cliNatTSS C.ℓ) hHmB _ hlBS P_sat.handle gq hRespTS
      ⟨C.hw0, fits_mono hFitsRam (hHmB.trans (Nat.sub_le _ _))⟩ hLayS hStepHp.1 hStepHp.2 snap hsnapTch hInv
      (C.inOK_gq hWC hlen) (bhQueryTD_mono hlen) (htimeS ρ) ((sEnc_eq_aEnc C.ℓ X25519Pt) ▸ hFitsS_s) hokS tH
  have hHaltS := desSerOKG_totalGenOKCF_halts_wireIso C.eW C.ansW C.w (SEnc C.ℓ) C.qcSpec.A W0.rc.step
    P_sat.handle hTotS hroomS (35 * costAtS P_sat.handle ρ + W0.XS ρ) tH snap (BitCodec.encode gq) ρ le_rfl hFuelS
    (Nat.sub_le _ _) id (Hop1StepRelCanon C.S C.ℓ C.w C.nAns C.hw0 P_sat gq (W0.InvN m rem')) hFitsS_s hDsS hTchS_wire
    (fun out snap' => out.length ≤ C.nAns ∧
      BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, C.ws.game.decR gq out⟩ : Σ q', (BhCliGA C.S C.ℓ).Range q') ∧
      ∃ s', W0.InvN m rem' snap' s' ∧ W0.Reach m s')
    (fun _ _ v hv hRel => ⟨hRel.2.2.1, hRel.1, v.2, hRel.2.2.2, H.hReachS m s hm hReach gq hlen v hv⟩)
  have hHaltStep := ramPhaseHaltsStepAt_of_haltsAt C.W C.hw0 (shortAnsNonemptyAt_hop1_uncond C.S C.ℓ) hHaltS
    (fun h => touched_wireIso C.eW C.ansW (fun hW0 => hTchS_wire hW0) h)
  have hPcS : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ _root_.MainSecurity.supportAnsAt (spec := C.W) C.ansW
        (ramRunPhase (spec := C.W) C.w RAMMacros.none pH tH snap (BitCodec.encode gq)) →
      c_end.pc = pH.length - 1 := fun hmem =>
    desSerOKG_totalGenOKCF_haltPc_wireIso C.eW C.ansW C.w (SEnc C.ℓ) C.qcSpec.A W0.rc.step
      P_sat.handle hTotS hroomS (35 * costAtS P_sat.handle ρ + W0.XS ρ) tH snap (BitCodec.encode gq) ρ le_rfl hFuelS id
      (Hop1StepRelCanon C.S C.ℓ C.w C.nAns C.hw0 P_sat gq (W0.InvN m rem')) hFitsS_s hDsS hmem
  refine and4_of_pair hHaltStep ?_ hPcS
  show RAMPhaseCanonQueriesWhere C.W C.w C.bhQBuf pH tH C.ansW snap (BitCodec.encode gq) ∧
    RAMPhaseCanonQueriesWhere C.W C.w (C.kmQBuf gq) pH tH C.ansW snap (BitCodec.encode gq)
  generalize (tH : ℕ) = fuelH
  exact C.handle_canonK_of_gen P_sat Reach H m rem' snap s gq fuelH hroomS hFitsS_s (hQDomK (m + 1) s gq hReach hlen) hDsS

end HandleIrred

section FinishAndRes
variable (hWC : Hop1WidthCore C.w C.ℓ C.qep C.n C.b.q_total C.qStart C.qDR)
  (hFitsRam : Fits C.w C.ramT) (H : C.Spec P_sat Reach)
include hWC hFitsRam H

theorem finish_halts_canon (slack : ℕ) (hSlack : slack ≤ C.qStart)
    (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (s : P_sat.σ.denote) (bOut : Bool)
    (hm : m ≤ C.qTot) (hremLe : ∀ k, rem k ≤ C.counts k)
    (hsnapTch : ∀ a ∈ snap.touched, a < C.ramT - slack)
    (hInv : (C.W0 P_sat Reach).InvN m rem snap s) (hReach : (C.W0 P_sat Reach).Reach m s) :
    let W0 := C.W0 P_sat Reach; let pF := C.cPhase W0.rc.fin P_sat.finish; let tF := phaseFuel 35 W0.rc.fin P_sat.finish
    RAMPhaseHaltsStepAt C.W C.w pF tF 0 W0.S_mem C.ansW (fun touched => ∀ a ∈ touched, a < C.ramT - slack)
      (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail)) snap (BitCodec.encode bOut) ∧
    RAMPhaseCanonQueriesWhere C.W C.w C.bhQBuf pF tF C.ansW snap (BitCodec.encode bOut) := by
  intro W0 pF tF
  obtain ⟨_, _, _, _, _, hReqF, _, _, hLayF⟩ := C.rcCaps P_sat Reach hWC H
  have hHmB := C.hmBound P_sat Reach H hSlack
  have hTSS23 : 23 ≤ cliNatTSS C.ℓ := le_trans (by decide : 23 ≤ 50000) (Nat.le_add_left 50000 _)
  have hFitsF_s := H.hFitsF m s bOut hm hReach
  obtain ⟨_, _, hTotF, _, hCanF⟩ := C.tot_and_canon P_sat Reach H
  have hDsF := C.dsFin P_sat Reach hWC hFitsRam H m rem snap s bOut hm hremLe hInv hReach
  have hroomF : C.cReq P_sat.finish ≤ W0.rc.fin.room := (Nat.le_add_left _ W0.rc.fin.dst).trans hReqF.1
  have hGenF_HT := compileComp_hop1_okOnHT C.hwWin RAMMacros.none (hop1WireShortAns C.S C.ℓ C.w C.hw0)
    C.qcSpec.A C.qcSpec.qc (cliHop1QueryCodeTotal_okOnHT_inst C.S C.ℓ C.w C.hwWin C.hℓ (B_cost := 35))
    H.hXbF H.hOps.2.2 H.hU.finish
  obtain ⟨hlBF, _, htimeF, hokF⟩ := compilePhase_compOKGHT_of_genOKCHT W0.rc.fin hGenF_HT (Nat.le_add_left _ 3)
  have hHpFin : C.hp P_sat rem + C.Δ_fin P_sat ≤ C.Hm P_sat :=
    Nat.add_le_add_right (hp2Kind_mono (Nat.sub_le _ _) (Nat.sub_le _ _)) (C.Δ_fin P_sat)
  have hTchF_wire : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere C.shortAns
        (ramRunPhase (spec := wireSpec C.J) C.w RAMMacros.none pF tF snap (BitCodec.encode bOut)) →
      ∀ a ∈ c_end.touched, a < C.ramT - slack :=
    compFinishPC_touched_where_at C.shortAns C.hw0 RAMMacros.none C.qcSpec.A C.FB C.HB 3 (3 + C.cReq P_sat.finish)
      (C.hp P_sat rem) (C.Hm P_sat) 5000 (C.cLen P_sat.finish) (35 * P_sat.finish.cost + 5000) (C.w + 50) 23
      ((Nat.add_le_add_left hTSS23 (C.Hm P_sat)).trans hHmB) _ hlBF P_sat.finish (C.widthAt P_sat Reach hFitsRam H (by decide))
      hLayF hHpFin le_rfl le_rfl snap hsnapTch hInv (BitCodec.encode bOut) rfl (C.inOK_bool hWC bOut)
      ((htimeF (.cons s (.cons bOut .nil))).trans (Nat.add_le_add_left (H.hXbFLe s bOut) _))
      ((sEnc_eq_aEnc C.ℓ X25519Pt) ▸ hFitsF_s) hokF tF
  have hDsF_bits : DesSerOKG C.J C.w RAMMacros.none (SEnc C.ℓ) C.qcSpec.A W0.rc.fin pF
      (C.cLen P_sat.finish) (35 * P_sat.finish.cost + W0.rc.fin.xMax) snap
      (BitCodec.encode bOut) P_sat.finish (.cons s (.cons bOut .nil)) id (fun p o => p.1 = BitCodec.encode o) := by
    dsimp only [SEnc]; rw [sEnc_eq_aEnc C.ℓ X25519Pt]
    exact compFinishPC_desSerOKG_bits_at C.hw0 RAMMacros.none C.qcSpec.A C.FB C.HB 3
      (3 + C.cReq P_sat.finish) (C.hp P_sat rem) (C.Hm P_sat) 5000 (C.cLen P_sat.finish)
      (35 * P_sat.finish.cost + 5000) (C.w + 50) 23 _ hlBF P_sat.finish
      (C.widthAt P_sat Reach hFitsRam H (by decide)) hLayF hHpFin le_rfl le_rfl hInv (C.inOK_bool hWC bOut)
  have hHaltF := desSerOKG_totalGenOKCF_halts_wireIso C.eW C.ansW C.w (SEnc C.ℓ) C.qcSpec.A W0.rc.fin
    P_sat.finish hTotF hroomF (35 * P_sat.finish.cost + W0.rc.fin.xMax) tF snap
    (BitCodec.encode bOut) (.cons s (.cons bOut .nil)) (Nat.add_le_add_left (H.hXbFLe s bOut) _)
    le_rfl (Nat.sub_le _ _) id (fun p o => p.1 = BitCodec.encode o) hFitsF_s hDsF_bits hTchF_wire
    (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail))
    (fun out _ v _ hRel => ⟨v, [], by change out = BitCodec.encode v at hRel; rw [hRel]; cases v <;> rfl⟩)
  exact ⟨ramPhaseHaltsStepAt_of_haltsAt C.W C.hw0 (shortAnsNonemptyAt_hop1_uncond C.S C.ℓ) hHaltF
      (fun h => touched_wireIso C.eW C.ansW (fun hW0 => hTchF_wire hW0) h),
    ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso C.eW C.ansW C.w (SEnc C.ℓ) C.qcSpec.A C.domP C.bhQBuf
      W0.rc.fin P_sat.finish hCanF hroomF (35 * P_sat.finish.cost + W0.rc.fin.xMax) tF snap (BitCodec.encode bOut)
      (.cons s (.cons bOut .nil)) (Nat.add_le_add_left (H.hXbFLe s bOut) _) id
      (fun p o => C.ws.cOut.decodeOut p.1 = o) hFitsF_s (H.hQDomF s bOut) hDsF⟩

theorem residualOKOf
    (hQDomK : ∀ m s gq, Reach m s → (BitCodec.encode gq).length ≤ C.n →
      WireQDom C.J C.qcSpec.A (C.kmDomP gq) (wireEval P_sat.handle (C.envS P_sat s gq))) :
    CliHop1PhaseResidualOKOf C.S C.ℓ C.qep C.b C.qStart C.qs C.w C.n C.hwWin C.qcSpec P_sat (C.W0 P_sat Reach) := by
  obtain ⟨hCapsI, hCapsS, hCapsF, hReqI, hReqS, hReqF, _, _, _⟩ := C.rcCaps P_sat Reach hWC H
  exact ⟨hCapsI, hCapsS, hCapsF, hReqI, hReqS, hReqF,
    base_of_tInit_add_tFin_le C.S C.ℓ C.qep C.b C.qStart C.qDR C.w C.n C.hwWin C.hℓ P_sat H.cIEq H.cFEq,
    H.hReachI, H.hReachS, H.hXbI, H.hXbILe, H.hXbS, H.hXbF, fun _ _ _ s bOut _ _ _ _ => H.hXbFLe s bOut,
    H.hFitsI, fun m _ gq _ s hm _ _ hlen _ hR => H.hFitsS m s gq hm hR hlen,
    fun m _ _ s bOut hm _ _ hR => H.hFitsF m s bOut hm hR,
    fun gq _ => cliHop1FS_le_stepFuel_of C.S C.ℓ C.qep C.b C.qStart C.w C.n C.hwWin C.hℓ P_sat gq,
    C.dsInit P_sat Reach hWC hFitsRam H, C.stepCore P_sat Reach hWC hFitsRam H, C.dsFin P_sat Reach hWC hFitsRam H,
    C.init_halts_canon P_sat Reach hWC hFitsRam H 0 (Nat.zero_le _),
    fun m rem snap s gq hm hpos hrem hTch hInv hR hlen =>
      proj_both_to_ok (fun _ _ ⟨_, hEq, hS⟩ => ⟨hEq, hS⟩)
        (C.handle_halts_canon_both P_sat Reach hWC hFitsRam H hQDomK 0 (Nat.zero_le _) m rem snap s gq
          hm hpos hrem hTch hInv hR hlen),
    C.finish_halts_canon P_sat Reach hWC hFitsRam H 0 (Nat.zero_le _)⟩

end FinishAndRes

end WithRed
end
end BaseCtx

private abbrev mkBaseCtx (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ)
    (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) : BaseCtx :=
  ⟨S, ℓ, qep, b, qStart, qs, w, n, hwWin, hℓ⟩

section BaseAbstractSpecIrred
attribute [local irreducible] wireEval gsupp WireQDom compFitsW cliAdapterHop1PureSat exactX costAtS

private theorem stdCtx_spec (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (w n : ℕ) (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart (hop1QDR qStart qs)) :
    (mkBaseCtx S ℓ qep b qStart qs w n hwWin hℓ).Spec
      (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin)) (Hop1Reach S ℓ b qStart w (hwPos hwWin)) := by
  have hw0 := hwPos hwWin; let qDR := hop1QDR qStart qs
  have hq192 : qStart < 2 ^ 192 := lt_of_le_of_lt hWC.1 (Nat.pow_lt_pow_right (by decide) (by have := hwWin.2; omega))
  let qcSpec := Hop1QC S ℓ w hwWin hℓ
  let hA := cliHop1AnsPred_bounds S ℓ w hw0; let hQXQ := cliHop1QueryCodeTotal_xq_bounds S ℓ w hwWin
  let ⟨hOps, hNodes, hSz⟩ := cliAdapterHop1PureSat_static_bounds hS ℓ b hw0 hq192
  let ⟨sI, sH, sF, qI, qH, qF⟩ := cliAdapterHop1PureSat_simple_and_queries S ℓ b qStart w hw0
  let ⟨cI, _, cF, _⟩ := cliAdapterHop1PureSat_exact_metrics S ℓ b qStart w hw0
  exact ⟨hOps, hNodes, hSz, cliAdapterHop1PureSat_queriesIn_active S ℓ b qStart w hw0,
    sI, sH, sF, qI, qH, qF, cI, cF,
    hop1_compXB_init S ℓ b qStart w hwWin hA qcSpec.qc, hop1_exactX_init_le S ℓ b qStart w hwWin hA qcSpec.qc,
    hop1_compXB_handle S ℓ b qStart w hwWin hA qcSpec.qc, hop1_compXB_finish S ℓ b qStart w hwWin hA qcSpec.qc,
    hop1_exactX_finish_le S ℓ b qStart w hwWin hA qcSpec.qc,
    hop1Reach_init S ℓ b qStart w (b.q_total + qStart + qDR) hwWin qcSpec.A,
    hop1Reach_step S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA,
    hop1_compFitsW_init S ℓ b qStart w hwWin qcSpec.A,
    hop1_compFitsW_handle S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA,
    hop1_compFitsW_finish S ℓ b qStart w hwWin (qTot := b.q_total + qStart + qDR) qcSpec.A,
    hop1_wireQDom_init S ℓ b qStart w (sessionIOBound ℓ qep n) hw0 qcSpec.A,
    hop1_wireQDom_handle S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA,
    hop1_wireQDom_finish S ℓ b qStart w (sessionIOBound ℓ qep n) hw0 qcSpec.A,
    hop1_resp_bits_le S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA,
    hop1_resp_bits_le_ansBound S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA,
    hop1_step_budget_kind0 S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA hQXQ,
    hop1_step_budget_kind1 S ℓ qep b qStart w n hwWin hA hQXQ⟩

end BaseAbstractSpecIrred

private theorem fitsRam_of_hW {S : Setup} {ℓ qep : ℕ} {b : QueryBudget}
    {qStart : ℕ} {qs : ℕ → ℕ} {w n : ℕ}
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (hop1QDR qStart qs))
        (b.q_total + qStart + hop1QDR qStart qs) (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    Fits w (ramTime (cliAdapterStepCostMin S ℓ b qStart (hop1QDR qStart qs))
      (b.q_total + qStart + hop1QDR qStart qs) (sessionIOBound ℓ qep n)) := by
  let R := ramTime (cliAdapterStepCostMin S ℓ b qStart (hop1QDR qStart qs))
    (b.q_total + qStart + hop1QDR qStart qs) (sessionIOBound ℓ qep n)
  let nIO := sessionIOBound ℓ qep n
  have hlt := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (Nat.mul_ne_zero (by omega) (by omega))).mp (Nat.lt_of_succ_le hW)
  exact lt_of_le_of_lt (le_trans (by omega : R ≤ 16 * R + nIO + 1) (Nat.le_mul_of_pos_right _ (by omega))) hlt

private noncomputable abbrev std_handle_both (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (w n : ℕ) (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (hop1QDR qStart qs))
        (b.q_total + qStart + hop1QDR qStart qs) (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) (slack : ℕ) (hSlack : slack ≤ qStart) :=
  let hWC := hop1WidthCore_of_ramWidthOK hwWin hW
  (mkBaseCtx S ℓ qep b qStart qs w n hwWin hℓ).handle_halts_canon_both
    (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin)) (Hop1Reach S ℓ b qStart w (hwPos hwWin))
    hWC (fitsRam_of_hW hW) (stdCtx_spec S ℓ qep b qStart qs w n hwWin hS hℓ hWC)
    (@hop1_wireQDom_handle_kindMatch S ℓ qep b qStart (hop1QDR qStart qs) w n hwWin hS hℓ
      hWC (Hop1QC S ℓ w hwWin hℓ).A (cliHop1AnsPred_bounds S ℓ w (hwPos hwWin))) slack hSlack

private theorem proj_both_to_flat {P₁ P₂ P₃ P₄ : Prop} (h : P₁ ∧ P₂ ∧ P₃ ∧ P₄) : P₁ ∧ P₃ := ⟨h.1, h.2.2.1⟩
private theorem proj_both_to_flat_lt {P₁ P₂ P₃ P₄ : Prop} (h : P₁ ∧ P₂ ∧ P₃ ∧ P₄) : P₁ ∧ P₃ ∧ P₄ := ⟨h.1, h.2.2.1, h.2.2.2⟩

public section

/-- Additive `CliHop1PhaseResidual` whose `InvN`, `Reach`, `S_mem`, and `rc` are transparent
inside this module so `hndlHop1Base_*` are proved directly without modifying `CliHop1Compile.lean`. -/
noncomputable def hndlHop1BaseResidual (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    CliHop1PhaseResidual S ℓ qep b qStart qs w n hwWin (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ) where
  w0 := baseWitnessOf S ℓ qep b qStart qs w n hwWin hℓ
    (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin))
    (Hop1Reach S ℓ b qStart w (hwPos hwWin))
  ok :=
    let hWC := hop1WidthCore_of_ramWidthOK hwWin hW
    (mkBaseCtx S ℓ qep b qStart qs w n hwWin hℓ).residualOKOf
      (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin)) (Hop1Reach S ℓ b qStart w (hwPos hwWin))
      hWC (fitsRam_of_hW hW) (stdCtx_spec S ℓ qep b qStart qs w n hwWin hS hℓ hWC)
      (@hop1_wireQDom_handle_kindMatch S ℓ qep b qStart (hop1QDR qStart qs) w n hwWin hS hℓ
        hWC (Hop1QC S ℓ w hwWin hℓ).A (cliHop1AnsPred_bounds S ℓ w (hwPos hwWin)))

theorem hndlHop1Base_sMem_eq (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    (hndlHop1BaseResidual S ℓ qep b qStart qs w n hwWin hS hℓ hW).w0.S_mem =
      ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n) := by rfl

theorem hndlHop1Base_invN_preserved_of_lowMem (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n))
    {m : ℕ} {rem : Fin 2 → ℕ} {snap snap' : RAMSnapshot numRegs}
    {s : (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin)).σ.denote}
    (gq : (BhCliGA S ℓ).Domain)
    (hrem : ∀ k, rem k ≤ bhKindCounts b qStart (∑ j ∈ Finset.range qStart, qs j) k)
    (_hpos : 0 < rem (bhQueryKind gq))
    (hInv : (hndlHop1BaseResidual S ℓ qep b qStart qs w n hwWin hS hℓ hW).w0.InvN (m + 1) rem snap s)
    (hReach : (hndlHop1BaseResidual S ℓ qep b qStart qs w n hwWin hS hℓ hW).w0.Reach (m + 1) s)
    (hRegs : snap'.data.regs = snap.data.regs)
    (hMemHi : ∀ a ≥ compNatHB (sessionIOBound ℓ qep n), snap'.data.mem a = snap.data.mem a) :
    (hndlHop1BaseResidual S ℓ qep b qStart qs w n hwWin hS hℓ hW).w0.InvN m
        (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) snap' s ∧
      (hndlHop1BaseResidual S ℓ qep b qStart qs w n hwWin hS hℓ hW).w0.Reach m s := by
  refine ⟨?_, hReach⟩
  change NatInv2Kind w (aEnc ℓ X25519Pt) (compNatHB (sessionIOBound ℓ qep n)) _ _ _ _ _ _ _ snap' s
  change NatInv2Kind w (aEnc ℓ X25519Pt) (compNatHB (sessionIOBound ℓ qep n)) _ _ _ _ _ _ _ snap s at hInv
  obtain ⟨hLo, hHi, _, hRepr⟩ := hInv
  have hSubLe : ∀ k : Fin 2, bhKindCounts b qStart (∑ j ∈ Finset.range qStart, qs j) k - rem k ≤
      bhKindCounts b qStart (∑ j ∈ Finset.range qStart, qs j) k -
        Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1) k := fun k => by
    by_cases hk : bhQueryKind gq = k
    · subst hk; rw [Function.update_self]; have := hrem (bhQueryKind gq); omega
    · rw [Function.update_of_ne (Ne.symm hk)]
  exact ⟨hRegs ▸ hLo, le_trans (hRegs ▸ hHi) (hp2Kind_mono (hSubLe 0) (hSubLe 1)),
    le_trans (hp2Kind_mono (Nat.sub_le _ _) (Nat.sub_le _ _)) (Nat.le_add_right _ _),
    hRegs ▸ Repr_stable w (aEnc ℓ X25519Pt) (fun a ha _ => hMemHi a ha) _ s _ hRepr⟩

theorem hndlHop1Base_handle_halts_canon_flat (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    let H := hndlHop1BaseResidual S ℓ qep b qStart qs w n hwWin hS hℓ hW
    let R₁ := cliHop1Transducer S ℓ qep b qStart qs w n hwWin (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ) H
    let nAns := sessionGameAnsBound ℓ qep n; let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ k ∈ Finset.range qStart, qs k; let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR; let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ) (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
    let ws := adapterWire S ℓ
    ∀ m rem snap s (gq : (BhCliGA S ℓ).Domain),
      m < qTot → 0 < rem (bhQueryKind gq) → (∀ k, rem k ≤ counts k) →
      (∀ a ∈ snap.touched, a < ramTime c_exec qTot nIO) →
      H.w0.InvN (m + 1) rem snap s → H.w0.Reach (m + 1) s → (BitCodec.encode gq).length ≤ n →
      let tH := stepFuel w R₁.tStep R₁.tStepK ws.game gq
      RAMPhaseHaltsStepAt W w R₁.handleP tH 1 H.w0.S_mem ansW
        (fun touched => ∀ a ∈ touched, a < ramTime c_exec qTot nIO)
        (fun out snap' => out.length ≤ nAns ∧
          BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
          ∃ s', H.w0.InvN m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) snap' s' ∧ H.w0.Reach m s')
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere W w (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq)) R₁.handleP tH ansW
        snap (BitCodec.encode gq) := by
  exact fun m rem snap s gq hm hpos hrem hTch hInv hR hlen =>
    proj_both_to_flat (std_handle_both S ℓ qep b qStart qs w n hwWin hS hℓ hW 0 (Nat.zero_le _)
      m rem snap s gq hm hpos hrem hTch hInv hR hlen)

/-- Disjointness headroom: `qStart` words fit cleanly at the top of `[0, ramTime c_exec qTot nIO)`. -/
theorem hndlHop1Base_corrBase_gt_HB (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (n : ℕ) :
    let nIO := sessionIOBound ℓ qep n; let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR; let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    compNatHB nIO + qStart ≤ ramTime c_exec qTot nIO := by
  intro nIO qDR qTot c_exec
  have hnIO : 276824064 ≤ nIO := by have := two_pow_28_le_sessionIOBound ℓ qep n; omega
  have hq : qStart ≤ qTot * (nIO + 1) := by
    have hqLe : qStart ≤ qTot := by dsimp [qTot]; omega
    exact le_trans (by bound_solve) (Nat.mul_le_mul_right (nIO + 1) hqLe)
  dsimp only [compNatHB, ramTime, ramTimeK, ramQueryIOK, ramTime0]
  have hExp : 1024 * ((qTot + 1) * (nIO + 1)) = 1024 * (nIO + 1) + 1024 * (qTot * (nIO + 1)) := by nat_ring
  rw [hExp]; omega

theorem lt13_numRegs : 13 < numRegs := by unfold numRegs; omega
theorem lt14_numRegs : 14 < numRegs := by unfold numRegs; omega

/-- The final instruction of `R₁.handleP` is `.halt ⟨13, _⟩ ⟨14, _⟩` (`regOut`, `regLen`). -/
theorem hndlHop1Base_handle_last_eq (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    let H := hndlHop1BaseResidual S ℓ qep b qStart qs w n hwWin hS hℓ hW
    let R₁ := cliHop1Transducer S ℓ qep b qStart qs w n hwWin (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ) H
    0 < R₁.handleP.length ∧
    R₁.handleP[R₁.handleP.length - 1]? =
      some (.halt (⟨13, lt13_numRegs⟩ : Fin R₁.r) (⟨14, lt14_numRegs⟩ : Fin R₁.r)) := by
  intro H R₁
  have hLast : ∀ (pc : PhaseCode) (body : RAMProgram numRegs),
      0 < (phaseProg pc body).length ∧ (phaseProg pc body)[(phaseProg pc body).length - 1]? = some (.halt pc.ptr pc.len) := by
    intro pc body
    have hEq : phaseProg pc body = (pc.pre ++ body ++ pc.suf) ++ [.halt pc.ptr pc.len] := by
      simp [phaseProg, List.append_assoc]
    rw [hEq]; generalize pc.pre ++ body ++ pc.suf = l
    exact ⟨by simp, by rw [List.length_append, List.length_singleton, Nat.add_sub_cancel,
      List.getElem?_append_right le_rfl, Nat.sub_self]; rfl⟩
  exact hLast H.w0.rc.step _

/-- Tightened init-phase halting with all touched addresses `< ramTime - qStart`. -/
theorem hndlHop1Base_init_halts_canon_lt (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    let H := hndlHop1BaseResidual S ℓ qep b qStart qs w n hwWin hS hℓ hW
    let R₁ := cliHop1Transducer S ℓ qep b qStart qs w n hwWin (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ) H
    let nIO := sessionIOBound ℓ qep n; let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR; let counts := bhKindCounts b qStart qDR
    let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR; let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ) (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
    RAMPhaseHaltsStepAt W w R₁.initP R₁.tInit 0 H.w0.S_mem ansW
      (fun touched => ∀ a ∈ touched, a < ramTime c_exec qTot nIO - qStart)
      (fun _ snap₀ => ∃ s₀, H.w0.InvN qTot counts snap₀ s₀ ∧ H.w0.Reach qTot s₀)
      (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
    RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) R₁.initP R₁.tInit ansW
      (RAMSnapshot.empty numRegs) (BitCodec.encode ()) :=
  let hWC := hop1WidthCore_of_ramWidthOK hwWin hW
  (mkBaseCtx S ℓ qep b qStart qs w n hwWin hℓ).init_halts_canon
    (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin)) (Hop1Reach S ℓ b qStart w (hwPos hwWin))
    hWC (fitsRam_of_hW hW) (stdCtx_spec S ℓ qep b qStart qs w n hwWin hS hℓ hWC) qStart le_rfl

/-- Tightened handle-phase halting + canonical queries + exact last-PC halt (`< ramTime - qStart`). -/
theorem hndlHop1Base_handle_halts_canon_flat_lt (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    let H := hndlHop1BaseResidual S ℓ qep b qStart qs w n hwWin hS hℓ hW
    let R₁ := cliHop1Transducer S ℓ qep b qStart qs w n hwWin (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ) H
    let nAns := sessionGameAnsBound ℓ qep n; let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ k ∈ Finset.range qStart, qs k; let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR; let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ) (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
    let ws := adapterWire S ℓ
    ∀ m rem snap s (gq : (BhCliGA S ℓ).Domain),
      m < qTot → 0 < rem (bhQueryKind gq) → (∀ k, rem k ≤ counts k) →
      (∀ a ∈ snap.touched, a < ramTime c_exec qTot nIO - qStart) →
      H.w0.InvN (m + 1) rem snap s → H.w0.Reach (m + 1) s → (BitCodec.encode gq).length ≤ n →
      let tH := stepFuel w R₁.tStep R₁.tStepK ws.game gq
      RAMPhaseHaltsStepAt W w R₁.handleP tH 1 H.w0.S_mem ansW
        (fun touched => ∀ a ∈ touched, a < ramTime c_exec qTot nIO - qStart)
        (fun out snap' => out.length ≤ nAns ∧
          BitCodec.encode gq ++ out = BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
          ∃ s', H.w0.InvN m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) snap' s' ∧ H.w0.Reach m s')
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere W w (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq)) R₁.handleP tH ansW
        snap (BitCodec.encode gq) ∧
      (∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ _root_.MainSecurity.supportAnsAt (spec := W) ansW
          (ramRunPhase (spec := W) w RAMMacros.none R₁.handleP tH snap (BitCodec.encode gq)) →
        c_end.pc = R₁.handleP.length - 1) := by
  exact fun m rem snap s gq hm hpos hrem hTch hInv hR hlen =>
    proj_both_to_flat_lt (std_handle_both S ℓ qep b qStart qs w n hwWin hS hℓ hW qStart le_rfl
      m rem snap s gq hm hpos hrem hTch hInv hR hlen)

/-- Tightened finish-phase halting with all touched addresses `< ramTime - qStart`. -/
theorem hndlHop1Base_finish_halts_canon_lt (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    let H := hndlHop1BaseResidual S ℓ qep b qStart qs w n hwWin hS hℓ hW
    let R₁ := cliHop1Transducer S ℓ qep b qStart qs w n hwWin (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ) H
    let nIO := sessionIOBound ℓ qep n; let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR; let counts := bhKindCounts b qStart qDR
    let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR; let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ) (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
    ∀ m rem snap s (bOut : Bool), m ≤ qTot → (∀ k, rem k ≤ counts k) →
      (∀ a ∈ snap.touched, a < ramTime c_exec qTot nIO - qStart) →
      H.w0.InvN m rem snap s → H.w0.Reach m s →
      RAMPhaseHaltsStepAt W w R₁.finishP R₁.tFin 0 H.w0.S_mem ansW
        (fun touched => ∀ a ∈ touched, a < ramTime c_exec qTot nIO - qStart)
        (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail))
        snap (BitCodec.encode bOut) ∧
      RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) R₁.finishP R₁.tFin ansW snap (BitCodec.encode bOut) :=
  let hWC := hop1WidthCore_of_ramWidthOK hwWin hW
  (mkBaseCtx S ℓ qep b qStart qs w n hwWin hℓ).finish_halts_canon
    (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin)) (Hop1Reach S ℓ b qStart w (hwPos hwWin))
    hWC (fitsRam_of_hW hW) (stdCtx_spec S ℓ qep b qStart qs w n hwWin hS hℓ hWC) qStart le_rfl

end

end BaseResidual

/-! ## §3. Sharp Length, `descBits`, and `relocTransducer1BitsTight` Bounds -/

section TightReloc

private theorem wideBits_const_le_390_b {N : ℕ} (r : Fin numRegs) {v : ℕ} (hv : v ≤ 2 ^ 193) :
    wideBits N (RAMInstr.const r v) ≤ 390 := by
  have hr : r.val < 16 := by simpa [numRegs] using r.isLt
  have hfm : fmax (RAMInstr.const r v) ≤ 2 ^ 193 := by
    dsimp only [fmax]
    have h16 : 16 ≤ (2 : ℕ) ^ 193 := by norm_num
    omega
  have h193 : natFieldBits (2 ^ 193) = 390 := by simpa using natFieldBits_two_pow 193
  exact (wideBits_le N _).trans ((natFieldBits_mono hfm).trans (by omega))

private theorem baseRC_of_caps27 (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR) (P_sat : Hop1Red S ℓ w hwWin)
    (hNodes : compNodes P_sat.init + compNodes P_sat.handle + compNodes P_sat.finish ≤ 100000)
    (hlI : compLen (hop1EMF ℓ w) (hop1EC S ℓ w hwWin hℓ) P_sat.init ≤ 2 ^ 24)
    (hlH : compLen (hop1EMF ℓ w) (hop1EC S ℓ w hwWin hℓ) P_sat.handle ≤ 2 ^ 24)
    (hlF : compLen (hop1EMF ℓ w) (hop1EC S ℓ w hwWin hℓ) P_sat.finish ≤ 2 ^ 24) :
    let E := hop1EMF ℓ w; let EC := hop1EC S ℓ w hwWin hℓ
    let rc := baseRC_of S ℓ qep b qStart w n hwWin hℓ P_sat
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
  have h24 : (2 : ℕ) ^ 24 + 20000 ≤ 2 ^ 27 := by norm_num
  obtain ⟨⟨rI, rS, rF⟩, hI, hS, hF⟩ := baseRC_size_wide S ℓ qep b qStart w n (2 ^ 27) hwWin hℓ P_sat
    (by norm_num) (hwWin.2.trans (by norm_num)) (by omega) (by omega) (by omega)
  change compReq E EC P_sat.init ≤ 7 * compNodes P_sat.init at rI
  change compReq E EC P_sat.handle ≤ 7 * compNodes P_sat.handle at rS
  change compReq E EC P_sat.finish ≤ 7 * compNodes P_sat.finish at rF
  obtain ⟨hFB193, hHB193⟩ := hop1_fb_hb_193 hwWin.2 hWC
  have hHBw := wideBits_const_le_390_b (N := 2 ^ 27) regHp hHB193
  have hFBw := wideBits_const_le_390_b (N := 2 ^ 27) regFp hFB193
  have h8ell : wideBits (2 ^ 27) (.const rN (8 * ℓ)) = 0 := by
    have hr : rN.val < 16 := by simp
    dsimp only [wideBits, fmax]; exact ite_eq_left_iff.2 fun h => absurd (max_le (by omega) (by omega)) h
  have h27 : 3 + 7 * 100000 ≤ (2 : ℕ) ^ 27 := by norm_num
  exact ⟨⟨hI.1, by rw [hI.2.1]; omega, fun k hk => (hI.2.2 k hk).trans (by norm_num),
      by change 3 + compReq E EC P_sat.init ≤ _; omega⟩,
    ⟨hS.1, by rw [hS.2.1, h8ell]; omega, fun k hk => (hS.2.2 k hk).trans (by norm_num),
      by change 3 + compReq E EC P_sat.handle ≤ _; omega⟩,
    ⟨hF.1, by rw [hF.2.1]; omega, fun k hk => (hF.2.2 k hk).trans (by norm_num),
      by change 3 + compReq E EC P_sat.finish ≤ _; omega⟩⟩

private theorem compilePhase_len_and_bits16_le_27 {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {w : ℕ} {opW : O.Op → ℕ}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (hw : w ≤ 2 ^ 27) (hEW : ExtWOp (2 ^ 27) opW E) (hQW : QueryW (2 ^ 27) qc)
    (pc : PhaseCode) {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (hNs : NoSamples cm)
    {cP cL Wpc : ℕ} (hLenP : pc.pre.length + pc.suf.length ≤ cP)
    (hWideP : wideSum (2 ^ 27) pc.pre + wideSum (2 ^ 27) pc.suf ≤ Wpc)
    (hOffs : ∀ k ∈ pc.offs, k ≤ 2 ^ 27)
    (hd : pc.dst + compReq E (concreteExtCodeC sc qc) cm ≤ 2 ^ 27)
    (hcL : compLen E (concreteExtCodeC sc qc) cm ≤ cL) (hl : cP + cL + 1 ≤ 2 ^ 27) :
    (compilePhase w E (concreteExtCodeC sc qc) pc cm).length ≤ cP + cL + 1 ∧
    ramProgramBits (compilePhase w E (concreteExtCodeC sc qc) pc cm) ≤
      70 + 102 * (cP + cL + 1) + Wpc + compLitW cm + compOpW opW cm := by
  obtain ⟨h1, h2⟩ := compileComp_genW_op_noSamples E sc qc (by norm_num : 15 ≤ (2 : ℕ) ^ 27)
    hw hEW hQW cm hNs pc.offs pc.dst pc.pre.length hOffs hd (by omega)
  have hlen : (compilePhase w E (concreteExtCodeC sc qc) pc cm).length ≤ cP + cL + 1 := by
    rw [compilePhase_length, h1]; omega
  have hh : wideBits (2 ^ 27) (RAMInstr.halt pc.ptr pc.len) = 0 := by
    have hp : pc.ptr.val < 16 := by simpa [numRegs] using pc.ptr.isLt
    have hq : pc.len.val < 16 := by simpa [numRegs] using pc.len.isLt
    dsimp only [wideBits, fmax]; exact ite_eq_left_iff.2 fun h => absurd (max_le (by omega) (by omega)) h
  have hwide : wideSum (2 ^ 27) (compilePhase w E (concreteExtCodeC sc qc) pc cm) ≤ Wpc + compLitW cm + compOpW opW cm := by
    simp only [compilePhase, phaseProg, wideSum_append, wideSum_cons, hh,
      show wideSum (2 ^ 27) ([] : List (RAMInstr numRegs)) = 0 from rfl]; omega
  have hprog := ramProgramBits16_le (by norm_num : 15 ≤ (2 : ℕ) ^ 27) (hlen.trans hl)
  rw [show natFieldBits (2 ^ 27) = 58 by simpa using natFieldBits_two_pow 27] at hprog
  have hmul : 102 * (compilePhase w E (concreteExtCodeC sc qc) pc cm).length ≤ 102 * (cP + cL + 1) := by bound_solve
  exact ⟨hlen, by omega⟩

private theorem plainProg_app {r : ℕ} {p q : RAMProgram r} (hp : PlainProg p) (hq : PlainProg q) :
    PlainProg (p ++ q) := plainProg_append.mpr ⟨hp, hq⟩

private theorem plainProg_cons' {r : ℕ} {i : RAMInstr r} {p : RAMProgram r}
    (hi : isPlainInstr i = true) (hp : PlainProg p) : PlainProg (i :: p) := plainProg_cons.mpr ⟨hi, hp⟩

private theorem plainProg_iteC {cnd : RAMCond numRegs} {o : ℕ} {el th : ℕ → List (RAMInstr numRegs)}
    (hel : ∀ o', PlainProg (el o')) (hth : ∀ o', PlainProg (th o')) : PlainProg (iteC cnd o el th) :=
  plainProg_cons' rfl (plainProg_app (hel _) (plainProg_cons' rfl (hth _)))

private theorem plainProg_navCode (π : List Bool) : PlainProg (navCode π) := by
  unfold navCode navSteps
  refine plainProg_cons' rfl ?_
  induction π with
  | nil => rfl
  | cons b tl ih =>
      simp only [List.flatMap_cons]
      exact plainProg_app (by cases b <;> rfl) ih

private theorem plainProg_wrConstSeq (lenR : Fin numRegs) (bs : List Bool) (o : ℕ) :
    PlainProg (wrConstSeq lenR bs o) := by
  induction bs generalizing o with
  | nil => rfl
  | cons b tl ih => unfold wrConstSeq; exact plainProg_app (by cases b <;> rfl) (ih _)

private theorem plainProg_nserPrefixed {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (A : NSerI w enc lenR t π) (hA : ∀ o, PlainProg (A.code o)) (o : ℕ) :
    PlainProg ((nserPrefixed h13 pre A).code o) := plainProg_app (plainProg_wrConstSeq lenR pre o) (hA _)

private theorem plainProg_nserBranch {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerI w enc lenR t (π ++ [true])) (B : NSerI w enc lenR u (π ++ [true]))
    (hA : ∀ o, PlainProg (A.code o)) (hB : ∀ o, PlainProg (B.code o)) (o : ℕ) :
    PlainProg ((nserBranch h13 A B).code o) :=
  plainProg_app (plainProg_navCode π) (plainProg_cons' rfl (plainProg_iteC hB hA))

private theorem plainProg_sessFlatSer {S : Sig} [SigCodec S] {w : ℕ} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) : ∀ (t : Ty S) (ht : tyFlat t = true) (π : List Bool) (o : ℕ),
      PlainProg ((flatSer (w := w) h13 t ht π).code o)
  | .unit, _, _, _ => rfl
  | .base _, _, π, _ | .bool, _, π, _ | .nat, _, π, _ => plainProg_app (plainProg_navCode π) (plainProg_cons' rfl rfl)
  | .opt t, ht, π, _ => plainProg_app (plainProg_navCode π)
      (plainProg_iteC (fun _ => plainProg_app rfl (plainProg_sessFlatSer h13 t ht (π ++ [false]) _)) (fun _ => rfl))
  | .prod t u, ht, π, o => plainProg_app (plainProg_sessFlatSer h13 t (Bool.and_eq_true_iff.1 ht).1 (π ++ [false]) o)
      (plainProg_sessFlatSer h13 u (Bool.and_eq_true_iff.1 ht).2 (π ++ [true]) _)
  | .sum t u, ht, π, _ => plainProg_app (plainProg_navCode π) (plainProg_cons' rfl (plainProg_iteC
      (fun _ => plainProg_app rfl (plainProg_sessFlatSer h13 u (Bool.and_eq_true_iff.1 ht).2 (π ++ [true]) _))
      (fun _ => plainProg_app rfl (plainProg_sessFlatSer h13 t (Bool.and_eq_true_iff.1 ht).1 (π ++ [true]) _))))
  | .list _, ht, _, _ | .tbl _, ht, _, _ => Bool.noConfusion ht

private theorem plainProg_cpFrame (fr : Frame) (o : ℕ) : PlainProg (cpFrame fr o) := by
  induction fr generalizing o with
  | fixed _ | listFixed _ => rfl
  | seq _ _ ihf ihg => unfold cpFrame; exact plainProg_app (ihf o) (ihg _)

mutual
private theorem plainProg_ndes {S : Sig} (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool)
    (hw : 0 < w) : ∀ {t : Ty S} (L : Lay t) (hL : LayW w L) (o : ℕ), PlainProg ((ndes w enc hw L hL).code o)
  | _, .unit, _, _ | _, .bool, _, _ | _, .nat, _, _ | _, .natFix _, _, _ => rfl
  | _, .base _ fr, _, _ => plainProg_app (plainProg_cons' rfl (plainProg_app (plainProg_cpFrame fr _) rfl)) rfl
  | _, .opt L, hL, _ => plainProg_app rfl (plainProg_iteC (fun _ => plainProg_app rfl (plainProg_app (plainProg_ndes w enc hw L hL _) rfl)) (fun _ => rfl))
  | _, .sum L M, hLM, _ => plainProg_app rfl (plainProg_iteC
      (fun _ => plainProg_app rfl (plainProg_app (plainProg_ndes w enc hw M hLM.2 _) rfl))
      (fun _ => plainProg_app rfl (plainProg_app (plainProg_ndes w enc hw L hLM.1 _) rfl)))
  | _, .prod L M, hLM, _ => plainProg_app rfl (plainProg_app (plainProg_ndes w enc hw L hLM.1 _)
      (plainProg_app rfl (plainProg_app (plainProg_ndes w enc hw M hLM.2 _) rfl)))
  | _, .list L, hL, _ => plainProg_app rfl (plainProg_app rfl (plainProg_cons' rfl
      (plainProg_app rfl (plainProg_app (plainProg_ndes w enc hw L hL _)
        (plainProg_app rfl (plainProg_app rfl (plainProg_cons' rfl rfl)))))))
  | _, .tag T, hT, _ => plainProg_app rfl (plainProg_app rfl (plainProg_ntag w enc hw T hT.2 _))

private theorem plainProg_ntag {S : Sig} (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool)
    (hw : 0 < w) : ∀ {t : Ty S} (T : TagLay t) (hT : TagW w T) (o : ℕ), PlainProg ((ntag w enc hw T hT).code o)
  | _, .one L, hL, o => plainProg_ndes w enc hw L hL o
  | _, .cons L T, hLT, _ => by
      dsimp only [ntag, ntagCons, ntagConsCode]
      exact plainProg_iteC
        (fun _ => plainProg_app rfl (plainProg_app (plainProg_ntag w enc hw T hLT.2 _) rfl))
        (fun _ => plainProg_app rfl (plainProg_app (plainProg_ndes w enc hw L hLT.1 _) rfl))
end

private def hop1TagQ {S : Setup} {ℓ w : ℕ} {hw0 : 0 < w} : (adapterCompileIfaceR S ℓ w hw0).Tag → ℕ
  | .inl (.inr (.inr _)) => 1
  | _ => 0

private theorem plainProg_sidChalSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (S : Setup) (w : ℕ)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre π : List Bool) (o : ℕ) :
    PlainProg ((sidChalSer (ℓ := ℓ) (Pt := Pt) S w h13 pre π).code o) := by
  unfold sidChalSer
  repeat (refine plainProg_nserBranch h13 _ _ (fun _ => plainProg_nserPrefixed h13 _ _ (plainProg_sessFlatSer h13 _ _ _) _) (fun _ => ?_) _)
  exact plainProg_nserPrefixed h13 _ _ (plainProg_sessFlatSer h13 _ _ _) _

private theorem plainProg_keyIndChalSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (S : Setup) (w : ℕ)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (o : ℕ) :
    PlainProg ((keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w h13 pre).code o) := by
  unfold keyIndChalSer
  repeat (
    refine plainProg_nserBranch h13 _ _ (fun _ => ?_) (fun _ => ?_) _
    · first | exact plainProg_nserPrefixed h13 _ _ (plainProg_sessFlatSer h13 _ _ _) _
            | exact plainProg_sidChalSer S w h13 _ _ _)
  exact plainProg_nserPrefixed h13 _ _ (plainProg_sessFlatSer h13 _ _ _) _

private theorem plainProg_rrCheckBody0 (w : ℕ) (o : ℕ) : PlainProg (rrCheckBody0 w o) := by
  unfold rrCheckBody0 rrSomeArm0 rrAcceptedArm0 rrInnerIte0 rrChkNat0
  simp [plainProg_append, plainProg_cons, iteC, isPlainInstr]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem queryCountsOK_cliHop1QueryCodeTotal_b (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (hw4 : 4 ≤ w) (capS : ℕ) :
    QueryCountsOK (cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS)
      (@hop1TagQ S ℓ w hw0) (@hop1TagQ S ℓ w hw0) (@hop1TagQ S ℓ w hw0) := by
  have hQNS : ∀ {stk lS lG cap : ℕ} {serC desC : ℕ → List (RAMInstr numRegs)} {offs : Slots} {dst o : ℕ},
      (∀ o', PlainProg (serC o')) → (∀ o', PlainProg (desC o')) →
      progQueryCount (codeQueryNS stk serC (zeroLenGuardBlk cap) desC lS lG offs dst o) ≤ 1 ∧
      progHaltCount (codeQueryNS stk serC (zeroLenGuardBlk cap) desC lS lG offs dst o) ≤ 1 ∧
      progMacroCount (codeQueryNS stk serC (zeroLenGuardBlk cap) desC lS lG offs dst o) ≤ 1 := by
    intro stk lS lG cap serC desC offs dst o hS hD
    obtain ⟨s1, s2, s3⟩ := plainProg_counts_zero (hS (o + 6))
    obtain ⟨d1, d2, d3⟩ := plainProg_counts_zero (hD (o + 6 + lS + 1 + lG + 4))
    obtain ⟨p1, p2, p3⟩ := plainProg_counts_zero (p := qSeg1S stk (offs.headD 0)) rfl
    obtain ⟨q1, q2, q3⟩ := plainProg_counts_zero (p := qSeg3N) rfl
    obtain ⟨r1, r2, r3⟩ := plainProg_counts_zero (p := storeSlot regX regD dst) rfl
    have hG : progQueryCount (zeroLenGuardBlk cap (o + 6 + lS + 1)) = 0 ∧
        progHaltCount (zeroLenGuardBlk cap (o + 6 + lS + 1)) = 1 ∧
        progMacroCount (zeroLenGuardBlk cap (o + 6 + lS + 1)) = 0 := ⟨rfl, rfl, rfl⟩
    have hQ' : ∀ a b c d : Fin numRegs, progQueryCount [RAMInstr.query (r := numRegs) a b c d] = 1 ∧
        progHaltCount [RAMInstr.query (r := numRegs) a b c d] = 0 ∧
        progMacroCount [RAMInstr.query (r := numRegs) a b c d] = 0 := fun _ _ _ _ => ⟨rfl, rfl, rfl⟩
    simp only [codeQueryNS, progQueryCount_append, progHaltCount_append, progMacroCount_append, hQ']; omega
  have hNwS : ∀ {S' : Sig} {enc : (b : S'.Base) → S'.den b → List Bool} {lenR : Fin numRegs} {stk : ℕ} {t : Ty S'}
      (S0 : NSerS w enc lenR stk t []) (src : Fin numRegs) (o : ℕ), (∀ o', PlainProg (S0.code o')) → PlainProg (nwSerCodeS S0 src o) :=
    fun _ _ _ hS => plainProg_app rfl (plainProg_app (hS _) rfl)
  have hSLay : ∀ (kPt : ℕ) (t : Ty (atomicSig ℓ X25519Pt)) (h : t.NoTbl) (o : ℕ),
      PlainProg (sLayKDesCode ℓ kPt w X25519Pt hw0 t h o) := fun _ _ _ _ =>
    plainProg_app rfl (plainProg_app (plainProg_ndes w _ hw0 _ _ _) rfl)
  have hIdx : ∀ gS o, PlainProg ((cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w gS).code o) := fun _ _ => by
    unfold cliSessIdxSer nsersProd
    exact plainProg_app
      (plainProg_nserPrefixed regQ_ge13 _ _ (fun _ => by
        unfold nserNat; exact plainProg_app (plainProg_navCode _) (plainProg_cons' rfl rfl)) _)
      (plainProg_nserPrefixed regQ_ge13 _ _ (plainProg_sessFlatSer regQ_ge13 _ _ _) _)
  have hAll : ∀ g offs dst o,
      progQueryCount ((cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS).gQ g offs dst o) ≤ hop1TagQ g ∧
      progHaltCount ((cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS).gQ g offs dst o) ≤ hop1TagQ g ∧
      progMacroCount ((cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS).gQ g offs dst o) ≤ hop1TagQ g := by
    intro g offs dst o
    rcases g with (⟨_, _⟩ | (s | g0)) | _
    · obtain ⟨h1, h2, h3⟩ := plainProg_counts_zero (p := storeSlot regX regD dst) rfl
      dsimp [cliHop1QueryCodeTotal, hop1TagQ]; omega
    · exact nomatch s
    · cases g0 <;> dsimp only [cliHop1QueryCodeTotal, hop1TagQ]
      · exact hQNS (fun o' => hNwS _ _ o' (plainProg_keyIndChalSer S w regQ_ge13 _))
          (fun _ => plainProg_app rfl (plainProg_app (plainProg_ndes w _ _ _ _ _) rfl))
      · exact hQNS (fun o' => hNwS _ _ o' (plainProg_sidChalSer S w regQ_ge13 _ _))
          (fun _ => plainProg_app rfl (plainProg_iteC (hSLay _ _ _) (fun _ => rfl)))
      · exact hQNS (fun o' => hNwS _ _ o' (hIdx _)) (hSLay _ _ _)
      · exact hQNS (fun o' => hNwS _ _ o' (hIdx _)) (hSLay _ _ _)
      · exact hQNS (fun o' => hNwS _ _ o' (hIdx _))
          (fun _ => plainProg_app (plainProg_rrCheckBody0 w _) (plainProg_iteC (hSLay _ _ _) (fun _ => rfl)))
      · exact hQNS (fun o' => hNwS _ _ o' (hIdx _))
          (fun _ => plainProg_app (plainProg_rrCheckBody0 w _) (plainProg_iteC (hSLay _ _ _) (fun _ => rfl)))
      · exact hQNS (desC := optBaseTailDesCode w) (fun o' => hNwS _ _ o' (hIdx _))
          (fun _ => plainProg_app rfl (plainProg_iteC (fun _ => rfl) (fun _ => rfl)))
    · obtain ⟨h1, h2, h3⟩ := plainProg_counts_zero (p := storeSlot regX regD dst) rfl
      dsimp [cliHop1QueryCodeTotal, hop1TagQ]; omega
  exact ⟨fun g offs dst o => (hAll g offs dst o).1, fun g offs dst o => (hAll g offs dst o).2.1, fun g offs dst o => (hAll g offs dst o).2.2⟩

private theorem plainExt_hop1EMF_b (ℓ w : ℕ) (hWin : RAMWordWindow w) : PlainExt (hop1EMF ℓ w) := by
  have hFull := plainExt_compFullEMFInst ℓ X25519Pt w hWin
  have hLoop := plainExt_loopBase (atomicPureOps ℓ X25519Pt)
  refine ⟨hFull.findB, hFull.anyB, hFull.mapB, hFull.foldrB, fun o ga la hga => ?_⟩
  by_cases ho : o = .spqrStateSplit
  · subst ho
    change PlainGen ((withInlineE (loopBase (atomicPureOps ℓ X25519Pt)) (compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w))).op .spqrStateSplit ga la)
    dsimp only [withInlineE, compFullTbl, InlineTbl.orElse, hop1ExtraTbl]
    cases hB : compBaseMFTbl ℓ X25519Pt w .spqrStateSplit with
    | none => simp only [reduceCtorEq, ↓reduceDIte]; exact hLoop.op .spqrStateSplit ga la hga
    | some _ =>
        have hF := hFull.op .spqrStateSplit ga la hga
        dsimp only [compFullEMFInst, compFullEMF, inlineE, withInlineE, compFullTbl, InlineTbl.orElse] at hF
        rwa [hB] at hF
  · have hEqOp : hop1ExtraTbl ℓ X25519Pt w o = compExtraTblInst ℓ X25519Pt w hWin o := by
      rw [compExtraTblInst_eq_orElse]; cases o with
      | spqrStateSplit => exact absurd rfl ho
      | _ => simp [hop1ExtraTbl, InlineTbl.orElse, atomicSpqrStateSplitTbl, atomicEncodeSessionRecordTbl]
    have hF := hFull.op o ga la hga
    dsimp only [hop1EMF, compFullEMFInst, compFullEMF, inlineE, withInlineE, compFullTbl, InlineTbl.orElse] at hF ⊢
    rwa [hEqOp]

private theorem compQW_renameM_b {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (qW : I.Tag → ℕ) {Γ Γ' : List (Ty S)} {t : Ty S}
    (ρ : ∀ ⦃u⦄, _root_.ReductionDsl.Var Γ u → _root_.ReductionDsl.Var Γ' u) (cm : Comp O I Γ t) :
    compQW qW (cm.renameM ρ) = compQW qW cm := by
  induction cm generalizing Γ' <;> simp [_root_.ReductionDsl.Comp.renameM, compQW, *]

private theorem compQW_liftE_zero_b {S : Sig} {O : Ops S} {ι₁ ι₂ : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} (I : Iface S T₁) (E : TEmbed T₁ T₂)
    (tbl : OpQTbl O T₂) (stbl : SampQTbl I T₂) (qW : (withOpQ I E tbl stbl).Tag → ℕ)
    (hZero : ∀ op, qW (.inl op) = 0) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    compQW qW (liftE I E tbl stbl e) = 0 := by
  induction e <;> (dsimp only [liftE, guardQ]; try split_ifs) <;>
    simp [compQW, _root_.ReductionDsl.Comp.wk1, _root_.ReductionDsl.Comp.wk2, compQW_renameM_b, *]

private theorem compQW_liftC_b {S : Sig} {O : Ops S} {ι₁ ι₂ : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} (I : Iface S T₁) (E : TEmbed T₁ T₂)
    (tbl : OpQTbl O T₂) (stbl : SampQTbl I T₂) (qW : (withOpQ I E tbl stbl).Tag → ℕ)
    (hZeroOp : ∀ op, qW (.inl op) = 0) (hZeroS : ∀ s, qW (.inr (.inl s)) = 0)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) :
    compQW qW (liftC I E tbl stbl cm) = compQW (fun g => qW (.inr (.inr g))) cm := by
  induction cm <;> (dsimp only [liftC]; try split_ifs) <;>
    simp [compQW, _root_.ReductionDsl.Comp.wk1, compQW_renameM_b, compQW_liftE_zero_b I E tbl stbl qW hZeroOp, *]

private theorem compQW_hop1_tight_b (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ) (hw0 : 0 < w) :
    let P_sat := cliAdapterHop1PureSat S ℓ b qStart w hw0
    compQW (@hop1TagQ S ℓ w hw0) P_sat.init = 0 ∧
    compQW (@hop1TagQ S ℓ w hw0) P_sat.handle ≤ 50 ∧
    compQW (@hop1TagQ S ℓ w hw0) P_sat.finish = 0 := by
  have hRe : ∀ {S' O} {ι : Type} {T : OracleSpec ι} {I : Iface S' T} (f : SampFn I) (qW : I.Tag → ℕ) {Γ t} (cm : Comp O I Γ t),
      compQW (I := reSampI I f) qW (reSampC f cm) = compQW qW cm := by
    intro _ _ _ _ _ f qW Γ t cm; induction cm <;> simp [reSampC, compQW, *]
  have hUn : ∀ {S' O₁ O₂} {ι : Type} {T : OracleSpec ι} {I : Iface S' T} (qW : I.Tag → ℕ) {Γ t} (cm : Comp (Ops.sum O₁ O₂) I Γ t)
      (h : CompOps IsInlOp cm), compQW qW (compUnInl cm h) = compQW qW cm := by
    intro _ _ _ _ _ _ qW Γ t cm h; induction cm with
    | ret _ | sample _ _ | query _ _ => rfl
    | bind _ _ i1 i2 => simp only [compUnInl, compQW]; rw [i1 h.1, i2 h.2]
    | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
        simp only [compUnInl, compQW]; rw [i1 h.2.1, i2 h.2.2]
    | iter _ _ _ i | findM _ _ _ i | anyM _ _ _ i | mapM _ _ _ i =>
        simp only [compUnInl, compQW]; rw [i h.2]
    | consumeFirstM _ _ _ _ i => simp only [compUnInl, compQW]; rw [i h.2.1]
    | foldM _ _ _ _ i => simp only [compUnInl, compQW]; rw [i h.2.2]
  have hInlR : ∀ {S' O} {ι : Type} {T : OracleSpec ι} (I₁ : Iface S' T) (Rt : RestQ S' T)
      (qW : (Computational.Proofs.ReductionDsl.OpQuery.Iface.addRest I₁ Rt).Tag → ℕ) {Γ t} (cm : Comp O I₁ Γ t),
      compQW qW (Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR I₁ Rt cm) = compQW (fun g => qW (.inl g)) cm := by
    intro _ _ _ _ I₁ Rt qW Γ t cm; induction cm <;> simp [Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR, compQW, *]
  have hMap : ∀ {S₁ S₂ O₁ O₂} {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} (hO : OpsHom S₁ S₂ O₁ O₂)
      (hI : IfaceHom S₁ S₂ I₁ I₂ hO.fSort hO.toDen) (qW : I₂.Tag → ℕ) {Γ t} (cm : Comp O₁ I₁ Γ t),
      compQW qW (mapComp hO hI cm) = compQW (fun g => qW (hI.fTag g)) cm := by
    intro _ _ _ O₂ _ _ _ I₂ hO hI qW Γ t cm
    have hCast : ∀ {Γ' t₁ t₂} (ht : t₁ = t₂) (c' : Comp O₂ I₂ Γ' t₁), compQW qW (castComp ht c') = compQW qW c' := by
      rintro _ _ _ rfl _; rfl
    induction cm <;> simp [mapComp, compQW, *]
  have hOfProg : ∀ (R_prog : Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.CliToModelAdapterProgHonest S ℓ x25519DecT x25519EncT),
      let P_sat := pureAdapterRedOf S ℓ (adapterBaseMP ℓ) w hw0
        (mapCostedReduction (adapterOpsHom ℓ x25519DecT x25519EncT)
          (adapterIfaceHom S ℓ X25519Pt) (adapterCodecHom S ℓ X25519Pt) R_prog)
      compQW (@hop1TagQ S ℓ w hw0) P_sat.init = compQW (fun _ => 1) R_prog.init ∧
      compQW (@hop1TagQ S ℓ w hw0) P_sat.handle = compQW (fun _ => 1) R_prog.handle ∧
      compQW (@hop1TagQ S ℓ w hw0) P_sat.finish = compQW (fun _ => 1) R_prog.finish := by
    intro R_prog
    let O_ad := atomicAdapterOps ℓ x25519DecT x25519EncT
    let I_e2e := _root_.CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt
    let R_at := mapCostedReduction (adapterOpsHom ℓ x25519DecT x25519EncT)
      (adapterIfaceHom S ℓ X25519Pt) (adapterCodecHom S ℓ X25519Pt) R_prog
    let I_r := e2eBhAdapterIfaceR S ℓ X25519Pt w hw0
    let Emb := modelE ℓ X25519Pt (BhG S ℓ)
    let Tbl := modelAdapterTbl (BhG S ℓ) (adapterBaseMP ℓ)
    let Rest := adapterRest ℓ X25519Pt (BhG S ℓ)
    have hStep : ∀ {Γ t} (cm : Comp O_ad I_e2e Γ t) (hOp),
        compQW (@hop1TagQ S ℓ w hw0) (compUnInl (Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR
          (withOpQ I_r Emb Tbl (noStbl I_r)) Rest (liftC I_r Emb Tbl (noStbl I_r)
            (reSampC (I := I_e2e) (atomicSampFn ℓ X25519Pt w hw0) cm))) hOp) =
        compQW (I := I_e2e) (fun _ => 1) cm := fun cm hOp =>
      (hUn _ _ hOp).trans ((hInlR _ _ _ _).trans ((compQW_liftC_b _ _ _ _ _ (fun _ => rfl) (fun _ => rfl) _).trans (hRe _ _ cm)))
    have hCastCtx : ∀ {Γ₁ Γ₂ t₁ t₂} (hΓ : Γ₁ = Γ₂) (ht : t₁ = t₂) (cm : Comp O_ad I_e2e Γ₁ t₁),
        compQW (I := I_e2e) (fun _ => 1) (castCompCtx hΓ ht cm) = compQW (I := I_e2e) (fun _ => 1) cm := by
      rintro _ _ _ _ rfl rfl _; rfl
    refine ⟨(hStep _ _).trans (by
        dsimp only [mapCostedReduction]
        exact hMap (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt) (fun _ => 1) R_prog.init), ?_,
      (hStep _ _).trans (by
        dsimp only [mapCostedReduction]
        exact hMap (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt) (fun _ => 1) R_prog.finish)⟩
    refine (hStep _ _).trans ?_
    dsimp only [R_at, mapCostedReduction]
    exact (hCastCtx _ _ _).trans
      (hMap (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt) (fun _ => 1) R_prog.handle)
  obtain ⟨hI, hH, hF⟩ := hOfProg (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT)
  refine ⟨hI.trans rfl, hH.trans_le ?_, hF.trans rfl⟩
  simp only [cliAdapterHop1Prog, cliToModelAdapterProg, cliAdapterHop1Handle,
    cliAdapterKiOrCtlArmHop1, cliAdapterSmDispatch, cliAdapterTrArm, cliAdapterChArm,
    cliAdapterDlArm, cliAdapterIjArm, adapterCrArm, cliQuery,
    Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface,
    CryptoVerification.E2E.Costed.e2eAdapterIface, compQW]
  omega

private theorem abstract_hop1_len_and_reloc (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : Hop1Red S ℓ w hwWin) (rc : RedCode)
    (hNs : NoSamples P_sat.init ∧ NoSamples P_sat.handle ∧ NoSamples P_sat.finish)
    (hLenC : compLen (hop1EMF ℓ w) (hop1EC S ℓ w hwWin hℓ) P_sat.init ≤ 300 ∧
      compLen (hop1EMF ℓ w) (hop1EC S ℓ w hwWin hℓ) P_sat.handle ≤ 76000 ∧
      compLen (hop1EMF ℓ w) (hop1EC S ℓ w hwWin hℓ) P_sat.finish ≤ 50)
    (hCaps :
      (rc.init.pre.length + rc.init.suf.length ≤ 39 ∧
        wideSum (2 ^ 27) rc.init.pre + wideSum (2 ^ 27) rc.init.suf ≤ 780 ∧
        (∀ k ∈ rc.init.offs, k ≤ 2 ^ 27) ∧ rc.init.dst + compReq (hop1EMF ℓ w) (hop1EC S ℓ w hwWin hℓ) P_sat.init ≤ 2 ^ 27) ∧
      (rc.step.pre.length + rc.step.suf.length ≤ 15266 ∧
        wideSum (2 ^ 27) rc.step.pre + wideSum (2 ^ 27) rc.step.suf ≤ 390 ∧
        (∀ k ∈ rc.step.offs, k ≤ 2 ^ 27) ∧ rc.step.dst + compReq (hop1EMF ℓ w) (hop1EC S ℓ w hwWin hℓ) P_sat.handle ≤ 2 ^ 27) ∧
      (rc.fin.pre.length + rc.fin.suf.length ≤ 63 ∧
        wideSum (2 ^ 27) rc.fin.pre + wideSum (2 ^ 27) rc.fin.suf ≤ 390 ∧
        (∀ k ∈ rc.fin.offs, k ≤ 2 ^ 27) ∧ rc.fin.dst + compReq (hop1EMF ℓ w) (hop1EC S ℓ w hwWin hℓ) P_sat.finish ≤ 2 ^ 27))
    (hWts : compOpW hop1OpW P_sat.init + compOpW hop1OpW P_sat.handle + compOpW hop1OpW P_sat.finish ≤ 26000 ∧
      compLitW P_sat.init + compLitW P_sat.handle + compLitW P_sat.finish ≤ 5000)
    (hQW : compQW (@hop1TagQ S ℓ w (hwPos hwWin)) P_sat.init = 0 ∧
      compQW (@hop1TagQ S ℓ w (hwPos hwWin)) P_sat.handle ≤ 50 ∧
      compQW (@hop1TagQ S ℓ w (hwPos hwWin)) P_sat.finish = 0) :
    let R := withKindFuels (compileRedB 35 w (hop1EMF ℓ w) (hop1EC S ℓ w hwWin hℓ) P_sat rc)
      [hop1KFuel0 S ℓ b qStart (sessionIOBound ℓ qep n), hop1KFuel1 (sessionIOBound ℓ qep n)]
    relocTransducer1BitsTight R ≤ 126500000 ∧
    R.initP.length ≤ 340 ∧ R.handleP.length ≤ 91267 ∧ R.finishP.length ≤ 114 ∧
    R.initP.length + R.handleP.length + R.finishP.length ≤ 91721 := by
  intro R
  let hw0 := hwPos hwWin; let qcSpec := Hop1QC S ℓ w hwWin hℓ
  let E := hop1EMF ℓ w; let sc := adapterSampCodeR S ℓ w hw0; let EC := hop1EC S ℓ w hwWin hℓ
  have hw27 : w ≤ 2 ^ 27 := hwWin.2.trans (by norm_num)
  have hEW := hop1EMF_extWOp_27 ℓ w hwWin.1 hwWin.2 hℓ
  have hQW27 := cliHop1QueryCodeTotal_queryW_27 S hwWin hℓ
  obtain ⟨⟨hIL, hIW, hIO, hID⟩, ⟨hSL, hSW, hSO, hSD⟩, ⟨hFL, hFW, hFO, hFD⟩⟩ := hCaps
  obtain ⟨hLI, pIBits⟩ := compilePhase_len_and_bits16_le_27 E sc qcSpec.qc hw27 hEW hQW27
    rc.init P_sat.init hNs.1 hIL hIW hIO hID hLenC.1 (by norm_num)
  obtain ⟨hLH, pHBits⟩ := compilePhase_len_and_bits16_le_27 E sc qcSpec.qc hw27 hEW hQW27
    rc.step P_sat.handle hNs.2.1 hSL hSW hSO hSD hLenC.2.1 (by norm_num)
  obtain ⟨hLF, pFBits⟩ := compilePhase_len_and_bits16_le_27 E sc qcSpec.qc hw27 hEW hQW27
    rc.fin P_sat.finish hNs.2.2 hFL hFW hFO hFD hLenC.2.2 (by norm_num)
  have hDesc : R.descBits ≤ 9388312 := by
    change ramProgramBits (compilePhase w E (concreteExtCodeC sc qcSpec.qc) rc.init P_sat.init) +
      ramProgramBits (compilePhase w E (concreteExtCodeC sc qcSpec.qc) rc.step P_sat.handle) +
      ramProgramBits (compilePhase w E (concreteExtCodeC sc qcSpec.qc) rc.fin P_sat.finish) ≤ 9388312
    omega
  have hE := plainExt_hop1EMF_b ℓ w hwWin
  have hS_gen : ∀ s, PlainGen (sc.gS s) := fun s => plainGen_atomicSampCodeR hw0 rfl s
  have hQ_ok := queryCountsOK_cliHop1QueryCodeTotal_b S ℓ w hw0 (hwFour hwWin) (18 * ℓ + 2 ^ 26)
  have hPhaseB : ∀ {Γ t} (pc : PhaseCode) (cm : Comp (atomicPureOps ℓ X25519Pt) (Hop1J S ℓ w hwWin) Γ t),
      4929 * progQueryCount (compilePhase w E EC pc cm) + 1409 * progHaltCount (compilePhase w E EC pc cm) ≤
        4929 * (pc.pre.length + pc.suf.length) + 6338 * compQW (@hop1TagQ S ℓ w hw0) cm + 1409 := by
    intro Γ t pc cm
    obtain ⟨cQ, cH, _⟩ := compileComp_concreteExtCodeC_counts w E hE sc hS_gen qcSpec.qc _ _ _ hQ_ok cm pc.offs pc.dst pc.pre.length
    have hPre := advQH_sum_le_length 0 pc.pre; have hSuf := advQH_sum_le_length 0 pc.suf
    rw [advQuerySitesAux_length_eq_progQueryCount, advHaltSitesAux_length_eq_progHaltCount] at hPre hSuf
    unfold compilePhase phaseProg; simp only [progQueryCount_append, progHaltCount_append]
    have hhq : progQueryCount [RAMInstr.halt (r := numRegs) pc.ptr pc.len] = 0 := rfl
    have hhh : progHaltCount [RAMInstr.halt (r := numRegs) pc.ptr pc.len] = 1 := rfl
    change progQueryCount (compileComp w E EC cm pc.offs pc.dst pc.pre.length) ≤ _ at cQ
    change progHaltCount (compileComp w E EC cm pc.offs pc.dst pc.pre.length) ≤ _ at cH
    omega
  have hPI := hPhaseB rc.init P_sat.init; have hPH := hPhaseB rc.step P_sat.handle; have hPF := hPhaseB rc.fin P_sat.finish
  have hRel := relocTransducer1BitsTight_eq R
  simp only [advQuerySitesAux_length_eq_progQueryCount, advHaltSitesAux_length_eq_progHaltCount] at hRel
  change 4929 * progQueryCount R.initP + 1409 * progHaltCount R.initP ≤ _ at hPI
  change 4929 * progQueryCount R.handleP + 1409 * progHaltCount R.handleP ≤ _ at hPH
  change 4929 * progQueryCount R.finishP + 1409 * progHaltCount R.finishP ≤ _ at hPF
  change R.initP.length ≤ 340 at hLI; change R.handleP.length ≤ 91267 at hLH; change R.finishP.length ≤ 114 at hLF
  exact ⟨by omega, hLI, hLH, hLF, by omega⟩

private theorem compLen_hop1_le_ec {S : Setup} {ℓ w : ℕ} (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    {Γ : List (Ty (atomicSig ℓ X25519Pt))} {t : Ty (atomicSig ℓ X25519Pt)}
    (cm : Comp (atomicPureOps ℓ X25519Pt) (Hop1J S ℓ w hwWin) Γ t)
    (hNs : NoSamples cm) (hQ : QueriesIn (@hop1ActiveTag S ℓ w (hwPos hwWin)) cm) :
    compLen (hop1EMF ℓ w) (hop1EC S ℓ w hwWin hℓ) cm ≤ tightCompLen hop1OpLen hop1TagLen cm :=
  compLen_hop1_le hwWin hℓ (adapterSampCodeR S ℓ w (hwPos hwWin)) cm hNs hQ

private theorem add3_le_of_eq {a b c a' b' c' B : ℕ}
    (ha : a = a') (hb : b = b') (hc : c = c') (h : a' + b' + c' ≤ B) : a + b + c ≤ B := by omega

section TightMetricsIrred
attribute [local irreducible] cliAdapterHop1PureSat

private theorem hndlHop1Base_tight_metrics (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hq192 : qStart < 2 ^ 192) :
    let P_sat := cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin)
    let E := hop1EMF ℓ w; let EC := hop1EC S ℓ w hwWin hℓ
    (NoSamples P_sat.init ∧ NoSamples P_sat.handle ∧ NoSamples P_sat.finish) ∧
    (compLen E EC P_sat.init ≤ 300 ∧ compLen E EC P_sat.handle ≤ 76000 ∧ compLen E EC P_sat.finish ≤ 50) ∧
    compNodes P_sat.init + compNodes P_sat.handle + compNodes P_sat.finish ≤ 100000 ∧
    (compOpW hop1OpW P_sat.init + compOpW hop1OpW P_sat.handle + compOpW hop1OpW P_sat.finish ≤ 26000 ∧
      compLitW P_sat.init + compLitW P_sat.handle + compLitW P_sat.finish ≤ 5000) := by
  intro P_sat E EC
  obtain ⟨⟨nsI, nsH, nsF⟩, ⟨tlI, tlH, tlF⟩, ⟨owI, owH, owF⟩, ⟨lwI, lwH, lwF⟩, _⟩ :=
    cliAdapterHop1PureSat_tight_eq S ℓ b qStart w (hwPos hwWin)
  obtain ⟨pLenI, pLenH, pLenF, pOpW, pLitW⟩ := cliAdapterHop1Prog_tight_bounds hS ℓ b hq192
  obtain ⟨hUI, hUH, hUF⟩ := cliAdapterHop1PureSat_queriesIn_active S ℓ b qStart w (hwPos hwWin)
  obtain ⟨_, hNodes, _⟩ := cliAdapterHop1PureSat_static_bounds hS ℓ b (hwPos hwWin) hq192
  have hStep : ∀ {Γ t} (cm : Comp (atomicPureOps ℓ X25519Pt) (Hop1J S ℓ w hwWin) Γ t)
      {m B : ℕ}, NoSamples cm → QueriesIn (@hop1ActiveTag S ℓ w (hwPos hwWin)) cm →
      tightCompLen hop1OpLen hop1TagLen cm = m → m ≤ B → compLen E EC cm ≤ B := fun {_ _} cm {_ _} hNs hQ hEq hLe =>
    (compLen_hop1_le_ec hwWin hℓ cm hNs hQ).trans (hEq.trans_le hLe)
  exact ⟨⟨nsI, nsH, nsF⟩,
    ⟨hStep P_sat.init nsI hUI tlI pLenI, hStep P_sat.handle nsH hUH tlH pLenH, hStep P_sat.finish nsF hUF tlF pLenF⟩,
    hNodes, ⟨add3_le_of_eq owI owH owF pOpW, add3_le_of_eq lwI lwH lwF pLitW⟩⟩

end TightMetricsIrred

public section

/-- Sharp `relocTransducer1BitsTight ≤ 126,500,000` and exact phase lengths for
`cliHop1Transducer ... (hndlHop1BaseResidual ...)`. -/
theorem hndlHop1Base_relocBitsTight_le (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    let H := hndlHop1BaseResidual S ℓ qep b qStart qs w n hwWin hS hℓ hW
    let R := cliHop1Transducer S ℓ qep b qStart qs w n hwWin (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ) H
    relocTransducer1BitsTight R ≤ 126500000 ∧
    R.initP.length ≤ 340 ∧ R.handleP.length ≤ 91267 ∧ R.finishP.length ≤ 114 ∧
    R.initP.length + R.handleP.length + R.finishP.length ≤ 91721 := by
  intro H R
  have hw0 := hwPos hwWin
  let P_sat := cliAdapterHop1PureSat S ℓ b qStart w hw0
  obtain ⟨_, hq192, _, _⟩ := qStart_and_width_bounds hwWin hℓ hW
  obtain ⟨hNs, hLenC, hNodes, hWts⟩ := hndlHop1Base_tight_metrics S ℓ b qStart w hwWin hS hℓ hq192
  have hCaps := baseRC_of_caps27 S ℓ qep b qStart (hop1QDR qStart qs) w n hwWin hℓ
    (hop1WidthCore_of_ramWidthOK hwWin hW) P_sat hNodes
    (hLenC.1.trans (by norm_num)) (hLenC.2.1.trans (by norm_num)) (hLenC.2.2.trans (by norm_num))
  exact abstract_hop1_len_and_reloc S ℓ qep b qStart w n hwWin hℓ P_sat H.w0.rc hNs hLenC hCaps hWts
    (compQW_hop1_tight_b S ℓ b qStart w hw0)

end

end TightReloc

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Base
