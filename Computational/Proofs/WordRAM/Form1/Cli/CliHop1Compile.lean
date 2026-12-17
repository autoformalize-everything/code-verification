/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`CliHop1AdapterMPrimLink` in statements)
public import Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge
-- proof-setup: allow-public-import (`CliHop1PhaseResidual`, `CompiledCliHop1ForNative` in statements)
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst
-- proof-setup: allow-public-import (`Hop1WidthCore` in statements)
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis
-- proof-setup: allow-public-import (`cliHop1QueryCodecSpecTotal` in statements)
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal
-- proof-setup: allow-public-import (`wideSum` in `cliHop1PhaseResidual_of_ramWidthOK_rc_caps27`)
public import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.E2E.Dsl.AtomicLiftDefs
import Computational.Proofs.E2E.Dsl.CliAdapterCosted
import Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.Auto.PostTouched
import Computational.Proofs.WordRAM.Compile.Auto.StaticCaps
import Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport
import Computational.Proofs.WordRAM.Form1.AutoV3.TotalPhase
import Computational.Proofs.WordRAM.Compile.CanonLoops
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.DescBits
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched
import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.GenOKCAt
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Native.DesSlope
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqPhaseCodecAt
import Computational.Proofs.WordRAM.Native.SessQuerySer

/-! # Unconditional Stage-B Native Compilation of the Hop-1 CLI Adapter (`CliHop1Compile`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits OracleRangeCodec RAMCfg RAMInstr RAMMacros
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow
  ShortAnsAt ansBudgetSum natFieldBits nativeWire ramCanonQueriesWhere ramQueryIOK ramRunPhase
  ramTime ramTime0 ramTimeK runnerIOK stepFuel)
open _root_.MainSecurity.BitCodec (encode)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open CryptoVerification.E2E (bhKindCounts bhQueryKind cliGameSmSpec e2eBhAdapterCodec
  e2eBhAdapterIface)
open CryptoVerification.E2E.Abstract (BhCliGA BhGA MPrimGA cliAdapterStepCostMin cliGameAnsBudget
  mprimAnsBudget sessionGameAnsBound sessionIOBound)
open CryptoVerification.E2E.RAM (BhCliG BhG ModelPrimArgs adapterWire)
open _root_.ReductionDsl (Comp CostedReduction Env Iface Ops Sig Ty atomicAdapterOps atomicPureOps
  atomicSig)
open Computational.Proofs.E2E.Dsl.AtomicLiftDefs (adapterIfaceHom adapterOpsHom mapComp
  mapCostedReduction)
open Computational.Proofs.E2E.Dsl.CliAdapterCosted (cliAdapterChArm cliAdapterDlArm
  cliAdapterIjArm cliAdapterTrArm finish_cost_cliToModelAdapterProg init_cost_cliToModelAdapterProg)
open Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs (cliQuery)
open Computational.Proofs.E2E.Dsl.TablesHonest (adapterCrArm)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR liftC withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (adapterRest)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelAdapterTbl modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.Auto.PostTouched (compFitsW_congr_enc compXB_congr_EC
  desSerOKG_congr_pc_prog desSerOKG_mono_rel desSerOK_congr_pc_prog genCanonCF_congr_EC
  touched_where_congr_pc_prog)
open Computational.Proofs.WordRAM.Compile.Auto.StaticCaps (inlR_simple_queries liftC_simple_queries
  reSampC_simple_queries)
open Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport (castCompCtx_eq_self compOps_mono
  compUnInl_simple_queries mapComp_simple_queries)
open Computational.Proofs.WordRAM.Form1.AutoV3.TotalPhase (TotalGenOKCF compFinishPC_desSerOKG_at
  compFinishPC_touched_where_at compInitPC_desSerOK_at compInitPC_touched_where_at
  desSerOKG_totalGenOKCF_halts_wireIso simpleComp_totalGenOKCF)
open Computational.Proofs.WordRAM.Compile.CanonLoops (concreteCompileComp_canonOn_on
  concreteLoopCanonOK)
open Computational.Proofs.WordRAM.Compile.CanonQueries (GenCanonCF WireQDom
  asmCompileComp_canonAtOn_on ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso
  ramPhaseCanonQueriesWhere_of_desSerOK_wireIso)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes fmax wideBits wideBits_le wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (PCCaps)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (desSerOKG_of_V)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK PhaseCode RedCode compilePhase
  phaseFuel phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG desSerOKG_of_desSerOK)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.DescBits (natFieldBits_mono natFieldBits_two_pow)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (SampL SampR asmExtCodeC
  compReq_concreteExtCodeC_le_nodes concreteCompMapCfmCode concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs regFp regHp wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono rN)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (InOK LayoutOK stStoreCode)
open Computational.Proofs.WordRAM.Compile.ReSamp (compOps_reSampC reSampC)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (ramPhaseHaltsAt_to_ramPhaseHaltsStepAt
  ramRunHaltsAt_mono_post)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_L atomicSampCodeR_R
  atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds (adapterBaseMP)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst (CliHop1PhaseResidual
  CliHop1PhaseResidualOKOf CliHop1PhaseWitness Hop1StepRelCanon adapterCompileIfaceR
  adapterSampCodeR adapterWireIsoR cliAdapterHop1PureSat cliAdapterHop1PureSat_exact_metrics
  cliAdapterHop1PureSat_queriesIn_active cliAdapterHop1PureSat_static_bounds cliHop1Transducer
  e2eBhAdapterCodecSat e2eBhAdapterIfaceR hop1ActiveTag hop1EMF hop1EMF_extBounds_193
  hop1EMF_extOKOn hop1KFuel0 hop1KFuel1 hop1OnlyBhQBufOK hop1PureOpOK
  hop1_split_cost_le_two_stepCostMin pureAdapterRedOf redOps_isInl_cliAdapterHop1Atomic
  withAdapterCodecSat)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis (Hop1Reach Hop1WidthCore cliNatTSS
  hop1DomPred hop1KindMatchDomPred hop1Reach_init hop1Reach_step hop1WidthCore_of_ramWidthOK
  hop1_compFitsW_finish hop1_compFitsW_handle hop1_compFitsW_init hop1_compXB_finish
  hop1_compXB_handle hop1_compXB_init hop1_exactX_finish_le hop1_exactX_init_le hop1_resp_bits_le
  hop1_resp_bits_le_ansBound hop1_resp_bits_le_cliBudget hop1_step_budget_kind0
  hop1_step_budget_kind1 hop1_wireQDom_finish hop1_wireQDom_handle_kindMatch hop1_wireQDom_init)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal (SimpleComp
  cliHop1AnsPred_bounds cliHop1QueryCodeTotal cliHop1QueryCodeTotal_canonOn_inst
  cliHop1QueryCodeTotal_okOnHT_inst cliHop1QueryCodeTotal_totalOn_inst
  cliHop1QueryCodeTotal_xq_bounds cliHop1QueryCodecSpecTotal)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched (cliHandlePC cliHandlePC_touched_where_at
  cliHandle_dsStep_strong_at cliHop1AnsPred cliRespPairSer cliRespPairSer_tS_le
  compileComp_hop1_okAt_onOHT compileComp_hop1_okOnHT compilePhase_compOKGHT_of_genOKCFHT
  compilePhase_compOKGHT_of_genOKCHT hop1WireShortAns shortAnsNonemptyAt_hop1_uncond touched_wireIso)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (cliAdapterHop1Atomic
  cliAdapterHop1Handle cliAdapterHop1Prog cliAdapterKiOrCtlArmHop1 cliAdapterSmDispatch)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (bhAnsBudgetTight)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (bhQueryDesCode_length
  bhQueryDesLen bhQueryTD bhQueryTD_mono bhRespPairSer_len_le boolLayA boolLayA_layEnc
  boolLayA_layMaxK boolLayA_layOK boolLayA_noList boolLayA_phaseDesLen boolSerA boolSerA_bits
  boolSerA_time compFinishPC compHandlePC compHandlePC_size_wide compInitPC natSerSufS_length
  pairQLoadCode_length pcCaps_of_bhPhase_wide sp_boolSerA sp_unitSerA unitLayA unitLayA_layMaxK
  unitLayA_noList unitLayA_phaseDesLen unitSerA)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
  (compLen_concreteExtCodeC_le_nodes_size_on)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compNatFB compNatHB
  compNat_inOK compNat_layoutOK_of_req_le two_pow_28_le_sessionIOBound)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp compUnInl)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)
open Computational.Proofs.WordRAM.Form1.KindFuel (le_stepFuel)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (RAMPhaseHaltsAt)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Native.DesSlope (layConst laySlope ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (natFinishPC natFinishPC_size_wide natInitPC
  natInitPC_size_wide pcCaps_of_init_wide pcCaps_of_step_wide)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInv2Kind NatInvAt NatWidthAt hp2Kind
  hp2Kind_mono hp2Kind_step_nonzero hp2Kind_step_zero hp2Kind_zero natDesSerOK_finishVR_at)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc)

local notation "AtS" ℓ:max => atomicSig ℓ X25519Pt
local notation "AtO" ℓ:max => atomicPureOps ℓ X25519Pt
local notation "sEncA" ℓ:max => @sEnc (atomicSig ℓ X25519Pt) _
local notation "AIf" S:max ℓ:max w:max h:max => adapterCompileIfaceR S ℓ w h
local notation "AIfW" S:max ℓ:max w:max hw:max => adapterCompileIfaceR S ℓ w (hwPos hw)
local notation "SatC" S:max ℓ:max w:max => e2eBhAdapterCodecSat S ℓ X25519Pt w
local notation "PSatW" S:max ℓ:max b:max q:max w:max hw:max => cliAdapterHop1PureSat S ℓ b q w (hwPos hw)
local notation "HProg" S:max ℓ:max b:max q:max => cliAdapterHop1Prog S ℓ b q x25519DecT x25519EncT
local notation "QSpec" S:max ℓ:max w:max hw:max hℓ:max => cliHop1QueryCodecSpecTotal S ℓ w hw hℓ
local notation "qDRSum" q:max qs:max => ∑ k ∈ Finset.range q, qs k

local notation "Hop1Red" S:max ℓ:max w:max hw:max =>
  CostedReduction (AtO ℓ) (AIfW S ℓ w hw) (BhCliG S ℓ) (SatC S ℓ w) Ty.unit Ty.unit Ty.bool Ty.bool

private noncomputable abbrev hop1EC (S : Setup) (ℓ w : ℕ) (hwWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) :=
  concreteExtCodeC (O := AtO ℓ) (adapterSampCodeR S ℓ w (hwPos hwWin)) (QSpec S ℓ w hwWin hℓ).qc

private abbrev hop1W (S : Setup) (ℓ : ℕ) := MPrimGA ℓ X25519Pt + BhGA S ℓ

private noncomputable abbrev hop1AnsW (S : Setup) (ℓ : ℕ) :=
  ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
    (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)

/-! ## §1. Structural `SimpleComp` & `.queries` Transfer to `cliAdapterHop1PureSat` -/

section SimpleAndQueries

private theorem pureAdapterRedOf_simple_queries (S : Setup) (ℓ : ℕ)
    (MP₀ : ModelPrimArgs ℓ X25519Pt) (w : ℕ) (hw0 : 0 < w)
    (R_orig : CostedReduction (atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT)
      (e2eBhAdapterIface S ℓ X25519Pt) (BhCliG S ℓ)
      (e2eBhAdapterCodec S ℓ X25519Pt) .unit .unit .bool .bool)
    (hSimp : SimpleComp R_orig.init ∧ SimpleComp R_orig.handle ∧ SimpleComp R_orig.finish)
    (hOp : RedOps IsInlOp R_orig) :
    let P_sat := withAdapterCodecSat w (pureAdapterRedOf S ℓ MP₀ w hw0 R_orig)
    SimpleComp P_sat.init ∧ SimpleComp P_sat.handle ∧ SimpleComp P_sat.finish ∧
    P_sat.init.queries (fun _ => 1) (fun _ => 0) =
      R_orig.init.queries (fun _ => 1) (fun _ => 0) ∧
    P_sat.handle.queries (fun _ => 1) (fun _ => 0) =
      R_orig.handle.queries (fun _ => 1) (fun _ => 0) ∧
    P_sat.finish.queries (fun _ => 1) (fun _ => 0) =
      R_orig.finish.queries (fun _ => 1) (fun _ => 0) := by
  intro P_sat
  let I_r := e2eBhAdapterIfaceR S ℓ X25519Pt w hw0
  let Emb := modelE ℓ X25519Pt (BhG S ℓ); let Tbl := modelAdapterTbl (BhG S ℓ) MP₀
  let Rt := adapterRest ℓ X25519Pt (BhG S ℓ)
  have hTbl : ∀ o, IsInlOp o → Tbl o = none := by rintro (_ | _) h <;> [rfl; exact nomatch h]
  have hP : ∀ {Γ t} (c : Comp (atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT)
      (e2eBhAdapterIface S ℓ X25519Pt) Γ t) (hS : SimpleComp c) (hO : CompOps IsInlOp c)
      (hp : CompOps IsInlOp (Comp.inlR (withOpQ I_r Emb Tbl (noStbl I_r)) Rt (liftC I_r Emb Tbl
        (noStbl I_r) (reSampC (I := e2eBhAdapterIface S ℓ X25519Pt)
          (atomicSampFn ℓ X25519Pt w hw0) c)))),
      SimpleComp (compUnInl _ hp) ∧
      (compUnInl _ hp).queries (fun _ => 1) (fun _ => 0) = c.queries (fun _ => 1) (fun _ => 0) := by
    intro _ _ c hS hO hp
    obtain ⟨sR, qR⟩ := reSampC_simple_queries c hS
    obtain ⟨sL, qL⟩ := liftC_simple_queries (I := I_r) Emb Tbl (noStbl I_r) _ sR
      (compOps_mono hTbl _ ((compOps_reSampC _ _ c).2 hO))
    obtain ⟨sI, qI⟩ := inlR_simple_queries (withOpQ I_r Emb Tbl (noStbl I_r)) Rt _ sL
    obtain ⟨sU, qU⟩ := compUnInl_simple_queries _ hp sI
    exact ⟨sU, qU.trans (qI.trans (qL.trans qR))⟩
  obtain ⟨sI, qI⟩ := hP R_orig.init hSimp.1 hOp.1 _
  obtain ⟨sH, qH⟩ := hP R_orig.handle hSimp.2.1 hOp.2.1 _
  obtain ⟨sF, qF⟩ := hP R_orig.finish hSimp.2.2 hOp.2.2 _
  exact ⟨sI, sH, sF, qI, qH, qF⟩

theorem cliAdapterHop1PureSat_simple_and_queries (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w) :
    let P_sat := cliAdapterHop1PureSat S ℓ b qStart w hw0
    SimpleComp P_sat.init ∧
    SimpleComp P_sat.handle ∧
    SimpleComp P_sat.finish ∧
    P_sat.init.queries (fun _ => 1) (fun _ => 0) = 0 ∧
    P_sat.handle.queries (fun _ => 1) (fun _ => 0) = 1 ∧
    P_sat.finish.queries (fun _ => 1) (fun _ => 0) = 0 := by
  intro P_sat
  let R_prog := cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT
  have hProgSimp : SimpleComp R_prog.init ∧ SimpleComp R_prog.handle ∧ SimpleComp R_prog.finish := by
    refine ⟨trivial, ?_, trivial⟩
    simp only [R_prog, cliAdapterHop1Prog, cliAdapterHop1Handle, cliAdapterKiOrCtlArmHop1,
      cliAdapterSmDispatch, cliAdapterTrArm, cliAdapterChArm, cliAdapterDlArm, cliAdapterIjArm,
      adapterCrArm, cliQuery, SimpleComp, Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.SimpleComp,
      and_self]
  have hProgQH : R_prog.handle.queries (fun _ => 1) (fun _ => 0) = 1 := by
    dsimp only [R_prog, cliAdapterHop1Prog, cliAdapterHop1Handle, cliAdapterKiOrCtlArmHop1,
      cliAdapterSmDispatch, cliAdapterTrArm, cliAdapterChArm, cliAdapterDlArm, cliAdapterIjArm,
      adapterCrArm, cliQuery, Comp.queries]; decide
  let H := adapterOpsHom ℓ x25519DecT x25519EncT
  let HI := adapterIfaceHom S ℓ X25519Pt
  have hAtI : (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT).init =
      mapComp H HI R_prog.init := rfl
  have hAtH : (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT).handle =
      mapComp H HI R_prog.handle := by
    dsimp only [cliAdapterHop1Atomic, mapCostedReduction]; exact castCompCtx_eq_self _ _ _
  have hAtF : (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT).finish =
      mapComp H HI R_prog.finish := rfl
  obtain ⟨smI, qmI⟩ := mapComp_simple_queries H HI R_prog.init hProgSimp.1
  obtain ⟨smH, qmH⟩ := mapComp_simple_queries H HI R_prog.handle hProgSimp.2.1
  obtain ⟨smF, qmF⟩ := mapComp_simple_queries H HI R_prog.finish hProgSimp.2.2
  obtain ⟨sI, sH, sF, qI, qH, qF⟩ := pureAdapterRedOf_simple_queries S ℓ (adapterBaseMP ℓ) w hw0
    (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT)
    ⟨by rw [hAtI]; exact smI, by rw [hAtH]; exact smH, by rw [hAtF]; exact smF⟩
    (redOps_isInl_cliAdapterHop1Atomic S ℓ b qStart)
  exact ⟨sI, sH, sF,
    qI.trans ((congrArg (Comp.queries (fun _ => 1) (fun _ => 0)) hAtI).trans qmI),
    qH.trans ((congrArg (Comp.queries (fun _ => 1) (fun _ => 0)) hAtH).trans (qmH.trans hProgQH)),
    qF.trans ((congrArg (Comp.queries (fun _ => 1) (fun _ => 0)) hAtF).trans qmF)⟩

end SimpleAndQueries

/-! ## §2. Concrete `cliHop1RC`, `PCCaps (2 ^ 193) 16384`, `LayoutOK`, & Heap Ceiling Bounds -/

section ConcreteRCAndHeap

/-- Abstract Hop-1 `RedCode` framing parameterized over an abstract `P_sat`. -/
noncomputable def cliHop1RC_of (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : Hop1Red S ℓ w hwWin) : RedCode :=
  let hw0 := hwPos hwWin; let E := hop1EMF ℓ w; let EC := hop1EC S ℓ w hwWin hℓ
  let nIO := sessionIOBound ℓ qep n; let FB := compNatFB nIO; let HB := compNatHB nIO
  { init := compInitPC ℓ w X25519Pt hw0 FB HB (3 + compReq E EC P_sat.init) 50000
      (compLen E EC P_sat.init) (w + 25) 10 3
    step := cliHandlePC S ℓ w X25519Pt (hwFour hwWin) FB (3 + compReq E EC P_sat.handle)
      (hop1KFuel0 S ℓ b qStart nIO + hop1KFuel1 nIO) (compLen E EC P_sat.handle)
      (bhQueryTD w n) (cliNatTSS ℓ) 3
    fin := compFinishPC ℓ w X25519Pt hw0 FB (3 + compReq E EC P_sat.finish) 5000
      (compLen E EC P_sat.finish) (w + 50) 23 3 }

/-- Concrete Hop-1 `RedCode` framing on `cliAdapterHop1PureSat`. -/
noncomputable def cliHop1RC (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) : RedCode :=
  cliHop1RC_of S ℓ qep b qStart w n hwWin hℓ (PSatW S ℓ b qStart w hwWin)

section ConcreteRCPrivate
variable (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart qDR w n : ℕ)
  (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (P_sat : Hop1Red S ℓ w hwWin)
include S ℓ qep b qStart w n hwWin hℓ P_sat

private theorem cliHop1_base_req_bounds
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR) :
    let E := hop1EMF ℓ w; let EC := hop1EC S ℓ w hwWin hℓ; let nIO := sessionIOBound ℓ qep n
    9 * ℓ + 2 ≤ 2 ^ 193 ∧ compNatFB nIO ≤ 2 ^ 193 ∧ compNatHB nIO ≤ 2 ^ 193 ∧
    compReq E EC P_sat.init ≤ 7 * compNodes P_sat.init ∧
    compReq E EC P_sat.handle ≤ 7 * compNodes P_sat.handle ∧
    compReq E EC P_sat.finish ≤ 7 * compNodes P_sat.finish := by
  intro E EC nIO
  have h9ell : 9 * ℓ + 2 ≤ 2 ^ 193 := by have : 9 * 10 ^ 6 + 2 ≤ (2 : ℕ) ^ 193 := (by norm_num); omega
  have hnIO_lt : nIO < 2 ^ 192 :=
    lt_of_lt_of_le hWC.2.2 (Nat.pow_le_pow_right (by decide) (by have := hwWin.2; omega))
  have h2 : (2 : ℕ) ^ 192 + 2 ^ 192 = 2 ^ 193 := by norm_num
  have hFB193 : compNatFB nIO ≤ 2 ^ 193 := by
    dsimp only [compNatFB]; have : (8 : ℕ) < 2 ^ 192 := (by norm_num); omega
  have hHB193 : compNatHB nIO ≤ 2 ^ 193 := by
    dsimp only [compNatHB]; have : (756000016 : ℕ) < 2 ^ 192 := (by norm_num); omega
  obtain ⟨hER, _, _⟩ := hop1EMF_extBounds_193 ℓ w hwWin.1 hwWin.2 h9ell
  have hscR : SampR 7 (adapterSampCodeR S ℓ w (hwPos hwWin)) :=
    atomicSampCodeR_R (hwPos hwWin) (by decide) rfl
  have hR := fun {Γ t} (c : Comp _ _ Γ t) =>
    compReq_concreteExtCodeC_le_nodes E (adapterSampCodeR S ℓ w (hwPos hwWin))
      (QSpec S ℓ w hwWin hℓ).qc (le_refl 7) hER hscR (QSpec S ℓ w hwWin hℓ).qc_r c
  exact ⟨h9ell, hFB193, hHB193, hR P_sat.init, hR P_sat.handle, hR P_sat.finish⟩

private theorem cliHop1RC_of_size_wide (N₀ : ℕ) (h512 : 512 ≤ N₀) (hwN : w ≤ N₀)
    (hLI : compLen (hop1EMF ℓ w) (hop1EC S ℓ w hwWin hℓ) P_sat.init + 40 ≤ N₀)
    (hLH : compLen (hop1EMF ℓ w) (hop1EC S ℓ w hwWin hℓ) P_sat.handle + 15270 ≤ N₀)
    (hLF : compLen (hop1EMF ℓ w) (hop1EC S ℓ w hwWin hℓ) P_sat.finish + 70 ≤ N₀) :
    let nIO := sessionIOBound ℓ qep n
    let rc := cliHop1RC_of S ℓ qep b qStart w n hwWin hℓ P_sat
    (rc.init.pre.length + rc.init.suf.length ≤ 39 ∧
      wideSum N₀ rc.init.pre + wideSum N₀ rc.init.suf =
        wideBits N₀ (RAMInstr.const regHp (compNatHB nIO)) +
          wideBits N₀ (RAMInstr.const regFp (compNatFB nIO)) ∧
      ∀ k ∈ rc.init.offs, k ≤ 2) ∧
    (rc.step.pre.length + rc.step.suf.length ≤ 15266 ∧
      wideSum N₀ rc.step.pre + wideSum N₀ rc.step.suf =
        3 * wideBits N₀ (RAMInstr.const rN (8 * ℓ)) +
          wideBits N₀ (RAMInstr.const regFp (compNatFB nIO)) ∧
      ∀ k ∈ rc.step.offs, k ≤ 2) ∧
    (rc.fin.pre.length + rc.fin.suf.length ≤ 63 ∧
      wideSum N₀ rc.fin.pre + wideSum N₀ rc.fin.suf =
        wideBits N₀ (RAMInstr.const regFp (compNatFB nIO)) ∧
      ∀ k ∈ rc.fin.offs, k ≤ 2) := by
  intro nIO rc
  let E := hop1EMF ℓ w; let EC := hop1EC S ℓ w hwWin hℓ
  change compLen E EC P_sat.init + 40 ≤ N₀ at hLI
  change compLen E EC P_sat.handle + 15270 ≤ N₀ at hLH
  change compLen E EC P_sat.finish + 70 ≤ N₀ at hLF
  have hw0 := hwPos hwWin; have h15 : 15 ≤ N₀ := (by omega); have h3 : 3 ≤ N₀ := by omega
  have hszI := natInitPC_size_wide (S := AtS ℓ) (N₀ := N₀) (enc := aEnc ℓ X25519Pt)
    hw0 h15 hwN (compNatFB nIO) (compNatHB nIO) (3 + compReq E EC P_sat.init) 50000
    (compLen E EC P_sat.init) (w + 25) 10 (unitLayA (ℓ := ℓ) (Pt := X25519Pt)) trivial
    unitLayA_noList (by rw [unitLayA_layMaxK]; exact Nat.zero_le _)
    (unitSerA (ℓ := ℓ) (Pt := X25519Pt) w []) (dst := 3) h3 (fun o _ => sp_unitSerA [] o)
    (by rw [unitLayA_phaseDesLen, show (unitSerA (ℓ := ℓ) (Pt := X25519Pt) w []).len = 0 from rfl]; omega)
  rw [unitLayA_phaseDesLen, show (unitSerA (ℓ := ℓ) (Pt := X25519Pt) w []).len = 0 from rfl] at hszI
  have hszF := natFinishPC_size_wide (S := AtS ℓ) (N₀ := N₀) (enc := aEnc ℓ X25519Pt)
    hw0 h15 hwN (compNatFB nIO) (3 + compReq E EC P_sat.finish) 5000 (compLen E EC P_sat.finish)
    (w + 50) 23 (boolLayA (ℓ := ℓ) (Pt := X25519Pt)) trivial boolLayA_noList
    (by rw [boolLayA_layMaxK]; omega) (boolSerA (ℓ := ℓ) (Pt := X25519Pt) w []) (dst := 3) h3
    (fun o ho => sp_boolSerA [] o ho)
    (by rw [boolLayA_phaseDesLen, show (boolSerA (ℓ := ℓ) (Pt := X25519Pt) w []).len = 13 from rfl]; omega)
  rw [boolLayA_phaseDesLen, show (boolSerA (ℓ := ℓ) (Pt := X25519Pt) w []).len = 13 from rfl] at hszF
  have hsL := bhRespPairSer_len_le S ℓ w X25519Pt (π := []) (by simp)
  let pcH := compHandlePC S ℓ w X25519Pt (hwFour hwWin) (compNatFB nIO)
    (3 + compReq E EC P_sat.handle) (hop1KFuel0 S ℓ b qStart nIO + hop1KFuel1 nIO)
    (compLen E EC P_sat.handle) (bhQueryTD w n) (cliNatTSS ℓ) 3
  have hszS := compHandlePC_size_wide S ℓ w N₀ X25519Pt (hwFour hwWin) h512 hwN (compNatFB nIO)
    (3 + compReq E EC P_sat.handle) (hop1KFuel0 S ℓ b qStart nIO + hop1KFuel1 nIO)
    (compLen E EC P_sat.handle) (bhQueryTD w n) (cliNatTSS ℓ) (dst := 3) h3
    (by rw [show bhQueryDesLen = 9034 from rfl]; omega)
  have hStepLen : pcH.pre.length + pcH.suf.length ≤ 15266 := by
    simp only [pcH, compHandlePC, List.length_append, bhQueryDesCode_length, bhQueryDesLen,
      stStoreCode, pairQLoadCode_length, natSerSufS_length, List.length_cons, List.length_nil]
    omega
  refine ⟨⟨hszI.1.le, hszI.2.1, hszI.2.2⟩, ?_, ⟨hszF.1.le, hszF.2.1, hszF.2.2⟩⟩
  exact ⟨hStepLen, hszS.2.1, hszS.2.2.1⟩

private theorem cliHop1RC_of_pccaps_and_layout
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    (hNodes : compNodes P_sat.init + compNodes P_sat.handle + compNodes P_sat.finish ≤ 100000)
    (hSz : P_sat.size ≤ 50000) (hU : RedQueriesIn (@hop1ActiveTag S ℓ w (hwPos hwWin)) P_sat) :
    let E := hop1EMF ℓ w; let EC := hop1EC S ℓ w hwWin hℓ; let nIO := sessionIOBound ℓ qep n
    let rc := cliHop1RC_of S ℓ qep b qStart w n hwWin hℓ P_sat
    PCCaps (2 ^ 193) 16384 rc.init ∧ PCCaps (2 ^ 193) 16384 rc.step ∧
    PCCaps (2 ^ 193) 16384 rc.fin ∧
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
  have hw0 := hwPos hwWin
  obtain ⟨h9ell, hFB193, hHB193, rI, rS, rF⟩ :=
    cliHop1_base_req_bounds S ℓ qep b qStart qDR w n hwWin hℓ P_sat hWC
  obtain ⟨_, hEL, _⟩ := hop1EMF_extBounds_193 ℓ w hwWin.1 hwWin.2 h9ell
  have hscL : SampL 16384 (adapterSampCodeR S ℓ w hw0) :=
    atomicSampCodeR_L (by have := hwWin.1; omega) (by norm_num) rfl
  have hL := fun {Γ t} (c : Comp _ _ Γ t) hq =>
    compLen_concreteExtCodeC_le_nodes_size_on E (adapterSampCodeR S ℓ w hw0)
      (QSpec S ℓ w hwWin hℓ).qc (by norm_num : 104 ≤ 16384) hEL hscL (QSpec S ℓ w hwWin hℓ).qc_l c hq
  have lI : compLen E EC P_sat.init ≤ 16384 * compNodes P_sat.init + P_sat.init.size := hL P_sat.init hU.init
  have lS : compLen E EC P_sat.handle ≤ 16384 * compNodes P_sat.handle + P_sat.handle.size := hL P_sat.handle hU.handle
  have lF : compLen E EC P_sat.finish ≤ 16384 * compNodes P_sat.finish + P_sat.finish.size := hL P_sat.finish hU.finish
  dsimp only [E, EC] at lI lS lF
  change P_sat.init.size + P_sat.handle.size + P_sat.finish.size ≤ 50000 at hSz
  have h193c : 16384 * 100000 + 50000 + 15270 ≤ (2 : ℕ) ^ 193 := by norm_num
  have h15 : 15 ≤ (2 : ℕ) ^ 193 := by norm_num
  have h2 : 2 ≤ (2 : ℕ) ^ 193 := by norm_num
  obtain ⟨hszI, hszS, hszF⟩ := cliHop1RC_of_size_wide S ℓ qep b qStart w n hwWin hℓ P_sat (2 ^ 193)
    (by norm_num) (hwWin.2.trans (by norm_num)) (by omega) (by omega) (by omega)
  have hCapS : PCCaps (2 ^ 193) 16000 rc.step :=
    pcCaps_of_bhPhase_wide h15 hFB193 (by omega) (hszS.1.trans (by decide)) hszS.2.1 hszS.2.2
  have hReqB : 3 + 7 * 100000 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hQ := fun {Γ t} (c : Comp _ _ Γ t) (hc : compReq E EC c ≤ 7 * compNodes c)
      (hn : compNodes c ≤ 100000) =>
    show 3 + compReq E EC c ≤ 2 ^ 193 ∧ LayoutOK (compNatFB nIO) (compNatHB nIO) 3 (3 + compReq E EC c) from
      ⟨by dsimp only [E, EC] at hc ⊢; omega,
       compNat_layoutOK_of_req_le nIO 3 _ (by decide) (by decide) (by dsimp only [E, EC] at hc ⊢; omega)⟩
  obtain ⟨qI, layI⟩ := hQ P_sat.init rI (by omega)
  obtain ⟨qS, layS⟩ := hQ P_sat.handle rS (by omega)
  obtain ⟨qF, layF⟩ := hQ P_sat.finish rF (by omega)
  exact ⟨pcCaps_of_init_wide hHB193 hFB193 (hszI.1.trans (by decide)) hszI.2.1 hszI.2.2 h2,
    ⟨hCapS.1.trans (by decide), hCapS.2⟩,
    pcCaps_of_step_wide hFB193 (hszF.1.trans (by decide)) hszF.2.1 hszF.2.2 h2,
    ⟨le_rfl, qI⟩, ⟨le_rfl, qS⟩, ⟨le_rfl, qF⟩, layI, layS, layF⟩

private theorem cliHop1Hm_of_add_tSS_le_ramTime
    (cIEq : P_sat.init.cost = (HProg S ℓ b qStart).init.cost)
    (cFEq : P_sat.finish.cost = (HProg S ℓ b qStart).finish.cost) :
    let nIO := sessionIOBound ℓ qep n; let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR; let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let HB := compNatHB nIO
    let Δ_init := (w + 25) + (35 * P_sat.init.cost + 50000)
    let Δ₀ := hop1KFuel0 S ℓ b qStart nIO; let Δ₁ := hop1KFuel1 nIO
    let Δ_fin := (w + 50) + (35 * P_sat.finish.cost + 5000)
    hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0) (counts 1) + Δ_fin + cliNatTSS ℓ ≤
      ramTime c_exec qTot nIO := by
  intro nIO qTot counts c_exec HB Δ_init Δ₀ Δ₁ Δ_fin
  have hcI24 : P_sat.init.cost ≤ 24 :=
    cIEq.trans_le (init_cost_cliToModelAdapterProg (S := S) (ℓ := ℓ) x25519DecT x25519EncT)
  have hcF4 : P_sat.finish.cost ≤ 4 :=
    cFEq.trans_le (finish_cost_cliToModelAdapterProg (S := S) (ℓ := ℓ) x25519DecT x25519EncT)
  have htss : cliNatTSS ℓ < 6000000000 :=
    calc 64 * (18 * ℓ + 2 ^ 26 + 2 ^ 23) + 50000
        ≤ 64 * (18 * 10 ^ 6 + 2 ^ 26 + 2 ^ 23) + 50000 := by omega
      _ < 6000000000 := by norm_num
  have hnIO : 276824064 ≤ nIO :=
    (show 276824064 = 2 ^ 28 + 2 ^ 23 by norm_num) ▸ two_pow_28_le_sessionIOBound ℓ qep n
  have hc0 : counts 0 ≤ qTot := by dsimp [counts, bhKindCounts, qTot]; omega
  have hc1 : counts 1 ≤ qTot := by dsimp [counts, bhKindCounts, qTot]; omega
  have hSplit : ((HProg S ℓ b qStart).init.cost + (HProg S ℓ b qStart).finish.cost) +
      counts 0 * (HProg S ℓ b qStart).handle.cost + counts 1 * 200 ≤ 2 * c_exec :=
    hop1_split_cost_le_two_stepCostMin S ℓ b qStart qDR
  have hw := hwWin.2
  dsimp only [hp2Kind, HB, compNatHB, Δ_init, Δ₀, hop1KFuel0, Δ₁, hop1KFuel1, Δ_fin,
    ramTime, ramTimeK, ramQueryIOK, ramTime0]
  have hIO : (counts 0 * 600 + counts 1 * 380) * (nIO + 1) ≤ 1024 * (qTot * (nIO + 1)) :=
    (Nat.mul_le_mul_right (nIO + 1) (by omega : counts 0 * 600 + counts 1 * 380 ≤ 1024 * qTot)).trans
      (le_of_eq (by ring))
  have hL : ∀ (sI sF : ℕ), ((nIO + 756000016) + ((w + 25) + (35 * sI + 50000)) +
      counts 0 * (16384 * (HProg S ℓ b qStart).handle.cost + 600 * (nIO + 1)) +
      counts 1 * (16384 * 200 + 380 * (nIO + 1)) + ((w + 50) + (35 * sF + 5000))) + cliNatTSS ℓ =
      16384 * (counts 0 * (HProg S ℓ b qStart).handle.cost + counts 1 * 200) +
      ((nIO + 756000016) + ((w + 25) + (35 * sI + 50000)) + ((w + 50) + (35 * sF + 5000)) + cliNatTSS ℓ) +
      (counts 0 * 600 + counts 1 * 380) * (nIO + 1) := fun _ _ => by ring
  have hR : 65536 * c_exec + 1024 * ((qTot + 1) * (nIO + 1)) + 1024 =
      65536 * c_exec + 1024 * (nIO + 1) + 1024 * (qTot * (nIO + 1)) + 1024 := by ring
  rw [hL, hR]; omega

private theorem cliHop1_of_tInit_add_tFin_le
    (cIEq : P_sat.init.cost = (HProg S ℓ b qStart).init.cost)
    (cFEq : P_sat.finish.cost = (HProg S ℓ b qStart).finish.cost) :
    let R_prog := HProg S ℓ b qStart
    let rc := cliHop1RC_of S ℓ qep b qStart w n hwWin hℓ P_sat
    let nIO := sessionIOBound ℓ qep n; let qTot := b.q_total + qStart + qDR
    phaseFuel 35 rc.init P_sat.init + phaseFuel 35 rc.fin P_sat.finish ≤
      16384 * (R_prog.init.cost + R_prog.finish.cost) + ((qTot + 1) * (nIO + 1) + 1024) := by
  intro R_prog rc nIO qTot
  have hw := hwWin.2
  have hnIO : 276824064 ≤ nIO :=
    (show 276824064 = 2 ^ 28 + 2 ^ 23 by norm_num) ▸ two_pow_28_le_sessionIOBound ℓ qep n
  have hqn : nIO + 1 ≤ (qTot + 1) * (nIO + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos qTot)
  have hI : rc.init.tPre ≤ 300 ∧ rc.init.tSuf ≤ 50 := by
    dsimp only [rc, cliHop1RC_of, compInitPC, natInitPC]; omega
  have hF : rc.fin.tPre ≤ 300 ∧ rc.fin.tSuf ≤ 60 := by
    dsimp only [rc, cliHop1RC_of, compFinishPC, natFinishPC]; omega
  unfold phaseFuel
  rw [show rc.init.xMax = 50000 from rfl, show rc.fin.xMax = 5000 from rfl, cIEq, cFEq]
  dsimp only [R_prog]; omega

end ConcreteRCPrivate

/-- Concrete per-query `fS` witness matching `ks = [hop1KFuel0, hop1KFuel1]`. -/
def cliHop1FS (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart nIO : ℕ)
    (gq : (BhCliGA S ℓ).Domain) : ℕ :=
  if (bhQueryKind gq).val = 0 then hop1KFuel0 S ℓ b qStart nIO else hop1KFuel1 nIO

private theorem cliHop1FS_le_stepFuel_aux {S : Setup} {ℓ w : ℕ} {b : QueryBudget}
    {qStart nIO tPre c tSuf : ℕ} (gq : (BhCliGA S ℓ).Domain) :
    let k0 := hop1KFuel0 S ℓ b qStart nIO; let k1 := hop1KFuel1 nIO
    cliHop1FS S ℓ b qStart nIO gq ≤
      stepFuel w (tPre + (35 * c + (k0 + k1)) + tSuf + 1) [k0, k1] (adapterWire S ℓ).game gq := by
  intro k0 k1
  rcases Fin.exists_fin_two.mp ⟨bhQueryKind gq, rfl⟩ with hk | hk
  · have hv : (bhQueryKind gq).val = 0 := by rw [hk]; rfl
    exact le_stepFuel (by simp only [cliHop1FS, hv, ↓reduceIte]; omega)
      (by change _ ≤ [k0, k1].getD (bhQueryKind gq).val _ + _; unfold cliHop1FS; rw [hv]; exact Nat.le_add_right _ _)
  · have hv : (bhQueryKind gq).val = 1 := by rw [hk]; rfl
    exact le_stepFuel (by simp only [cliHop1FS, hv, Nat.one_ne_zero, ↓reduceIte]; omega)
      (by change _ ≤ [k0, k1].getD (bhQueryKind gq).val _ + _; unfold cliHop1FS; rw [hv]; exact Nat.le_add_right _ _)

private theorem cliHop1FS_le_stepFuel_of (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : Hop1Red S ℓ w hwWin) (gq : (BhCliGA S ℓ).Domain) :
    let rc := cliHop1RC_of S ℓ qep b qStart w n hwWin hℓ P_sat
    let nIO := sessionIOBound ℓ qep n
    let ks := [hop1KFuel0 S ℓ b qStart nIO, hop1KFuel1 nIO]
    cliHop1FS S ℓ b qStart nIO gq ≤
      stepFuel w (phaseFuel 35 rc.step P_sat.handle) ks (adapterWire S ℓ).game gq :=
  cliHop1FS_le_stepFuel_aux (tPre := (cliHop1RC_of S ℓ qep b qStart w n hwWin hℓ P_sat).step.tPre)
    (c := P_sat.handle.cost) (tSuf := (cliHop1RC_of S ℓ qep b qStart w n hwWin hℓ P_sat).step.tSuf) gq

end ConcreteRCAndHeap

/-! ## §3. Concrete `CliHop1PhaseWitness` & `CliHop1PhaseResidual` Instantiation -/

section PhaseResidualInst

private theorem totalGenOKCF_congr_EC_Q {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S₀ T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {E : ExtCode O} {EC₁ EC₂ : ExtCodeC O I} {Γ : List (Ty S₀)} {t : Ty S₀} {F_time : Env Γ → ℕ}
    (cm : Comp O I Γ t) {Q₁ Q₂ : ℕ} (hEC : EC₁ = EC₂) (hQ : Q₁ = Q₂)
    (h : TotalGenOKCF P w enc A (compileComp w E EC₁ cm) (compLen E EC₁ cm)
      (compReq E EC₁ cm) F_time cm Q₁) :
    TotalGenOKCF P w enc A (compileComp w E EC₂ cm) (compLen E EC₂ cm)
      (compReq E EC₂ cm) F_time cm Q₂ := by
  subst hEC; subst hQ; exact h

private theorem compFinishPC_desSerOKG_bits_at {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw : 0 < w) (M : RAMMacros) (A : AnsPred I)
    (FB HB dst room hp_cur Hm xMax lB tB tD tS : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (body : RAMProgram numRegs) (hlB : body.length = lB) (cm : Comp O I [σ, .bool] .bool)
    {s : σ.denote} {b : Bool} {snap : RAMSnapshot numRegs}
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room) (hΔ : hp_cur + (tD + tB) ≤ Hm)
    (htD : w + 50 ≤ tD) (htS : 23 ≤ tS) (hinv : NatInvAt w (aEnc ℓ Pt) HB hp_cur Hm σ snap s)
    (hin : InOK w HB ((nativeWire false).encode b)) :
    DesSerOKG I w M (aEnc ℓ Pt) A (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst)
      (phaseProg (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst) body) lB tB
      snap ((nativeWire false).encode b) cm (.cons s (.cons b .nil) : Env [σ, .bool]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Bool) => p.1 = encode o) := by
  have hbs1 : ((nativeWire false).encode b).length = 1 := by cases b <;> rfl
  exact desSerOKG_of_V (natDesSerOK_finishVR_at hw M (aEnc ℓ Pt) FB HB dst room hp_cur Hm xMax
    lB tB tD tS (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial rfl (boolSerA (ℓ := ℓ) (Pt := Pt) w [])
    body hlB (fun bs' o => bs' = encode o) (fun _ => True) _ (fun _ _ => trivial) hW hL hΔ
    (fun o _ => by rw [boolSerA_time]; omega) (fun o _ => boolSerA_bits w [] o)
    snap s hinv _ hin (boolLayA_layEnc b).symm (boolLayA_layOK b) trivial
    (by rw [hbs1]; simp [boolLayA, ndesSlopeTD, laySlope, layConst]; omega))

private theorem encode_sm_sigma_eq {St Msg PQC C : Type}
    [BitCodec St] [BitCodec Msg] [BitCodec PQC] [BitCodec C]
    (sq : (_root_.CryptoGames.SM.spec St Msg PQC C).Domain)
    (r : (_root_.CryptoGames.SM.spec St Msg PQC C).Range sq) :
    encode sq ++ @encode _ (OracleRangeCodec.codec sq) r =
      encode (⟨sq, r⟩ :
        Σ q' : (_root_.CryptoGames.SM.spec St Msg PQC C).Domain,
          (_root_.CryptoGames.SM.spec St Msg PQC C).Range q') := by
  rcases sq with (((_ | _) | _) | _) | _ <;> rfl

theorem encode_bhCli_sigma_eq {S : Setup} {ℓ : ℕ}
    (gq : (BhCliGA S ℓ).Domain) (r : (BhCliGA S ℓ).Range gq) :
    encode gq ++ @encode _ (OracleRangeCodec.codec gq) r =
      encode (⟨gq, r⟩ : Σ q' : (BhCliGA S ℓ).Domain, (BhCliGA S ℓ).Range q') := by
  rcases gq with (_ | _) | ⟨idx, sq⟩
  · rfl
  · rfl
  · change (true :: (encode idx ++ encode sq)) ++
        @encode _ (OracleRangeCodec.codec (G := cliGameSmSpec ℓ (BitVec 512)) sq) r =
      true :: (encode idx ++
        encode (⟨sq, r⟩ :
          Σ q' : (cliGameSmSpec ℓ (BitVec 512)).Domain, (cliGameSmSpec ℓ (BitVec 512)).Range q'))
    rw [← encode_sm_sigma_eq sq r]; simp [List.append_assoc]

private theorem ramCanonQueriesWhere_mono {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w maxTime : ℕ} {qBuf₁ qBuf₂ : ℕ → List Bool → Prop} {ansW : spec.Domain → ℕ}
    {p : RAMProgram numRegs} (hImp : ∀ l bs, qBuf₁ l bs → qBuf₂ l bs) :
    ∀ fuel c, ramCanonQueriesWhere spec w qBuf₁ p maxTime ansW fuel c →
      ramCanonQueriesWhere spec w qBuf₂ p maxTime ansW fuel c
  | 0, _, _ => trivial
  | fuel + 1, c, ⟨hHere, hNext⟩ =>
      ⟨by cases hp : p[c.pc]? with
          | none => trivial
          | some ins => cases ins <;> simp only [hp] at hHere ⊢; exact fun ht => hImp _ _ (hHere ht),
       fun st hst => by
         have h := hNext st hst
         cases st <;> first | trivial | exact ramCanonQueriesWhere_mono hImp fuel _ h⟩

private theorem hop1_step_weaken {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w tH Sm : ℕ} {ansW : W.Domain → ℕ} {p : RAMProgram numRegs} {Tch : Finset ℕ → Prop}
    {P Q : List Bool → RAMSnapshot numRegs → Prop} {q1 q2 : ℕ → List Bool → Prop}
    {snap : RAMSnapshot numRegs} {bs : List Bool}
    (h : RAMPhaseHaltsStepAt W w p tH 1 Sm ansW Tch (fun o s => P o s ∧ Q o s) snap bs ∧
         RAMPhaseCanonQueriesWhere W w q1 p tH ansW snap bs)
    (hQ : ∀ l bs, q1 l bs → q2 l bs) :
    RAMPhaseHaltsStepAt W w p tH 1 Sm ansW Tch Q snap bs ∧
    RAMPhaseCanonQueriesWhere W w q2 p tH ansW snap bs :=
  ⟨let ⟨c₀, hl, hr⟩ := h.1; ⟨c₀, hl, ramRunHaltsAt_mono_post W (fun _ _ x => x.2) hr⟩,
   fun c₀ hc₀ => ramCanonQueriesWhere_mono hQ tH c₀ (h.2 c₀ hc₀)⟩

private theorem hop1_canon_wire {S : Setup} {ℓ w : ℕ} {hw0 : 0 < w} {σ : Ty (AtS ℓ)}
    {qDom : (g : (AIf S ℓ w hw0).Tag) → ((AIf S ℓ w hw0).dom g).denote → Prop}
    {qBuf : ℕ → List Bool → Prop} {A : AnsPred (AIf S ℓ w hw0)}
    {pc : PhaseCode} {P_sat : Comp (AtO ℓ) (AIf S ℓ w hw0) [σ, (SatC S ℓ w).Q] (.prod (SatC S ℓ w).R σ)}
    {E : ExtCode (AtO ℓ)} {EC : ExtCodeC (AtO ℓ) (AIf S ℓ w hw0)}
    {F_time : Env [σ, (SatC S ℓ w).Q] → ℕ} {tB fuel : ℕ}
    {snap : RAMSnapshot numRegs} {bs : List Bool} {ρ : Env [σ, (SatC S ℓ w).Q]}
    {outRel : List Bool × RAMSnapshot numRegs → (SatC S ℓ w).R.denote × σ.denote → Prop}
    (hCan : GenCanonCF (ShortAnsAt (wireSpec (AIf S ℓ w hw0)) (hop1AnsW S ℓ ∘ (adapterWireIsoR S ℓ w hw0).toQ))
      qDom qBuf w (sEncA ℓ) A (compileComp w E EC P_sat) (compLen E EC P_sat) (compReq E EC P_sat) F_time P_sat)
    (hroom : compReq E EC P_sat ≤ pc.room) (hF : F_time ρ ≤ tB)
    (hFits : compFitsW w (sEncA ℓ) A P_sat ρ) (hQD : WireQDom (AIf S ℓ w hw0) A qDom (wireEval P_sat ρ))
    (hDs : DesSerOKG (AIf S ℓ w hw0) w RAMMacros.none (sEncA ℓ) A pc (compilePhase w E EC pc P_sat)
      (compLen E EC P_sat) tB snap bs P_sat ρ id outRel) :
    RAMPhaseCanonQueriesWhere (hop1W S ℓ) w qBuf (compilePhase w E EC pc P_sat) fuel (hop1AnsW S ℓ) snap bs :=
  ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso (adapterWireIsoR S ℓ w hw0) (hop1AnsW S ℓ) w (sEncA ℓ)
    A qDom qBuf pc P_sat hCan hroom tB fuel snap bs ρ hF id outRel hFits hQD hDs

private theorem fits_ramTime_of_ramWidthOK {w R nIO : ℕ} (hW : RAMWidthOK w (16 * R) nIO) :
    Fits w R := by
  have hlt := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (Nat.mul_ne_zero (by omega) (by omega))).mp
    (Nat.lt_of_succ_le hW)
  exact lt_of_le_of_lt ((by omega : R ≤ 16 * R + nIO + 1).trans (Nat.le_mul_of_pos_right _ (by omega))) hlt

private theorem ramPhaseHaltsStepAt_of_haltsAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w T Q B Sp : ℕ} {ansW : spec.Domain → ℕ}
    {p p' : RAMProgram numRegs} {post : List Bool → RAMSnapshot numRegs → Prop}
    {snap : RAMSnapshot numRegs} {bs : List Bool}
    (hw : 0 < w) (hNE : ShortAnsNonemptyAt spec ansW) (hp : p = p') (hB : B = Sp)
    (hHalts : RAMPhaseHaltsAt spec w RAMMacros.none p T Q B ansW
      (fun out snap' => (∀ a ∈ snap'.touched, a < B) ∧ post out snap') snap bs)
    (hTch : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt spec ansW)
        (ramRunPhase (spec := spec) w RAMMacros.none p' T snap bs) →
      ∀ a ∈ c_end.touched, a < B) :
    RAMPhaseHaltsStepAt spec w p' T Q Sp ansW (fun s => ∀ a ∈ s, a < B) post snap bs := by
  subst hp; subst hB
  obtain ⟨c₀, hload₀, hrun₀⟩ := ramPhaseHaltsAt_to_ramPhaseHaltsStepAt spec hw hNE le_rfl hHalts hTch
  exact ⟨c₀, hload₀, ramRunHaltsAt_mono_post spec (fun _ _ ⟨⟨_, hpost⟩, _⟩ => hpost) hrun₀⟩

private theorem step_hp2Kind_bounds {S : Setup} {ℓ : ℕ} {b : QueryBudget}
    {qStart nIO tB : ℕ} {counts rem : Fin 2 → ℕ} {gq : (BhCliGA S ℓ).Domain}
    (HB Δ_init Δ_fin : ℕ) (hremPos : 0 < rem (bhQueryKind gq)) (hremLe : ∀ k, rem k ≤ counts k)
    (htB : tB ≤ cliHop1FS S ℓ b qStart nIO gq) :
    let Δ₀ := hop1KFuel0 S ℓ b qStart nIO; let Δ₁ := hop1KFuel1 nIO
    let Hm := hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0) (counts 1) + Δ_fin
    let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
    hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0 - rem 0) (counts 1 - rem 1) + tB ≤
      hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0 - rem' 0) (counts 1 - rem' 1) ∧
    hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0 - rem' 0) (counts 1 - rem' 1) ≤ Hm := by
  intro Δ₀ Δ₁ Hm rem'
  have hLe : hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0 - rem' 0) (counts 1 - rem' 1) ≤ Hm :=
    (hp2Kind_mono (Nat.sub_le _ _) (Nat.sub_le _ _)).trans (Nat.le_add_right _ _)
  rcases Fin.exists_fin_two.mp ⟨bhQueryKind gq, rfl⟩ with hk | hk
  · have hpos := hk ▸ hremPos; have hle := hremLe 0
    have hc0' : counts 0 - rem' 0 = (counts 0 - rem 0) + 1 := by dsimp only [rem']; rw [hk, Function.update_self]; omega
    have hc1' : counts 1 - rem' 1 = counts 1 - rem 1 := by dsimp only [rem']; rw [hk, Function.update_of_ne (by decide)]
    have hfs : cliHop1FS S ℓ b qStart nIO gq = Δ₀ := by unfold cliHop1FS; rw [show (bhQueryKind gq).val = 0 from by rw [hk]; rfl]; rfl
    exact ⟨by rw [hc0', hc1', ← hp2Kind_step_zero]; omega, hLe⟩
  · have hpos := hk ▸ hremPos; have hle := hremLe 1
    have hc0' : counts 0 - rem' 0 = counts 0 - rem 0 := by dsimp only [rem']; rw [hk, Function.update_of_ne (by decide)]
    have hc1' : counts 1 - rem' 1 = (counts 1 - rem 1) + 1 := by dsimp only [rem']; rw [hk, Function.update_self]; omega
    have hfs : cliHop1FS S ℓ b qStart nIO gq = Δ₁ := by unfold cliHop1FS; rw [show (bhQueryKind gq).val = 1 from by rw [hk]; rfl]; rfl
    exact ⟨by rw [hc0', hc1', ← hp2Kind_step_nonzero]; omega, hLe⟩

/-- Abstract `CliHop1PhaseWitness` parameterized over `(P_sat, Reach)`. -/
noncomputable def cliHop1PhaseWitnessOf (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : Hop1Red S ℓ w hwWin) (Reach : ℕ → P_sat.σ.denote → Prop) :
    CliHop1PhaseWitness S ℓ P_sat.σ (SatC S ℓ w).Q where
  rc := cliHop1RC_of S ℓ qep b qStart w n hwWin hℓ P_sat
  InvN :=
    let nIO := sessionIOBound ℓ qep n; let qDR := qDRSum qStart qs
    let counts := bhKindCounts b qStart qDR; let HB := compNatHB nIO
    let Δ_init := (w + 25) + (35 * P_sat.init.cost + 50000)
    let Δ₀ := hop1KFuel0 S ℓ b qStart nIO; let Δ₁ := hop1KFuel1 nIO
    let Δ_fin := (w + 50) + (35 * P_sat.finish.cost + 5000)
    let Hm := hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0) (counts 1) + Δ_fin
    fun _m rem snap s =>
      NatInv2Kind w (aEnc ℓ X25519Pt) HB Δ_init Δ₀ Δ₁
        (counts 0 - rem 0) (counts 1 - rem 1) Hm P_sat.σ snap s
  Reach := Reach
  XI := exactX (QSpec S ℓ w hwWin hℓ).A (hop1EMF ℓ w) (hop1EC S ℓ w hwWin hℓ) P_sat.init
  XS := exactX (QSpec S ℓ w hwWin hℓ).A (hop1EMF ℓ w) (hop1EC S ℓ w hwWin hℓ) P_sat.handle
  XF := exactX (QSpec S ℓ w hwWin hℓ).A (hop1EMF ℓ w) (hop1EC S ℓ w hwWin hℓ) P_sat.finish
  fS := cliHop1FS S ℓ b qStart (sessionIOBound ℓ qep n)
  S_mem := ramTime (cliAdapterStepCostMin S ℓ b qStart (qDRSum qStart qs))
    (b.q_total + qStart + qDRSum qStart qs) (sessionIOBound ℓ qep n)

/-- Concrete `CliHop1PhaseWitness` on `(cliAdapterHop1PureSat, Hop1Reach)`. -/
noncomputable def cliHop1PhaseWitness (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) :
    CliHop1PhaseWitness S ℓ (PSatW S ℓ b qStart w hwWin).σ (SatC S ℓ w).Q :=
  cliHop1PhaseWitnessOf S ℓ qep b qStart qs w n hwWin hℓ
    (PSatW S ℓ b qStart w hwWin) (Hop1Reach S ℓ b qStart w (hwPos hwWin))

/-- Kind-preserving canonical query-buffer predicate for `cliHop1Transducer.handleP`. -/
@[expose] def hop1KindMatchQBufOK (S : Setup) (ℓ nIO : ℕ) (k : Fin 2)
    (rawLen : ℕ) (bs : List Bool) : Prop :=
  ∃ bq : (BhGA S ℓ).Domain,
    bhQueryKind bq = k ∧ (encode bq).length ≤ nIO ∧
    rawLen = (encode bq).length + 1 ∧ bs = true :: encode bq

private theorem qspec_A_eq (S : Setup) (ℓ w : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) :
    (QSpec S ℓ w hwWin hℓ).A = cliHop1AnsPred S ℓ w (hwPos hwWin) (18 * ℓ + 2 ^ 26) := rfl

private theorem qspec_EC_eq (S : Setup) (ℓ w : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) :
    hop1EC S ℓ w hwWin hℓ =
      concreteExtCodeC (O := AtO ℓ) (adapterSampCodeR S ℓ w (hwPos hwWin))
        (cliHop1QueryCodeTotal S ℓ w (hwPos hwWin) (hwFour hwWin) (18 * ℓ + 2 ^ 26)) := rfl

section SpecDefs
variable (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart qTot w n : ℕ) (hwWin : RAMWordWindow w)
  (A : AnsPred (AIfW S ℓ w hwWin)) (EC : ExtCodeC (AtO ℓ) (AIfW S ℓ w hwWin))
  (P_sat : Hop1Red S ℓ w hwWin) (Reach : ℕ → P_sat.σ.denote → Prop)

private def Hop1SpecA : Prop :=
  let E := hop1EMF ℓ w; let R := HProg S ℓ b qStart; let eI : Env [.unit] := .cons () .nil
  (RedOps (O := AtO ℓ) (hop1PureOpOK ℓ) P_sat ∧
    compNodes P_sat.init + compNodes P_sat.handle + compNodes P_sat.finish ≤ 100000 ∧
    P_sat.size ≤ 50000 ∧ RedQueriesIn (@hop1ActiveTag S ℓ w (hwPos hwWin)) P_sat) ∧
  (SimpleComp P_sat.init ∧ SimpleComp P_sat.handle ∧ SimpleComp P_sat.finish ∧
    P_sat.init.queries (fun _ => 1) (fun _ => 0) = 0 ∧
    P_sat.handle.queries (fun _ => 1) (fun _ => 0) = 1 ∧
    P_sat.finish.queries (fun _ => 1) (fun _ => 0) = 0 ∧
    P_sat.init.cost = R.init.cost ∧ P_sat.finish.cost = R.finish.cost) ∧
  (CompXB A E EC P_sat.init (exactX A E EC P_sat.init) ∧
    exactX A E EC P_sat.init eI ≤ 50000 ∧
    CompXB A E EC P_sat.handle (exactX A E EC P_sat.handle) ∧
    CompXB A E EC P_sat.finish (exactX A E EC P_sat.finish) ∧
    ∀ s bOut, exactX A E EC P_sat.finish (.cons s (.cons bOut .nil)) ≤ 5000)

private def Hop1SpecB1 : Prop :=
  let J := AIfW S ℓ w hwWin; let nIO := sessionIOBound ℓ qep n; let hw0 := hwPos hwWin
  let eI : Env [.unit] := .cons () .nil
  let hE (s : P_sat.σ.denote) (gq : (BhCliGA S ℓ).Domain) : Env [P_sat.σ, (SatC S ℓ w).Q] :=
    .cons s (.cons ((SatC S ℓ w).qenc gq) .nil)
  ((∀ v ∈ gsupp J A (wireEval P_sat.init eI), Reach qTot v.2) ∧
    ∀ m s, m < qTot → Reach (m + 1) s → ∀ gq : (BhCliGA S ℓ).Domain, (encode gq).length ≤ n →
      ∀ v ∈ gsupp J A (wireEval P_sat.handle (hE s gq)), Reach m v.2) ∧
  (WireQDom J A (hop1DomPred S ℓ w nIO hw0) (wireEval P_sat.init eI) ∧
    (∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → (encode gq).length ≤ n →
      WireQDom J A (hop1KindMatchDomPred S ℓ w nIO hw0 (bhQueryKind gq)) (wireEval P_sat.handle (hE s gq))) ∧
    ∀ s bOut, WireQDom J A (hop1DomPred S ℓ w nIO hw0) (wireEval P_sat.finish (.cons s (.cons bOut .nil))))

private def Hop1SpecB2 : Prop :=
  compFitsW w (sEncA ℓ) A P_sat.init (.cons () .nil) ∧
  (∀ m s (gq : (BhCliGA S ℓ).Domain), m < qTot → Reach (m + 1) s → (encode gq).length ≤ n →
    compFitsW w (sEncA ℓ) A P_sat.handle (.cons s (.cons ((SatC S ℓ w).qenc gq) .nil))) ∧
  ∀ m s bOut, m ≤ qTot → Reach m s → compFitsW w (sEncA ℓ) A P_sat.finish (.cons s (.cons bOut .nil))

private def Hop1SpecC1 : Prop :=
  let J := AIfW S ℓ w hwWin
  let hE (s : P_sat.σ.denote) (gq : (BhCliGA S ℓ).Domain) : Env [P_sat.σ, (SatC S ℓ w).Q] :=
    .cons s (.cons ((SatC S ℓ w).qenc gq) .nil)
  let rB (B : (BhCliGA S ℓ).Domain → ℕ) :=
    ∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → (encode gq).length ≤ n →
      ∀ v ∈ gsupp J A (wireEval P_sat.handle (hE s gq)),
        (@encode ((BhCliGA S ℓ).Range gq) (OracleRangeCodec.codec gq) ((SatC S ℓ w).rdec gq v.1)).length ≤ B gq
  rB (fun _ => 18 * ℓ + 2 ^ 26 + 2 ^ 23) ∧ rB (fun _ => sessionGameAnsBound ℓ qep n) ∧
    rB (cliGameAnsBudget S ℓ qep)

private def Hop1SpecC2 : Prop :=
  let E := hop1EMF ℓ w; let nIO := sessionIOBound ℓ qep n
  let hE (s : P_sat.σ.denote) (gq : (BhCliGA S ℓ).Domain) : Env [P_sat.σ, (SatC S ℓ w).Q] :=
    .cons s (.cons ((SatC S ℓ w).qenc gq) .nil)
  let cH s gq := (bhQueryTD w n + 5) +
    (35 * costAtS P_sat.handle (hE s gq) + exactX A E EC P_sat.handle (hE s gq)) +
    (14 + (3 + 2 * cliNatTSS ℓ)) + 1
  (∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → bhQueryKind gq = 0 → (encode gq).length ≤ n →
    cH s gq ≤ hop1KFuel0 S ℓ b qStart nIO) ∧
  (∀ s (gq : (BhCliGA S ℓ).Domain), bhQueryKind gq = 1 → (encode gq).length ≤ n →
    cH s gq ≤ hop1KFuel1 nIO)

end SpecDefs

private theorem abstract_cliHop1_bundle (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart (qDRSum qStart qs))
    (hFitsRam : Fits w (ramTime (cliAdapterStepCostMin S ℓ b qStart (qDRSum qStart qs))
      (b.q_total + qStart + qDRSum qStart qs) (sessionIOBound ℓ qep n)))
    (P_sat : Hop1Red S ℓ w hwWin) (Reach : ℕ → P_sat.σ.denote → Prop)
    (HA : Hop1SpecA S ℓ b qStart w hwWin (QSpec S ℓ w hwWin hℓ).A (hop1EC S ℓ w hwWin hℓ) P_sat)
    (HB1 : Hop1SpecB1 S ℓ qep (b.q_total + qStart + qDRSum qStart qs) w n hwWin
      (QSpec S ℓ w hwWin hℓ).A P_sat Reach)
    (HB2 : Hop1SpecB2 S ℓ (b.q_total + qStart + qDRSum qStart qs) w n hwWin
      (QSpec S ℓ w hwWin hℓ).A P_sat Reach)
    (HC1 : Hop1SpecC1 S ℓ qep w n hwWin (QSpec S ℓ w hwWin hℓ).A P_sat Reach)
    (HC2 : Hop1SpecC2 S ℓ qep b qStart w n hwWin (QSpec S ℓ w hwWin hℓ).A (hop1EC S ℓ w hwWin hℓ) P_sat Reach) :
    let qcSpec := QSpec S ℓ w hwWin hℓ
    let W0 := cliHop1PhaseWitnessOf S ℓ qep b qStart qs w n hwWin hℓ P_sat Reach
    let nIO := sessionIOBound ℓ qep n; let qDR := qDRSum qStart qs
    let qTot := b.q_total + qStart + qDR; let counts := bhKindCounts b qStart qDR
    let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let ks := [hop1KFuel0 S ℓ b qStart nIO, hop1KFuel1 nIO]
    let pH := compilePhase w (hop1EMF ℓ w) (hop1EC S ℓ w hwWin hℓ) W0.rc.step P_sat.handle
    let ws := adapterWire S ℓ
    CliHop1PhaseResidualOKOf S ℓ qep b qStart qs w n hwWin qcSpec P_sat W0 ∧
    (∀ m rem snap s (gq : (BhCliGA S ℓ).Domain),
      m < qTot → 0 < rem (bhQueryKind gq) → (∀ k, rem k ≤ counts k) →
      (∀ a ∈ snap.touched, a < ramTime c_exec qTot nIO) →
      W0.InvN (m + 1) rem snap s → W0.Reach (m + 1) s → (encode gq).length ≤ n →
      let tH := stepFuel w (phaseFuel 35 W0.rc.step P_sat.handle) ks ws.game gq
      RAMPhaseHaltsStepAt (hop1W S ℓ) w pH tH 1 W0.S_mem (hop1AnsW S ℓ)
        (fun touched => ∀ a ∈ touched, a < ramTime c_exec qTot nIO)
        (fun out snap' =>
          out.length ≤ cliGameAnsBudget S ℓ qep gq ∧
          encode gq ++ out = encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
          ∃ s', W0.InvN m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) snap' s' ∧
            W0.Reach m s')
        snap (encode gq) ∧
      RAMPhaseCanonQueriesWhere (hop1W S ℓ) w (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq)) pH tH
        (hop1AnsW S ℓ) snap (encode gq)) := by
  intro qcSpec W0 nIO qDR qTot counts c_exec ks pH ws
  have hw0 := hwPos hwWin; have hw4 := hwFour hwWin
  let J := adapterCompileIfaceR S ℓ w hw0; let eW := adapterWireIsoR S ℓ w hw0
  let sc := adapterSampCodeR S ℓ w hw0; let E := hop1EMF ℓ w; let EC := hop1EC S ℓ w hwWin hℓ
  let W := hop1W S ℓ; let ansW := hop1AnsW S ℓ; let nAns := sessionGameAnsBound ℓ qep n
  let FB := compNatFB nIO; let HB := compNatHB nIO
  let Δ_init := (w + 25) + (35 * P_sat.init.cost + 50000)
  let Δ₀ := hop1KFuel0 S ℓ b qStart nIO; let Δ₁ := hop1KFuel1 nIO
  let Δ_fin := (w + 50) + (35 * P_sat.finish.cost + 5000)
  let Hm := hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0) (counts 1) + Δ_fin
  obtain ⟨⟨hOps, hNodes, hSz, hU⟩, ⟨hSimpI, hSimpH, hSimpF, hQI0, hQH1, hQF0, cIEq, cFEq⟩,
    ⟨hXbI, hXbILe, hXbS, hXbF, hXbFLe⟩⟩ := HA
  obtain ⟨⟨hReachI, hReachS⟩, ⟨hQDomI, hQDomK, hQDomF⟩⟩ := HB1
  obtain ⟨hFitsI, hFitsS, hFitsF⟩ := HB2
  obtain ⟨hResp1, hResp2, hResp3⟩ := HC1
  obtain ⟨hKind0, hKind1⟩ := HC2
  obtain ⟨hCapsI, hCapsS, hCapsF, hReqI, hReqS, hReqF, hLayI, hLayS, hLayF⟩ :=
    cliHop1RC_of_pccaps_and_layout S ℓ qep b qStart qDR w n hwWin hℓ P_sat hWC hNodes hSz hU
  have hHmB := cliHop1Hm_of_add_tSS_le_ramTime S ℓ qep b qStart qDR w n hwWin hℓ P_sat cIEq cFEq
  have hTSS_ge23 : 23 ≤ cliNatTSS ℓ := (by decide : 23 ≤ 50000).trans (Nat.le_add_left 50000 _)
  have hW_SI : NatWidthAt w Hm 10 :=
    ⟨hw0, fits_mono hFitsRam ((Nat.add_le_add_left ((by decide : 10 ≤ 23).trans hTSS_ge23) Hm).trans hHmB)⟩
  have hW_SS : NatWidthAt w Hm (cliNatTSS ℓ) := ⟨hw0, fits_mono hFitsRam hHmB⟩
  have hW_SF : NatWidthAt w Hm 23 :=
    ⟨hw0, fits_mono hFitsRam ((Nat.add_le_add_left hTSS_ge23 Hm).trans hHmB)⟩
  have hFitsNIO : Fits w nIO :=
    lt_of_lt_of_le hWC.2.2 (Nat.pow_le_pow_right (by decide) (Nat.sub_le w 20))
  have hEC : asmExtCodeC (O := AtO ℓ) sc qcSpec.qc concreteCompMapCfmCode = EC := rfl
  have hExtOn := hop1EMF_extOKOn ℓ w 35 hwWin.1 (by norm_num)
  have hSampOK := atomicSampCodeR_ok35' (O := AtO ℓ) (I := J)
    (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) qcSpec.A hwWin.1 rfl
  have hwB : 23 * w + 30 ≤ 128 * 35 := by have := hwWin.2; omega
  have hqcTot := cliHop1QueryCodeTotal_totalOn_inst S ℓ w hwWin hℓ (B_cost := 35)
  have hqcCan := cliHop1QueryCodeTotal_canonOn_inst S ℓ w hwWin hℓ (B_cost := 35)
    (hop1DomPred S ℓ w nIO hw0) (hop1OnlyBhQBufOK S ℓ nIO) (fun _ _ _ h => h)
  have hqcHT := cliHop1QueryCodeTotal_okOnHT_inst S ℓ w hwWin hℓ (B_cost := 35)
  have hTotA := fun {Γ t} (c : Comp (AtO ℓ) J Γ t) hS (hX : CompXB qcSpec.A E EC c (exactX qcSpec.A E EC c)) hO hQ =>
    simpleComp_totalGenOKCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) (@hop1ActiveTag S ℓ w hw0)
      E sc qcSpec.qc hExtOn (by decide) hwB hqcTot hS (compXB_congr_EC c hEC.symm hX) hO hQ
  have hTotI := totalGenOKCF_congr_EC_Q P_sat.init hEC hQI0 (hTotA P_sat.init hSimpI hXbI hOps.1 hU.init).1
  have hTotS := totalGenOKCF_congr_EC_Q P_sat.handle hEC hQH1 (hTotA P_sat.handle hSimpH hXbS hOps.2.1 hU.handle).2
  have hTotF := totalGenOKCF_congr_EC_Q P_sat.finish hEC hQF0 (hTotA P_sat.finish hSimpF hXbF hOps.2.2 hU.finish).1
  have hCanI := concreteCompileComp_canonOn_on E sc qcSpec.qc hExtOn hSampOK hqcCan (le_refl 35)
    hwB hXbI hOps.1 hU.init
  have hCanF := concreteCompileComp_canonOn_on E sc qcSpec.qc hExtOn hSampOK hqcCan (le_refl 35)
    hwB hXbF hOps.2.2 hU.finish
  have hNE := shortAnsNonemptyAt_hop1_uncond S ℓ
  let lI := compLen E EC P_sat.init; let lH := compLen E EC P_sat.handle; let lF := compLen E EC P_sat.finish
  let pI := compilePhase w E EC W0.rc.init P_sat.init; let pF := compilePhase w E EC W0.rc.fin P_sat.finish
  let pfI := phaseFuel 35 W0.rc.init P_sat.init; let pfF := phaseFuel 35 W0.rc.fin P_sat.finish
  let tBI := 35 * P_sat.init.cost + W0.rc.init.xMax; let tBF := 35 * P_sat.finish.cost + W0.rc.fin.xMax
  -- Init phase: `DesSerOK`, halting + touched + canonical queries
  let pcI := compInitPC ℓ w X25519Pt hw0 FB HB (3 + compReq E EC P_sat.init) 50000 lI (w + 25) 10 3
  let hpOf (r : Fin 2 → ℕ) := hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0 - r 0) (counts 1 - r 1)
  have hHp0 : HB + Δ_init ≤ hp2Kind HB Δ_init Δ₀ Δ₁ 0 0 ∧ hp2Kind HB Δ_init Δ₀ Δ₁ 0 0 ≤ Hm := by
    rw [hp2Kind_zero]
    exact ⟨le_rfl, (hp2Kind_zero HB Δ_init Δ₀ Δ₁).symm.trans_le
      ((hp2Kind_mono (Nat.zero_le _) (Nat.zero_le _)).trans (Nat.le_add_right _ _))⟩
  have hDsI : DesSerOK J w RAMMacros.none (sEncA ℓ) W0.rc.init pI lI tBI (RAMSnapshot.empty numRegs)
      (ws.cIn.encode ()) (.prod .unit P_sat.σ) (.cons () .nil : Env [.unit]) id
      (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ W0.InvN qTot counts p.2 q.2) := by
    have hHpI : HB + Δ_init ≤ hpOf counts ∧ hpOf counts ≤ Hm := by simpa [hpOf, Nat.sub_self] using hHp0
    exact desSerOK_congr_pc_prog P_sat.init (sEnc_eq_aEnc ℓ X25519Pt).symm rfl
      (compInitPC_desSerOK_at hw0 RAMMacros.none FB HB 3 (3 + compReq E EC P_sat.init)
        (hpOf counts) Hm 50000 lI tBI
        (w + 25) 10 _ (hTotI.1 pcI.offs pcI.dst pcI.pre.length) ws.cIn ws.cAIn rfl rfl hW_SI hLayI
        hHpI.1 hHpI.2 le_rfl le_rfl)
  have hInitHC : RAMPhaseHaltsStepAt W w pI pfI 0 W0.S_mem ansW
        (fun touched => ∀ a ∈ touched, a < ramTime c_exec qTot nIO)
        (fun _ snap₀ => ∃ s₀, W0.InvN qTot counts snap₀ s₀ ∧ W0.Reach qTot s₀)
        (RAMSnapshot.empty numRegs) (encode ()) ∧
      RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) pI pfI ansW
        (RAMSnapshot.empty numRegs) (encode ()) := by
    obtain ⟨hlBI, _, htimeI, hokI⟩ := compilePhase_compOKGHT_of_genOKCHT pcI
      (compileComp_hop1_okOnHT hwWin RAMMacros.none (hop1WireShortAns S ℓ w hw0) qcSpec.A qcSpec.qc
        hqcHT hXbI hOps.1 hU.init) (Nat.le_add_left _ 3)
    have hTchI_wire := fun {out c_end} =>
      touched_where_congr_pc_prog (out := out) (c_end := c_end) P_sat.init (pc₁ := pcI) (pc₂ := W0.rc.init) rfl
        (compInitPC_touched_where_at (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) hw0 RAMMacros.none
          qcSpec.A FB HB 3 (3 + compReq E EC P_sat.init) (hp2Kind HB Δ_init Δ₀ Δ₁ 0 0) Hm 50000 lI
          tBI (w + 25) 10 ((Nat.add_le_add_left ((by decide : 10 ≤ 23).trans hTSS_ge23) Hm).trans hHmB)
          _ hlBI P_sat.init hW_SI hLayI hHp0.1 hHp0.2 le_rfl le_rfl (encode ()) rfl
          ((htimeI (.cons () .nil)).trans (Nat.add_le_add_left hXbILe _))
          (compFitsW_congr_enc P_sat.init (sEnc_eq_aEnc ℓ X25519Pt) hFitsI) hokI pfI)
    have hHaltI := desSerOKG_totalGenOKCF_halts_wireIso eW ansW w (sEncA ℓ) qcSpec.A W0.rc.init
      P_sat.init hTotI ((Nat.le_add_left _ W0.rc.init.dst).trans hReqI.1) tBI pfI
      (RAMSnapshot.empty numRegs) (encode ()) (.cons () .nil) (Nat.add_le_add_left hXbILe _)
      le_rfl le_rfl id (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ W0.InvN qTot counts p.2 q.2)
      hFitsI (desSerOKG_of_desSerOK hDsI) hTchI_wire
      (fun _ snap₀ => ∃ s₀, W0.InvN qTot counts snap₀ s₀ ∧ W0.Reach qTot s₀)
      (fun _ _ v hv hRel => ⟨v.2, hRel.2, hReachI v hv⟩)
    exact ⟨ramPhaseHaltsStepAt_of_haltsAt W hw0 hNE rfl rfl hHaltI
        (fun h => touched_wireIso eW ansW (fun hW0 => hTchI_wire hW0) h),
      ramPhaseCanonQueriesWhere_of_desSerOK_wireIso eW ansW w (sEncA ℓ) qcSpec.A
        (hop1DomPred S ℓ w nIO hw0) (hop1OnlyBhQBufOK S ℓ nIO) W0.rc.init P_sat.init hCanI
        ((Nat.le_add_left _ W0.rc.init.dst).trans hReqI.1) tBI pfI (RAMSnapshot.empty numRegs)
        (encode ()) (.cons () .nil) (Nat.add_le_add_left hXbILe _) id
        (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ W0.InvN qTot counts p.2 q.2) hFitsI hQDomI hDsI⟩
  -- Handle phase: `stepCore` + strengthened flat halting/canonical queries
  let pcS := cliHandlePC S ℓ w X25519Pt hw4 FB (3 + compReq E EC P_sat.handle) (Δ₀ + Δ₁) lH
    (bhQueryTD w n) (cliNatTSS ℓ) 3
  have hn_le_nIO : n ≤ nIO := by dsimp only [nIO]; unfold sessionIOBound sessionGameAnsBound; omega
  have hRespTSOf : ∀ {m s gq}, W0.Reach (m + 1) s → (encode gq).length ≤ n →
      let ρ := Env.cons s (.cons ((SatC S ℓ w).qenc gq) .nil)
      ∀ v ∈ gsupp J qcSpec.A (wireEval P_sat.handle ρ),
        2 + 3 + (5 + (cliRespPairSer S ℓ w X25519Pt []).time ((SatC S ℓ w).qenc gq, v.1) + 5) ≤ cliNatTSS ℓ :=
    fun hReach hlen v hv => (cliRespPairSer_tS_le S ℓ w X25519Pt _ v.1).trans
      (Nat.add_le_add (Nat.mul_le_mul_left 64 (hResp1 _ _ _ hReach hlen v hv))
        (by decide : 5000 ≤ 50000))
  have hStepCore : ∀ m rem gq snap s, m < qTot → 0 < rem (bhQueryKind gq) →
      (∀ k, rem k ≤ counts k) → (encode gq).length ≤ n →
      W0.InvN (m + 1) rem snap s → W0.Reach (m + 1) s →
      let ρ := Env.cons s (.cons ((SatC S ℓ w).qenc gq) .nil)
      W0.rc.step.tPre + (35 * costAtS P_sat.handle ρ + W0.XS ρ) + W0.rc.step.tSuf + 1 ≤ W0.fS gq ∧
      DesSerOKG J w RAMMacros.none (sEncA ℓ) qcSpec.A W0.rc.step pH lH
        (35 * costAtS P_sat.handle ρ + W0.XS ρ) snap (ws.game.encQ gq) P_sat.handle ρ id
        (Hop1StepRelCanon S ℓ w nAns hw0 P_sat gq
          (W0.InvN m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)))) := by
    intro m rem gq snap s _ hremPos hremLe hlen hInv hReach ρ
    have hBud : W0.rc.step.tPre + (35 * costAtS P_sat.handle ρ + W0.XS ρ) + W0.rc.step.tSuf + 1 ≤ W0.fS gq := by
      rcases Fin.exists_fin_two.mp ⟨bhQueryKind gq, rfl⟩ with hk | hk
      · have h0 := hKind0 (m + 1) s gq hReach hk hlen
        change _ ≤ cliHop1FS S ℓ b qStart nIO gq
        unfold cliHop1FS; rw [show (bhQueryKind gq).val = 0 from by rw [hk]; rfl]; exact h0
      · have h1 := hKind1 s gq hk hlen
        change _ ≤ cliHop1FS S ℓ b qStart nIO gq
        unfold cliHop1FS; rw [show (bhQueryKind gq).val = 1 from by rw [hk]; rfl]; exact h1
    refine ⟨hBud, ?_⟩
    have hStepHp := step_hp2Kind_bounds HB Δ_init Δ_fin hremPos hremLe
      (show bhQueryTD w n + (35 * costAtS P_sat.handle ρ + W0.XS ρ) ≤ cliHop1FS S ℓ b qStart nIO gq by
        change (bhQueryTD w n + 5) + (35 * costAtS P_sat.handle ρ + W0.XS ρ) +
          (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤ cliHop1FS S ℓ b qStart nIO gq at hBud; omega)
    have hDs0 := desSerOKG_congr_pc_prog P_sat.handle (sEnc_eq_aEnc ℓ X25519Pt).symm (pc₁ := pcS) rfl
      (cliHandle_dsStep_strong_at hw4 RAMMacros.none qcSpec.A FB HB 3 (3 + compReq E EC P_sat.handle)
        _ _ Hm (Δ₀ + Δ₁) lH (35 * costAtS P_sat.handle ρ + W0.XS ρ) (bhQueryTD w n) (cliNatTSS ℓ) _
        (hTotS.1 pcS.offs pcS.dst pcS.pre.length) P_sat.handle (hRespTSOf hReach hlen) hW_SS hLayS
        hStepHp.1 hStepHp.2 hInv (compNat_inOK hw0 hFitsNIO (hlen.trans hn_le_nIO)) (bhQueryTD_mono hlen))
    refine desSerOKG_mono_rel hDs0 (fun p v hv ⟨⟨hBitsEq, hDecEq⟩, hInv'⟩ => ?_)
    have hAnsLe := hResp2 (m + 1) s gq hReach hlen v hv
    exact ⟨by dsimp only [ws, adapterWire]; rw [hDecEq, hBitsEq]; exact encode_bhCli_sigma_eq gq _, hDecEq,
      by rw [hBitsEq]; exact hAnsLe, hInv'⟩
  have hHandleFlat : ∀ m rem snap s (gq : (BhCliGA S ℓ).Domain),
      m < qTot → 0 < rem (bhQueryKind gq) → (∀ k, rem k ≤ counts k) →
      (∀ a ∈ snap.touched, a < ramTime c_exec qTot nIO) →
      W0.InvN (m + 1) rem snap s → W0.Reach (m + 1) s → (encode gq).length ≤ n →
      let tH := stepFuel w (phaseFuel 35 W0.rc.step P_sat.handle) ks ws.game gq
      RAMPhaseHaltsStepAt W w pH tH 1 W0.S_mem ansW
        (fun touched => ∀ a ∈ touched, a < ramTime c_exec qTot nIO)
        (fun out snap' =>
          out.length ≤ cliGameAnsBudget S ℓ qep gq ∧
          encode gq ++ out = encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
          ∃ s', W0.InvN m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) snap' s' ∧
            W0.Reach m s')
        snap (encode gq) ∧
      RAMPhaseCanonQueriesWhere W w (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq)) pH tH ansW
        snap (encode gq) := by
    intro m rem snap s gq hm hremPos hremLe hsnapTch hInv hReach hlen tH
    let ρ := Env.cons s (.cons ((SatC S ℓ w).qenc gq) .nil)
    obtain ⟨hBud, hDsS⟩ := hStepCore m rem gq snap s hm hremPos hremLe hlen hInv hReach
    have hFuelS : W0.rc.step.tPre + (35 * costAtS P_sat.handle ρ + W0.XS ρ) + W0.rc.step.tSuf + 1 ≤ tH :=
      hBud.trans (cliHop1FS_le_stepFuel_of S ℓ qep b qStart w n hwWin hℓ P_sat gq)
    have hFitsS_s := hFitsS m s gq hm hReach hlen
    have hroomS : compReq E EC P_sat.handle ≤ W0.rc.step.room :=
      (Nat.le_add_left _ W0.rc.step.dst).trans hReqS.1
    obtain ⟨hlBS, _, htimeS, hokS⟩ := compilePhase_compOKGHT_of_genOKCFHT pcS
      (compileComp_hop1_okAt_onOHT hwWin RAMMacros.none (hop1WireShortAns S ℓ w hw0) qcSpec.A qcSpec.qc
        hqcHT hXbS hOps.2.1 hU.handle) (Nat.le_add_left _ 3)
    let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
    have hStepHp := step_hp2Kind_bounds HB Δ_init Δ_fin hremPos hremLe
      (show bhQueryTD w n + (35 * costAtS P_sat.handle ρ + W0.XS ρ) ≤ cliHop1FS S ℓ b qStart nIO gq by
        change (bhQueryTD w n + 5) + (35 * costAtS P_sat.handle ρ + W0.XS ρ) +
          (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤ cliHop1FS S ℓ b qStart nIO gq at hBud; omega)
    have hTchS_wire := fun {out c_end} =>
      touched_where_congr_pc_prog (out := out) (c_end := c_end) P_sat.handle (pc₁ := pcS) (pc₂ := W0.rc.step) rfl
        (cliHandlePC_touched_where_at (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) hw4 RAMMacros.none
          qcSpec.A FB HB 3 (3 + compReq E EC P_sat.handle) _ _ Hm (Δ₀ + Δ₁) lH
          (35 * costAtS P_sat.handle ρ + W0.XS ρ) (bhQueryTD w n) (cliNatTSS ℓ) hHmB _ hlBS
          P_sat.handle gq (hRespTSOf hReach hlen) hW_SS hLayS hStepHp.1 hStepHp.2 snap hsnapTch hInv
          (compNat_inOK hw0 hFitsNIO (hlen.trans hn_le_nIO)) (bhQueryTD_mono hlen) (htimeS ρ)
          (compFitsW_congr_enc P_sat.handle (sEnc_eq_aEnc ℓ X25519Pt) hFitsS_s) hokS tH)
    have hHaltS := desSerOKG_totalGenOKCF_halts_wireIso eW ansW w (sEncA ℓ)
      qcSpec.A W0.rc.step P_sat.handle hTotS hroomS (35 * costAtS P_sat.handle ρ + W0.XS ρ) tH
      snap (encode gq) ρ le_rfl hFuelS le_rfl id
      (Hop1StepRelCanon S ℓ w nAns hw0 P_sat gq (W0.InvN m rem')) hFitsS_s hDsS hTchS_wire
      (fun out snap' => out.length ≤ cliGameAnsBudget S ℓ qep gq ∧
        encode gq ++ out = encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
        ∃ s', W0.InvN m rem' snap' s' ∧ W0.Reach m s')
      (fun out _ v hv hRel => by
        have hOutEq : out = @encode ((BhCliGA S ℓ).Range gq) (OracleRangeCodec.codec gq)
            ((SatC S ℓ w).rdec gq v.1) := by
          have h1 := hRel.1; rw [hRel.2.1] at h1; dsimp only [id] at h1
          rw [← encode_bhCli_sigma_eq gq _] at h1; exact List.append_cancel_left h1
        exact ⟨by rw [hOutEq]; exact hResp3 (m + 1) s gq hReach hlen v hv,
          hRel.1, v.2, hRel.2.2.2, hReachS m s hm hReach gq hlen v hv⟩)
    refine ⟨ramPhaseHaltsStepAt_of_haltsAt W hw0 hNE rfl rfl hHaltS
        (fun h => touched_wireIso eW ansW (fun hW0 => hTchS_wire hW0) h), ?_⟩
    have hqcCanK := cliHop1QueryCodeTotal_canonOn_inst S ℓ w hwWin hℓ (B_cost := 35)
      (hop1KindMatchDomPred S ℓ w nIO hw0 (bhQueryKind gq))
      (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq))
      (fun _ _ _ ⟨hlenX, bq, hkq, hbs⟩ =>
        ⟨bq, hkq, by rw [hbs, List.length_cons] at hlenX; omega, by rw [hbs, List.length_cons], hbs⟩)
    have hCanSK := genCanonCF_congr_EC P_sat.handle hEC
      (asmCompileComp_canonAtOn_on E sc qcSpec.qc concreteCompMapCfmCode hExtOn hSampOK hqcCanK
        (concreteLoopCanonOK sc qcSpec.qc (le_refl 35)) (by decide) hwB
        (compXB_congr_EC P_sat.handle hEC.symm hXbS) hOps.2.1 hU.handle)
    generalize (tH : ℕ) = fuelH
    exact hop1_canon_wire hCanSK hroomS le_rfl hFitsS_s (hQDomK (m + 1) s gq hReach hlen) hDsS
  -- Finish phase: `DesSerOKG`, halting + touched + canonical queries
  let pcF := compFinishPC ℓ w X25519Pt hw0 FB (3 + compReq E EC P_sat.finish) 5000 lF (w + 50) 23 3
  have hBoolLen : ∀ bOut : Bool, (encode bOut).length ≤ nIO := fun bOut =>
    (le_of_eq (show (encode bOut).length = 1 by cases bOut <;> rfl)).trans
      ((by norm_num : 1 ≤ 2 ^ 28 + 2 ^ 23).trans (two_pow_28_le_sessionIOBound ℓ qep n))
  have hDsF : ∀ m rem snap s bOut, m ≤ qTot → (∀ k, rem k ≤ counts k) →
      W0.InvN m rem snap s → W0.Reach m s →
      DesSerOKG J w RAMMacros.none (sEncA ℓ) qcSpec.A W0.rc.fin pF lF tBF snap (ws.cAOut.encode bOut)
        P_sat.finish (.cons s (.cons bOut .nil)) id (fun p o => ws.cOut.decodeOut p.1 = o) := fun m rem snap s bOut _ _ hInv _ =>
    desSerOKG_congr_pc_prog P_sat.finish (sEnc_eq_aEnc ℓ X25519Pt).symm (pc₁ := pcF) rfl
      (compFinishPC_desSerOKG_at hw0 RAMMacros.none qcSpec.A FB HB 3 (3 + compReq E EC P_sat.finish)
        (hpOf rem) Hm 5000 lF tBF (w + 50) 23 _
        (hTotF.1 pcF.offs pcF.dst pcF.pre.length) P_sat.finish ws.cAOut ws.cOut rfl rfl hW_SF hLayF
        (Nat.add_le_add_right (hp2Kind_mono (Nat.sub_le _ _) (Nat.sub_le _ _)) Δ_fin) le_rfl le_rfl
        hInv (compNat_inOK hw0 hFitsNIO (hBoolLen bOut)))
  have hFinishHC : ∀ m rem snap s (bOut : Bool), m ≤ qTot → (∀ k, rem k ≤ counts k) →
      (∀ a ∈ snap.touched, a < ramTime c_exec qTot nIO) → W0.InvN m rem snap s → W0.Reach m s →
      RAMPhaseHaltsStepAt W w pF pfF 0 W0.S_mem ansW
        (fun touched => ∀ a ∈ touched, a < ramTime c_exec qTot nIO)
        (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail)) snap (encode bOut) ∧
      RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) pF pfF ansW snap (encode bOut) := by
    intro m rem snap s bOut hm hremLe hsnapTch hInv hReach
    have hFitsF_s := hFitsF m s bOut hm hReach
    have hroomF : compReq E EC P_sat.finish ≤ W0.rc.fin.room :=
      (Nat.le_add_left _ W0.rc.fin.dst).trans hReqF.1
    obtain ⟨hlBF, _, htimeF, hokF⟩ := compilePhase_compOKGHT_of_genOKCHT pcF
      (compileComp_hop1_okOnHT hwWin RAMMacros.none (hop1WireShortAns S ℓ w hw0) qcSpec.A qcSpec.qc
        hqcHT hXbF hOps.2.2 hU.finish) (Nat.le_add_left _ 3)
    let hpCur := hpOf rem
    have hHpFin : hpCur + Δ_fin ≤ Hm :=
      Nat.add_le_add_right (hp2Kind_mono (Nat.sub_le _ _) (Nat.sub_le _ _)) Δ_fin
    have hinB : InOK w HB (encode bOut) := compNat_inOK hw0 hFitsNIO (hBoolLen bOut)
    have hTchF_wire := fun {out c_end} =>
      touched_where_congr_pc_prog (out := out) (c_end := c_end) P_sat.finish (pc₁ := pcF) (pc₂ := W0.rc.fin) rfl
        (compFinishPC_touched_where_at (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) hw0 RAMMacros.none
          qcSpec.A FB HB 3 (3 + compReq E EC P_sat.finish) hpCur Hm 5000 lF tBF (w + 50) 23
          ((Nat.add_le_add_left hTSS_ge23 Hm).trans hHmB) _ hlBF P_sat.finish hW_SF hLayF hHpFin
          le_rfl le_rfl snap hsnapTch hInv (encode bOut) rfl hinB
          ((htimeF (.cons s (.cons bOut .nil))).trans (Nat.add_le_add_left (hXbFLe s bOut) _))
          (compFitsW_congr_enc P_sat.finish (sEnc_eq_aEnc ℓ X25519Pt) hFitsF_s) hokF pfF)
    have hDsF_bits := desSerOKG_congr_pc_prog P_sat.finish (sEnc_eq_aEnc ℓ X25519Pt).symm
      (pc₁ := pcF) rfl (compFinishPC_desSerOKG_bits_at hw0 RAMMacros.none qcSpec.A FB HB 3
        (3 + compReq E EC P_sat.finish) hpCur Hm 5000 lF tBF (w + 50) 23 _ hlBF P_sat.finish hW_SF
        hLayF hHpFin le_rfl le_rfl hInv hinB)
    have hHaltF := desSerOKG_totalGenOKCF_halts_wireIso eW ansW w (sEncA ℓ) qcSpec.A W0.rc.fin
      P_sat.finish hTotF hroomF tBF pfF snap (encode bOut) (.cons s (.cons bOut .nil))
      (Nat.add_le_add_left (hXbFLe s bOut) _) le_rfl le_rfl id (fun p o => p.1 = encode o)
      hFitsF_s hDsF_bits hTchF_wire
      (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail))
      (fun out _ v _ hRel => ⟨v, [], by change out = encode v at hRel; rw [hRel]; cases v <;> rfl⟩)
    exact ⟨ramPhaseHaltsStepAt_of_haltsAt W hw0 hNE rfl rfl hHaltF
        (fun h => touched_wireIso eW ansW (fun hW0 => hTchF_wire hW0) h),
      ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso eW ansW w (sEncA ℓ) qcSpec.A
        (hop1DomPred S ℓ w nIO hw0) (hop1OnlyBhQBufOK S ℓ nIO) W0.rc.fin P_sat.finish hCanF
        hroomF tBF pfF snap (encode bOut) (.cons s (.cons bOut .nil))
        (Nat.add_le_add_left (hXbFLe s bOut) _) id (fun p o => ws.cOut.decodeOut p.1 = o)
        hFitsF_s (hQDomF s bOut) (hDsF m rem snap s bOut hm hremLe hInv hReach)⟩
  refine ⟨⟨hCapsI, hCapsS, hCapsF, hReqI, hReqS, hReqF,
    cliHop1_of_tInit_add_tFin_le S ℓ qep b qStart qDR w n hwWin hℓ P_sat cIEq cFEq,
    hReachI, hReachS, hXbI, hXbILe, hXbS, hXbF, fun _ _ _ s bOut _ _ _ _ => hXbFLe s bOut,
    hFitsI, fun m _ gq _ s hm _ _ hlen _ hR => hFitsS m s gq hm hR hlen,
    fun m _ _ s bOut hm _ _ hR => hFitsF m s bOut hm hR,
    fun gq _ => cliHop1FS_le_stepFuel_of S ℓ qep b qStart w n hwWin hℓ P_sat gq,
    hDsI, hStepCore, hDsF, hInitHC, fun m rem snap s gq hm hremPos hremLe hsnapTch hInv hReach hlen =>
      hop1_step_weaken (hHandleFlat m rem snap s gq hm hremPos hremLe hsnapTch hInv hReach hlen)
        (fun _ _ ⟨bq, _, hL, hR, hB⟩ => ⟨hR ▸ Nat.add_le_add_right hL 1, bq, hB⟩),
    hFinishHC⟩, hHandleFlat⟩

section SpecInst
variable (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart qDR w n : ℕ)
  (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
include hS

private theorem cliHop1_specA (hq192 : qStart < 2 ^ 192) :
    Hop1SpecA S ℓ b qStart w hwWin (QSpec S ℓ w hwWin hℓ).A (hop1EC S ℓ w hwWin hℓ)
      (PSatW S ℓ b qStart w hwWin) := by
  rw [qspec_A_eq]
  let hw0 := hwPos hwWin; let hA := cliHop1AnsPred_bounds S ℓ w hw0; let qc := (QSpec S ℓ w hwWin hℓ).qc
  obtain ⟨hOps, hNodes, hSz⟩ := cliAdapterHop1PureSat_static_bounds hS ℓ b hw0 hq192
  obtain ⟨sI, sH, sF, qI, qH, qF⟩ := cliAdapterHop1PureSat_simple_and_queries S ℓ b qStart w hw0
  obtain ⟨cI, _, cF, _⟩ := cliAdapterHop1PureSat_exact_metrics S ℓ b qStart w hw0
  exact ⟨⟨hOps, hNodes, hSz, cliAdapterHop1PureSat_queriesIn_active S ℓ b qStart w hw0⟩,
    ⟨sI, sH, sF, qI, qH, qF, cI, cF⟩,
    ⟨hop1_compXB_init S ℓ b qStart w hwWin hA qc, hop1_exactX_init_le S ℓ b qStart w hwWin hA qc,
     hop1_compXB_handle S ℓ b qStart w hwWin hA qc, hop1_compXB_finish S ℓ b qStart w hwWin hA qc,
     hop1_exactX_finish_le S ℓ b qStart w hwWin hA qc⟩⟩

section
attribute [local irreducible] wireEval gsupp WireQDom

private theorem cliHop1_specB1 (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR) :
    Hop1SpecB1 S ℓ qep (b.q_total + qStart + qDR) w n hwWin (QSpec S ℓ w hwWin hℓ).A
      (PSatW S ℓ b qStart w hwWin) (Hop1Reach S ℓ b qStart w (hwPos hwWin)) := by
  rw [qspec_A_eq]
  let hw0 := hwPos hwWin
  let A := cliHop1AnsPred S ℓ w hw0 (18 * ℓ + 2 ^ 26)
  let hA := cliHop1AnsPred_bounds S ℓ w hw0
  exact ⟨⟨hop1Reach_init S ℓ b qStart w (b.q_total + qStart + qDR) hwWin A,
    hop1Reach_step S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA⟩,
   ⟨hop1_wireQDom_init S ℓ b qStart w (sessionIOBound ℓ qep n) hw0 A,
    @hop1_wireQDom_handle_kindMatch S ℓ qep b qStart qDR w n hwWin hS hℓ hWC A hA,
    hop1_wireQDom_finish S ℓ b qStart w (sessionIOBound ℓ qep n) hw0 A⟩⟩

end

private theorem cliHop1_specB2 (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR) :
    Hop1SpecB2 S ℓ (b.q_total + qStart + qDR) w n hwWin (QSpec S ℓ w hwWin hℓ).A
      (PSatW S ℓ b qStart w hwWin) (Hop1Reach S ℓ b qStart w (hwPos hwWin)) :=
  let A := (QSpec S ℓ w hwWin hℓ).A; let hA := cliHop1AnsPred_bounds S ℓ w (hwPos hwWin)
  ⟨hop1_compFitsW_init S ℓ b qStart w hwWin A,
   hop1_compFitsW_handle S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA,
   hop1_compFitsW_finish S ℓ b qStart w hwWin (qTot := b.q_total + qStart + qDR) A⟩

section
attribute [local irreducible] wireEval gsupp

private theorem cliHop1_specC1 (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR) :
    Hop1SpecC1 S ℓ qep w n hwWin (QSpec S ℓ w hwWin hℓ).A
      (PSatW S ℓ b qStart w hwWin) (Hop1Reach S ℓ b qStart w (hwPos hwWin)) := by
  rw [qspec_A_eq]
  let hA := cliHop1AnsPred_bounds S ℓ w (hwPos hwWin)
  exact ⟨hop1_resp_bits_le S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA,
    hop1_resp_bits_le_ansBound S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA,
    hop1_resp_bits_le_cliBudget S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA⟩

end

private theorem cliHop1_specC2 (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR) :
    Hop1SpecC2 S ℓ qep b qStart w n hwWin (QSpec S ℓ w hwWin hℓ).A (hop1EC S ℓ w hwWin hℓ)
      (PSatW S ℓ b qStart w hwWin) (Hop1Reach S ℓ b qStart w (hwPos hwWin)) := by
  rw [qspec_A_eq, qspec_EC_eq]
  let hA := cliHop1AnsPred_bounds S ℓ w (hwPos hwWin)
  let hQXQ := cliHop1QueryCodeTotal_xq_bounds S ℓ w hwWin
  exact ⟨hop1_step_budget_kind0 S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA hQXQ,
    hop1_step_budget_kind1 S ℓ qep b qStart w n hwWin hA hQXQ⟩

end SpecInst

local notation "Hop1Bundle" S:max ℓ:max qep:max b:max qS:max qs:max w:max n:max hw:max hS:max hℓ:max hWC:max hF:max =>
  abstract_cliHop1_bundle S ℓ qep b qS qs w n hw hℓ hWC hF
    (PSatW S ℓ b qS w hw) (Hop1Reach S ℓ b qS w (hwPos hw))
    (cliHop1_specA S ℓ b qS w hw hS hℓ
      (lt_of_le_of_lt hWC.1 (Nat.pow_lt_pow_right (by decide) (by have := hw.2; omega))))
    (cliHop1_specB1 S ℓ qep b qS (qDRSum qS qs) w n hw hS hℓ hWC)
    (cliHop1_specB2 S ℓ qep b qS (qDRSum qS qs) w n hw hS hℓ hWC)
    (cliHop1_specC1 S ℓ qep b qS (qDRSum qS qs) w n hw hS hℓ hWC)
    (cliHop1_specC2 S ℓ qep b qS (qDRSum qS qs) w n hw hS hℓ hWC)

/-- Unified `CliHop1PhaseResidual` constructor under `Hop1WidthCore` and `Fits w (ramTime ...)`. -/
noncomputable def cliHop1PhaseResidualInst (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart (qDRSum qStart qs))
    (hFitsRam : Fits w (ramTime (cliAdapterStepCostMin S ℓ b qStart (qDRSum qStart qs))
      (b.q_total + qStart + qDRSum qStart qs) (sessionIOBound ℓ qep n))) :
    CliHop1PhaseResidual S ℓ qep b qStart qs w n hwWin (QSpec S ℓ w hwWin hℓ) where
  w0 := cliHop1PhaseWitness S ℓ qep b qStart qs w n hwWin hℓ
  ok := (Hop1Bundle S ℓ qep b qStart qs w n hwWin hS hℓ hWC hFitsRam).1

private theorem cliHop1RC_of_caps27 (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR) (P_sat : Hop1Red S ℓ w hwWin)
    (hNodes : compNodes P_sat.init + compNodes P_sat.handle + compNodes P_sat.finish ≤ 100000)
    (hlI : compLen (hop1EMF ℓ w) (hop1EC S ℓ w hwWin hℓ) P_sat.init ≤ 2 ^ 24)
    (hlH : compLen (hop1EMF ℓ w) (hop1EC S ℓ w hwWin hℓ) P_sat.handle ≤ 2 ^ 24)
    (hlF : compLen (hop1EMF ℓ w) (hop1EC S ℓ w hwWin hℓ) P_sat.finish ≤ 2 ^ 24) :
    let E := hop1EMF ℓ w; let EC := hop1EC S ℓ w hwWin hℓ
    let rc := cliHop1RC_of S ℓ qep b qStart w n hwWin hℓ P_sat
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
  let nIO := sessionIOBound ℓ qep n
  obtain ⟨_, hFB193, hHB193, rI, rS, rF⟩ :=
    cliHop1_base_req_bounds S ℓ qep b qStart qDR w n hwWin hℓ P_sat hWC
  have hWide390 : ∀ (r : Fin numRegs) {v : ℕ}, v ≤ 2 ^ 193 → wideBits (2 ^ 27) (RAMInstr.const r v) ≤ 390 := by
    intro r v hv
    have hr : r.val < 16 := by simpa [numRegs] using r.isLt
    have h16 : 16 ≤ 2 ^ 193 := by norm_num
    have h193 : natFieldBits (2 ^ 193) = 390 := by simpa using natFieldBits_two_pow 193
    exact (wideBits_le _ _).trans ((natFieldBits_mono (n' := 2 ^ 193) (by show max r.val v ≤ 2 ^ 193; omega)).trans (by omega))
  have hHBw := hWide390 regHp hHB193; have hFBw := hWide390 regFp hFB193
  have h8ell : wideBits (2 ^ 27) (RAMInstr.const rN (8 * ℓ)) = 0 := by
    have hr : rN.val < 16 := by simp
    dsimp only [wideBits, fmax]; exact ite_eq_left_iff.2 fun h => absurd (max_le (by omega) (by omega)) h
  obtain ⟨hInitPC, hStepPC, hFinPC⟩ := cliHop1RC_of_size_wide S ℓ qep b qStart w n hwWin hℓ P_sat
    (2 ^ 27) (by norm_num) (hwWin.2.trans (by norm_num)) (by omega) (by omega) (by omega)
  let h193 := fun {Γ t} (c : Comp _ _ Γ t) (h : compReq E EC c ≤ 7 * compNodes c) (hn : compNodes c ≤ 100000) =>
    show 3 + compReq E EC c ≤ 2 ^ 27 by dsimp only [E, EC] at h ⊢; omega
  exact ⟨⟨hInitPC.1, by rw [hInitPC.2.1]; omega, fun k hk => (hInitPC.2.2 k hk).trans (by norm_num),
      h193 P_sat.init rI (by omega)⟩,
    ⟨hStepPC.1, by rw [hStepPC.2.1, h8ell]; omega, fun k hk => (hStepPC.2.2 k hk).trans (by norm_num),
      h193 P_sat.handle rS (by omega)⟩,
    ⟨hFinPC.1, by rw [hFinPC.2.1]; omega, fun k hk => (hFinPC.2.2 k hk).trans (by norm_num),
      h193 P_sat.finish rF (by omega)⟩⟩

section PublicWidthInst
variable (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ)
  (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
  (hW : RAMWidthOK w
    (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (qDRSum qStart qs))
      (b.q_total + qStart + qDRSum qStart qs) (sessionIOBound ℓ qep n))
    (sessionIOBound ℓ qep n))
include hS hℓ hW

/-- Direct `CliHop1PhaseResidual` constructor under `RAMWidthOK w (16 * ramTime ...) nIO`. -/
noncomputable def cliHop1PhaseResidual_of_ramWidthOK :
    CliHop1PhaseResidual S ℓ qep b qStart qs w n hwWin (QSpec S ℓ w hwWin hℓ) :=
  cliHop1PhaseResidualInst S ℓ qep b qStart qs w n hwWin hS hℓ
    (hop1WidthCore_of_ramWidthOK hwWin hW) (fits_ramTime_of_ramWidthOK hW)

/-- Strengthened handle-phase halting + kind-preserving canonical-query theorem. -/
theorem cliHop1_handle_halts_canon_flat :
    let H := cliHop1PhaseResidual_of_ramWidthOK S ℓ qep b qStart qs w n hwWin hS hℓ hW
    let R₁ := cliHop1Transducer S ℓ qep b qStart qs w n hwWin (QSpec S ℓ w hwWin hℓ) H
    let nIO := sessionIOBound ℓ qep n; let qDR := qDRSum qStart qs
    let qTot := b.q_total + qStart + qDR; let counts := bhKindCounts b qStart qDR
    let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
      (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
    let ws := adapterWire S ℓ
    ∀ m rem snap s (gq : (BhCliGA S ℓ).Domain),
      m < qTot → 0 < rem (bhQueryKind gq) → (∀ k, rem k ≤ counts k) →
      (∀ a ∈ snap.touched, a < ramTime c_exec qTot nIO) →
      H.w0.InvN (m + 1) rem snap s → H.w0.Reach (m + 1) s → (encode gq).length ≤ n →
      let tH := stepFuel w R₁.tStep R₁.tStepK ws.game gq
      RAMPhaseHaltsStepAt W w R₁.handleP tH 1 H.w0.S_mem ansW
        (fun touched => ∀ a ∈ touched, a < ramTime c_exec qTot nIO)
        (fun out snap' =>
          out.length ≤ cliGameAnsBudget S ℓ qep gq ∧
          encode gq ++ out = encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
          ∃ s', H.w0.InvN m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) snap' s' ∧
            H.w0.Reach m s')
        snap (encode gq) ∧
      RAMPhaseCanonQueriesWhere W w (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq)) R₁.handleP tH ansW
        snap (encode gq) :=
  (Hop1Bundle S ℓ qep b qStart qs w n hwWin hS hℓ
    (hop1WidthCore_of_ramWidthOK hwWin hW) (fits_ramTime_of_ramWidthOK hW)).2

/-- Tight `N = 2 ^ 27` `PhaseCode` framing bounds on `(cliHop1PhaseResidual_of_ramWidthOK ...).w0.rc`. -/
theorem cliHop1PhaseResidual_of_ramWidthOK_rc_caps27
    (hlI : compLen (hop1EMF ℓ w)
      (concreteExtCodeC (O := AtO ℓ) (adapterSampCodeR S ℓ w (hwPos hwWin)) (QSpec S ℓ w hwWin hℓ).qc)
      (PSatW S ℓ b qStart w hwWin).init ≤ 2 ^ 24)
    (hlH : compLen (hop1EMF ℓ w)
      (concreteExtCodeC (O := AtO ℓ) (adapterSampCodeR S ℓ w (hwPos hwWin)) (QSpec S ℓ w hwWin hℓ).qc)
      (PSatW S ℓ b qStart w hwWin).handle ≤ 2 ^ 24)
    (hlF : compLen (hop1EMF ℓ w)
      (concreteExtCodeC (O := AtO ℓ) (adapterSampCodeR S ℓ w (hwPos hwWin)) (QSpec S ℓ w hwWin hℓ).qc)
      (PSatW S ℓ b qStart w hwWin).finish ≤ 2 ^ 24) :
    let rc := (cliHop1PhaseResidual_of_ramWidthOK S ℓ qep b qStart qs w n hwWin hS hℓ hW).w0.rc
    let hw0 := hwPos hwWin; let qcSpec := QSpec S ℓ w hwWin hℓ; let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := AtO ℓ) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let P_sat := cliAdapterHop1PureSat S ℓ b qStart w hw0
    (rc.init.pre.length + rc.init.suf.length ≤ 39 ∧
      wideSum (2 ^ 27) rc.init.pre + wideSum (2 ^ 27) rc.init.suf ≤ 780 ∧
      (∀ k ∈ rc.init.offs, k ≤ 2 ^ 27) ∧ rc.init.dst + compReq E EC P_sat.init ≤ 2 ^ 27) ∧
    (rc.step.pre.length + rc.step.suf.length ≤ 15266 ∧
      wideSum (2 ^ 27) rc.step.pre + wideSum (2 ^ 27) rc.step.suf ≤ 390 ∧
      (∀ k ∈ rc.step.offs, k ≤ 2 ^ 27) ∧ rc.step.dst + compReq E EC P_sat.handle ≤ 2 ^ 27) ∧
    (rc.fin.pre.length + rc.fin.suf.length ≤ 63 ∧
      wideSum (2 ^ 27) rc.fin.pre + wideSum (2 ^ 27) rc.fin.suf ≤ 390 ∧
      (∀ k ∈ rc.fin.offs, k ≤ 2 ^ 27) ∧ rc.fin.dst + compReq E EC P_sat.finish ≤ 2 ^ 27) := by
  have hWC := hop1WidthCore_of_ramWidthOK hwWin hW
  have hq192 : qStart < 2 ^ 192 :=
    lt_of_le_of_lt hWC.1 (Nat.pow_lt_pow_right (by decide) (by have := hwWin.2; omega))
  obtain ⟨_, hNodes, _⟩ := cliAdapterHop1PureSat_static_bounds hS ℓ b (hwPos hwWin) hq192
  exact cliHop1RC_of_caps27 S ℓ qep b qStart (qDRSum qStart qs) w n hwWin hℓ hWC
    (PSatW S ℓ b qStart w hwWin) hNodes hlI hlH hlF

end PublicWidthInst

end PhaseResidualInst

end Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile
