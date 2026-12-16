/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Auto.StaticCaps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.Auto.AstMetric
import Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport
import Computational.Proofs.E2E.Dsl.CliAdapterCosted
import Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs
import Computational.Proofs.E2E.Dsl.CliAdapterTblByKind
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExprCompileOn
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineBlobEq
import Computational.Proofs.WordRAM.Compile.InlineLitOps
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Cli.AdapterBhBij
import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.GenOKCAt
import Computational.Proofs.WordRAM.Form1.KindBudgetRAM
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.WireBijIso
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# Hop-1 Compiled CLI Adapter Transducer Spine & Kernel Assembly (`CliHop1Inst`)

Untrusted proof-only module constructing `cliHop1Transducer` for `Hop1AdapterList.cliAdapterHop1Prog`
and discharging static-AST, pure-op, per-kind step-fuel, query-cap, and `CliHop1PhaseResidual`
obligations.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllQueriesFit BitCodec Fits LawfulBitCodec OracleRAMTransducer RAMCfg
  RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep RAMWidthOK
  RAMWordWindow ansBudgetSum evalRAMPhase packBits ramCanonQueriesWhere ramInstrPreCost ramLoad
  ramQueryIOK ramQueryPreOK ramRunHaltsAt ramRunPhase ramRunWithin ramStep ramStepWithin ramTime
  ramTime0 ramTimeK restrictAnsAt runRAMHandleLoop runnerIOK specAnsAt stepFuel supportAnsAt
  unpackWords wordsFor writeWords)
open _root_.MainSecurity.RAMBound (ramKindIO)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open CryptoVerification.SignalSession (stdinCapBytes)
open CryptoVerification.E2E (BHDRCtlQuery CliGameAdversary bhAdapterCostBudget
  bhAdapterCostBudgetByKind bhCtlUnStart bhKindCounts bhQueryKind cliGameAdversaryReassoc
  e2eBhAdapterCodec e2eBhAdapterIface)
open CryptoVerification.E2E.Abstract (BhCliGA BhGA MPrimGA ModelPrimBundle cliAdapterStepCostMin
  mprimAnsBudget sessionAnsSlack sessionGameAnsBound sessionIOBound simMPrimAdv)
open CryptoVerification.E2E.RAM (BhCliG BhG MPrimG ModelPrimArgs adapterWire)
open CryptoVerification.E2E.Costed (E2EPureOp FinT PB bundleT e2eAdapterCodec e2eAdapterIface
  e2eAdapterOps e2eSig hdrT keyIndQT keyIndRT sidT smQenc)
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction Env Expr GameCodec Iface Ops Sig Ty Var
  anyML atomicAdapterOps atomicPureOps atomicSig bits consumeFirstML findML foldML handlerImpl
  iterM mapML reductionSizeBudget)
open Computational.Proofs.E2E.Dsl.AtomicLiftDefs (GameCodecHom IfaceHom OpsHom adapterCodecHom
  adapterIfaceHom adapterOpsHom castComp castCompCtx castExpr mapComp mapComp_cost mapComp_size
  mapCostedReduction mapEnv mapExpr mapTy mapVar toAtomicVal_surjective toDen toVal ιSort)
open Computational.Proofs.E2E.Dsl.CliAdapterCosted (cliAdapterChArm cliAdapterDlArm
  cliAdapterIjArm cliAdapterStateTy cliAdapterTrArm cliAliceUpdateStateExpr cliBobUpdateStateExpr
  cliToModelAdapterProg drvMirrorTy finish_cost_cliToModelAdapterProg
  init_cost_cliToModelAdapterProg opkOkPredExpr sidEqExpr)
open Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs (capOkBytesExpr cliQuery initRegIdExpr
  isEmptyBytesExpr)
open Computational.Proofs.E2E.Dsl.CliAdapterTblByKind (isRoQueryExpr)
open Computational.Proofs.E2E.Dsl.TablesHonest (adapterCrArm adapterCrArm_cost adapterCrArm_size
  adapterNoneSmRespExpr adapterPureOp cost_adapterPureOp size_adapterPureOp)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_nat lawfulBitCodec_prod
  lawfulBitCodec_sum)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR OpQTbl RestQ SampQTbl TEmbed WireBij
  guardQ inlRed_eval liftC liftE liftRed qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (adapterIface adapterRest adapterWireBij)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelAdapterTbl modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.none' OpQTbl.sum adapterTbl curveTbl
  noStbl)
open Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_mono)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (astCompM astCompM_reSampC)
open Computational.Proofs.WordRAM.Compile.Auto.StaticCaps (qFree_of_exprOps)
open Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport (astCompM_compSizeSpec
  astCompM_compUnInl astCompM_congr_noSamples_ops astCompM_inlR
  astCompM_liftC_of_untabled_noSamples astCompM_mapComp castCompCtx_eq_self compOps_mono
  compSizeSpec compUnInl_costAtS exprOps_mono inlR_metrics liftC_metrics_of_untabled_noSamples
  mapComp_costAtS noSamples_mapComp noSamples_reSampC pullSpecInlOp pullSpecInlR pullSpecWithOpQ
  reSampC_costAtS_of_noSamples)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes compNodes_le)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (PCCaps)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps ExtWOp RedOps
  compSize_le_two_dslCompSize dslCompSize dslExprSize genW_mono_L)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueryCodeOKOn queriesIn_true)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFOpB compMFOpB_covers)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK RedCode compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR QueryW SampCode
  concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE_extOKOn)
open Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord (encodeSessionRecordOp
  encodeSessionRecordOp_OK genW_encodeSessionRecord)
open Computational.Proofs.WordRAM.Compile.InlineLitOps (atomicLitTbl_covers_bytesLit
  atomicLitTbl_covers_pbytesLit)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred compSize gsupp numRegs wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (redOps_inlRed redOps_liftRed
  redOps_liftRed_of_untabled redQueriesIn_inlRed redQueriesIn_liftRed tblPostOps_of_opFree)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn compOps_reSampC cost_reSampC reSampC
  reSampI reSampR size_reSampC)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR)
open Computational.Proofs.WordRAM.Form1.Cli.AdapterBhBij (bhAdapterWireBij)
open Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds (adapterBaseMP)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker (hop1HonestW)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (M_id_on M_on M_opk_on M_send_on
  M_spk_on cliAdapterHop1Atomic cliAdapterHop1Handle cliAdapterHop1Prog cliAdapterKiOrCtlArmHop1
  cliAdapterSmDispatch cliDslBA_hop1 guardPromoteHop1Expr stepBaseMirrorHop1Expr)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (bhAnsBudgetTight)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (ExtLSize QueryLOn
  compFullEMF_extBounds_193)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (ramPhaseHaltsAt_of_stepAt)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp compBaseMFTbl_OK
  compFullEMF compFullTbl compOpSizeCap compUnInl compUnInl_cost compUnInl_eval compUnInl_size
  queriesIn_compUnInl redOps_opSize_le redOps_redUnInl redUnInl redUnInl_eval)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)
open Computational.Proofs.WordRAM.Form1.KindBudgetRAM (hio_of_scaled)
open Computational.Proofs.WordRAM.Form1.KindFuel (stepFuel_cons withKindFuels)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_keyIndQuery lawful_sessionId)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_sessG_domain)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (clsPredTwoSum)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (liftPred)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (BridgeCompatJ liftRestRed)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij WireIso.ofBij_bridge)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)

/-! ## §1. Re-Sampled CLI Adapter Interface, `e2eBhAdapterCodecSat`, & Sample/Table Freedom -/

section ReSampledIfaceAndCodec

/-- Re-sampled `e2eBhAdapterIface` replacing `atomicBaseSamplers` with macro-free `atomicBaseRand`
via `atomicSampFn`. -/
@[expose] def e2eBhAdapterIfaceR (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (w : ℕ) (hw0 : 0 < w) :
    Iface (atomicSig ℓ Pt) (unifSpec + BhG S ℓ) :=
  reSampI (e2eBhAdapterIface S ℓ Pt) (atomicSampFn ℓ Pt w hw0)

/-- Exact two-sided `WireBij` of `e2eBhAdapterIfaceR` onto `BhG S ℓ`. -/
@[expose] def bhAdapterWireBijR (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (w : ℕ) (hw0 : 0 < w) :
    WireBij (BhG S ℓ) (e2eBhAdapterIfaceR S ℓ Pt w hw0) :=
  let B := bhAdapterWireBij S ℓ Pt
  { toQ := B.toQ, enc_eq := B.enc_eq, ofQ := B.ofQ, ofQ_toQ := B.ofQ_toQ, toQ_ofQ := B.toQ_ofQ
    ansBack := B.ansBack, dec_heq := B.dec_heq, ansFwd := B.ansFwd
    back_fwd := B.back_fwd, fwd_back := B.fwd_back }

/-- Macro-free lifted compile interface for the Hop-1 CLI adapter over
`unifSpec + (MPrimG ℓ X25519Pt + BhG S ℓ)`. -/
noncomputable abbrev adapterCompileIfaceR (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) :
    Iface (atomicSig ℓ X25519Pt) (unifSpec + (MPrimG ℓ X25519Pt + BhG S ℓ)) :=
  adapterIface ℓ X25519Pt (BhG S ℓ) (adapterBaseMP ℓ) (e2eBhAdapterIfaceR S ℓ X25519Pt w hw0)

/-- Two-sided `WireBij` of `adapterCompileIfaceR S ℓ w hw0` onto `MPrimG ℓ X25519Pt + BhG S ℓ`. -/
@[expose] noncomputable def adapterWireBijR (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) :
    WireBij (MPrimG ℓ X25519Pt + BhG S ℓ) (adapterCompileIfaceR S ℓ w hw0) :=
  adapterWireBij ℓ X25519Pt (BhG S ℓ) (adapterBaseMP ℓ)
    (e2eBhAdapterIfaceR S ℓ X25519Pt w hw0) (bhAdapterWireBijR S ℓ X25519Pt w hw0)

@[reducible] noncomputable instance instAdapterDomCodecR (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) :
    BitCodec (Σ g : (adapterCompileIfaceR S ℓ w hw0).Tag,
      ((adapterCompileIfaceR S ℓ w hw0).dom g).denote) :=
  (adapterWireBijR S ℓ w hw0).domCodec

@[reducible] noncomputable instance instAdapterPairCodecR (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) :
    BitCodec (Σ q : (Σ g : (adapterCompileIfaceR S ℓ w hw0).Tag,
      ((adapterCompileIfaceR S ℓ w hw0).dom g).denote),
      (wireSpec (adapterCompileIfaceR S ℓ w hw0)).Range q) :=
  (adapterWireBijR S ℓ w hw0).pairCodec

/-- Unconditional `WireIso` from `wireSpec (adapterCompileIfaceR S ℓ w hw0)` onto
`MPrimG ℓ X25519Pt + BhG S ℓ`. -/
@[expose] noncomputable def adapterWireIsoR (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) :
    WireIso (wireSpec (adapterCompileIfaceR S ℓ w hw0)) (MPrimG ℓ X25519Pt + BhG S ℓ) :=
  WireIso.ofBij (adapterWireBijR S ℓ w hw0)

theorem adapterCompileIfaceR_fwdU (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (u : ℕ) :
    (adapterCompileIfaceR S ℓ w hw0).fwdU u =
      (liftM ((unifSpec + (MPrimG ℓ X25519Pt + BhG S ℓ)).query (.inl u)) :
        OracleComp (unifSpec + (MPrimG ℓ X25519Pt + BhG S ℓ)) (unifSpec.Range u)) := by
  change simulateQ (modelE ℓ X25519Pt (BhG S ℓ)).impl
    (liftM ((unifSpec + BhG S ℓ).query (.inl u))) = _
  rw [simulateQ_spec_query]; exact id_map _

/-- Unconditional `BridgeCompatJ` for `adapterWireIsoR` against `(adapterWire S ℓ).bridge`. -/
theorem adapterBridgeCompatJR (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) :
    BridgeCompatJ (adapterWireIsoR S ℓ w hw0) (adapterWire S ℓ).bridge :=
  WireIso.ofBij_bridge (adapterWireBijR S ℓ w hw0) (adapterWire S ℓ).bridge
    (fun u => (adapterCompileIfaceR_fwdU S ℓ w hw0 u).symm) (fun _ => rfl)

/-- Macro-free sampler code on `adapterCompileIfaceR S ℓ w hw0` (`SampCodeOK` at `B = 35`). -/
@[expose] noncomputable def adapterSampCodeR (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) :
    SampCode (adapterCompileIfaceR S ℓ w hw0) :=
  atomicSampCodeR w hw0 rfl

/-- Saturating `BhCliG S ℓ` game codec clamping `.inr ⟨idx, sq⟩` to `min idx (2 ^ (w - 2))`. -/
@[expose] def e2eBhAdapterCodecSat (S : Setup) (ℓ : ℕ) (Pt : Type := Empty) (w : ℕ) :
    GameCodec (atomicSig ℓ Pt) (BhCliG S ℓ) :=
  { e2eBhAdapterCodec S ℓ Pt with
    qenc
      | .inl q => (e2eBhAdapterCodec S ℓ Pt).qenc (.inl q)
      | .inr ⟨i, sq⟩ => (e2eBhAdapterCodec S ℓ Pt).qenc (.inr ⟨min i (2 ^ (w - 2)), sq⟩) }

@[simp] theorem e2eBhAdapterCodecSat_Q (S : Setup) (ℓ : ℕ) (Pt : Type) (w : ℕ) :
    (e2eBhAdapterCodecSat S ℓ Pt w).Q = (e2eBhAdapterCodec S ℓ Pt).Q := rfl

@[simp] theorem e2eBhAdapterCodecSat_R (S : Setup) (ℓ : ℕ) (Pt : Type) (w : ℕ) :
    (e2eBhAdapterCodecSat S ℓ Pt w).R = (e2eBhAdapterCodec S ℓ Pt).R := rfl

@[simp] theorem e2eBhAdapterCodecSat_rdec (S : Setup) (ℓ : ℕ) (Pt : Type) (w : ℕ) :
    (e2eBhAdapterCodecSat S ℓ Pt w).rdec = (e2eBhAdapterCodec S ℓ Pt).rdec := rfl

@[simp] theorem e2eBhAdapterCodecSat_codecCost (S : Setup) (ℓ : ℕ) (Pt : Type) (w : ℕ) :
    (e2eBhAdapterCodecSat S ℓ Pt w).codecCost = (e2eBhAdapterCodec S ℓ Pt).codecCost := rfl

/-- Re-type a 1-stage `CostedReduction` from `e2eBhAdapterCodec` to `e2eBhAdapterCodecSat`. -/
@[expose] def withAdapterCodecSat {S : Setup} {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} (w : ℕ)
    (R : CostedReduction O I (BhCliG S ℓ) (e2eBhAdapterCodec S ℓ Pt) rIn aIn aOut out) :
    CostedReduction O I (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ Pt w) rIn aIn aOut out where
  σ := R.σ
  init := R.init
  handle := R.handle
  finish := R.finish

/-- Every op in `liftRestRed` over `modelAdapterTbl` lies in `atomicPureOps` (`IsInlOp`). -/
theorem redOps_isInl_liftRestAdapter (S : Setup) (ℓ : ℕ)
    (MP₀ : ModelPrimArgs ℓ X25519Pt) (w : ℕ) (hw0 : 0 < w)
    (R₀ : CostedReduction (atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT)
      (e2eBhAdapterIfaceR S ℓ X25519Pt w hw0) (BhCliG S ℓ)
      (e2eBhAdapterCodec S ℓ X25519Pt) .unit .unit .bool .bool) :
    RedOps IsInlOp
      (liftRestRed (e2eBhAdapterIfaceR S ℓ X25519Pt w hw0) (modelE ℓ X25519Pt (BhG S ℓ))
        (modelAdapterTbl (BhG S ℓ) MP₀) (noStbl _) (adapterRest ℓ X25519Pt (BhG S ℓ)) R₀) := by
  refine redOps_inlRed _ _ _ (redOps_liftRed_of_untabled
    (tblPostOps_of_opFree fun o e he => by
      rcases o with _ | o₂
      · simp [modelAdapterTbl, adapterTbl, OpQTbl.sum, OpQTbl.none'] at he
      · cases o₂ <;> cases he <;> rfl) ?_ R₀)
  rintro (_ | o₂) hNone
  · trivial
  · cases o₂ <;> simp [modelAdapterTbl, adapterTbl, curveTbl, OpQTbl.sum] at hNone

/-- Generic pure-projected adapter reduction lift (`pureAdapterRedOf`). -/
@[expose] noncomputable def pureAdapterRedOf (S : Setup) (ℓ : ℕ)
    (MP₀ : ModelPrimArgs ℓ X25519Pt) (w : ℕ) (hw0 : 0 < w)
    (R_orig : CostedReduction (atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT)
      (e2eBhAdapterIface S ℓ X25519Pt) (BhCliG S ℓ)
      (e2eBhAdapterCodec S ℓ X25519Pt) .unit .unit .bool .bool) :
    CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterIface ℓ X25519Pt (BhG S ℓ) MP₀ (e2eBhAdapterIfaceR S ℓ X25519Pt w hw0))
      (BhCliG S ℓ) (e2eBhAdapterCodec S ℓ X25519Pt) .unit .unit .bool .bool :=
  let R₀ := reSampR (I := e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0) R_orig
  redUnInl
    (liftRestRed (e2eBhAdapterIfaceR S ℓ X25519Pt w hw0) (modelE ℓ X25519Pt (BhG S ℓ))
      (modelAdapterTbl (BhG S ℓ) MP₀) (noStbl _) (adapterRest ℓ X25519Pt (BhG S ℓ)) R₀)
    (redOps_isInl_liftRestAdapter S ℓ MP₀ w hw0 R₀)

/-- Pure-projected Hop-1 CLI adapter over `adapterCompileIfaceR` (unsaturated codec). -/
@[expose] noncomputable def cliAdapterHop1PureR (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w) :
    CostedReduction (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w hw0)
      (BhCliG S ℓ) (e2eBhAdapterCodec S ℓ X25519Pt) .unit .unit .bool .bool :=
  pureAdapterRedOf S ℓ (adapterBaseMP ℓ) w hw0
    (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT)

/-- Pure-projected Hop-1 CLI adapter over `adapterCompileIfaceR` and saturating
`e2eBhAdapterCodecSat`, ready for `compileRedB 35` at `w ∈ [64, 192]`. -/
@[expose] noncomputable def cliAdapterHop1PureSat (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w) :
    CostedReduction (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w hw0)
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool :=
  withAdapterCodecSat w (cliAdapterHop1PureR S ℓ b qStart w hw0)

/-- Structural sample-freedom predicate on `Comp` (`cliAdapterHop1Prog` has zero `.sample` nodes). -/
abbrev NoSamples {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) : Prop :=
  Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.NoSamples c

private theorem noSamples_castCompCtx {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ₁ Γ₂ : List (Ty S₀)} {t₁ t₂ : Ty S₀}
    (hΓ : Γ₁ = Γ₂) (ht : t₁ = t₂) (c : Comp O I Γ₁ t₁) :
    NoSamples (castCompCtx hΓ ht c) ↔ NoSamples c := by
  cases hΓ; cases ht; exact Iff.rfl

theorem noSamples_cliAdapterHop1Atomic (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) :
    NoSamples (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT).init ∧
    NoSamples (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT).handle ∧
    NoSamples (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT).finish := by
  dsimp only [cliAdapterHop1Atomic, mapCostedReduction]
  refine ⟨noSamples_mapComp _ _ _ trivial,
    (noSamples_castCompCtx _ _ _).2 (noSamples_mapComp _ _ _ ?_), noSamples_mapComp _ _ _ trivial⟩
  simp only [cliAdapterHop1Prog, cliAdapterHop1Handle, cliAdapterKiOrCtlArmHop1,
    cliAdapterSmDispatch, cliAdapterTrArm, cliAdapterChArm, cliAdapterDlArm, cliAdapterIjArm,
    adapterCrArm, cliQuery, Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.NoSamples,
    and_self]

private theorem reSampC_eval_of_noSamples {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (f : SampFn I) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t), NoSamples c →
      ∀ ρ : Env Γ, (reSampC f c).eval ρ = c.eval ρ
  | _, _, .ret _, _, _ | _, _, .query _ _, _, _ => rfl
  | _, _, .sample _ _, h, _ => nomatch h
  | _, _, .bind c k, h, ρ => by
      simp only [reSampC, Comp.eval, reSampC_eval_of_noSamples f c h.1 ρ]
      exact bind_congr fun x => reSampC_eval_of_noSamples f k h.2 (.cons x ρ)
  | _, _, .ite b c d, h, ρ => by
      simp only [reSampC, Comp.eval]
      cases b.eval ρ <;>
        [exact reSampC_eval_of_noSamples f d h.2 ρ; exact reSampC_eval_of_noSamples f c h.1 ρ]
  | _, _, .caseOpt e n s, h, ρ => by
      simp only [reSampC, Comp.eval]
      cases e.eval ρ <;>
        [exact reSampC_eval_of_noSamples f n h.1 ρ; exact reSampC_eval_of_noSamples f s h.2 _]
  | _, _, .caseSum e l r, h, ρ => by
      simp only [reSampC, Comp.eval]
      cases e.eval ρ <;>
        [exact reSampC_eval_of_noSamples f l h.1 _; exact reSampC_eval_of_noSamples f r h.2 _]
  | _, _, .iter _ _ p, h, ρ | _, _, .findM _ _ p, h, ρ
  | _, _, .anyM _ _ p, h, ρ | _, _, .mapM _ _ p, h, ρ => by
      simp only [reSampC, Comp.eval]; congr 1
      funext x; exact reSampC_eval_of_noSamples f p h (.cons x ρ)
  | _, _, .consumeFirstM _ _ p _, h, ρ => by
      simp only [reSampC, Comp.eval]
      rw [show (fun x => (reSampC f p).eval (.cons x ρ)) = fun x => p.eval (.cons x ρ) from
        funext fun x => reSampC_eval_of_noSamples f p h (.cons x ρ)]
  | _, _, .foldM _ _ _ body, h, ρ => by
      simp only [reSampC, Comp.eval]; congr 1
      funext x acc; exact reSampC_eval_of_noSamples f body h (.cons x (.cons acc ρ))

/-- Exact `OracleComp` equality: `reSampR` evaluates identically to `R_orig` when sample-free. -/
theorem reSampR_eval_eq_of_noSamples {S₀ : Sig} {O : Ops S₀} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    (f : SampFn I) (R_orig : CostedReduction O I G Cd .unit .unit .bool .bool)
    (hNs : NoSamples R_orig.init ∧ NoSamples R_orig.handle ∧ NoSamples R_orig.finish)
    (Adv : Unit → OracleComp (unifSpec + G) Bool) (x : Unit) :
    (reSampR f R_orig).eval Adv x = R_orig.eval Adv x := by
  obtain ⟨hi, hh, hf⟩ := hNs
  dsimp only [reSampR, CostedReduction.eval, CostedReduction.impl]
  rw [reSampC_eval_of_noSamples f R_orig.init hi]
  refine bind_congr fun p => ?_
  have hH : handlerImpl (reSampC f R_orig.handle) = handlerImpl R_orig.handle := by
    funext q; rcases q with _ | t
    · rfl
    · simp only [handlerImpl, reSampC_eval_of_noSamples f R_orig.handle hh]
  rw [hH]
  exact bind_congr fun r => reSampC_eval_of_noSamples f R_orig.finish hf _

private theorem redOps_mapCostedReduction_of {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {P₁ : O₁.Op → Prop} {P₂ : O₂.Op → Prop}
    {ι κ : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    {G : OracleSpec κ} {C₁ : GameCodec S₁ G} {C₂ : GameCodec S₂ G}
    (H : OpsHom S₁ S₂ O₁ O₂) (HI : IfaceHom S₁ S₂ I₁ I₂ H.fSort H.toDen)
    (HC : GameCodecHom S₁ S₂ C₁ C₂ H.fSort H.toDen) (hf : ∀ o, P₁ o → P₂ (H.fOp o))
    {R : CostedReduction O₁ I₁ G C₁ .unit .unit .bool .bool} (hR : RedOps P₁ R) :
    RedOps P₂ (mapCostedReduction H HI HC R) := by
  have hCE : ∀ {Γ} {u₁ u₂ : Ty S₂} (hu : u₁ = u₂) (e : Expr O₂ Γ u₁),
      ExprOps P₂ (castExpr hu e) ↔ ExprOps P₂ e := fun hu _ => by cases hu; exact Iff.rfl
  have hCC : ∀ {Γ} {u₁ u₂ : Ty S₂} (hu : u₁ = u₂) (c : Comp O₂ I₂ Γ u₁),
      CompOps P₂ (castComp hu c) ↔ CompOps P₂ c := fun hu _ => by cases hu; exact Iff.rfl
  have hCCtx : ∀ {Γ₁ Γ₂} {u₁ u₂ : Ty S₂} (hΓ : Γ₁ = Γ₂) (hu : u₁ = u₂) (c : Comp O₂ I₂ Γ₁ u₁),
      CompOps P₂ (castCompCtx hΓ hu c) ↔ CompOps P₂ c :=
    fun hΓ hu _ => by cases hΓ; cases hu; exact Iff.rfl
  have hE : ∀ {Γ t} {e : Expr O₁ Γ t}, ExprOps P₁ e → ExprOps P₂ (mapExpr H e) := by
    intro Γ t e he
    induction e with
    | var _ | unit | bool _ | nat _ | none | nil => trivial
    | op o _ ih => exact (hCE _ _).2 ⟨hf o he.1, (hCE _ _).2 (ih he.2)⟩
    | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
    | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih he
    | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
    | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
    | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
    | letE _ _ ih1 ih2 => exact ⟨ih1 he.1, ih2 he.2⟩
    | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
    | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
        exact ⟨ih1 he.1, ih2 he.2.1, ih3 he.2.2⟩
  have hC : ∀ {Γ t} {c : Comp O₁ I₁ Γ t}, CompOps P₁ c → CompOps P₂ (mapComp H HI c) := by
    intro Γ t c hc
    induction c with
    | ret _ => exact hE hc
    | sample _ _ | query _ _ => exact (hCC _ _).2 ((hCE _ _).2 (hE hc))
    | bind _ _ ih1 ih2 => exact ⟨ih1 hc.1, ih2 hc.2⟩
    | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
        exact ⟨hE hc.1, ih1 hc.2.1, ih2 hc.2.2⟩
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih => exact ⟨hE hc.1, ih hc.2⟩
    | consumeFirstM _ _ _ _ ih => exact ⟨hE hc.1, ih hc.2.1, hE hc.2.2⟩
    | foldM _ _ _ _ ih => exact ⟨hE hc.1, hE hc.2.1, ih hc.2.2⟩
  exact ⟨hC hR.1, (hCCtx _ _ _).2 (hC hR.2.1), hC hR.2.2⟩

theorem redOps_isLeft_cliAdapterHop1Prog (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) :
    RedOps (fun o : (e2eAdapterOps ℓ x25519DecT x25519EncT).Op =>
        match o with | .inl .spqrStateSplit => False | .inl _ => True | .inr _ => False)
      (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [cliAdapterHop1Prog, cliToModelAdapterProg, CompOps, ExprOps, and_self]
  · simp only [cliAdapterHop1Prog, cliAdapterHop1Handle, cliAdapterKiOrCtlArmHop1,
      isRoQueryExpr, stepBaseMirrorHop1Expr, guardPromoteHop1Expr, sidEqExpr, initRegIdExpr,
      opkOkPredExpr, cliAdapterSmDispatch, cliAdapterTrArm, cliAdapterChArm, cliAdapterDlArm,
      cliAdapterIjArm, adapterCrArm, cliBobUpdateStateExpr, cliAliceUpdateStateExpr,
      adapterNoneSmRespExpr, isEmptyBytesExpr, capOkBytesExpr, cliQuery, adapterPureOp,
      CompOps, ExprOps, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, and_self]
  · simp only [cliAdapterHop1Prog, cliToModelAdapterProg, CompOps, ExprOps]

theorem redOps_isInl_cliAdapterHop1Atomic (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) :
    RedOps IsInlOp (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT) := by
  refine redOps_mapCostedReduction_of
    (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt)
    (adapterCodecHom S ℓ X25519Pt) (fun o ho => ?_)
    (redOps_isLeft_cliAdapterHop1Prog S ℓ b qStart)
  rcases o with p | _
  · cases p <;> trivial
  · exact nomatch ho

private theorem qFree_of_untabled {S₀ : Sig} {O : Ops S₀} {P : O.Op → Prop}
    {ι' : Type} {T' : OracleSpec ι'} {tbl : OpQTbl O T'} (htbl : ∀ o, P o → (tbl o).isSome = false)
    {Γ : List (Ty S₀)} {t : Ty S₀} {e : Expr O Γ t} (he : ExprOps P e) :
    qFree tbl e = true :=
  qFree_of_exprOps tbl e (exprOps_mono (fun o ho => by
    cases h : tbl o with
    | none => rfl
    | some _ => have := htbl o ho; simp [h] at this) e he)

private theorem liftE_eq_ret_of_qFree {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {Γ : List (Ty S₀)} {t : Ty S₀} {e : Expr O Γ t} (hq : qFree tbl e = true) :
    liftE I Emb tbl stbl e = .ret e := by
  cases e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ =>
      have ho : (tbl o).isSome = false := by
        simp only [qFree, Bool.and_eq_true, Bool.not_eq_true'] at hq; exact hq.1
      simp [liftE, ho, guardQ, hq]
  | _ => simp [liftE, guardQ, hq]

private theorem mapComp_preserves {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (H : OpsHom S₁ S₂ O₁ O₂) (HI : IfaceHom S₁ S₂ I₁ I₂ H.fSort H.toDen)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) :
    (mapComp H HI c).cost = c.cost ∧ (mapComp H HI c).size = c.size ∧
    compSize (mapComp H HI c) = compSize c :=
  ⟨mapComp_cost H HI c, mapComp_size H HI c,
   by rw [← astCompM_compSizeSpec I₂, astCompM_mapComp H HI (compSizeSpec I₂) c]
      exact astCompM_compSizeSpec I₁ c⟩

private theorem cliAdapterHop1Atomic_init_eq (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) :
    (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT).init =
      mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt)
        (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).init := rfl

private theorem cliAdapterHop1Atomic_handle_eq (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) :
    (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT).handle =
      mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt)
        (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).handle := by
  dsimp only [cliAdapterHop1Atomic, mapCostedReduction]; exact castCompCtx_eq_self _ _ _

private theorem cliAdapterHop1Atomic_finish_eq (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) :
    (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT).finish =
      mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt)
        (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).finish := rfl

/-- Generic `O(1)` metric & `costAtS` preservation for `pureAdapterRedOf`. -/
theorem pureAdapterRedOf_metrics (S : Setup) (ℓ : ℕ)
    (MP₀ : ModelPrimArgs ℓ X25519Pt) (w : ℕ) (hw0 : 0 < w)
    (R_orig : CostedReduction (atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT)
      (e2eBhAdapterIface S ℓ X25519Pt) (BhCliG S ℓ)
      (e2eBhAdapterCodec S ℓ X25519Pt) .unit .unit .bool .bool)
    (hNs : NoSamples R_orig.init ∧ NoSamples R_orig.handle ∧ NoSamples R_orig.finish)
    (hOp : RedOps IsInlOp R_orig) :
    let P_sat := withAdapterCodecSat w (pureAdapterRedOf S ℓ MP₀ w hw0 R_orig)
    P_sat.init.cost = R_orig.init.cost ∧
    P_sat.handle.cost = R_orig.handle.cost ∧
    P_sat.finish.cost = R_orig.finish.cost ∧
    P_sat.size = R_orig.size ∧
    compSize P_sat.init = compSize R_orig.init ∧
    compSize P_sat.handle = compSize R_orig.handle ∧
    compSize P_sat.finish = compSize R_orig.finish ∧
    ∀ ρ, costAtS P_sat.handle ρ = costAtS R_orig.handle ρ := by
  intro P_sat
  let I₀ := e2eBhAdapterIface S ℓ X25519Pt; let fS := atomicSampFn ℓ X25519Pt w hw0
  let I_r := e2eBhAdapterIfaceR S ℓ X25519Pt w hw0
  let Emb := modelE ℓ X25519Pt (BhG S ℓ); let Tbl := modelAdapterTbl (BhG S ℓ) MP₀
  let Rt := adapterRest ℓ X25519Pt (BhG S ℓ)
  have hTblNone : ∀ o, IsInlOp o → Tbl o = none := by rintro (_ | _) h <;> [rfl; exact nomatch h]
  have hPhase : ∀ {Γ t} (c : Comp (atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT) I₀ Γ t)
      (hns : NoSamples c) (hop : CompOps IsInlOp c)
      (hpost : CompOps IsInlOp (Comp.inlR (withOpQ I_r Emb Tbl (noStbl I_r)) Rt
        (liftC I_r Emb Tbl (noStbl I_r) (reSampC (I := I₀) fS c)))),
      let c' := compUnInl _ hpost
      c'.cost = c.cost ∧ c'.size = c.size ∧ compSize c' = compSize c ∧
      ∀ ρ, costAtS c' ρ = costAtS c ρ := by
    intro Γ t c hns hop hpost
    have hreNs := noSamples_reSampC (I := I₀) fS c hns
    have hreInl : CompOps IsInlOp (reSampC (I := I₀) fS c) := (compOps_reSampC fS _ c).2 hop
    have hreTbl : CompOps (fun o => Tbl o = none) (reSampC (I := I₀) fS c) :=
      compOps_mono hTblNone _ hreInl
    obtain ⟨lc, ls, _, la⟩ := liftC_metrics_of_untabled_noSamples I_r Emb Tbl (noStbl I_r) _ hreNs hreTbl
    obtain ⟨ic, is_, _, ia⟩ := inlR_metrics (withOpQ I_r Emb Tbl (noStbl I_r)) Rt _
    refine ⟨(compUnInl_cost _ _).trans (ic.trans (lc.trans (cost_reSampC _ c))),
      (compUnInl_size _ _).trans (is_.trans (ls.trans (size_reSampC _ c))), ?_,
      fun ρ => (compUnInl_costAtS _ _ ρ).trans ((ia ρ).trans ((la ρ).trans (reSampC_costAtS_of_noSamples _ c hns ρ)))⟩
    let sp1 := pullSpecWithOpQ I_r Emb Tbl (noStbl I_r)
      (pullSpecInlR (withOpQ I_r Emb Tbl (noStbl I_r)) Rt (pullSpecInlOp (compSizeSpec _)))
    have hSz1 : compSize (compUnInl _ hpost) = astCompM sp1 (reSampC (I := I₀) fS c) :=
      (astCompM_compSizeSpec _ _).symm.trans ((astCompM_compUnInl _ _ hpost).trans
        ((astCompM_inlR _ _ _ _).trans
          (astCompM_liftC_of_untabled_noSamples I_r Emb Tbl (noStbl I_r) _ _ hreNs hreTbl)))
    have hSz2 := astCompM_congr_noSamples_ops (P := IsInlOp) (sp₁ := sp1)
      (sp₂ := (compSizeSpec (O := atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT) I₀).reSamp fS)
      rfl (fun o ho => by rcases o with _ | _ <;> [rfl; exact nomatch ho]) (fun _ => rfl)
      (reSampC (I := I₀) fS c) hreNs hreInl
    exact hSz1.trans (hSz2.trans ((astCompM_reSampC (compSizeSpec _) _ c).trans (astCompM_compSizeSpec _ c)))
  obtain ⟨cI, szI, csI, _⟩ := hPhase R_orig.init hNs.1 hOp.1 _
  obtain ⟨cH, szH, csH, caH⟩ := hPhase R_orig.handle hNs.2.1 hOp.2.1 _
  obtain ⟨cF, szF, csF, _⟩ := hPhase R_orig.finish hNs.2.2 hOp.2.2 _
  exact ⟨cI, cH, cF, congrArg₂ (· + ·) (congrArg₂ (· + ·) szI szH) szF, csI, csH, csF, caH⟩

/-- Exact preservation of phase `.cost`, `.size`, and `compSize` to `cliAdapterHop1PureSat`. -/
theorem cliAdapterHop1PureSat_exact_metrics (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w) :
    let P_sat := cliAdapterHop1PureSat S ℓ b qStart w hw0
    let R_prog := cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT
    P_sat.init.cost = R_prog.init.cost ∧
    P_sat.handle.cost = R_prog.handle.cost ∧
    P_sat.finish.cost = R_prog.finish.cost ∧
    P_sat.size = R_prog.size ∧
    compSize P_sat.init = compSize R_prog.init ∧
    compSize P_sat.handle = compSize R_prog.handle ∧
    compSize P_sat.finish = compSize R_prog.finish := by
  intro P_sat R_prog
  obtain ⟨cI, cH, cF, szEq, csI, csH, csF, _⟩ := pureAdapterRedOf_metrics S ℓ (adapterBaseMP ℓ)
    w hw0 (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT)
    (noSamples_cliAdapterHop1Atomic S ℓ b qStart) (redOps_isInl_cliAdapterHop1Atomic S ℓ b qStart)
  let H := adapterOpsHom ℓ x25519DecT x25519EncT; let HI := adapterIfaceHom S ℓ X25519Pt
  obtain ⟨mcI, msI, mcsI⟩ := mapComp_preserves H HI R_prog.init
  obtain ⟨mcH, msH, mcsH⟩ := mapComp_preserves H HI R_prog.handle
  obtain ⟨mcF, msF, mcsF⟩ := mapComp_preserves H HI R_prog.finish
  have hAtI := cliAdapterHop1Atomic_init_eq S ℓ b qStart
  have hAtH := cliAdapterHop1Atomic_handle_eq S ℓ b qStart
  have hAtF := cliAdapterHop1Atomic_finish_eq S ℓ b qStart
  have szAt : (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT).size = R_prog.size := by
    change _ + _ + _ = R_prog.init.size + R_prog.handle.size + R_prog.finish.size
    rw [hAtI, hAtH, hAtF]; exact congrArg₂ (· + ·) (congrArg₂ (· + ·) msI msH) msF
  exact ⟨cI.trans ((congrArg Comp.cost hAtI).trans mcI),
    cH.trans ((congrArg Comp.cost hAtH).trans mcH),
    cF.trans ((congrArg Comp.cost hAtF).trans mcF), szEq.trans szAt,
    csI.trans ((congrArg compSize hAtI).trans mcsI),
    csH.trans ((congrArg compSize hAtH).trans mcsH),
    csF.trans ((congrArg compSize hAtF).trans mcsF)⟩

/-- Input-specialized `costAtS` bound `≤ 200` on `cliAdapterHop1PureSat.handle` for `.roQuery`. -/
theorem cliAdapterHop1PureSat_costAtS_roQuery_le (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w)
    (s : (cliAdapterHop1PureSat S ℓ b qStart w hw0).σ.denote) (sec : SignalPqxdh.Bytes) :
    costAtS (cliAdapterHop1PureSat S ℓ b qStart w hw0).handle
      (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc
        (.inl (.inl (.roQuery sec)))) .nil)) ≤ 200 := by
  obtain ⟨_, _, _, _, _, _, _, hCostAtS⟩ := pureAdapterRedOf_metrics S ℓ (adapterBaseMP ℓ)
    w hw0 (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT)
    (noSamples_cliAdapterHop1Atomic S ℓ b qStart) (redOps_isInl_cliAdapterHop1Atomic S ℓ b qStart)
  have hAtH := cliAdapterHop1Atomic_handle_eq S ℓ b qStart
  let s₀ : (mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (cliAdapterStateTy S ℓ)).denote := s
  obtain ⟨s_e2e, hs_e2e⟩ := toAtomicVal_surjective ℓ X25519Pt (cliAdapterStateTy S ℓ) s₀
  let q_e2e := (e2eAdapterCodec S ℓ bhCtlUnStart).qenc (.inl (.inl (.roQuery sec)))
  have hq_raw : (e2eBhAdapterCodec S ℓ X25519Pt).qenc (.inl (.inl (.roQuery sec))) =
      toVal (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (toDen ℓ X25519Pt)
        (e2eAdapterCodec S ℓ bhCtlUnStart).Q q_e2e := by
    have h0 := (adapterCodecHom S ℓ X25519Pt).qenc_eq (.inl (.inl (.roQuery sec)))
    rwa [show (adapterCodecHom S ℓ X25519Pt).Q_eq = rfl from Subsingleton.elim _ _] at h0
  let ρ₀ : Env [mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (cliAdapterStateTy S ℓ),
      mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (e2eAdapterCodec S ℓ bhCtlUnStart).Q] :=
    .cons s₀ (.cons ((e2eBhAdapterCodec S ℓ X25519Pt).qenc (.inl (.inl (.roQuery sec)))) .nil)
  have hEnvEq : ρ₀ = mapEnv (adapterOpsHom ℓ x25519DecT x25519EncT).fSort
      (adapterOpsHom ℓ x25519DecT x25519EncT).toDen (.cons s_e2e (.cons q_e2e .nil)) :=
    congrArg₂ Env.cons hs_e2e.symm (congrArg (Env.cons · .nil) hq_raw)
  have hMapEq := hEnvEq ▸ mapComp_costAtS (adapterOpsHom ℓ x25519DecT x25519EncT)
    (adapterIfaceHom S ℓ X25519Pt) (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).handle
    (.cons s_e2e (.cons q_e2e .nil))
  have hE2E : costAtS (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).handle
      (.cons s_e2e (.cons q_e2e .nil)) ≤ 200 := by
    dsimp only [q_e2e, cliAdapterHop1Prog, cliAdapterHop1Handle, cliAdapterKiOrCtlArmHop1,
      isRoQueryExpr, cliQuery,
      Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface,
      e2eAdapterIface, e2eAdapterCodec,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndQenc,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Var.zero, Var.succ]
    simp only [costAtS, Comp.pureEval?, Comp.cost, Expr.cost, Expr.eval, Env.get, ↓reduceIte]
    norm_num
  exact ((hCostAtS ρ₀).trans ((congrArg (fun c => costAtS c ρ₀) hAtH).trans hMapEq)).trans_le hE2E

/-- Width & query-count bounds from `RAMWordWindow w`, `ℓ < 10 ^ 6`, and `RAMWidthOK`. -/
theorem qStart_and_width_bounds {w c_exec bq qStart qDR nIO ℓ : ℕ}
    (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (16 * ramTime c_exec (bq + qStart + qDR) nIO) nIO) :
    qStart ≤ 2 ^ (w - 2) ∧ qStart < 2 ^ 192 ∧ 9 * ℓ + 2 ≤ 2 ^ 193 ∧ Fits w nIO := by
  have ⟨hw64, hw192⟩ := hwWin
  let T := 16 * ramTime c_exec (bq + qStart + qDR) nIO
  have hlt : (T + nIO + 1) * (w + 1) < 2 ^ w :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (Nat.mul_ne_zero (by omega) (by omega))).mp
      (Nat.lt_of_succ_le hW)
  have hpow : 2 ^ w = 2 ^ (w - 2) * 4 := by
    conv_lhs => rw [show w = (w - 2) + 2 by omega, Nat.pow_add]
  have hqLe : qStart + 1 ≤ ramTime c_exec (bq + qStart + qDR) nIO := by
    dsimp only [ramTime, ramTimeK, ramQueryIOK, ramTime0]
    have h2 : qStart + 1 ≤ (bq + qStart + qDR + 1) * (nIO + 1) :=
      (by omega : qStart + 1 ≤ (qStart + 1) * 1).trans (Nat.mul_le_mul (by omega) (by omega))
    omega
  have hmul4 : (qStart + 1) * 4 ≤ (T + nIO + 1) * (w + 1) :=
    Nat.mul_le_mul (by dsimp only [T]; omega) (by omega)
  have hqSub2 : qStart ≤ 2 ^ (w - 2) := by omega
  have hpow192 : 2 ^ (w - 2) < 2 ^ 192 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hnIO : nIO < 2 ^ w := by
    have : nIO + 1 ≤ (T + nIO + 1) * (w + 1) :=
      (by omega : nIO + 1 ≤ (T + nIO + 1) * 1).trans (Nat.mul_le_mul_left _ (by omega))
    omega
  have h9ell : 9 * ℓ + 2 ≤ 2 ^ 193 := by
    have : (10 : ℕ) ^ 6 * 9 + 2 ≤ 2 ^ 193 := by norm_num
    omega
  exact ⟨hqSub2, lt_of_le_of_lt hqSub2 hpow192, h9ell, hnIO⟩

private theorem liftC_eval_of_untabled {S₀ : Sig} {O : Ops S₀} {P : O.Op → Prop}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (htbl : ∀ o, P o → (tbl o).isSome = false) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t), CompOps P c → NoSamples c →
      ∀ ρ : Env Γ, (liftC I Emb tbl (noStbl I) c).eval ρ = simulateQ Emb.impl (c.eval ρ)
  | _, _, .ret _, hp, _, _ => by
      rw [liftC, liftE_eq_ret_of_qFree I Emb tbl (noStbl I) (qFree_of_untabled htbl hp)]
      simp [Comp.eval]
  | _, _, .sample _ _, _, hs, _ => nomatch hs
  | _, _, .query _ _, hp, _, _ => by
      simp [liftC, qFree_of_untabled htbl hp, Comp.eval, withOpQ, TEmbed.impl, simulateQ_map]
  | _, _, .bind c k, hp, hs, ρ => by
      simp only [liftC, Comp.eval, simulateQ_bind, liftC_eval_of_untabled I Emb tbl htbl c hp.1 hs.1 ρ]
      exact bind_congr fun x => liftC_eval_of_untabled I Emb tbl htbl k hp.2 hs.2 (.cons x ρ)
  | _, _, .ite b c d, hp, hs, ρ => by
      simp only [liftC, qFree_of_untabled htbl hp.1, ↓reduceIte, Comp.eval]
      cases b.eval ρ <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact liftC_eval_of_untabled I Emb tbl htbl d hp.2.2 hs.2 ρ
      · exact liftC_eval_of_untabled I Emb tbl htbl c hp.2.1 hs.1 ρ
  | _, _, .caseOpt e n s, hp, hs, ρ => by
      simp only [liftC, qFree_of_untabled htbl hp.1, ↓reduceIte, Comp.eval]
      cases e.eval ρ <;>
        [exact liftC_eval_of_untabled I Emb tbl htbl n hp.2.1 hs.1 ρ;
         exact liftC_eval_of_untabled I Emb tbl htbl s hp.2.2 hs.2 _]
  | _, _, .caseSum e l r, hp, hs, ρ => by
      simp only [liftC, qFree_of_untabled htbl hp.1, ↓reduceIte, Comp.eval]
      cases e.eval ρ <;>
        [exact liftC_eval_of_untabled I Emb tbl htbl l hp.2.1 hs.1 _;
         exact liftC_eval_of_untabled I Emb tbl htbl r hp.2.2 hs.2 _]
  | _, _, .iter n e body, hp, hs, ρ => by
      simp only [liftC, qFree_of_untabled htbl hp.1, ↓reduceIte, Comp.eval]
      rw [show (fun a => (liftC I Emb tbl (noStbl I) body).eval (.cons a ρ)) =
          fun a => simulateQ Emb.impl (body.eval (.cons a ρ)) from
        funext fun a => liftC_eval_of_untabled I Emb tbl htbl body hp.2 hs (.cons a ρ)]
      clear hp hs; generalize e.eval ρ = a0
      induction n generalizing a0 with
      | zero => simp [iterM]
      | succ _ ihm => simp only [iterM, simulateQ_bind]; exact bind_congr ihm
  | _, _, .findM K l p, hp, hs, ρ => by
      simp only [liftC, qFree_of_untabled htbl hp.1, ↓reduceIte, Comp.eval]
      rw [show (fun x => (liftC I Emb tbl (noStbl I) p).eval (.cons x ρ)) =
          fun x => simulateQ Emb.impl (p.eval (.cons x ρ)) from
        funext fun x => liftC_eval_of_untabled I Emb tbl htbl p hp.2 hs (.cons x ρ)]
      clear hp hs; generalize (l.eval ρ).take K = xs
      induction xs with
      | nil => simp [findML]
      | cons _ _ ihs => simp only [findML, simulateQ_bind]; exact bind_congr fun b0 => by cases b0 <;> simp [ihs]
  | _, _, .anyM K l p, hp, hs, ρ => by
      simp only [liftC, qFree_of_untabled htbl hp.1, ↓reduceIte, Comp.eval]
      rw [show (fun x => (liftC I Emb tbl (noStbl I) p).eval (.cons x ρ)) =
          fun x => simulateQ Emb.impl (p.eval (.cons x ρ)) from
        funext fun x => liftC_eval_of_untabled I Emb tbl htbl p hp.2 hs (.cons x ρ)]
      clear hp hs; generalize (l.eval ρ).take K = xs
      induction xs with
      | nil => simp [anyML]
      | cons _ _ ihs => simp only [anyML, simulateQ_bind]; exact bind_congr fun b0 => by cases b0 <;> simp [ihs]
  | _, _, .mapM K l p, hp, hs, ρ => by
      simp only [liftC, qFree_of_untabled htbl hp.1, ↓reduceIte, Comp.eval]
      rw [show (fun x => (liftC I Emb tbl (noStbl I) p).eval (.cons x ρ)) =
          fun x => simulateQ Emb.impl (p.eval (.cons x ρ)) from
        funext fun x => liftC_eval_of_untabled I Emb tbl htbl p hp.2 hs (.cons x ρ)]
      clear hp hs; generalize (l.eval ρ).take K = xs
      induction xs with
      | nil => simp [mapML]
      | cons _ _ ihs =>
          simp only [mapML, simulateQ_bind]
          exact bind_congr fun _ => by rw [ihs]; exact bind_congr fun _ => by simp
  | _, _, .consumeFirstM K l p mk, hp, hs, ρ => by
      have hq : (qFree tbl l && qFree tbl mk) = true := by
        simp [qFree_of_untabled htbl hp.1, qFree_of_untabled htbl hp.2.2]
      simp only [liftC, hq, ↓reduceIte, Comp.eval]
      rw [show (fun x => (liftC I Emb tbl (noStbl I) p).eval (.cons x ρ)) =
          fun x => simulateQ Emb.impl (p.eval (.cons x ρ)) from
        funext fun x => liftC_eval_of_untabled I Emb tbl htbl p hp.2.1 hs (.cons x ρ)]
      clear hp hs hq; generalize (l.eval ρ).take K = xs
      induction xs with
      | nil => simp [consumeFirstML]
      | cons _ _ ihs =>
          simp only [consumeFirstML, simulateQ_bind]
          exact bind_congr fun b0 => by cases b0 <;> simp [ihs]
  | _, _, .foldM K l z f, hp, hs, ρ => by
      have hq : (qFree tbl l && qFree tbl z) = true := by
        simp [qFree_of_untabled htbl hp.1, qFree_of_untabled htbl hp.2.1]
      simp only [liftC, hq, ↓reduceIte, Comp.eval]
      rw [show (fun x acc => (liftC I Emb tbl (noStbl I) f).eval (.cons x (.cons acc ρ))) =
          fun x acc => simulateQ Emb.impl (f.eval (.cons x (.cons acc ρ))) from
        funext fun x => funext fun acc =>
          liftC_eval_of_untabled I Emb tbl htbl f hp.2.2 hs (.cons x (.cons acc ρ))]
      clear hp hs hq; generalize (l.eval ρ).take K = xs; generalize z.eval ρ = acc0
      induction xs generalizing acc0 with
      | nil => simp [foldML]
      | cons _ _ ihs => simp only [foldML, simulateQ_bind]; exact bind_congr ihs

private theorem inlR_eval_eq {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (I' : Iface S₀ T') (Rt : RestQ S₀ T') :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I' Γ t) (ρ : Env Γ),
      (Comp.inlR I' Rt c).eval ρ = c.eval ρ
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => rfl
  | _, _, .bind c k, ρ => by
      simp only [Comp.inlR, Comp.eval, inlR_eval_eq I' Rt c ρ]
      exact bind_congr fun x => inlR_eval_eq I' Rt k (.cons x ρ)
  | _, _, .ite b c d, ρ => by
      simp only [Comp.inlR, Comp.eval]
      cases b.eval ρ <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact inlR_eval_eq I' Rt d ρ
      · exact inlR_eval_eq I' Rt c ρ
  | _, _, .caseOpt e n s, ρ => by
      simp only [Comp.inlR, Comp.eval]
      cases e.eval ρ <;> [exact inlR_eval_eq I' Rt n ρ; exact inlR_eval_eq I' Rt s _]
  | _, _, .caseSum e l r, ρ => by
      simp only [Comp.inlR, Comp.eval]
      cases e.eval ρ <;> [exact inlR_eval_eq I' Rt l _; exact inlR_eval_eq I' Rt r _]
  | _, _, .iter _ _ p, ρ | _, _, .findM _ _ p, ρ
  | _, _, .anyM _ _ p, ρ | _, _, .mapM _ _ p, ρ => by
      simp only [Comp.inlR, Comp.eval]; congr 1
      funext x; exact inlR_eval_eq I' Rt p (.cons x ρ)
  | _, _, .consumeFirstM _ _ p _, ρ => by
      simp only [Comp.inlR, Comp.eval]
      rw [show (fun x => (Comp.inlR I' Rt p).eval (.cons x ρ)) = fun x => p.eval (.cons x ρ) from
        funext fun x => inlR_eval_eq I' Rt p (.cons x ρ)]
  | _, _, .foldM _ _ _ f, ρ => by
      simp only [Comp.inlR, Comp.eval]; congr 1
      funext x acc; exact inlR_eval_eq I' Rt f (.cons x (.cons acc ρ))

/-- Generic `.handle.eval` identity on abstract `(MP₀, R_orig)`. -/
theorem pureAdapterRedOf_handle_eval_eq (S : Setup) (ℓ : ℕ)
    (MP₀ : ModelPrimArgs ℓ X25519Pt) (w : ℕ) (hw0 : 0 < w)
    (R_orig : CostedReduction (atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT)
      (e2eBhAdapterIface S ℓ X25519Pt) (BhCliG S ℓ)
      (e2eBhAdapterCodec S ℓ X25519Pt) .unit .unit .bool .bool)
    (nsH : NoSamples R_orig.handle) (opH : CompOps IsInlOp R_orig.handle)
    (ρ : Env [R_orig.σ, (e2eBhAdapterCodec S ℓ X25519Pt).Q]) :
    (pureAdapterRedOf S ℓ MP₀ w hw0 R_orig).handle.eval ρ =
      simulateQ (modelE ℓ X25519Pt (BhG S ℓ)).impl (R_orig.handle.eval ρ) := by
  let I_r := e2eBhAdapterIfaceR S ℓ X25519Pt w hw0
  let Emb := modelE ℓ X25519Pt (BhG S ℓ); let Tbl := modelAdapterTbl (BhG S ℓ) MP₀
  have hTbl : ∀ o, IsInlOp o → (Tbl o).isSome = false := by rintro (_ | _) h <;> [rfl; exact nomatch h]
  let R₀ := reSampR (I := e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0) R_orig
  exact (compUnInl_eval _ _ ρ).trans
    ((inlR_eval_eq (withOpQ I_r Emb Tbl (noStbl I_r)) (adapterRest ℓ X25519Pt (BhG S ℓ)) _ ρ).trans
      ((liftC_eval_of_untabled I_r Emb Tbl hTbl R₀.handle
          ((compOps_reSampC _ _ R_orig.handle).2 opH) (noSamples_reSampC _ _ nsH) ρ).trans
        (congrArg (simulateQ Emb.impl) (reSampC_eval_of_noSamples _ R_orig.handle nsH ρ))))

private theorem liftRed_eval_of_untabled {S₀ : Sig} {O : Ops S₀} {P : O.Op → Prop}
    {ι ι' κ : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} {G : OracleSpec κ}
    {Cd : GameCodec S₀ G} (I : Iface S₀ T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (htbl : ∀ o, P o → (tbl o).isSome = false)
    (R₀ : CostedReduction O I G Cd .unit .unit .bool .bool)
    (hNs : NoSamples R₀.init ∧ NoSamples R₀.handle ∧ NoSamples R₀.finish) (hOp : RedOps P R₀)
    (Adv : Unit → OracleComp (unifSpec + G) Bool) (x : Unit) :
    (liftRed I Emb tbl (noStbl I) R₀).eval Adv x = simulateQ Emb.impl (R₀.eval Adv x) := by
  dsimp only [CostedReduction.eval, CostedReduction.impl, liftRed]
  rw [liftC_eval_of_untabled I Emb tbl htbl R₀.init hOp.1 hNs.1, simulateQ_bind]
  refine bind_congr fun p => ?_
  rw [simulateQ_bind]
  have hLoop : ∀ (oa : OracleComp (unifSpec + G) Bool) (s0 : R₀.σ.denote),
      (simulateQ (handlerImpl (liftC I Emb tbl (noStbl I) R₀.handle)) oa).run s0 =
      simulateQ Emb.impl ((simulateQ (handlerImpl R₀.handle) oa).run s0) := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _; simp
    | query_bind q _ ih =>
        intro s0; rcases q with _ | _
        · simp [handlerImpl, StateT.run_bind, withOpQ]; exact bind_congr fun a => ih a s0
        · simp [handlerImpl, StateT.run_bind, ih,
            liftC_eval_of_untabled I Emb tbl htbl R₀.handle hOp.2.1 hNs.2.1]
  rw [hLoop (Adv p.1) p.2]
  exact bind_congr fun _ => liftC_eval_of_untabled I Emb tbl htbl R₀.finish hOp.2.2 hNs.2.2 _

/-- Generic `.eval` identity on abstract `(MP₀, R_orig)`. -/
theorem pureAdapterRedOf_eval_eq (S : Setup) (ℓ : ℕ)
    (MP₀ : ModelPrimArgs ℓ X25519Pt) (w : ℕ) (hw0 : 0 < w)
    (R_orig : CostedReduction (atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT)
      (e2eBhAdapterIface S ℓ X25519Pt) (BhCliG S ℓ)
      (e2eBhAdapterCodec S ℓ X25519Pt) .unit .unit .bool .bool)
    (hNs : NoSamples R_orig.init ∧ NoSamples R_orig.handle ∧ NoSamples R_orig.finish)
    (hOp : RedOps IsInlOp R_orig)
    (Adv : Unit → OracleComp (unifSpec + BhCliG S ℓ) Bool) (x : Unit) :
    (pureAdapterRedOf S ℓ MP₀ w hw0 R_orig).eval Adv x =
      simulateQ (modelE ℓ X25519Pt (BhG S ℓ)).impl (R_orig.eval Adv x) := by
  dsimp only [pureAdapterRedOf]; rw [redUnInl_eval]
  let I_r := e2eBhAdapterIfaceR S ℓ X25519Pt w hw0
  let Emb := modelE ℓ X25519Pt (BhG S ℓ); let Tbl := modelAdapterTbl (BhG S ℓ) MP₀
  let R₀ : CostedReduction (atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT)
      I_r (BhCliG S ℓ) (e2eBhAdapterCodec S ℓ X25519Pt) .unit .unit .bool .bool :=
    reSampR (I := e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0) R_orig
  have hTbl : ∀ o, IsInlOp o → (Tbl o).isSome = false := by rintro (_ | _) h <;> [rfl; exact nomatch h]
  have hReOp : RedOps IsInlOp R₀ :=
    ⟨(compOps_reSampC _ _ R_orig.init).2 hOp.1, (compOps_reSampC _ _ R_orig.handle).2 hOp.2.1,
     (compOps_reSampC _ _ R_orig.finish).2 hOp.2.2⟩
  have hReNs : NoSamples R₀.init ∧ NoSamples R₀.handle ∧ NoSamples R₀.finish :=
    ⟨noSamples_reSampC _ _ hNs.1, noSamples_reSampC _ _ hNs.2.1, noSamples_reSampC _ _ hNs.2.2⟩
  exact (inlRed_eval _ _ _).trans
    ((liftRed_eval_of_untabled I_r Emb Tbl hTbl R₀ hReNs hReOp Adv x).trans
      (congrArg (simulateQ Emb.impl)
        (reSampR_eval_eq_of_noSamples (atomicSampFn ℓ X25519Pt w hw0) R_orig hNs Adv x)))

/-- Saturating-`idx` invariance of `cliAdapterHop1PureSat` on `.eval` when `qStart ≤ 2 ^ (w - 2)`. -/
theorem cliAdapterHop1PureSat_eval_eq_pureR (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    {qStart w : ℕ} (hw0 : 0 < w) (hq : qStart ≤ 2 ^ (w - 2))
    (Adv : Unit → OracleComp (unifSpec + BhCliG S ℓ) Bool) (x : Unit) :
    (cliAdapterHop1PureSat S ℓ b qStart w hw0).eval Adv x =
      (cliAdapterHop1PureR S ℓ b qStart w hw0).eval Adv x := by
  obtain ⟨_, nsH, _⟩ := noSamples_cliAdapterHop1Atomic S ℓ b qStart
  obtain ⟨_, opH, _⟩ := redOps_isInl_cliAdapterHop1Atomic S ℓ b qStart
  have hAtH := cliAdapterHop1Atomic_handle_eq S ℓ b qStart
  dsimp only [cliAdapterHop1PureSat, withAdapterCodecSat, CostedReduction.eval, CostedReduction.impl]
  refine bind_congr fun _ => ?_
  have hHandler :
      handlerImpl (C := e2eBhAdapterCodecSat S ℓ X25519Pt w)
        (cliAdapterHop1PureR S ℓ b qStart w hw0).handle =
      handlerImpl (C := e2eBhAdapterCodec S ℓ X25519Pt)
        (cliAdapterHop1PureR S ℓ b qStart w hw0).handle := by
    funext q; rcases q with _ | ((_ | _) | ⟨idx, sq⟩)
    · rfl
    · rfl
    · rfl
    · dsimp only [handlerImpl, e2eBhAdapterCodecSat]
      apply congrArg StateT.mk; funext s; apply congrArg (· >>= _)
      by_cases hlt : idx < qStart
      · rw [Nat.min_eq_left (by omega)]
      · have hqenc : ∀ j : ℕ, (e2eBhAdapterCodec S ℓ X25519Pt).qenc (.inr ⟨j, sq⟩) =
            .inr (j, smQenc sq) := fun _ => by rcases sq with (((_ | _) | _) | _) | _ <;> rfl
        have hOut : ∀ (s0 : (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT).σ.denote)
            (j : ℕ), ¬ (j < qStart) →
            (mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt)
              (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).handle).eval
              (.cons s0 (.cons (.inr (j, smQenc sq)) .nil)) =
            pure ((Sum.inr (none, (none, none)) :
              (e2eBhAdapterCodec S ℓ X25519Pt).R.denote), s0) := fun s0 j hj => by
          dsimp only [cliAdapterHop1Prog, cliAdapterHop1Handle, mapComp, mapExpr, mapVar,
            adapterNoneSmRespExpr, Comp.eval, Expr.eval, Expr.v0, Expr.v1, Var.zero, Var.succ, Env.get]
          change (if decide (j < qStart) = true then _ else pure (_, s0)) = _
          rw [decide_eq_false hj]; rfl
        let s0 : (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT).σ.denote := s
        let mkρ : ℕ → Env [(cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT).σ,
            (e2eBhAdapterCodec S ℓ X25519Pt).Q] := fun j =>
          .cons s0 (.cons ((e2eBhAdapterCodec S ℓ X25519Pt).qenc (.inr ⟨j, sq⟩)) .nil)
        have hEqρ : ∀ j, mkρ j = .cons s0 (.cons (.inr (j, smQenc sq)) .nil) := fun j =>
          congrArg (Env.cons s0) (congrArg (Env.cons · .nil) (hqenc j))
        have h1 := pureAdapterRedOf_handle_eval_eq S ℓ (adapterBaseMP ℓ) w hw0
          (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT) nsH opH (mkρ (min idx (2 ^ (w - 2))))
        have h2 := pureAdapterRedOf_handle_eval_eq S ℓ (adapterBaseMP ℓ) w hw0
          (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT) nsH opH (mkρ idx)
        have hCore : (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT).handle.eval
              (mkρ (min idx (2 ^ (w - 2)))) =
            (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT).handle.eval (mkρ idx) :=
          (congrArg (Comp.eval · _) hAtH).trans ((congrArg _ (hEqρ _)).trans
            ((hOut s0 _ (by omega)).trans ((hOut s0 idx hlt).symm.trans
              ((congrArg _ (hEqρ idx).symm).trans (congrArg (Comp.eval · _) hAtH.symm)))))
        exact h1.trans ((congrArg (simulateQ (modelE ℓ X25519Pt (BhG S ℓ)).impl) hCore).trans h2.symm)
  rw [hHandler]

/-- Exact `simMPrimAdv` = `cliDslBA_hop1` identity for every `MP` when `qStart ≤ 2 ^ (w - 2)`. -/
theorem simulateQ_simMPrimAdv_cliAdapterHop1PureSat_eq (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    {qStart w : ℕ} (hw0 : 0 < w) (hq : qStart ≤ 2 ^ (w - 2))
    (MP : ModelPrimBundle ℓ X25519Pt) (A : CliGameAdversary S ℓ (BitVec 512)) :
    simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
        ((cliAdapterHop1PureSat S ℓ b qStart w hw0).eval
          (fun _ => cliGameAdversaryReassoc A) ()) =
      cliDslBA_hop1 S ℓ b qStart A := by
  rw [cliAdapterHop1PureSat_eval_eq_pureR S ℓ b hw0 hq]
  dsimp only [cliAdapterHop1PureR]
  rw [pureAdapterRedOf_eval_eq S ℓ (adapterBaseMP ℓ) w hw0
    (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT)
    (noSamples_cliAdapterHop1Atomic S ℓ b qStart) (redOps_isInl_cliAdapterHop1Atomic S ℓ b qStart)]
  have hSimId : ∀ {α : Type} (m : OracleComp (unifSpec + BhG S ℓ) α),
      simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
        (simulateQ (modelE ℓ X25519Pt (BhG S ℓ)).impl m) = m := by
    intro α m
    induction m using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q mx ih =>
        simp only [simulateQ_bind]
        have hq : simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
            ((modelE ℓ X25519Pt (BhG S ℓ)).impl q) = liftM (OracleSpec.query q) := by
          rcases q with _ | _ <;> (dsimp only [TEmbed.impl, modelE, TEmbed.mid]; rw [id_map, simulateQ_query]; rfl)
        change (simulateQ _ ((modelE ℓ X25519Pt (BhG S ℓ)).impl q) >>= _) = liftM (OracleSpec.query q) >>= mx
        rw [hq]; exact bind_congr ih
  exact hSimId _

end ReSampledIfaceAndCodec

/-! ## §2. Pure-Op Coverage (`hop1ExtraTbl`), 7-Tag `hop1ActiveTag`, & Static Bounds -/

section StaticOpsAndDesc

open Classical in
/-- Single-op `InlineTbl` covering `.encodeSessionRecord`. -/
@[expose] noncomputable def hop1ExtraTbl (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) :
    InlineTbl (atomicPureOps ℓ Pt) :=
  fun o => if h : o = .encodeSessionRecord then some (h ▸ encodeSessionRecordOp ℓ Pt w) else none

/-- Full macro-free `ExtCode (atomicPureOps ℓ X25519Pt)` for the Hop-1 CLI adapter. -/
@[expose] noncomputable def hop1EMF (ℓ w : ℕ) : ExtCode (atomicPureOps ℓ X25519Pt) :=
  compFullEMF ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w)

/-- Op-validity predicate for `cliAdapterHop1PureSat`. -/
@[expose] def hop1PureOpOK (ℓ : ℕ) (o : AtomicPureOp) : Prop :=
  o ≠ .spqrStateSplit ∧ (atomicPureOps ℓ X25519Pt).opSize o ≤ compOpSizeCap

theorem hop1ExtraTbl_OK (ℓ w B : ℕ) (hw : 64 ≤ w) :
    (hop1ExtraTbl ℓ X25519Pt w).OK w (@sEnc (atomicSig ℓ X25519Pt) _) B := by
  intro o io h; dsimp only [hop1ExtraTbl] at h; split at h
  · next heq => subst heq; cases h; exact encodeSessionRecordOp_OK ℓ X25519Pt w B hw
  · cases h

theorem hop1FullTbl_covers (ℓ w : ℕ) (hw : 64 ≤ w) (o : AtomicPureOp) (ho : hop1PureOpOK ℓ o) :
    (compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w)).Covers o := by
  by_cases hMF : compMFOpB o = true
  · exact InlineTbl.orElse_covers (Or.inl (InlineTbl.orElse_covers (Or.inl
      (compMFOpB_covers ℓ X25519Pt w hw o hMF))))
  · cases o with
    | pbytesLit m v =>
        have hv : v.length ≤ compOpSizeCap := ho.2
        have hv32 : v.length < 2 ^ 32 := by unfold compOpSizeCap reductionSizeBudget at hv; omega
        exact InlineTbl.orElse_covers (Or.inl (InlineTbl.orElse_covers (Or.inr
          (atomicLitTbl_covers_pbytesLit ℓ X25519Pt w compOpSizeCap hw m v hv32 hv))))
    | bytesLit m v =>
        have hv : v.length ≤ compOpSizeCap := ho.2
        have hv32 : v.length < 2 ^ 32 := by unfold compOpSizeCap reductionSizeBudget at hv; omega
        exact InlineTbl.orElse_covers (Or.inl (InlineTbl.orElse_covers (Or.inr
          (atomicLitTbl_covers_bytesLit ℓ X25519Pt w compOpSizeCap hw m v hv32 hv))))
    | spqrStateSplit => exact absurd rfl ho.1
    | encodeSessionRecord =>
        exact InlineTbl.orElse_covers (Or.inr (by simp [InlineTbl.Covers, hop1ExtraTbl]))
    | _ => simp [compMFOpB] at hMF

/-- Unconditional `ExtOKOn` at `B = 35` on `hop1EMF ℓ w` (`RAMMacros.none`). -/
theorem hop1EMF_extOKOn (ℓ w B : ℕ) (hw : 64 ≤ w) (hB : 28 ≤ B) :
    ExtOKOn (hop1PureOpOK ℓ) w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) B (hop1EMF ℓ w) := by
  have h := inlineE_extOKOn (compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w)) hB
    (InlineTbl.orElse_OK (compBaseMFTbl_OK ℓ X25519Pt w B hw) (hop1ExtraTbl_OK ℓ w B hw))
    (M := RAMMacros.none)
  exact { findB_ok := h.findB_ok, anyB_ok := h.anyB_ok, mapB_ok := h.mapB_ok,
          foldrB_ok := h.foldrB_ok,
          op_ok := fun o a ga la ra Xa ho ha => h.op_ok o a ga la ra Xa (hop1FullTbl_covers ℓ w hw o ho) ha }

/-- Unconditional `(ExtR 7, ExtLSize 16384, ExtWOp (2 ^ 193))` on `hop1EMF ℓ w`. -/
theorem hop1EMF_extBounds_193 (ℓ w : ℕ) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (h9ell : 9 * ℓ + 2 ≤ 2 ^ 193) :
    ExtR 7 (hop1EMF ℓ w) ∧
    ExtLSize 16384 (hop1EMF ℓ w) ∧
    ExtWOp (2 ^ 193) (fun o => 190000 + 54 * (atomicPureOps ℓ X25519Pt).opSize o)
      (hop1EMF ℓ w) := by
  obtain ⟨hR, hL8, hW⟩ := compFullEMF_extBounds_193 ℓ X25519Pt w hw hw192 h9ell
    (hop1ExtraTbl ℓ X25519Pt w)
    (fun o io h ra => by
      dsimp only [hop1ExtraTbl] at h; split at h
      · next heq => subst heq; cases h; show max 2 (ra + 1) ≤ ra + 7; omega
      · cases h)
    (fun o io h la => by
      dsimp only [hop1ExtraTbl] at h; split at h
      · next heq =>
          subst heq; cases h
          show la + 4171 ≤ la + 8192 + (atomicPureOps ℓ X25519Pt).opSize .encodeSessionRecord; omega
      · cases h)
    (fun o io h ga la ra La hA => by
      dsimp only [hop1ExtraTbl] at h; split at h
      · next heq =>
          subst heq; cases h
          exact genW_mono_L
            (genW_encodeSessionRecord (N := 2 ^ 193) (w := w) (by norm_num)
              (hw192.trans (by norm_num)) ga la ra La hA) (by omega)
      · cases h)
  exact ⟨hR, hL8.mono (by norm_num), hW⟩

private theorem dslCompSize_le_size {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) :
    dslCompSize cm ≤ cm.size := by
  have hE : ∀ {Γ' t'} (e : Expr O Γ' t'), dslExprSize e ≤ e.size := fun e => by
    induction e <;> simp only [dslExprSize, Expr.size] <;> omega
  induction cm with
  | ret e | sample _ e | query _ e | ite e _ _ | caseOpt e _ _ | caseSum e _ _
  | iter _ e _ | findM _ e _ | anyM _ e _ | mapM _ e _ =>
      have := hE e; simp only [dslCompSize, Comp.size]; omega
  | bind _ _ => simp only [dslCompSize, Comp.size]; omega
  | consumeFirstM _ l _ mk | foldM _ l mk _ =>
      have := hE l; have := hE mk; simp only [dslCompSize, Comp.size]; omega

private theorem hop1_sidEqExpr_size_le (S : Setup) (ℓ : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (s₁ s₂ : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (sidT S)) :
    (sidEqExpr s₁ s₂).size ≤ 16 * s₁.size + 16 * s₂.size + 128 := by
  dsimp [sidEqExpr, Expr.size, size_adapterPureOp, E2EPureOp.opSize,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3]; omega

private theorem hop1_initRegIdExpr_size_le (S : Setup) (ℓ : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (s : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (sidT S)) :
    (initRegIdExpr s).size ≤ 4 * s.size + 32 := by
  dsimp [initRegIdExpr, Expr.size, size_adapterPureOp, E2EPureOp.opSize, Expr.v0]; omega

private theorem hop1_stepBaseMirror_size_le (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (drvMirrorTy S ℓ))
    (kq : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (keyIndQT S))
    (kr : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ keyIndRT) :
    (stepBaseMirrorHop1Expr S b drv kq kr).size ≤
      32 * drv.size + 32 * kq.size + 32 * kr.size + bits (M_id_on S b) + bits (M_spk_on S b) +
        bits (M_opk_on S b) + 2 * bits (M_send_on S b) + 4096 := by
  dsimp [stepBaseMirrorHop1Expr, Expr.size, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
    Expr.v4, Expr.v5, Expr.v6]; omega

private theorem hop1_guardPromote_size_le (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    {Γ₀ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ₀ (drvMirrorTy S ℓ))
    (sid : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ₀ (sidT S)) :
    (guardPromoteHop1Expr S b drv sid).size ≤
      8 * drv.size + 8 * sid.size + bits (M_id_on S b) + bits (M_spk_on S b) +
        bits (M_opk_on S b) + bits (M_send_on S b) + 2600 := by
  have hS0 := hop1_sidEqExpr_size_le S ℓ
    (Γ := .prod (sidT S) (.prod bundleT hdrT) :: .prod (drvMirrorTy S ℓ) (sidT S) :: Γ₀)
    (.fst .v0) (.snd .v1)
  have hR0 := hop1_initRegIdExpr_size_le S ℓ
    (Γ := .prod (.prod (FinT S.N_id) (FinT S.N_recv)) (.prod (PB 32) (PB 1568)) ::
      .prod (sidT S) (.prod bundleT hdrT) :: .prod (drvMirrorTy S ℓ) (sidT S) :: Γ₀) (.snd .v2)
  dsimp [guardPromoteHop1Expr, opkOkPredExpr, Expr.size, size_adapterPureOp, E2EPureOp.opSize,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3] at hS0 hR0 ⊢
  omega

private theorem cliAdapterHop1Prog_size_le_50000 {S : Setup} (hS : SetupFits32 S) (ℓ : ℕ)
    (b : QueryBudget) {qStart : ℕ} (hq192 : qStart < 2 ^ 192) :
    (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).size ≤ 50000 := by
  obtain ⟨hId, hRecv, hOpk, _, hSOpk, hSNo⟩ := hS
  have hSpkTot : S.N_spk_tot ≤ 2 ^ 64 := le_trans (Nat.mul_le_mul hId hRecv) (by norm_num)
  have hOpkTot : S.N_opk_tot ≤ 2 ^ 96 := le_trans (Nat.mul_le_mul hSpkTot hOpk) (by norm_num)
  have hSendTot : S.N_send_tot ≤ 2 ^ 65 := by
    unfold Setup.N_send_tot Setup.N_send_opk_tot Setup.N_send_no_opk_tot
    rw [← Nat.mul_add]; exact le_trans (Nat.mul_le_mul hId (Nat.add_le_add hSOpk hSNo)) (by norm_num)
  have hbPow : ∀ {m k : ℕ}, m ≤ 2 ^ k → bits m ≤ k + 1 := fun {m k} hm =>
    (bits_mono hm).trans (by rw [bits, Nat.log_pow (by decide : 1 < 2)])
  have hbId : bits (M_id_on S b) ≤ 33 := hbPow ((Nat.min_le_right _ _).trans hId)
  have hbSpk : bits (M_spk_on S b) ≤ 65 := hbPow ((Nat.min_le_right _ _).trans hSpkTot)
  have hbOpk : bits (M_opk_on S b) ≤ 97 := hbPow ((Nat.min_le_right _ _).trans hOpkTot)
  have hbSend : bits (M_send_on S b) ≤ 66 := hbPow ((Nat.min_le_right _ _).trans hSendTot)
  have hbq : bits qStart ≤ 192 := by
    by_cases h0 : qStart = 0
    · subst h0; decide
    · unfold bits; have := (Nat.log_lt_iff_lt_pow (by decide) h0).mpr hq192; omega
  have hb0 : bits 0 = 1 := by decide
  have hbCap : bits stdinCapBytes = 21 := by
    unfold stdinCapBytes bits
    rw [show (1 <<< 20 : ℕ) = 2 ^ 20 by norm_num, Nat.log_pow (by decide : 1 < 2)]
  have h1 : (cliAdapterKiOrCtlArmHop1 S ℓ b x25519DecT x25519EncT).size ≤ 12000 := by
    have hm := hop1_stepBaseMirror_size_le S ℓ b (Γ := [keyIndRT, keyIndQT S,
      .sum (keyIndQT S) (sidT S), cliAdapterStateTy S ℓ,
      (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q])
      (.snd (.snd .v3)) .v1 .v0
    have hg := hop1_guardPromote_size_le S ℓ b (Γ₀ := [.nat, .opt .nat, sidT S,
      .sum (keyIndQT S) (sidT S), cliAdapterStateTy S ℓ,
      (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q])
      (.snd (.snd .v4)) .v2
    dsimp only [cliAdapterKiOrCtlArmHop1, isRoQueryExpr, cliQuery,
      Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface, e2eAdapterIface,
      Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5] at hm hg ⊢
    omega
  have hSm : (cliAdapterSmDispatch S ℓ x25519DecT x25519EncT).size ≤ 5000 := by
    have h6 := adapterCrArm_size S ℓ BHDRCtlQuery.startDR (bhCtlUnStart (S := S))
      x25519DecT x25519EncT (drvMirrorTy S ℓ)
    dsimp only [cliAdapterSmDispatch, cliAdapterTrArm, cliAdapterChArm, cliAdapterDlArm,
      cliAdapterIjArm, cliBobUpdateStateExpr, cliAliceUpdateStateExpr, isEmptyBytesExpr,
      capOkBytesExpr, cliQuery, Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface,
      e2eAdapterIface, adapterNoneSmRespExpr, Comp.size, Expr.size, size_adapterPureOp,
      E2EPureOp.opSize, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
    rw [hb0, hbCap]; omega
  dsimp only [CostedReduction.size, cliAdapterHop1Prog, cliToModelAdapterProg,
    cliAdapterHop1Handle, adapterNoneSmRespExpr, Comp.size, Expr.size, Expr.v0, Expr.v1]
  omega

/-- Generic static-bounds theorem on abstract `(MP₀, R_orig)` (`O(1)` kernel checking). -/
theorem pureAdapterRedOf_static_bounds (S : Setup) (ℓ : ℕ)
    (MP₀ : ModelPrimArgs ℓ X25519Pt) (w : ℕ) (hw0 : 0 < w)
    (R_orig : CostedReduction (atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT)
      (e2eBhAdapterIface S ℓ X25519Pt) (BhCliG S ℓ)
      (e2eBhAdapterCodec S ℓ X25519Pt) .unit .unit .bool .bool)
    (hNs : NoSamples R_orig.init ∧ NoSamples R_orig.handle ∧ NoSamples R_orig.finish)
    (hOp : RedOps IsInlOp R_orig)
    (hNoSpqr : RedOps (Sum.elim (fun o : AtomicPureOp => o ≠ .spqrStateSplit) (fun _ => False)) R_orig)
    (hSz0 : R_orig.size ≤ 50000) :
    let P_sat := withAdapterCodecSat w (pureAdapterRedOf S ℓ MP₀ w hw0 R_orig)
    RedOps (hop1PureOpOK ℓ) P_sat ∧
    compNodes P_sat.init + compNodes P_sat.handle + compNodes P_sat.finish ≤ 100000 ∧
    P_sat.size ≤ 50000 := by
  intro P_sat
  obtain ⟨_, _, _, hSzEq, _, _, _, _⟩ := pureAdapterRedOf_metrics S ℓ MP₀ w hw0 R_orig hNs hOp
  have hSz50k : P_sat.size ≤ 50000 := hSzEq.trans_le hSz0
  have hN : ∀ {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ X25519Pt) T} {Γ t}
      (c : Comp (atomicPureOps ℓ X25519Pt) I Γ t), compNodes c ≤ 2 * c.size :=
    fun c => (compNodes_le c).trans ((compSize_le_two_dslCompSize c).trans
      (Nat.mul_le_mul_left 2 (dslCompSize_le_size c)))
  have hNodes100k : compNodes P_sat.init + compNodes P_sat.handle + compNodes P_sat.finish ≤ 100000 := by
    have := hN P_sat.init; have := hN P_sat.handle; have := hN P_sat.finish
    change _ ≤ _ at this; change P_sat.init.size + P_sat.handle.size + P_sat.finish.size ≤ 50000 at hSz50k
    omega
  have hOpSz : RedOps (fun o => (atomicPureOps ℓ X25519Pt).opSize o ≤ compOpSizeCap) P_sat :=
    redOps_opSize_le P_sat (hSz50k.trans (by unfold compOpSizeCap reductionSizeBudget; norm_num))
  let R₀ := reSampR (I := e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0) R_orig
  have hNoSpqrRe : RedOps
      (Sum.elim (fun o : AtomicPureOp => o ≠ .spqrStateSplit) (fun _ => False)) R₀ :=
    ⟨(compOps_reSampC _ _ R_orig.init).2 hNoSpqr.1,
     (compOps_reSampC _ _ R_orig.handle).2 hNoSpqr.2.1,
     (compOps_reSampC _ _ R_orig.finish).2 hNoSpqr.2.2⟩
  have hNoSpqrLift : RedOps
      (Sum.elim (fun o : AtomicPureOp => o ≠ .spqrStateSplit) (fun _ => False))
      (liftRestRed (e2eBhAdapterIfaceR S ℓ X25519Pt w hw0) (modelE ℓ X25519Pt (BhG S ℓ))
        (modelAdapterTbl (BhG S ℓ) MP₀) (noStbl _) (adapterRest ℓ X25519Pt (BhG S ℓ)) R₀) :=
    redOps_inlRed _ _ _ (redOps_liftRed
      (tblPostOps_of_opFree fun o e he => by
        rcases o with _ | o₂
        · simp [modelAdapterTbl, adapterTbl, OpQTbl.sum, OpQTbl.none'] at he
        · cases o₂ <;> cases he <;> rfl) R₀
      ⟨compOps_mono (fun _ h => Or.inr h) _ hNoSpqrRe.1,
       compOps_mono (fun _ h => Or.inr h) _ hNoSpqrRe.2.1,
       compOps_mono (fun _ h => Or.inr h) _ hNoSpqrRe.2.2⟩)
  have hNoSpqrPure := redOps_redUnInl _ (redOps_isInl_liftRestAdapter S ℓ MP₀ w hw0 R₀) hNoSpqrLift
  have hJoinComp : ∀ {Γ t} {c : Comp (atomicPureOps ℓ X25519Pt)
      (adapterIface ℓ X25519Pt (BhG S ℓ) MP₀ (e2eBhAdapterIfaceR S ℓ X25519Pt w hw0)) Γ t},
      CompOps (fun o => o ≠ AtomicPureOp.spqrStateSplit) c →
      CompOps (fun o => (atomicPureOps ℓ X25519Pt).opSize o ≤ compOpSizeCap) c →
      CompOps (hop1PureOpOK ℓ) c := by
    have hJoinE : ∀ {Γ' t'} {e : Expr (atomicPureOps ℓ X25519Pt) Γ' t'},
        ExprOps (fun o => o ≠ AtomicPureOp.spqrStateSplit) e →
        ExprOps (fun o => (atomicPureOps ℓ X25519Pt).opSize o ≤ compOpSizeCap) e →
        ExprOps (hop1PureOpOK ℓ) e := by
      intro Γ' t' e h1 h2
      induction e with
      | var _ | unit | bool _ | nat _ | none | nil => trivial
      | op _ _ ih => exact ⟨⟨h1.1, h2.1⟩, ih h1.2 h2.2⟩
      | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
      | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih h1 h2
      | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
      | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
      | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
      | letE _ _ ih1 ih2 => exact ⟨ih1 h1.1 h2.1, ih2 h1.2 h2.2⟩
      | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
      | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
          exact ⟨ih1 h1.1 h2.1, ih2 h1.2.1 h2.2.1, ih3 h1.2.2 h2.2.2⟩
    intro Γ t c h1 h2
    induction c with
    | ret _ | sample _ _ | query _ _ => exact hJoinE h1 h2
    | bind _ _ ih1 ih2 => exact ⟨ih1 h1.1 h2.1, ih2 h1.2 h2.2⟩
    | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
        exact ⟨hJoinE h1.1 h2.1, ih1 h1.2.1 h2.2.1, ih2 h1.2.2 h2.2.2⟩
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
        exact ⟨hJoinE h1.1 h2.1, ih h1.2 h2.2⟩
    | consumeFirstM _ _ _ _ ih => exact ⟨hJoinE h1.1 h2.1, ih h1.2.1 h2.2.1, hJoinE h1.2.2 h2.2.2⟩
    | foldM _ _ _ _ ih => exact ⟨hJoinE h1.1 h2.1, hJoinE h1.2.1 h2.2.1, ih h1.2.2 h2.2.2⟩
  exact ⟨⟨hJoinComp hNoSpqrPure.1 hOpSz.1, hJoinComp hNoSpqrPure.2.1 hOpSz.2.1,
    hJoinComp hNoSpqrPure.2.2 hOpSz.2.2⟩, hNodes100k, hSz50k⟩

/-- `cliAdapterHop1PureSat` static op/node/size bounds under `SetupFits32 S` and `qStart < 2 ^ 192`. -/
theorem cliAdapterHop1PureSat_static_bounds {S : Setup} (hS : SetupFits32 S) (ℓ : ℕ)
    (b : QueryBudget) {qStart w : ℕ} (hw0 : 0 < w) (hq192 : qStart < 2 ^ 192) :
    let P_sat := cliAdapterHop1PureSat S ℓ b qStart w hw0
    RedOps (hop1PureOpOK ℓ) P_sat ∧
    compNodes P_sat.init + compNodes P_sat.handle + compNodes P_sat.finish ≤ 100000 ∧
    P_sat.size ≤ 50000 := by
  have hNoSpqrAtomic : RedOps
      (Sum.elim (fun o : AtomicPureOp => o ≠ .spqrStateSplit) (fun _ => False))
      (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT) :=
    redOps_mapCostedReduction_of (adapterOpsHom ℓ x25519DecT x25519EncT)
      (adapterIfaceHom S ℓ X25519Pt) (adapterCodecHom S ℓ X25519Pt)
      (fun o ho => by
        rcases o with p | _
        · cases p <;> first | (intro h; cases h; done) | exact nomatch ho
        · exact nomatch ho)
      (redOps_isLeft_cliAdapterHop1Prog S ℓ b qStart)
  have hSzAt : (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT).size ≤ 50000 := by
    let H := adapterOpsHom ℓ x25519DecT x25519EncT; let HI := adapterIfaceHom S ℓ X25519Pt
    have hEq : (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT).size =
        (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).size := by
      change _ + _ + _ = _
      rw [cliAdapterHop1Atomic_init_eq, cliAdapterHop1Atomic_handle_eq, cliAdapterHop1Atomic_finish_eq]
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (mapComp_size H HI _) (mapComp_size H HI _))
        (mapComp_size H HI _)
    exact hEq.trans_le (cliAdapterHop1Prog_size_le_50000 hS ℓ b hq192)
  exact pureAdapterRedOf_static_bounds S ℓ (adapterBaseMP ℓ) w hw0
    (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT)
    (noSamples_cliAdapterHop1Atomic S ℓ b qStart)
    (redOps_isInl_cliAdapterHop1Atomic S ℓ b qStart) hNoSpqrAtomic hSzAt

/-- Polymorphic 7-tag active predicate on `adapterIface`. -/
@[expose] def adapterActiveTag {S : Setup} {ℓ w : ℕ}
    {MP₀ : ModelPrimArgs ℓ X25519Pt} {hw0 : 0 < w} :
    (adapterIface ℓ X25519Pt (BhG S ℓ) MP₀ (e2eBhAdapterIfaceR S ℓ X25519Pt w hw0)).Tag → Prop
  | .inl (.inr (.inr _)) => True
  | _ => False

/-- Active-tag predicate on `adapterCompileIfaceR`: only the 7 `E2EAdapterTag` constructors. -/
abbrev hop1ActiveTag {S : Setup} {ℓ w : ℕ} {hw0 : 0 < w} :
    (adapterCompileIfaceR S ℓ w hw0).Tag → Prop :=
  @adapterActiveTag S ℓ w (adapterBaseMP ℓ) hw0

theorem pureAdapterRedOf_queriesIn_active (S : Setup) (ℓ : ℕ)
    (MP₀ : ModelPrimArgs ℓ X25519Pt) (w : ℕ) (hw0 : 0 < w)
    (R_orig : CostedReduction (atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT)
      (e2eBhAdapterIface S ℓ X25519Pt) (BhCliG S ℓ)
      (e2eBhAdapterCodec S ℓ X25519Pt) .unit .unit .bool .bool)
    (hOp : RedOps IsInlOp R_orig) :
    RedQueriesIn adapterActiveTag (withAdapterCodecSat w (pureAdapterRedOf S ℓ MP₀ w hw0 R_orig)) := by
  let I_r := e2eBhAdapterIfaceR S ℓ X25519Pt w hw0
  let Emb := modelE ℓ X25519Pt (BhG S ℓ); let Tbl := modelAdapterTbl (BhG S ℓ) MP₀
  let R₀ := reSampR (I := e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0) R_orig
  have hMono : ∀ o : (atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT).Op, IsInlOp o →
      ∀ (h : (Tbl o).isSome = true), (@adapterActiveTag S ℓ w MP₀ hw0) (.inl (.inl ⟨o, h⟩)) := by
    rintro (_ | _) ho h
    · simp [Tbl, adapterTbl, OpQTbl.sum, OpQTbl.none'] at h
    · exact nomatch ho
  have hRe : RedOps (fun o => ∀ (h : (Tbl o).isSome = true),
      (@adapterActiveTag S ℓ w MP₀ hw0) (.inl (.inl ⟨o, h⟩))) R₀ :=
    ⟨compOps_mono hMono _ ((compOps_reSampC _ _ R_orig.init).2 hOp.1),
     compOps_mono hMono _ ((compOps_reSampC _ _ R_orig.handle).2 hOp.2.1),
     compOps_mono hMono _ ((compOps_reSampC _ _ R_orig.finish).2 hOp.2.2)⟩
  have hInl := redQueriesIn_inlRed (withOpQ I_r Emb Tbl (noStbl I_r))
    (adapterRest ℓ X25519Pt (BhG S ℓ)) (liftRed I_r Emb Tbl (noStbl I_r) R₀)
    (redQueriesIn_liftRed (I := I_r) (Emb := Emb) (tbl := Tbl) (stbl := noStbl I_r)
      (fun _ hs => nomatch hs) R₀ hRe ⟨queriesIn_true _, queriesIn_true _, queriesIn_true _⟩)
  exact ⟨(queriesIn_compUnInl _ _).2 hInl.init, (queriesIn_compUnInl _ _).2 hInl.handle,
    (queriesIn_compUnInl _ _).2 hInl.finish⟩

theorem cliAdapterHop1PureSat_queriesIn_active (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w) :
    RedQueriesIn hop1ActiveTag (cliAdapterHop1PureSat S ℓ b qStart w hw0) :=
  pureAdapterRedOf_queriesIn_active S ℓ (adapterBaseMP ℓ) w hw0
    (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT)
    (redOps_isInl_cliAdapterHop1Atomic S ℓ b qStart)

end StaticOpsAndDesc

/-! ## §3. Simultaneous Uniform + Split Per-Kind Step-Fuel & Query-Budget Closure -/

section StepFuelAndQueryBudget

/-- Per-kind online handler fuel (`kind = 0`) for `cliHop1Transducer`. -/
@[expose] def hop1KFuel0 (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart nIO : ℕ) : ℕ :=
  16384 * (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).handle.cost + 600 * (nIO + 1)

/-- Per-kind offline `.roQuery` handler fuel (`kind = 1`) for `cliHop1Transducer`. -/
@[expose] def hop1KFuel1 (nIO : ℕ) : ℕ :=
  16384 * 200 + 380 * (nIO + 1)

/-- Per-kind `stepMax` vector (`Fin 2 → ℕ`) for `CompiledCliHop1ForNative`. -/
@[expose] def hop1StepMax (w : ℕ) (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart nIO : ℕ) :
    Fin 2 → ℕ :=
  ![hop1KFuel0 S ℓ b qStart nIO + ramKindIO w nIO, hop1KFuel1 nIO + ramKindIO w nIO]

private theorem add_max_le_of {c a b k : ℕ} (ha : c + a ≤ k) (hb : c + b ≤ k) :
    c + max a b ≤ k := by
  rcases le_total a b with h | h <;> [rwa [Nat.max_eq_right h]; rwa [Nat.max_eq_left h]]

private theorem max_add_le_of {a b c k : ℕ} (ha : a + c ≤ k) (hb : b + c ≤ k) :
    max a b + c ≤ k := by
  rcases le_total a b with h | h <;> [rwa [Nat.max_eq_right h]; rwa [Nat.max_eq_left h]]

local macro "solve_hop1_arm_cost" : tactic =>
  `(tactic| (
    simp only [Nat.add_assoc]
    repeat' (first | refine max_le ?_ ?_ | refine add_max_le_of ?_ ?_ | refine max_add_le_of ?_ ?_)
    all_goals omega))

private theorem hop1_trArm_cost_le (S : Setup) (ℓ : ℕ) :
    (cliAdapterTrArm S ℓ x25519DecT x25519EncT).cost ≤ 512 + 4 * (ℓ / 32) := by
  dsimp only [cliAdapterTrArm, cliQuery,
    Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface, e2eAdapterIface,
    adapterNoneSmRespExpr, Comp.cost, Expr.cost, cost_adapterPureOp, E2EPureOp.cost,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
  solve_hop1_arm_cost

private theorem hop1_chArm_cost_le (S : Setup) (ℓ : ℕ) :
    (cliAdapterChArm S ℓ x25519DecT x25519EncT).cost ≤ 512 + 5 * (ℓ / 32) := by
  dsimp only [cliAdapterChArm, cliQuery,
    Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface, e2eAdapterIface,
    adapterNoneSmRespExpr, Comp.cost, Expr.cost, cost_adapterPureOp, E2EPureOp.cost,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
  solve_hop1_arm_cost

private theorem hop1_dlArm_cost_le (S : Setup) (ℓ : ℕ) :
    (cliAdapterDlArm S ℓ x25519DecT x25519EncT).cost ≤ 1024 + 4 * (ℓ / 32) := by
  dsimp only [cliAdapterDlArm, cliBobUpdateStateExpr, cliAliceUpdateStateExpr, isEmptyBytesExpr,
    cliQuery, Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface,
    e2eAdapterIface, adapterNoneSmRespExpr, Comp.cost, Expr.cost, cost_adapterPureOp,
    E2EPureOp.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
  rw [show bits (32 : ℕ+) = 6 by decide, show bits 0 = 1 by decide,
    show ((32 : ℕ+) : ℕ) = 32 from rfl]
  solve_hop1_arm_cost

private theorem hop1_ijArm_cost_le (S : Setup) (ℓ : ℕ) :
    (cliAdapterIjArm S ℓ x25519DecT x25519EncT).cost ≤ 1024 + 4 * (ℓ / 32) := by
  have hBCap : bits stdinCapBytes = 21 := by
    unfold stdinCapBytes bits
    rw [show (1 <<< 20 : ℕ) = 2 ^ 20 by norm_num, Nat.log_pow (by decide : 1 < 2)]
  dsimp only [cliAdapterIjArm, cliAliceUpdateStateExpr, isEmptyBytesExpr, capOkBytesExpr,
    cliQuery, Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface,
    e2eAdapterIface, adapterNoneSmRespExpr, Comp.cost, Expr.cost, cost_adapterPureOp,
    E2EPureOp.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
  rw [show bits (32 : ℕ+) = 6 by decide, show bits 0 = 1 by decide, hBCap,
    show ((32 : ℕ+) : ℕ) = 32 from rfl]
  solve_hop1_arm_cost

private theorem cliAdapterSmDispatch_cost_le (S : Setup) (ℓ : ℕ) :
    (cliAdapterSmDispatch S ℓ x25519DecT x25519EncT).cost ≤ 226100 + 8 * (ℓ / 32) := by
  have h2 := hop1_trArm_cost_le S ℓ; have h3 := hop1_chArm_cost_le S ℓ
  have h4 := hop1_dlArm_cost_le S ℓ; have h5 := hop1_ijArm_cost_le S ℓ
  have h6 := adapterCrArm_cost S ℓ BHDRCtlQuery.startDR (bhCtlUnStart (S := S))
    x25519DecT x25519EncT (drvMirrorTy S ℓ)
  dsimp only [cliAdapterSmDispatch, Comp.cost, Expr.cost, Expr.v0]
  generalize (cliAdapterTrArm S ℓ x25519DecT x25519EncT).cost = c2 at h2 ⊢
  generalize (cliAdapterChArm S ℓ x25519DecT x25519EncT).cost = c3 at h3 ⊢
  generalize (cliAdapterDlArm S ℓ x25519DecT x25519EncT).cost = c4 at h4 ⊢
  generalize (cliAdapterIjArm S ℓ x25519DecT x25519EncT).cost = c5 at h5 ⊢
  generalize (adapterCrArm S ℓ BHDRCtlQuery.startDR (bhCtlUnStart (S := S))
    x25519DecT x25519EncT (drvMirrorTy S ℓ)).cost = c6 at h6 ⊢
  omega

private theorem hop1_sidEqExpr_cost_le (S : Setup) (ℓ : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (s₁ s₂ : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (sidT S)) :
    (sidEqExpr s₁ s₂).cost ≤ s₁.cost + s₂.cost + 48 := by
  dsimp [sidEqExpr, Expr.cost, cost_adapterPureOp, E2EPureOp.cost,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3]; omega

private theorem hop1_initRegIdExpr_cost_le (S : Setup) (ℓ : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (s : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (sidT S)) :
    (initRegIdExpr s).cost ≤ s.cost + 16 := by
  dsimp [initRegIdExpr, Expr.cost, cost_adapterPureOp, E2EPureOp.cost, Expr.v0]; omega

private theorem hop1_stepBaseMirror_cost_le (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (drvMirrorTy S ℓ))
    (kq : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (keyIndQT S))
    (kr : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ keyIndRT) :
    (stepBaseMirrorHop1Expr S b drv kq kr).cost ≤
      drv.cost + kq.cost + kr.cost + bits (M_id_on S b) + bits (M_spk_on S b) +
        bits (M_opk_on S b) + 2 * bits (M_send_on S b) + 300 := by
  dsimp [stepBaseMirrorHop1Expr, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
    Expr.v4, Expr.v5, Expr.v6]; omega

private theorem hop1_guardPromote_cost_le (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    {Γ₀ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ₀ (drvMirrorTy S ℓ))
    (sid : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ₀ (sidT S)) :
    (guardPromoteHop1Expr S b drv sid).cost ≤
      drv.cost + sid.cost + 64 * M_send_on S b + 3300 * M_spk_on S b +
        96 * M_id_on S b + 160 * M_opk_on S b + 128 := by
  have hS0 := hop1_sidEqExpr_cost_le S ℓ
    (Γ := .prod (sidT S) (.prod bundleT hdrT) :: .prod (drvMirrorTy S ℓ) (sidT S) :: Γ₀)
    (.fst .v0) (.snd .v1)
  have hR0 := hop1_initRegIdExpr_cost_le S ℓ
    (Γ := .prod (.prod (FinT S.N_id) (FinT S.N_recv)) (.prod (PB 32) (PB 1568)) ::
      .prod (sidT S) (.prod bundleT hdrT) :: .prod (drvMirrorTy S ℓ) (sidT S) :: Γ₀) (.snd .v2)
  dsimp [guardPromoteHop1Expr, opkOkPredExpr, Expr.cost, cost_adapterPureOp, E2EPureOp.cost,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3] at hS0 hR0 ⊢
  have hSendMul := Nat.mul_le_mul_left (M_send_on S b)
    (show (sidEqExpr (S := S) (ℓ := ℓ) (decT := x25519DecT) (encT := x25519EncT)
      (Γ := .prod (sidT S) (.prod bundleT hdrT) :: .prod (drvMirrorTy S ℓ) (sidT S) :: Γ₀)
      (Expr.var Var.zero).fst (Expr.var (Var.succ Var.zero)).snd).cost + 1 ≤ 64 by omega)
  rw [Nat.mul_comm (M_send_on S b) 64] at hSendMul; omega

private theorem cliAdapterHop1Handle_cost_le_P_on (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart : ℕ) :
    (cliAdapterHop1Handle S ℓ b qStart x25519DecT x25519EncT).cost ≤
      2 ^ 6 * (2 * M_id_on S b + 56 * M_spk_on S b + 3 * M_opk_on S b + 2 * M_send_on S b +
        2 * Nat.log 2 S.N_id + 8 * Nat.log 2 S.N_spk_tot +
        2 * Nat.log 2 S.N_opk_tot + 2 * Nat.log 2 S.N_send_tot +
        4 * qStart + 4 * ℓ + 2 ^ 12) := by
  have hKiC : (cliAdapterKiOrCtlArmHop1 S ℓ b x25519DecT x25519EncT).cost ≤
      1200 + 64 * M_send_on S b + 3300 * M_spk_on S b + 96 * M_id_on S b + 160 * M_opk_on S b +
        bits (M_id_on S b) + bits (M_spk_on S b) + bits (M_opk_on S b) +
        2 * bits (M_send_on S b) := by
    have hm := hop1_stepBaseMirror_cost_le S ℓ b (Γ := [keyIndRT, keyIndQT S,
      .sum (keyIndQT S) (sidT S), cliAdapterStateTy S ℓ,
      (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q])
      (.snd (.snd .v3)) .v1 .v0
    have hg := hop1_guardPromote_cost_le S ℓ b (Γ₀ := [.nat, .opt .nat, sidT S,
      .sum (keyIndQT S) (sidT S), cliAdapterStateTy S ℓ,
      (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q])
      (.snd (.snd .v4)) .v2
    dsimp only [cliAdapterKiOrCtlArmHop1, isRoQueryExpr, cliQuery,
      Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface, e2eAdapterIface,
      Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5] at hm hg ⊢
    omega
  have hSmC := cliAdapterSmDispatch_cost_le S ℓ
  have hBitsLog : ∀ x y : ℕ, x ≤ y → bits x ≤ Nat.log 2 y + 1 := fun _ _ h => by
    unfold bits; exact Nat.add_le_add_right (Nat.log_mono_right h) 1
  have hbId : bits (M_id_on S b) ≤ Nat.log 2 S.N_id + 1 := hBitsLog _ _ (Nat.min_le_right (M_on b) S.N_id)
  have hbSpk : bits (M_spk_on S b) ≤ Nat.log 2 S.N_spk_tot + 1 := hBitsLog _ _ (Nat.min_le_right (M_on b) S.N_spk_tot)
  have hbOpk : bits (M_opk_on S b) ≤ Nat.log 2 S.N_opk_tot + 1 := hBitsLog _ _ (Nat.min_le_right (M_on b) S.N_opk_tot)
  have hbSend : bits (M_send_on S b) ≤ Nat.log 2 S.N_send_tot + 1 := hBitsLog _ _ (Nat.min_le_right (M_on b) S.N_send_tot)
  have hbq : bits qStart ≤ qStart + 1 := by
    unfold bits; by_cases h0 : qStart = 0
    · subst h0; decide
    · have := Nat.log_lt_self 2 h0; omega
  dsimp only [cliAdapterHop1Handle, adapterNoneSmRespExpr, Comp.cost, Expr.cost, Expr.v0, Expr.v1]
  omega

/-- Simultaneous uniform + split per-kind cost bound (`≤ 2 * cliAdapterStepCostMin`). -/
theorem hop1_split_cost_le_two_stepCostMin (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart qDR : ℕ) :
    let R_prog := cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT
    let counts := bhKindCounts b qStart qDR
    (R_prog.init.cost + R_prog.finish.cost) +
      counts 0 * R_prog.handle.cost + counts 1 * 200 ≤
      2 * cliAdapterStepCostMin S ℓ b qStart qDR := by
  let mOn := min b.q_on b.q_total
  let mkInner := fun m =>
    2 * min m S.N_id + 56 * min m S.N_spk_tot + 3 * min m S.N_opk_tot + 2 * min m S.N_send_tot +
      2 * Nat.log 2 S.N_id + 8 * Nat.log 2 S.N_spk_tot + 2 * Nat.log 2 S.N_opk_tot +
      2 * Nat.log 2 S.N_send_tot + 4 * qStart + 4 * ℓ + 2 ^ 12
  let P_inner := mkInner mOn; let U_inner := mkInner b.q_total
  have hPU : P_inner ≤ U_inner := by dsimp only [P_inner, U_inner, mkInner, mOn]; omega
  have hc0Eq : bhKindCounts b qStart qDR 0 = mOn + qStart + qDR := by simp [bhKindCounts, mOn]
  have hc1Eq : bhKindCounts b qStart qDR 1 = min b.q_ro b.q_total := by simp [bhKindCounts]
  have hc0 : mOn + qStart + qDR ≤ b.q_total + qStart + qDR := by dsimp only [mOn]; omega
  have hc1 : min b.q_ro b.q_total ≤ b.q_total + qStart + qDR := by omega
  have hPpos : 2 ^ 12 ≤ P_inner := Nat.le_add_left (2 ^ 12) _
  have hIF : (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).init.cost +
      (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).finish.cost ≤ 2 ^ 6 * P_inner :=
    (Nat.add_le_add (init_cost_cliToModelAdapterProg (S := S) (ℓ := ℓ) x25519DecT x25519EncT)
      (finish_cost_cliToModelAdapterProg (S := S) (ℓ := ℓ) x25519DecT x25519EncT)).trans
      ((by norm_num : 24 + 4 ≤ 2 ^ 6 * 2 ^ 12).trans (Nat.mul_le_mul_left (2 ^ 6) hPpos))
  have hH : (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).handle.cost ≤ 2 ^ 6 * P_inner :=
    cliAdapterHop1Handle_cost_le_P_on S ℓ b qStart
  have hSplit : ∀ {ic fc hc c0 c1 qTot}, ic + fc ≤ 2 ^ 6 * P_inner → hc ≤ 2 ^ 6 * P_inner →
      c0 ≤ qTot → c1 ≤ qTot →
      (ic + fc) + c0 * hc + c1 * 200 ≤ 2 ^ 6 * (c0 + 1) * P_inner + 2 ^ 12 * c1 ∧
      (ic + fc) + c0 * hc + c1 * 200 ≤ 2 * (2 ^ 6 * (qTot + 1) * U_inner) := by
    intro ic fc hc c0 c1 qTot hif hhc hc0' hc1'
    refine ⟨?_, ?_⟩
    · have hOn : (ic + fc) + c0 * hc ≤ 2 ^ 6 * (c0 + 1) * P_inner :=
        (Nat.add_le_add hif (Nat.mul_le_mul_left c0 hhc)).trans (le_of_eq (by ring))
      exact Nat.add_le_add hOn (by omega)
    · have hSum : (ic + fc) + c0 * hc + c1 * 200 ≤ 2 * (2 ^ 6 * (qTot + 1) * P_inner) := by
        calc (ic + fc) + c0 * hc + c1 * 200
            ≤ 2 ^ 6 * P_inner + qTot * (2 ^ 6 * P_inner) + qTot * (2 ^ 6 * P_inner) :=
              Nat.add_le_add (Nat.add_le_add hif (Nat.mul_le_mul hc0' hhc))
                (Nat.mul_le_mul hc1' (by omega))
          _ ≤ 2 * (2 ^ 6 * P_inner) + qTot * (2 ^ 6 * P_inner) + qTot * (2 ^ 6 * P_inner) :=
              Nat.add_le_add_right (Nat.add_le_add_right (by omega) _) _
          _ = 2 * (2 ^ 6 * (qTot + 1) * P_inner) := by ring
      exact hSum.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hPU))
  obtain ⟨hLeByKind0, hLeTwoUnif0⟩ := hSplit hIF hH hc0 hc1
  show _ ≤ 2 * cliAdapterStepCostMin S ℓ b qStart qDR
  rw [hc0Eq, hc1Eq]; unfold cliAdapterStepCostMin
  rcases Nat.le_total (bhAdapterCostBudget S b qStart qDR ℓ)
      (bhAdapterCostBudgetByKind S b qStart qDR ℓ) with hle | hle
  · rw [Nat.min_eq_left hle]; exact hLeTwoUnif0
  · rw [Nat.min_eq_right hle]
    exact hLeByKind0.trans
      (Nat.le_mul_of_pos_left (bhAdapterCostBudgetByKind S b qStart qDR ℓ) (by norm_num))

private theorem stepMax_time_arith {k16 k65 tI tF icfc hc hc1 c0 c1 c_exec k840 k140 k1024 k0 qn kio : ℕ}
    (hk : 2 * k16 ≤ k65) (hCost2 : icfc + c0 * hc + c1 * hc1 ≤ 2 * c_exec)
    (hFix : tI + tF ≤ k16 * icfc + (qn + k0))
    (hio : (qn + k0) + c0 * (k840 + kio) + c1 * (k140 + kio) ≤ k1024 * qn + k0) :
    tI + (c0 * ((k16 * hc + k840) + kio) + c1 * ((k16 * hc1 + k140) + kio)) + tF ≤
      k65 * c_exec + k1024 * qn + k0 := by
  have hCost16 : k16 * (icfc + c0 * hc + c1 * hc1) ≤ k65 * c_exec :=
    (Nat.mul_le_mul_left k16 hCost2).trans
      ((le_of_eq (by ring)).trans (Nat.mul_le_mul_right c_exec hk))
  rw [show c0 * ((k16 * hc + k840) + kio) = k16 * (c0 * hc) + c0 * (k840 + kio) by ring,
      show c1 * ((k16 * hc1 + k140) + kio) = k16 * (c1 * hc1) + c1 * (k140 + kio) by ring]
  have : k16 * icfc + k16 * (c0 * hc) + k16 * (c1 * hc1) = k16 * (icfc + c0 * hc + c1 * hc1) := by ring
  omega

private theorem vec2_sum {a b : ℕ} (f : Fin 2 → ℕ) :
    (∑ k : Fin 2, f k * (![a, b] : Fin 2 → ℕ) k) = f 0 * a + f 1 * b := by
  rw [Fin.sum_univ_two]; rfl

private theorem stepFuel_two_le {a b1 w nIO : ℕ} (P : OracleRAMTransducer) (S : Setup) (ℓ : ℕ)
    (gq : (BhCliGA S ℓ).Domain)
    (hioGq : runnerIOK * ((BitCodec.encode gq).length / w + 1) ≤ ramKindIO w nIO) :
    stepFuel w (withKindFuels P [a, b1]).tStep (withKindFuels P [a, b1]).tStepK
      (adapterWire S ℓ).game gq ≤
      (![a + ramKindIO w nIO, b1 + ramKindIO w nIO] : Fin 2 → ℕ) (bhQueryKind gq) := by
  dsimp only [withKindFuels]; rw [stepFuel_cons]
  have hmin : min P.tStep ([a, b1].getD ((adapterWire S ℓ).game.kind gq) P.tStep +
      runnerIOK * (((adapterWire S ℓ).game.encQ gq).length / w + 1)) ≤ _ := min_le_right _ _
  rw [show (adapterWire S ℓ).game.kind gq = (bhQueryKind gq).val from rfl,
    show (adapterWire S ℓ).game.encQ gq = BitCodec.encode gq from rfl] at hmin ⊢
  rcases Fin.exists_fin_two.mp ⟨bhQueryKind gq, rfl⟩ with hki | hki <;>
    (rw [hki] at hmin ⊢; exact hmin.trans (Nat.add_le_add_left hioGq _))

/-- Unconditional per-kind step-time, `stepFuel`, and query-sum closure. -/
theorem hop1_stepMax_and_time_bounds (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hw64 : 64 ≤ w) (P : OracleRAMTransducer)
    (hFix : P.tInit + P.tFin ≤
      16384 * ((cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).init.cost +
        (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).finish.cost) +
      (((b.q_total + qStart + qDR + 1) * (sessionIOBound ℓ qep n + 1)) + 1024)) :
    let nIO := sessionIOBound ℓ qep n
    let qTot := b.q_total + qStart + qDR
    let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let counts := bhKindCounts b qStart qDR
    let ks := [hop1KFuel0 S ℓ b qStart nIO, hop1KFuel1 nIO]
    let R := withKindFuels P ks
    let stepMax := hop1StepMax w S ℓ b qStart nIO
    R.tInit + (∑ k : Fin 2, counts k * stepMax k) + R.tFin ≤ ramTime c_exec qTot nIO ∧
    (0 + (∑ k : Fin 2, counts k * 1) + 0 ≤ 2 * qTot + c_exec) ∧
    (∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
      stepFuel w R.tStep R.tStepK (adapterWire S ℓ).game gq ≤ stepMax (bhQueryKind gq)) := by
  intro nIO qTot c_exec counts ks R stepMax
  have hnIO512 : 512 ≤ nIO := by
    dsimp only [nIO]; unfold sessionIOBound sessionGameAnsBound sessionAnsSlack; omega
  have hc0 : counts 0 ≤ qTot := by dsimp [counts, bhKindCounts, qTot]; omega
  have hc1 : counts 1 ≤ qTot := by dsimp [counts, bhKindCounts, qTot]; omega
  refine ⟨?_, by rw [Fin.sum_univ_two]; omega, fun gq hlen => ?_⟩
  · have hVec : (∑ k : Fin 2, counts k * stepMax k) =
        counts 0 * (hop1KFuel0 S ℓ b qStart nIO + ramKindIO w nIO) +
        counts 1 * (hop1KFuel1 nIO + ramKindIO w nIO) := vec2_sum counts
    have htI : R.tInit = P.tInit := rfl; have htF : R.tFin = P.tFin := rfl
    rw [hVec, htI, htF]
    have hio := hio_of_scaled w nIO qTot counts hw64 hnIO512 hc0 hc1
      (XF := (qTot + 1) * (nIO + 1) + 1024) (Xa := 600 * (nIO + 1)) (Xb := 380 * (nIO + 1))
      (kF := 1) (kF0 := 1024) (kA := 600) (kB := 380) (by simp) le_rfl le_rfl (by norm_num) le_rfl
    rw [show ramTime c_exec qTot nIO = 65536 * c_exec + 1024 * ((qTot + 1) * (nIO + 1)) + 1024
      by simp only [ramTime, ramTimeK, ramQueryIOK, ramTime0]]
    dsimp only [hop1KFuel0, hop1KFuel1]
    exact stepMax_time_arith (by norm_num) (hop1_split_cost_le_two_stepCostMin S ℓ b qStart qDR)
      hFix hio
  · have hnLe : (BitCodec.encode gq).length ≤ nIO := by
      have : n ≤ nIO := by dsimp only [nIO]; unfold sessionIOBound sessionGameAnsBound; omega
      omega
    have hioGq : runnerIOK * ((BitCodec.encode gq).length / w + 1) ≤ ramKindIO w nIO :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.div_le_div_right hnLe) 1)
    exact stepFuel_two_le P S ℓ gq hioGq

end StepFuelAndQueryBudget

/-! ## §4. Kernel Query Caps (`hQCap0`, `hQCap1`), Phase Residual, & `cliHop1Transducer` -/

section KernelCapsAndAssembly

/-- Strict `BhGA`-only canonical query-buffer predicate. -/
@[expose] def hop1OnlyBhQBufOK (S : Setup) (ℓ nIO rawLen : ℕ) (bs : List Bool) : Prop :=
  rawLen ≤ nIO + 1 ∧ ∃ bq : (BhGA S ℓ).Domain, bs = true :: BitCodec.encode bq

/-- Lawfulness of `BitCodec` on `(BhGA S ℓ).Domain` (`BhG S ℓ`). -/
theorem lawful_bhGADomain (S : Setup) (ℓ : ℕ) : LawfulBitCodec (BhGA S ℓ).Domain := by
  have hCtl : LawfulBitCodec (BHDRCtlQuery S) := fun q rest => by
    cases q with
    | startDR sid =>
        change Option.map (fun x => (BHDRCtlQuery.startDR x.1, x.2))
          (BitCodec.decode (BitCodec.encode sid ++ rest)) = some (.startDR sid, rest)
        rw [lawful_sessionId S sid rest]; rfl
  exact lawfulBitCodec_sum (lawfulBitCodec_sum (lawful_keyIndQuery S) hCtl)
    (lawfulBitCodec_prod lawfulBitCodec_nat (lawful_sessG_domain ℓ))

private theorem query_eq_liftM {ι : Type} {spec : OracleSpec ι} (t : spec.Domain) :
    (query (spec := spec) t : OracleComp spec _) = liftM (spec.query t) := rfl

private theorem isQueryBoundP_bind_add {ι α β : Type} {spec : OracleSpec ι}
    {P : ι → Prop} [DecidablePred P] {oa : OracleComp spec α} {k : α → OracleComp spec β}
    {m n : ℕ} (hoa : IsQueryBoundP oa P m) (hk : ∀ x ∈ support oa, IsQueryBoundP (k x) P n) :
    IsQueryBoundP (oa >>= k) P (m + n) := by
  induction oa using OracleComp.inductionOn generalizing m with
  | pure x => simpa using (hk x (by simp)).mono (by omega)
  | query_bind t _ ih =>
      rw [bind_assoc, isQueryBoundP_query_bind_iff]
      rw [isQueryBoundP_query_bind_iff] at hoa
      by_cases ht : P t
      · have hmPos : 0 < m := hoa.1.resolve_left (not_not.mpr ht)
        refine ⟨Or.inr (by omega), fun u => ?_⟩
        have h1 := ih u (by simpa [ht] using hoa.2 u)
          (fun x hx => hk x (by rw [mem_support_bind_iff]; exact ⟨u, mem_support_query t u, hx⟩))
        simpa [ht, show m - 1 + n = m + n - 1 by omega] using h1
      · refine ⟨Or.inl ht, fun u => ?_⟩
        simpa [ht] using ih u (by simpa [ht] using hoa.2 u)
          (fun x hx => hk x (by rw [mem_support_bind_iff]; exact ⟨u, mem_support_query t u, hx⟩))

/-- Every phase certified by `RAMPhaseHaltsStepAt` (budget `Q`) and `hop1OnlyBhQBufOK` emits
`0` `MPrimGA` queries and `≤ Q` `BhGA` queries under `restrictAnsAt ansW`. -/
theorem isQueryBoundP_evalRAMPhase_of_onlyBh {r : ℕ} (S : Setup) (ℓ w nIO T Q S_mem : ℕ)
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    (p : RAMProgram r) (snap : RAMSnapshot r) (bs : List Bool)
    (hHalt : RAMPhaseHaltsStepAt (MPrimGA ℓ X25519Pt + BhGA S ℓ) w p T Q S_mem
      (ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
        (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))
      memOK post snap bs)
    (hCanon : RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
      (hop1OnlyBhQBufOK S ℓ nIO) p T
      (ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
        (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))
      snap bs) :
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
      (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := W) ansW)
        (evalRAMPhase (spec := W) w RAMMacros.none p T snap bs))
      (fun t => liftPred (clsPredTwoSum 0) t = true) 0 ∧
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := W) ansW)
        (evalRAMPhase (spec := W) w RAMMacros.none p T snap bs))
      (fun t => liftPred (clsPredTwoSum 1) t = true) Q := by
  intro W ansW
  let Pb (b : Bool) : (unifSpec + specAnsAt W ansW).Domain → Prop :=
    fun t => liftPred (clsPredTwoSum (if b then 1 else 0)) t = true
  let Qb (b : Bool) (c : RAMCfg r) : ℕ := if b then Q - c.queries else 0
  have go : ∀ (b : Bool) (fuel : ℕ) {c : RAMCfg r},
      ramRunHaltsAt W w p T Q S_mem ansW memOK post fuel c →
      ramCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) p T ansW fuel c →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := W) ansW)
        (ramRunWithin (spec := W) w RAMMacros.none p T fuel c)) (Pb b) (Qb b c) := by
    intro b fuel
    induction fuel with
    | zero => intro _ hH _; nomatch hH
    | succ fuel ih =>
        intro c ⟨_, _, _, _, hpre, hnext⟩ ⟨hHere, hNextC⟩
        have hSub : ∀ st ∈ supportAnsAt (spec := W) ansW
            (ramStepWithin (spec := W) w RAMMacros.none T p c),
            match st with
            | .next c' => IsQueryBoundP (simulateQ (restrictAnsAt (spec := W) ansW)
                (ramRunWithin (spec := W) w RAMMacros.none p T fuel c')) (Pb b) (Qb b c')
            | _ => True := fun st hst => by
          cases st with
          | next _ => exact ih (hnext _ hst) (hNextC _ hst)
          | _ => trivial
        have hPureStep : ∀ (st₀ : RAMStep r),
            ramStep (spec := W) w RAMMacros.none p c = pure st₀ →
            (∀ c', st₀ = .next c' → c'.queries = c.queries) →
            IsQueryBoundP (simulateQ (restrictAnsAt (spec := W) ansW)
              (ramRunWithin (spec := W) w RAMMacros.none p T (fuel + 1) c)) (Pb b) (Qb b c) := by
          intro st₀ hSt hQEq
          dsimp only [ramRunWithin, ramStepWithin]
          cases hp : p[c.pc]? with
          | none => simp
          | some instr =>
              by_cases ht : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T
              · simp only [ht, ↓reduceIte, hSt, pure_bind]
                cases st₀ with
                | fault => simp
                | halt _ c' => by_cases ht' : c'.time ≤ T <;> simp [ht']
                | next c' =>
                    by_cases ht' : c'.time ≤ T
                    · have hMem : RAMStep.next c' ∈ supportAnsAt (spec := W) ansW
                          (ramStepWithin (spec := W) w RAMMacros.none T p c) := by
                        simp [supportAnsAt, ramStepWithin, hp, ht, hSt, ht']
                      have hPair := hSub (.next c') hMem
                      dsimp only [Qb] at hPair ⊢; rw [hQEq c' rfl] at hPair
                      simpa [ht'] using hPair
                    · simp [ht']
              · simp [ht]
        cases hp : p[c.pc]? with
        | none => exact hPureStep .fault (by simp [ramStep, hp]) (by rintro _ ⟨⟩)
        | some instr =>
            cases instr with
            | const _ v =>
                refine hPureStep _ (by dsimp +zeta only [ramStep]; rw [hp]) (fun c' h => ?_)
                by_cases hf : Fits w v <;>
                  [simp only [hf, ↓reduceIte, RAMStep.next.injEq] at h; simp [hf] at h]
                subst h; rfl
            | bin f _ i j =>
                refine hPureStep _ (by dsimp +zeta only [ramStep]; rw [hp]) (fun c' h => ?_)
                by_cases hf : Fits w (f.eval (c.data.regs i) (c.data.regs j)) <;>
                  [simp only [hf, ↓reduceIte, RAMStep.next.injEq] at h; simp [hf] at h]
                subst h; rfl
            | copy _ _ | load _ _ | store _ _ | jump _ | branch _ _ =>
                exact hPureStep _ (by dsimp +zeta only [ramStep]; rw [hp]) (fun _ h => by cases h; rfl)
            | halt ptr len =>
                let c' : RAMCfg r := { c with
                  time := c.time + 1 + wordsFor w (c.data.regs len),
                  touched := c.touched ∪ Finset.Ico (c.data.regs ptr)
                    (c.data.regs ptr + wordsFor w (c.data.regs len)) }
                exact hPureStep
                  (if Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) then
                    .halt (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) c'
                  else .fault)
                  (by unfold ramStep; rw [hp]; dsimp only; split_ifs <;> rfl)
                  (fun _ h => by split_ifs at h)
            | «macro» _ _ _ _ _ =>
                exact hPureStep .fault (by dsimp +zeta only [ramStep]; rw [hp]; simp [RAMMacros.none])
                  (by rintro _ ⟨⟩)
            | rand d s =>
                dsimp only [ramRunWithin, ramStepWithin]; simp only [hp]
                by_cases ht : c.time + ramInstrPreCost w RAMMacros.none (.rand d s) c.data.regs ≤ T
                · simp only [ht, ↓reduceIte, ramStep, hp, bind_assoc, simulateQ_bind]
                  change IsQueryBoundP ((query (spec := unifSpec + specAnsAt W ansW)
                    (.inl (c.data.regs s)) : OracleComp (unifSpec + specAnsAt W ansW) _) >>= _)
                    (Pb b) (Qb b c)
                  rw [query_eq_liftM, isQueryBoundP_query_bind_iff]
                  have hFb : ¬ Pb b (.inl (c.data.regs s)) := by simp [Pb, liftPred]
                  refine ⟨Or.inl hFb, fun v => ?_⟩
                  simp only [hFb, ↓reduceIte]
                  by_cases hf : Fits w v.val
                  · by_cases ht' : c.time + 1 ≤ T
                    · have hMem : RAMStep.next
                          { c with pc := c.pc + 1, data := c.data.set d v.val, time := c.time + 1 } ∈
                          supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T p c) := by
                        simp only [supportAnsAt, ramStepWithin, hp, ht, ↓reduceIte, ramStep,
                          bind_assoc, simulateQ_bind, mem_support_bind_iff]
                        exact ⟨v, mem_support_query _ v, by simp [hf, ht']⟩
                      simpa [hf, ht'] using hSub _ hMem
                    · simp [hf, ht']
                  · simp [hf]
                · simp [ht]
            | query ptr len out outLen =>
                dsimp only [ramRunWithin, ramStepWithin]; simp only [hp]
                by_cases ht : c.time + ramInstrPreCost w RAMMacros.none
                    (.query ptr len out outLen) c.data.regs ≤ T
                · have ht' : c.time + 1 + wordsFor w (c.data.regs len) ≤ T := by
                    dsimp only [ramInstrPreCost] at ht; omega
                  simp only [ramQueryPreOK, hp] at hpre; simp only [hp] at hHere
                  obtain ⟨_, bq, hBuf⟩ := hHere ht'
                  have hq1 : c.queries + 1 ≤ Q := hpre.1
                  simp only [ht, ↓reduceIte, ramStep, hp]
                  by_cases hfA : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len))
                  · simp only [hfA, ↓reduceIte]
                    rcases hdec : BitCodec.decode (α := W.Domain)
                        (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with _ | ⟨q, rem⟩
                    · simp
                    · have hqInr : ∃ bq' : (BhGA S ℓ).Domain, q = .inr bq' := by
                        rw [hBuf] at hdec; simp only [BitCodec.decode, Option.map_eq_some_iff] at hdec
                        obtain ⟨⟨bq', _⟩, _, heq⟩ := hdec; cases heq; exact ⟨bq', rfl⟩
                      obtain ⟨bq', rfl⟩ := hqInr
                      simp only [bind_assoc, simulateQ_bind]
                      change IsQueryBoundP ((Subtype.val <$>
                        (query (spec := unifSpec + specAnsAt W ansW) (.inr (.inr bq')) :
                          OracleComp (unifSpec + specAnsAt W ansW) _)) >>= _) (Pb b) (Qb b c)
                      simp only [map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind,
                        query_eq_liftM, isQueryBoundP_query_bind_iff]
                      refine ⟨?_, fun ansSub => ?_⟩
                      · cases b
                        · exact Or.inl fun h => Bool.noConfusion h
                        · exact Or.inr (by simp only [Qb, ↓reduceIte]; omega)
                      · let bits := BitCodec.encode (⟨.inr bq', ansSub.1⟩ : Σ q' : W.Domain, W.Range q')
                        let ws := packBits w bits; let o := c.data.regs out
                        by_cases hfB : Fits w bits.length ∧ Fits w (o + ws.length)
                        · let c' : RAMCfg r :=
                            { pc := c.pc + 1
                              data := ⟨Function.update c.data.regs outLen bits.length,
                                writeWords c.data.mem o ws⟩
                              time := c.time + 1 + wordsFor w (c.data.regs len) + ws.length
                              queries := c.queries + 1
                              touched := c.touched ∪ Finset.Ico (c.data.regs ptr)
                                (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
                                Finset.Ico o (o + ws.length) }
                          by_cases ht2 : c'.time ≤ T
                          · have hMem : RAMStep.next c' ∈ supportAnsAt (spec := W) ansW
                                (ramStepWithin (spec := W) w RAMMacros.none T p c) := by
                              simp only [supportAnsAt, ramStepWithin, hp, ht, ↓reduceIte, ramStep,
                                hfA, hdec, bind_assoc, simulateQ_bind, mem_support_bind_iff]
                              refine ⟨ansSub.1, ?_, by simp [c', bits, ws, o, hfB, ht2]⟩
                              change ansSub.1 ∈ support (Subtype.val <$>
                                (query (spec := unifSpec + specAnsAt W ansW) (.inr (.inr bq')) :
                                  OracleComp (unifSpec + specAnsAt W ansW) _))
                              rw [support_map]; exact ⟨ansSub, mem_support_query _ ansSub, rfl⟩
                            have hEqQ : (if Pb b (.inr (.inr bq')) then Qb b c - 1 else Qb b c) =
                                Qb b c' := by
                              cases b
                              · simp [Pb, Qb, liftPred, clsPredTwoSum]
                              · have hT1 : Pb true (.inr (.inr bq')) := rfl
                                simp only [hT1, ↓reduceIte, Qb, c']; omega
                            rw [hEqQ]; simpa [c', bits, ws, o, hfB, ht2] using hSub (.next c') hMem
                          · simp [c', bits, ws, o, hfB, ht2]
                        · simp [bits, ws, o, hfB]
                  · simp [hfA]
                · simp [ht]
  obtain ⟨c₀, hLoad, hRun⟩ := hHalt
  have hC0 := hCanon c₀ hLoad
  have hc0q : c₀.queries = 0 := by dsimp +zeta only [ramLoad] at hLoad; split_ifs at hLoad; cases hLoad; rfl
  have h0 := go false T hRun hC0
  have h1 := go true T hRun hC0
  simp only [Pb, Qb, Bool.false_eq_true, ↓reduceIte] at h0 h1; rw [hc0q, Nat.sub_zero] at h1
  unfold evalRAMPhase ramRunPhase; rw [hLoad, simulateQ_bind]
  exact ⟨(isQueryBoundP_bind_add (n := 0) h0 fun o _ => by rcases o with _ | ⟨_, _⟩ <;> simp).mono (by omega),
    (isQueryBoundP_bind_add (n := 0) h1 fun o _ => by rcases o with _ | ⟨_, _⟩ <;> simp).mono (by omega)⟩

/-- Whole-kernel `hQCap0` (`≤ c_exec`) and `hQCap1` (`≤ qTot`) closure on `R.evalKernel`. -/
theorem isQueryBoundP_evalKernel_of_hop1Phases (S : Setup) (ℓ w n nIO qTot c_exec S_mem : ℕ)
    (R : OracleRAMTransducer) (counts : Fin 2 → ℕ)
    (Inv_loop : ℕ → (Fin 2 → ℕ) → RAMSnapshot R.r → Prop) {memOK : Finset ℕ → Prop}
    (hInitH : RAMPhaseHaltsStepAt (MPrimGA ℓ X25519Pt + BhGA S ℓ) w R.initP R.tInit 0 S_mem
      (ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
        (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))
      memOK (fun _ snap₀ => Inv_loop qTot counts snap₀)
      (RAMSnapshot.empty R.r) (BitCodec.encode ()))
    (hInitC : RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
      (hop1OnlyBhQBufOK S ℓ nIO) R.initP R.tInit
      (ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
        (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))
      (RAMSnapshot.empty R.r) (BitCodec.encode ()))
    (hStepH : ∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r) (gq : (BhCliGA S ℓ).Domain),
      Inv_loop (m + 1) rem snap → 0 < rem (bhQueryKind gq) → (BitCodec.encode gq).length ≤ n →
      RAMPhaseHaltsStepAt (MPrimGA ℓ X25519Pt + BhGA S ℓ) w R.handleP
        (stepFuel w R.tStep R.tStepK (adapterWire S ℓ).game gq) 1 S_mem
        (ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
          (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))
        memOK (fun _ snap' =>
          Inv_loop m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) snap')
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
        (hop1OnlyBhQBufOK S ℓ nIO) R.handleP
        (stepFuel w R.tStep R.tStepK (adapterWire S ℓ).game gq)
        (ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
          (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))
        snap (BitCodec.encode gq))
    (hFinH : ∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r) (bOut : Bool),
      Inv_loop m rem snap →
      RAMPhaseHaltsStepAt (MPrimGA ℓ X25519Pt + BhGA S ℓ) w R.finishP R.tFin 0 S_mem
        (ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
          (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))
        memOK (fun _ _ => True) snap (BitCodec.encode bOut) ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ X25519Pt + BhGA S ℓ) w
        (hop1OnlyBhQBufOK S ℓ nIO) R.finishP R.tFin
        (ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
          (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))
        snap (BitCodec.encode bOut))
    (oa : OracleComp (unifSpec + BhCliGA S ℓ) Bool) (hFit : AllQueriesFit n oa)
    (hKind : ∀ k : Fin 2,
      IsQueryBoundP oa (fun q => liftPred (fun t => decide (bhQueryKind t = k)) q = true) (counts k)) :
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
      (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := W) ansW)
        (R.evalKernel w RAMMacros.none (adapterWire S ℓ) (fun _ => oa) () qTot))
      (fun t => liftPred (clsPredTwoSum 0) t = true) c_exec ∧
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := W) ansW)
        (R.evalKernel w RAMMacros.none (adapterWire S ℓ) (fun _ => oa) () qTot))
      (fun t => liftPred (clsPredTwoSum 1) t = true) qTot := by
  intro W ansW
  let ws := adapterWire S ℓ
  let P0 : (unifSpec + specAnsAt W ansW).Domain → Prop := fun t => liftPred (clsPredTwoSum 0) t = true
  let P1 : (unifSpec + specAnsAt W ansW).Domain → Prop := fun t => liftPred (clsPredTwoSum 1) t = true
  have hPhaseInv : ∀ {r' : ℕ} {p : RAMProgram r'} {T Q : ℕ} {post : List Bool → RAMSnapshot r' → Prop}
      {snap : RAMSnapshot r'} {bs : List Bool},
      RAMPhaseHaltsStepAt W w p T Q S_mem ansW memOK post snap bs →
      ∀ pair ∈ support (simulateQ (restrictAnsAt (spec := W) ansW)
          (evalRAMPhase (spec := W) w RAMMacros.none p T snap bs)), post pair.1 pair.2 := by
    intro _ _ _ _ _ _ _ hS pair hpair
    unfold evalRAMPhase at hpair; rw [simulateQ_bind, mem_support_bind_iff] at hpair
    obtain ⟨o, ho, hpair'⟩ := hpair
    obtain ⟨_, _, rfl, _, _, _, _, hpost⟩ := ramPhaseHaltsAt_of_stepAt hS o ho
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hpair'
    subst hpair'; exact hpost
  let runL := runRAMHandleLoop (W_chal := W) w RAMMacros.none R.handleP
    (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut
  have hLoop : ∀ (oa' : OracleComp (unifSpec + BhCliGA S ℓ) Bool) (m : ℕ) (rem : Fin 2 → ℕ)
      (snap : RAMSnapshot R.r), AllQueriesFit n oa' →
      (∀ k : Fin 2, IsQueryBoundP oa' (fun q => liftPred (fun t => decide (bhQueryKind t = k)) q = true) (rem k)) →
      Inv_loop m rem snap →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := W) ansW) (runL oa' m snap)) P0 0 ∧
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := W) ansW) (runL oa' m snap)) P1 m ∧
      ∀ pair ∈ support (simulateQ (restrictAnsAt (spec := W) ansW) (runL oa' m snap)),
        ∃ m' rem', Inv_loop m' rem' pair.2 := by
    intro oa'
    induction oa' using OracleComp.inductionOn with
    | pure _ =>
        intro m rem snap _ _ hI
        simp only [runL, runRAMHandleLoop, construct_pure, simulateQ_pure]
        refine ⟨by simp, by simp, fun pair hp => ?_⟩
        simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨m, rem, hI⟩
    | query_bind q mx ih =>
        intro m rem snap hF hK hI
        simp only [AllQueriesFit, construct_query_bind] at hF
        rcases q with u | gq
        · have hUnifEq : runL (liftM (OracleSpec.query (Sum.inl u)) >>= mx) m snap =
              ((query (spec := unifSpec + W) (.inl u) : OracleComp (unifSpec + W) _) >>=
                fun r => runL (mx r) m snap) := by
            dsimp only [runL]; unfold runRAMHandleLoop; rw [construct_query_bind]
          rw [hUnifEq, simulateQ_bind]
          have hK' : ∀ r (k : Fin 2), IsQueryBoundP (mx r)
              (fun q => liftPred (fun t => decide (bhQueryKind t = k)) q = true) (rem k) := fun r k => by
            have hk := hK k; rw [isQueryBoundP_query_bind_iff] at hk
            simpa [show liftPred (fun t => decide (bhQueryKind t = k)) (.inl u) = false from rfl] using hk.2 r
          have hF0 : ¬ P0 (.inl u) := by simp [P0, liftPred]
          have hF1 : ¬ P1 (.inl u) := by simp [P1, liftPred]
          change IsQueryBoundP ((query (spec := unifSpec + specAnsAt W ansW) (.inl u) :
            OracleComp (unifSpec + specAnsAt W ansW) _) >>= _) P0 0 ∧
            IsQueryBoundP ((query (spec := unifSpec + specAnsAt W ansW) (.inl u) :
              OracleComp (unifSpec + specAnsAt W ansW) _) >>= _) P1 m ∧
            ∀ pair : Bool × RAMSnapshot R.r,
              pair ∈ support ((query (spec := unifSpec + specAnsAt W ansW) (.inl u) :
                OracleComp (unifSpec + specAnsAt W ansW) _) >>= _) → ∃ m' rem', Inv_loop m' rem' pair.2
          rw [query_eq_liftM, isQueryBoundP_query_bind_iff, isQueryBoundP_query_bind_iff]
          refine ⟨⟨Or.inl hF0, fun r => by simpa [hF0] using (ih r m rem snap (hF r) (hK' r) hI).1⟩,
            ⟨Or.inl hF1, fun r => by simpa [hF1] using (ih r m rem snap (hF r) (hK' r) hI).2.1⟩,
            fun pair hp => by
              rw [mem_support_bind_iff] at hp; obtain ⟨r, _, hp'⟩ := hp
              exact (ih r m rem snap (hF r) (hK' r) hI).2.2 pair hp'⟩
        · cases m with
          | zero =>
              have hZ : runL (liftM (OracleSpec.query (Sum.inr gq)) >>= mx) 0 snap =
                  pure (ws.cAOut.defaultVal, snap) := by
                dsimp only [runL]; unfold runRAMHandleLoop; rw [construct_query_bind]
              rw [hZ, simulateQ_pure]
              refine ⟨by simp, by simp, fun pair hp => ?_⟩
              simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨0, rem, hI⟩
          | succ m' =>
              have hStepEq : runL (liftM (OracleSpec.query (Sum.inr gq)) >>= mx) (m' + 1) snap =
                  (evalRAMPhase (spec := W) w RAMMacros.none R.handleP
                    (stepFuel w R.tStep R.tStepK ws.game gq) snap (ws.game.encQ gq) >>=
                    fun p => runL (mx (ws.game.decR gq p.1)) m' p.2) := by
                dsimp only [runL]; unfold runRAMHandleLoop; rw [construct_query_bind]
              have hkSelf := hK (bhQueryKind gq); rw [isQueryBoundP_query_bind_iff] at hkSelf
              have hRemPos : 0 < rem (bhQueryKind gq) := hkSelf.1.resolve_left (by simp [liftPred])
              let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
              have hK' : ∀ r (k : Fin 2), IsQueryBoundP (mx r)
                  (fun q => liftPred (fun t => decide (bhQueryKind t = k)) q = true) (rem' k) := fun r k => by
                have hk := hK k; rw [isQueryBoundP_query_bind_iff] at hk
                by_cases heq : bhQueryKind gq = k
                · subst heq; simpa [rem', liftPred] using hk.2 r
                · simpa [rem', Function.update_of_ne (Ne.symm heq), liftPred, heq] using hk.2 r
              obtain ⟨hSH, hCH⟩ := hStepH m' rem snap gq hI hRemPos hF.1
              obtain ⟨hPh0, hPh1⟩ := isQueryBoundP_evalRAMPhase_of_onlyBh S ℓ w nIO
                (stepFuel w R.tStep R.tStepK ws.game gq) 1 S_mem R.handleP snap (BitCodec.encode gq) hSH hCH
              rw [hStepEq, simulateQ_bind, show ws.game.encQ gq = BitCodec.encode gq from rfl]
              refine ⟨(isQueryBoundP_bind_add hPh0 fun p hp =>
                  (ih (ws.game.decR gq p.1) m' rem' p.2 (hF.2 _) (hK' _) (hPhaseInv hSH p hp)).1).mono (by omega),
                (isQueryBoundP_bind_add hPh1 fun p hp =>
                  (ih (ws.game.decR gq p.1) m' rem' p.2 (hF.2 _) (hK' _) (hPhaseInv hSH p hp)).2.1).mono (by omega),
                fun pair hp => by
                  rw [mem_support_bind_iff] at hp; obtain ⟨p, hp0, hp1⟩ := hp
                  exact (ih (ws.game.decR gq p.1) m' rem' p.2 (hF.2 _) (hK' _) (hPhaseInv hSH p hp0)).2.2 pair hp1⟩
  obtain ⟨hI0, hI1⟩ := isQueryBoundP_evalRAMPhase_of_onlyBh S ℓ w nIO R.tInit 0 S_mem R.initP
    (RAMSnapshot.empty R.r) (BitCodec.encode ()) hInitH hInitC
  have hTail : ∀ (P : (unifSpec + specAnsAt W ansW).Domain → Prop) [DecidablePred P] (kL kOut : ℕ),
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := W) ansW)
        (evalRAMPhase (spec := W) w RAMMacros.none R.initP R.tInit (RAMSnapshot.empty R.r) (BitCodec.encode ()))) P 0 →
      (∀ snap₀, Inv_loop qTot counts snap₀ →
        IsQueryBoundP (simulateQ (restrictAnsAt (spec := W) ansW) (runL oa qTot snap₀)) P kL) →
      (∀ snap₁ (bOut : Bool) m₁ rem₁, Inv_loop m₁ rem₁ snap₁ →
        IsQueryBoundP (simulateQ (restrictAnsAt (spec := W) ansW)
          (evalRAMPhase (spec := W) w RAMMacros.none R.finishP R.tFin snap₁ (BitCodec.encode bOut))) P 0) →
      kL ≤ kOut →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := W) ansW)
        (R.evalKernel w RAMMacros.none ws (fun _ => oa) () qTot)) P kOut := by
    intro P _ kL kOut hInitP hLoopP hFinP hle
    unfold OracleRAMTransducer.evalKernel
    rw [show ws.cIn.encode () = BitCodec.encode () from rfl, simulateQ_bind]
    refine (isQueryBoundP_bind_add (n := kL) hInitP fun p₀ hp₀ => ?_).mono (by omega)
    have hI₀ := hPhaseInv hInitH p₀ hp₀
    change IsQueryBoundP (simulateQ (restrictAnsAt (spec := W) ansW) (runL oa qTot p₀.2 >>= _)) P kL
    rw [simulateQ_bind]
    refine (isQueryBoundP_bind_add (n := 0) (hLoopP p₀.2 hI₀) fun p₁ hp₁ => ?_).mono (by omega)
    obtain ⟨m₁, rem₁, hI₁⟩ := (hLoop oa qTot counts p₀.2 hFit hKind hI₀).2.2 p₁ hp₁
    change IsQueryBoundP (simulateQ (restrictAnsAt (spec := W) ansW)
      (evalRAMPhase (spec := W) w RAMMacros.none R.finishP R.tFin p₁.2 (ws.cAOut.encode p₁.1) >>= _)) P 0
    rw [show ws.cAOut.encode p₁.1 = BitCodec.encode p₁.1 from rfl, simulateQ_bind]
    exact (isQueryBoundP_bind_add (n := 0) (hFinP p₁.2 p₁.1 m₁ rem₁ hI₁) fun _ _ => by simp).mono (by omega)
  exact ⟨hTail P0 0 c_exec hI0 (fun snap₀ hI₀ => (hLoop oa qTot counts snap₀ hFit hKind hI₀).1)
      (fun snap₁ bOut m₁ rem₁ hI₁ =>
        let ⟨hFH, hFC⟩ := hFinH m₁ rem₁ snap₁ bOut hI₁
        (isQueryBoundP_evalRAMPhase_of_onlyBh S ℓ w nIO R.tFin 0 S_mem R.finishP snap₁
          (BitCodec.encode bOut) hFH hFC).1) (Nat.zero_le _),
    hTail P1 qTot qTot hI1 (fun snap₀ hI₀ => (hLoop oa qTot counts snap₀ hFit hKind hI₀).2.1)
      (fun snap₁ bOut m₁ rem₁ hI₁ =>
        let ⟨hFH, hFC⟩ := hFinH m₁ rem₁ snap₁ bOut hI₁
        (isQueryBoundP_evalRAMPhase_of_onlyBh S ℓ w nIO R.tFin 0 S_mem R.finishP snap₁
          (BitCodec.encode bOut) hFH hFC).2) le_rfl⟩

/-- 7-tag external query codec specification (`CliHop1QueryCodecSpec`) for the Hop-1 CLI adapter. -/
structure CliHop1QueryCodecSpec (S : Setup) (ℓ w : ℕ) (hwWin : RAMWordWindow w) : Type where
  A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hwWin))
  qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hwWin))
  qc_ok : QueryCodeOKOn (O := atomicPureOps ℓ X25519Pt) w RAMMacros.none
    (@sEnc (atomicSig ℓ X25519Pt) _) A 35 (@hop1ActiveTag S ℓ w (hwPos hwWin)) qc
  qc_w : QueryW (2 ^ 193) qc
  qc_l : QueryLOn 16384 (@hop1ActiveTag S ℓ w (hwPos hwWin)) qc
  qc_r : QueryR 7 qc
  honest_to_A : ∀ g x a,
    hop1HonestW w S ℓ ((adapterWireIsoR S ℓ w (hwPos hwWin)).toQ ⟨g, x⟩) a →
      A g x ((adapterWireIsoR S ℓ w (hwPos hwWin)).ansBack ⟨g, x⟩ a)

/-- Canonical honest handle postcondition coupling native output bits and next snapshot. -/
@[expose] def Hop1StepRelCanon (S : Setup) (ℓ w nAns : ℕ) (hw0 : 0 < w)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w hw0)
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (gq : (BhCliGA S ℓ).Domain) (InvM : RAMSnapshot numRegs → P_sat.σ.denote → Prop)
    (p : List Bool × RAMSnapshot numRegs)
    (v : (e2eBhAdapterCodecSat S ℓ X25519Pt w).R.denote × P_sat.σ.denote) : Prop :=
  BitCodec.encode gq ++ p.1 =
    BitCodec.encode (⟨gq, (adapterWire S ℓ).game.decR gq p.1⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
  (adapterWire S ℓ).game.decR gq p.1 = (e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1 ∧
  p.1.length ≤ nAns ∧
  InvM p.2 v.2

/-- Pure data & invariant witness (`CliHop1PhaseWitness`) for `CliHop1PhaseResidual`. -/
structure CliHop1PhaseWitness (S : Setup) (ℓ : ℕ)
    (σ Q : Ty (atomicSig ℓ X25519Pt)) : Type where
  rc : RedCode
  InvN : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → σ.denote → Prop
  Reach : ℕ → σ.denote → Prop
  XI : Env [Ty.unit (S := atomicSig ℓ X25519Pt)] → ℕ
  XS : Env [σ, Q] → ℕ
  XF : Env [σ, .bool] → ℕ
  fS : (BhCliGA S ℓ).Domain → ℕ
  S_mem : ℕ

/-- Parametric phase-residual obligation (`CliHop1PhaseResidualOKOf`) over abstract `P_sat`. -/
@[expose] def CliHop1PhaseResidualOKOf (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ)
    (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (qcSpec : CliHop1QueryCodecSpec S ℓ w hwWin)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (W0 : CliHop1PhaseWitness S ℓ P_sat.σ (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q) : Prop :=
  let hw0 := hwPos hwWin
  let J := adapterCompileIfaceR S ℓ w hw0
  let E := hop1EMF ℓ w
  let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
  let R_prog := cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT
  let nAns := sessionGameAnsBound ℓ qep n
  let nIO := sessionIOBound ℓ qep n
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qTot := b.q_total + qStart + qDR
  let counts := bhKindCounts b qStart qDR
  let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR
  let ks := [hop1KFuel0 S ℓ b qStart nIO, hop1KFuel1 nIO]
  let pI := compilePhase w E EC W0.rc.init P_sat.init
  let tI := phaseFuel 35 W0.rc.init P_sat.init
  let pH := compilePhase w E EC W0.rc.step P_sat.handle
  let pF := compilePhase w E EC W0.rc.fin P_sat.finish
  let tF := phaseFuel 35 W0.rc.fin P_sat.finish
  let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
  let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
    (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
  let ws := adapterWire S ℓ
  PCCaps (2 ^ 193) 16384 W0.rc.init ∧
  PCCaps (2 ^ 193) 16384 W0.rc.step ∧
  PCCaps (2 ^ 193) 16384 W0.rc.fin ∧
  (W0.rc.init.dst + compReq E EC P_sat.init ≤ W0.rc.init.room ∧
    W0.rc.init.dst + compReq E EC P_sat.init ≤ 2 ^ 193) ∧
  (W0.rc.step.dst + compReq E EC P_sat.handle ≤ W0.rc.step.room ∧
    W0.rc.step.dst + compReq E EC P_sat.handle ≤ 2 ^ 193) ∧
  (W0.rc.fin.dst + compReq E EC P_sat.finish ≤ W0.rc.fin.room ∧
    W0.rc.fin.dst + compReq E EC P_sat.finish ≤ 2 ^ 193) ∧
  (tI + tF ≤ 16384 * (R_prog.init.cost + R_prog.finish.cost) + ((qTot + 1) * (nIO + 1) + 1024)) ∧
  (∀ v ∈ gsupp J qcSpec.A (wireEval P_sat.init (.cons () .nil)), W0.Reach qTot v.2) ∧
  (∀ m s, m < qTot → W0.Reach (m + 1) s →
    ∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
      ∀ v ∈ gsupp J qcSpec.A
          (wireEval P_sat.handle
            (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
        W0.Reach m v.2) ∧
  CompXB qcSpec.A E EC P_sat.init W0.XI ∧
  W0.XI (.cons () .nil) ≤ W0.rc.init.xMax ∧
  CompXB qcSpec.A E EC P_sat.handle W0.XS ∧
  CompXB qcSpec.A E EC P_sat.finish W0.XF ∧
  (∀ m rem snap s bOut, m ≤ qTot → (∀ k, rem k ≤ counts k) →
    W0.InvN m rem snap s → W0.Reach m s →
    W0.XF (.cons s (.cons bOut .nil)) ≤ W0.rc.fin.xMax) ∧
  compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A P_sat.init (.cons () .nil) ∧
  (∀ m rem gq snap s, m < qTot → 0 < rem (bhQueryKind gq) → (∀ k, rem k ≤ counts k) →
    (BitCodec.encode gq).length ≤ n → W0.InvN (m + 1) rem snap s → W0.Reach (m + 1) s →
    compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A P_sat.handle
      (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))) ∧
  (∀ m rem snap s bOut, m ≤ qTot → (∀ k, rem k ≤ counts k) →
    W0.InvN m rem snap s → W0.Reach m s →
    compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A P_sat.finish
      (.cons s (.cons bOut .nil))) ∧
  (∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
    W0.fS gq ≤ stepFuel w (phaseFuel 35 W0.rc.step P_sat.handle) ks ws.game gq) ∧
  DesSerOK J w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) W0.rc.init pI
    (compLen E EC P_sat.init) (35 * P_sat.init.cost + W0.rc.init.xMax)
    (RAMSnapshot.empty numRegs) (ws.cIn.encode ()) (.prod .unit P_sat.σ)
    (.cons () .nil : Env [.unit]) id
    (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ W0.InvN qTot counts p.2 q.2) ∧
  (∀ m rem gq snap s, m < qTot → 0 < rem (bhQueryKind gq) → (∀ k, rem k ≤ counts k) →
    (BitCodec.encode gq).length ≤ n → W0.InvN (m + 1) rem snap s → W0.Reach (m + 1) s →
    let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
    W0.rc.step.tPre + (35 * costAtS P_sat.handle ρ + W0.XS ρ) + W0.rc.step.tSuf + 1 ≤ W0.fS gq ∧
    DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A W0.rc.step pH
      (compLen E EC P_sat.handle) (35 * costAtS P_sat.handle ρ + W0.XS ρ) snap
      (ws.game.encQ gq) P_sat.handle ρ id
      (Hop1StepRelCanon S ℓ w nAns hw0 P_sat gq
        (W0.InvN m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1))))) ∧
  (∀ m rem snap s bOut, m ≤ qTot → (∀ k, rem k ≤ counts k) →
    W0.InvN m rem snap s → W0.Reach m s →
    DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A W0.rc.fin pF
      (compLen E EC P_sat.finish) (35 * P_sat.finish.cost + W0.rc.fin.xMax) snap
      (ws.cAOut.encode bOut) P_sat.finish (.cons s (.cons bOut .nil)) id
      (fun p o => ws.cOut.decodeOut p.1 = o)) ∧
  (RAMPhaseHaltsStepAt W w pI tI 0 W0.S_mem ansW
    (fun touched => ∀ a ∈ touched, a < ramTime c_exec qTot nIO)
    (fun _ snap₀ => ∃ s₀, W0.InvN qTot counts snap₀ s₀ ∧ W0.Reach qTot s₀)
    (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
   RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) pI tI ansW
    (RAMSnapshot.empty numRegs) (BitCodec.encode ())) ∧
  (∀ m rem snap s (gq : (BhCliGA S ℓ).Domain),
    m < qTot → 0 < rem (bhQueryKind gq) → (∀ k, rem k ≤ counts k) →
    (∀ a ∈ snap.touched, a < ramTime c_exec qTot nIO) →
    W0.InvN (m + 1) rem snap s → W0.Reach (m + 1) s → (BitCodec.encode gq).length ≤ n →
    let tH := stepFuel w (phaseFuel 35 W0.rc.step P_sat.handle) ks ws.game gq
    RAMPhaseHaltsStepAt W w pH tH 1 W0.S_mem ansW
      (fun touched => ∀ a ∈ touched, a < ramTime c_exec qTot nIO)
      (fun out snap' =>
        BitCodec.encode gq ++ out =
          BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
        ∃ s', W0.InvN m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) snap' s' ∧
          W0.Reach m s')
      snap (BitCodec.encode gq) ∧
    RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) pH tH ansW snap (BitCodec.encode gq)) ∧
  (∀ m rem snap s (bOut : Bool),
    m ≤ qTot → (∀ k, rem k ≤ counts k) →
    (∀ a ∈ snap.touched, a < ramTime c_exec qTot nIO) →
    W0.InvN m rem snap s → W0.Reach m s →
    RAMPhaseHaltsStepAt W w pF tF 0 W0.S_mem ansW
      (fun touched => ∀ a ∈ touched, a < ramTime c_exec qTot nIO)
      (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail))
      snap (BitCodec.encode bOut) ∧
    RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) pF tF ansW snap (BitCodec.encode bOut))

/-- Phase-residual obligation (`CliHop1PhaseResidualOK`) on `cliAdapterHop1PureSat`. -/
@[expose] def CliHop1PhaseResidualOK (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ)
    (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (qcSpec : CliHop1QueryCodecSpec S ℓ w hwWin)
    (W0 : CliHop1PhaseWitness S ℓ
      (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin)).σ
      (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q) : Prop :=
  CliHop1PhaseResidualOKOf S ℓ qep b qStart qs w n hwWin qcSpec
    (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin)) W0

/-- Clean 2-field `CliHop1PhaseResidual` package (`w0` + `ok`) for `cliAdapterHop1PureSat`. -/
structure CliHop1PhaseResidual (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ)
    (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (qcSpec : CliHop1QueryCodecSpec S ℓ w hwWin) : Type where
  w0 : CliHop1PhaseWitness S ℓ
    (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin)).σ
    (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q
  ok : CliHop1PhaseResidualOK S ℓ qep b qStart qs w n hwWin qcSpec w0

/-- Concrete macro-free `OracleRAMTransducer` for `CompiledCliHop1ForNative S ℓ`. -/
@[expose] noncomputable def cliHop1Transducer (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (qcSpec : CliHop1QueryCodecSpec S ℓ w hwWin)
    (H : CliHop1PhaseResidual S ℓ qep b qStart qs w n hwWin qcSpec) :
    OracleRAMTransducer :=
  let hw0 := hwPos hwWin
  let E := hop1EMF ℓ w
  let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
  let P_sat := cliAdapterHop1PureSat S ℓ b qStart w hw0
  let nIO := sessionIOBound ℓ qep n
  withKindFuels (compileRedB 35 w E EC P_sat H.w0.rc)
    [hop1KFuel0 S ℓ b qStart nIO, hop1KFuel1 nIO]

end KernelCapsAndAssembly

end Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst
