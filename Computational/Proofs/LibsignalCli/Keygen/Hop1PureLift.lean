/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (RAMNative types used in Hop1PureLift public signatures)
public import Computational.Proofs.IntermediateSpecs.MainSecurity.RAMNative
public import Computational.Proofs.LibsignalCli.Keygen.Hop1FixA  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.AtomicLiftDefs  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.AutoV3.TotalPhase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CanonQueries  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompXBExact  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.DynSites  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Spec  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.GenOKCAt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.KindFuel  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.CliAdapterCosted
import Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs
import Computational.Proofs.E2E.Dsl.CliAdapterTblByKind
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompGen
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExprCompileOn
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.ReSampDist
import Computational.Proofs.WordRAM.Compile.SpecG
import Computational.Proofs.WordRAM.Compile.Templates.BlobCopy
import Computational.Proofs.WordRAM.Compile.Templates.Branch
import Computational.Proofs.WordRAM.Compile.Templates.Comp
import Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordScan
import Computational.Proofs.WordRAM.Compile.Templates.Scalar
import Computational.Proofs.WordRAM.Compile.UnifSamp
import Computational.Proofs.WordRAM.Compile.UnifSampRand
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport
import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.KindBudgetRAM
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.RamLib.Run
import Computational.Proofs.WordRAM.RamLib.Spec
import Computational.Proofs.WordRAM.Session.MapsCongr

/-!
# Pure-Op Lift, `.sample`-Aware Transfer, & Per-Kind Cost Bounds for `keygen` Hop-1

Lifts `Hop1FixA.cliAdapterHop1KeygenProg` onto `atomicPureOps ℓ X25519Pt` and
`adapterCompileIfaceR S ℓ w hw0` (with saturating `e2eBhAdapterCodecSat`), extending the `SimpleComp`
transfer and total-compilation layers of `CliHop1PureBoundsActive` / `CliHop1QueryTotal` to support
its single `Comp.sample (.base E2EUnifBase.bv256) .unit` draw (compiled macro-free via
`UnifSampRandAtomic.atomicSampCodeR`):
1. `cliAdapterHop1KeygenPureR` / `cliAdapterHop1KeygenPureSat`, `RedOps IsInlOp`,
   `RedQueriesIn hop1ActiveTag`, and `SimpleCompWithSamp`.
2. `.sample`-aware `fullLiftC` transfer lemmas (`gsupp`, `compFitsW`, `WireQDom`, `dynX`, `SitesOK`).
3. Distributional equivalence `deqOnAnsPred_cliDslBA_hop1Keygen_pureSat` via `ReSampDist.eval_reSampR`
   and `atomicSampFn_deq`.
4. `.sample`-aware total compilation `simpleCompWithSamp_totalGenOKCF` (deriving `none ∉ support`
   and `RightQueriesWithin _ 0` directly from `SampCodeOK`).
5. Exact phase metrics, `costAtS ≤ 200` on `.roQuery`, `size ≤ 50000`, `handle.cost ≤ 2^6 * P_inner`,
   `hop1Keygen_split_cost_le_two_stepCostMin`, and `hop1Keygen_stepMax_and_time_bounds`.
-/

set_option autoImplicit false

public section

namespace Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift

open scoped BigOperators
open OracleComp OracleSpec
open _root_.SignalPqxdh (KeyIndQuery QueryBudget Setup SetupFits32)
open _root_.MainSecurity (BitCodec Fits OracleRAMTransducer RAMMacros RAMProgram RAMWordWindow
  ramTime ramTime0 ramTimeK ramQueryIOK runnerIOK stepFuel)
open _root_.MainSecurity.RAMBound (ramKindIO)
open _root_.ReductionDsl (AtomicBaseUnif AtomicPureOp Comp CostedReduction Env Expr GameCodec
  Iface Ops Sig Ty UniformSamplerTag Var atomicAdapterOps atomicBaseSamplers atomicPureOps
  atomicSig binStIo bits e2eEncodeSessionRecord ghostStIo handlerImpl)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_mono)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.LibsignalSession (GhostState MessageKeyGenerator ReceiverChain)
open CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open CryptoVerification.SignalSession (stdinCapBytes)
open CryptoVerification.E2E (BHDRCtlQuery Bytes CliGameAdversary bhAdapterCostBudget
  bhAdapterCostBudgetByKind bhCtlUnStart bhKindCounts bhQueryKind cliGameAdversaryReassoc
  e2eBhAdapterCodec e2eBhAdapterIface)
open CryptoVerification.E2E.Abstract (BhCliGA BhGA MPrimGA ModelPrimBundle cliAdapterStepCostMin
  sessionAnsSlack sessionGameAnsBound sessionIOBound simMPrimAdv)
open CryptoVerification.E2E.RAM (BhCliG BhG MPrimG SessG adapterWire)
open CryptoVerification.E2E.Costed (E2EAdapterTag E2EPureOp E2EUnifBase e2eAdapterCodec
  e2eAdapterIface e2eAdapterOps e2ePureOps e2eSig keyIndQT keyIndRT sidT smQenc)
open Computational.Proofs.E2E.Dsl.AtomicLiftDefs (GameCodecHom IfaceHom OpsHom adapterCodecHom
  adapterIfaceHom adapterOpsHom castComp castCompCtx castDen castExpr cast_toVal_ιSort mapComp
  mapCostedReduction mapEnv mapExpr mapTy mapTy_ιSort_denote pureOp_dom_eq pureOp_eval_eq
  toAtomicVal toDen toVal ιPureOp ιSort)
open Computational.Proofs.E2E.Dsl.CliAdapterCosted (sidEqExpr)
open Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs (byte1ToNatE capOkBytesExpr cliQuery
  initRegIdExpr isEmptyBytesExpr)
open Computational.Proofs.E2E.Dsl.CliAdapterTblByKind (isRoQueryExpr)
open Computational.Proofs.E2E.Dsl.TablesHonest (adapterCrArm adapterCrArm_cost adapterCrArm_size
  adapterNoneSmRespExpr adapterPureOp)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR OpQTbl SampQTbl TEmbed guardQ inlRed_eval
  liftC liftE liftRed qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (adapterIface adapterRest)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelAdapterTbl modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.none' OpQTbl.sum adapterTbl noStbl)
open Computational.Proofs.WordRAM.Compile.CanonQueries (WireQDom wireQDom_bind_iff)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes compNodes_le)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps
  compSize_le_two_dslCompSize)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompGen (codePrim eq_of_mem_gsupp_ret)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode blockAt_cast codeCaseOpt
  codeCaseSum codeIte codeLet compileExpr exprExtra exprLen exprReq)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn compileExpr_okOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCode SampCodeOK asmExtCodeC
  concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz encode_plain_length)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW compSize exprFitsW
  exprSize gsupp guardRun numRegs opFitsK wireCoins wireEval wireEvalA wireSpec)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (compOps_inlR compOps_liftC_of_untabled
  redOps_inlRed redOps_liftRed_of_untabled tblPostOps_of_opFree)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.QueryG (envHead envHead_cons)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif DEqS eval_reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (CompOKG_ret_of)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (encode_eq_fl fl_length)
open Computational.Proofs.WordRAM.Compile.Templates.Branch (caseOptArm caseSumArm iteHead_length
  payloadCopy_length sumHead_length)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (CompOKG_bind_of CompOKG_caseOpt_of
  CompOKG_caseSum_of CompOKG_ite_of armBindModel bindModel caseGenModel caseOptModel caseSumModel
  iteModel)
open Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordScan (encode_ghostState_eq
  encode_list_cons encode_list_nil encode_messageKey_eq encode_pk_len encode_receiverChain_eq)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin_length)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wireEvalA_sample)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampR)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand atomicSampR_deq)
open Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport (SimplePipeline mem_gsupp_bind_iff
  mem_gsupp_pure_iff valFitsW_castDen)
open Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds (adapterBaseMP)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis (BundleBytesBounded HdrBytesBounded
  Hop1WidthCore IsPureLeftOp e2eEnc e2eOpWeight ofAtomicVal)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst (adapterCompileIfaceR e2eBhAdapterCodecSat
  e2eBhAdapterIfaceR hop1ActiveTag hop1KFuel1 hop1PureOpOK pureAdapterRedOf
  pureAdapterRedOf_queriesIn_active redOps_isInl_liftRestAdapter withAdapterCodecSat)
open Computational.Proofs.WordRAM.Form1.AutoV3.TotalPhase (TotalCompOKG TotalGenOKCF
  TotalPrimOKC)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (M_id_on M_on M_opk_on M_send_on
  M_spk_on)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (deqOnAnsPred restrictAnsPred
  specAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp compOpSizeCap compUnInl
  compUnInl_cost compUnInl_size exprUnInl redOps_opSize_le redOps_redUnInl redUnInl_eval)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS costAtS_le_cost)
open Computational.Proofs.WordRAM.Form1.KindBudgetRAM (hio_of_scaled)
open Computational.Proofs.WordRAM.Form1.KindFuel (stepFuel_cons withKindFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (RightQueriesWithin
  rightQueriesWithin_bind rightQueriesWithin_mono)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn atomicSampFn_deq)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (implWhere)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.WordRAM.RamLib.Run (obind)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed)
open Computational.Proofs.WordRAM.Session.MapsCongr (advCoin)
open Computational.Proofs.LibsignalCli.Keygen.Hop1FixA (
  bv256LowU32Expr byteAt32ToNatExpr clampScalar25519Expr cliAdapterChArmKeygen
  cliAdapterDlArmKeygen cliAdapterHop1KeygenAtomic cliAdapterHop1KeygenHandle
  cliAdapterHop1KeygenProg cliAdapterIjArmKeygen cliAdapterKeygenStateTy
  cliAdapterKiOrCtlArmHop1Keygen cliAdapterSmDispatchKeygen cliAdapterTrArmKeygen
  cliAliceUpdateStateKeygenExpr cliBobUpdateStateKeygenExpr cliDslBA_hop1Keygen
  drvMirrorKeygenTy guardPromoteKeygenExpr isUninitGenOpkExpr natToByte1Expr
  shiftBundleDownExpr shiftBundleUpExpr shiftHdrDownExpr shiftHdrUpExpr
  shiftPu32DownExpr shiftPu32UpExpr sidInitPrinExpr stepBaseMirrorKeygenNonInitExpr
  translateKeyIndQDownExpr translateKeyIndRUpExpr
)

/-! ## §1. Pure-Projected Fix-A `keygen` Adapter, Op Restriction, & `SimpleCompWithSamp` -/

section PureDefs

/-- Pure-projected Fix-A `keygen` Hop-1 CLI adapter over `adapterCompileIfaceR` (unsaturated). -/
@[expose] noncomputable def cliAdapterHop1KeygenPureR (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w) :
    CostedReduction (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w hw0)
      (BhCliG S ℓ) (e2eBhAdapterCodec S ℓ X25519Pt) .unit .unit .bool .bool :=
  pureAdapterRedOf S ℓ (adapterBaseMP ℓ) w hw0
    (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT)

/-- Pure-projected Fix-A `keygen` Hop-1 CLI adapter over `adapterCompileIfaceR` and saturating
`e2eBhAdapterCodecSat`, ready for `compileRedB 35` at `w ∈ [64, 192]`. -/
@[expose] noncomputable def cliAdapterHop1KeygenPureSat (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w) :
    CostedReduction (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w hw0)
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool :=
  withAdapterCodecSat w (cliAdapterHop1KeygenPureR S ℓ b qStart w hw0)

/-- Loop-free `Comp` fragment (`ret`, `bind`, `ite`, `caseOpt`, `caseSum`, `query`, `sample`):
extends `SimpleComp` to allow uniform `.sample` draws. -/
@[expose] def SimpleCompWithSamp {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} : {Γ : List (Ty S₀)} → {t : Ty S₀} → Comp O I Γ t → Prop
  | _, _, .ret _ | _, _, .query _ _ | _, _, .sample _ _ => True
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      SimpleCompWithSamp c ∧ SimpleCompWithSamp k
  | _, _, .iter _ _ _ | _, _, .findM _ _ _ | _, _, .anyM _ _ _
  | _, _, .mapM _ _ _ | _, _, .consumeFirstM _ _ _ _ | _, _, .foldM _ _ _ _ => False

/-- Per-kind fuel cap for kind `0` (online/SM queries) of `cliAdapterHop1KeygenProg`. -/
@[expose] def hop1KeygenKFuel0 (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart nIO : ℕ) : ℕ :=
  16384 * (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle.cost +
    600 * (nIO + 1)

/-- Per-kind step-time caps `[kind0, kind1]` for `cliAdapterHop1KeygenProg`. -/
@[expose] def hop1KeygenStepMax (w : ℕ) (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart nIO : ℕ) : Fin 2 → ℕ :=
  ![hop1KeygenKFuel0 S ℓ b qStart nIO + ramKindIO w nIO, hop1KFuel1 nIO + ramKindIO w nIO]

private theorem redOps_mapCostedReduction_local {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {P₁ : O₁.Op → Prop} {P₂ : O₂.Op → Prop}
    {ι κ : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    {G : OracleSpec κ} {C₁ : GameCodec S₁ G} {C₂ : GameCodec S₂ G}
    (H : OpsHom S₁ S₂ O₁ O₂) (HI : IfaceHom S₁ S₂ I₁ I₂ H.fSort H.toDen)
    (HC : GameCodecHom S₁ S₂ C₁ C₂ H.fSort H.toDen) (hf : ∀ o, P₁ o → P₂ (H.fOp o))
    {R : CostedReduction O₁ I₁ G C₁ .unit .unit .bool .bool} (hR : RedOps P₁ R) :
    RedOps P₂ (mapCostedReduction H HI HC R) := by
  have hCE : ∀ {Γ} {u₁ u₂ : Ty S₂} (hu : u₁ = u₂) (e : Expr O₂ Γ u₁), ExprOps P₂ (castExpr hu e) ↔ ExprOps P₂ e := by
    intro _ _ _ hu _
    cases hu
    exact Iff.rfl
  have hCC : ∀ {Γ} {u₁ u₂ : Ty S₂} (hu : u₁ = u₂) (c : Comp O₂ I₂ Γ u₁), CompOps P₂ (castComp hu c) ↔ CompOps P₂ c := by
    intro _ _ _ hu _
    cases hu
    exact Iff.rfl
  have hCCtx : ∀ {Γ₁ Γ₂} {u₁ u₂ : Ty S₂} (hΓ : Γ₁ = Γ₂) (hu : u₁ = u₂) (c : Comp O₂ I₂ Γ₁ u₁),
      CompOps P₂ (castCompCtx hΓ hu c) ↔ CompOps P₂ c := by
    intro _ _ _ _ hΓ hu _
    cases hΓ
    cases hu
    exact Iff.rfl
  have hE : ∀ {Γ : List (Ty S₁)} {t : Ty S₁} {e : Expr O₁ Γ t}, ExprOps P₁ e → ExprOps P₂ (mapExpr H e) := by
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
    | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 => exact ⟨ih1 he.1, ih2 he.2.1, ih3 he.2.2⟩
  have hC : ∀ {Γ : List (Ty S₁)} {t : Ty S₁} {c : Comp O₁ I₁ Γ t}, CompOps P₁ c → CompOps P₂ (mapComp H HI c) := by
    intro Γ t c hc
    induction c with
    | ret _ => exact hE hc
    | sample _ _ | query _ _ => exact (hCC _ _).2 ((hCE _ _).2 (hE hc))
    | bind _ _ ih1 ih2 => exact ⟨ih1 hc.1, ih2 hc.2⟩
    | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 => exact ⟨hE hc.1, ih1 hc.2.1, ih2 hc.2.2⟩
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih => exact ⟨hE hc.1, ih hc.2⟩
    | consumeFirstM _ _ _ _ ih => exact ⟨hE hc.1, ih hc.2.1, hE hc.2.2⟩
    | foldM _ _ _ _ ih => exact ⟨hE hc.1, hE hc.2.1, ih hc.2.2⟩
  exact ⟨hC hR.1, (hCCtx _ _ _).2 (hC hR.2.1), hC hR.2.2⟩

theorem redOps_isLeft_cliAdapterHop1KeygenProg (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) :
    RedOps (IsPureLeftOp ℓ) (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT) := by
  refine ⟨by simp only [cliAdapterHop1KeygenProg, CompOps, ExprOps, and_self], ?_,
    by simp only [cliAdapterHop1KeygenProg, CompOps, ExprOps]⟩
  simp only [cliAdapterHop1KeygenProg, cliAdapterHop1KeygenHandle,
    cliAdapterKiOrCtlArmHop1Keygen, cliAdapterSmDispatchKeygen,
    cliAdapterTrArmKeygen, cliAdapterChArmKeygen, cliAdapterDlArmKeygen,
    cliAdapterIjArmKeygen, adapterCrArm,
    isRoQueryExpr, isUninitGenOpkExpr, sidInitPrinExpr,
    stepBaseMirrorKeygenNonInitExpr, guardPromoteKeygenExpr,
    translateKeyIndQDownExpr, translateKeyIndRUpExpr,
    clampScalar25519Expr, bv256LowU32Expr, byteAt32ToNatExpr, natToByte1Expr,
    shiftBundleUpExpr, shiftBundleDownExpr, shiftHdrUpExpr, shiftHdrDownExpr,
    shiftPu32UpExpr, shiftPu32DownExpr, cliBobUpdateStateKeygenExpr, cliAliceUpdateStateKeygenExpr,
    sidEqExpr, initRegIdExpr, adapterNoneSmRespExpr, isEmptyBytesExpr, capOkBytesExpr, byte1ToNatE,
    cliQuery, adapterPureOp, IsPureLeftOp, CompOps, ExprOps, Expr.rename,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, and_self]

theorem redOps_isInl_cliAdapterHop1KeygenAtomic (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) :
    RedOps IsInlOp (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT) :=
  redOps_mapCostedReduction_local (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt)
    (adapterCodecHom S ℓ X25519Pt)
    (fun o ho => match o, ho with | .inl p, _ => by cases p <;> trivial | .inr _, ho => nomatch ho)
    (redOps_isLeft_cliAdapterHop1KeygenProg S ℓ b qStart)

theorem cliAdapterHop1KeygenPureSat_queriesIn_active (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w) :
    RedQueriesIn hop1ActiveTag (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0) :=
  pureAdapterRedOf_queriesIn_active S ℓ (adapterBaseMP ℓ) w hw0
    (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT)
    (redOps_isInl_cliAdapterHop1KeygenAtomic S ℓ b qStart)

theorem simpleCompWithSamp_cliAdapterHop1KeygenProg (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) :
    let R := cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT
    SimpleCompWithSamp R.init ∧ SimpleCompWithSamp R.handle ∧ SimpleCompWithSamp R.finish :=
  ⟨trivial, by simp only [cliAdapterHop1KeygenProg, cliAdapterHop1KeygenHandle,
    cliAdapterKiOrCtlArmHop1Keygen, cliAdapterSmDispatchKeygen, cliAdapterTrArmKeygen,
    cliAdapterChArmKeygen, cliAdapterDlArmKeygen, cliAdapterIjArmKeygen, adapterCrArm,
    cliQuery, SimpleCompWithSamp, and_self], trivial⟩

theorem compOps_cliAdapterHop1KeygenProg (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) :
    let R := cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT
    CompOps (IsPureLeftOp ℓ) R.init ∧ CompOps (IsPureLeftOp ℓ) R.handle ∧ CompOps (IsPureLeftOp ℓ) R.finish :=
  redOps_isLeft_cliAdapterHop1KeygenProg S ℓ b qStart

private theorem castCompCtx_eq_self_local {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {t : Ty S₀} (hΓ : Γ = Γ) (ht : t = t) (c : Comp O I Γ t) :
    castCompCtx hΓ ht c = c := by
  rw [Subsingleton.elim hΓ rfl, Subsingleton.elim ht rfl]
  rfl

private theorem cast_inj_eq_local {α β : Type} (h : α = β) {u v : α} (huv : cast h u = cast h v) : u = v := by
  cases h
  exact huv

theorem ofAtomicVal_toAtomicVal (ℓ : ℕ) (Pt : Type) (t : Ty (e2eSig ℓ)) (x : t.denote) :
    ofAtomicVal ℓ Pt t (toAtomicVal ℓ Pt t x) = x :=
  cast_toVal_ιSort ℓ Pt t x

theorem toAtomicVal_ofAtomicVal (ℓ : ℕ) (Pt : Type) (t : Ty (e2eSig ℓ))
    (y : (mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort t).denote) :
    toAtomicVal ℓ Pt t (ofAtomicVal ℓ Pt t y) = y :=
  cast_inj_eq_local (mapTy_ιSort_denote ℓ Pt t) (cast_toVal_ιSort ℓ Pt t (ofAtomicVal ℓ Pt t y))

private theorem castDen_toAtomicVal_eq_local {ℓ : ℕ} {t₁ : Ty (e2eSig ℓ)} {t₂ : Ty (atomicSig ℓ X25519Pt)}
    (ht : mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort t₁ = t₂) (hD : t₂.denote =
      t₁.denote) (x : t₁.denote) :
    cast hD (castDen ht (toAtomicVal ℓ X25519Pt t₁ x)) = x := by
  cases ht
  rw [Subsingleton.elim hD (mapTy_ιSort_denote ℓ X25519Pt t₁)]
  exact cast_toVal_ιSort ℓ X25519Pt t₁ x

private theorem fLeftOp_h_local (ℓ : ℕ) :
    ∀ (o : (e2eAdapterOps ℓ x25519DecT x25519EncT).Op) (ho : IsPureLeftOp ℓ o),
      (adapterOpsHom ℓ x25519DecT x25519EncT).fOp o =
        Sum.inl (match o, ho with | .inl p, _ => ιPureOp p | .inr _, ho => False.elim ho) := by
  rintro (p | _) ho
  · cases p <;> first | exact False.elim ho | rfl
  · exact False.elim ho

private theorem toDen_ofDen_aux_local (ℓ : ℕ) (b : (e2eSig ℓ).Base) (y : (atomicSig ℓ X25519Pt).den (ιSort b)) :
    toDen ℓ X25519Pt b (cast (mapTy_ιSort_denote ℓ X25519Pt (.base b)) y) = y :=
  cast_inj_eq_local (mapTy_ιSort_denote ℓ X25519Pt (.base b))
    (cast_toVal_ιSort ℓ X25519Pt (.base b) (cast (mapTy_ιSort_denote ℓ X25519Pt (.base b)) y))

private theorem modelAdapterTbl_post_isInl_local (S : Setup) (ℓ : ℕ) :
    Computational.Proofs.WordRAM.Compile.LiftOpsOn.TblPostOps IsInlOp (modelAdapterTbl (BhG S ℓ) (adapterBaseMP ℓ)) :=
  tblPostOps_of_opFree fun o _ he => by
    rcases o with _ | o₂
    · simp [modelAdapterTbl, adapterTbl, OpQTbl.sum, OpQTbl.none'] at he
    · cases o₂ <;> cases he <;> rfl

private noncomputable def liftAdapterWrap (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ X25519Pt))} {t : Ty (atomicSig ℓ X25519Pt)}
    (c : Comp (atomicAdapterOps ℓ x25519DecT x25519EncT) (e2eBhAdapterIface S ℓ X25519Pt) Γ t) :
    Comp (atomicAdapterOps ℓ x25519DecT x25519EncT) (adapterCompileIfaceR S ℓ w hw0) Γ t :=
  Comp.inlR (withOpQ (e2eBhAdapterIfaceR S ℓ X25519Pt w hw0)
      (modelE ℓ X25519Pt (BhG S ℓ)) (modelAdapterTbl (BhG S ℓ) (adapterBaseMP ℓ)) (noStbl _))
    (adapterRest ℓ X25519Pt (BhG S ℓ))
    (liftC (e2eBhAdapterIfaceR S ℓ X25519Pt w hw0)
      (modelE ℓ X25519Pt (BhG S ℓ)) (modelAdapterTbl (BhG S ℓ) (adapterBaseMP ℓ))
      (noStbl _) (reSampC (I := e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0) c))

private theorem liftRestC_isInlOp (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ X25519Pt))} {t : Ty (atomicSig ℓ X25519Pt)}
    (c : Comp (atomicAdapterOps ℓ x25519DecT x25519EncT) (e2eBhAdapterIface S ℓ X25519Pt) Γ t) :
    CompOps IsInlOp (liftAdapterWrap S ℓ w hw0 c) :=
  (compOps_inlR _ _ _).2 (compOps_liftC_of_untabled (modelAdapterTbl_post_isInl_local S ℓ)
    (fun o hNone => by
      rcases o with _ | o₂
      · trivial
      · cases o₂ <;> simp [modelAdapterTbl, adapterTbl,
          Computational.Proofs.ReductionDsl.OpQuerySess.curveTbl, OpQTbl.sum] at hNone) _)

private noncomputable def cliHop1KeygenPipeline (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) : SimplePipeline where
  S₁ := e2eSig ℓ; S₂ := atomicSig ℓ X25519Pt
  O₁ := e2eAdapterOps ℓ x25519DecT x25519EncT; O₂ := atomicPureOps ℓ X25519Pt
  O₃ := _root_.ReductionDsl.atomicCurveCheckOps ℓ x25519DecT x25519EncT
  ι := _; T := unifSpec + BhG S ℓ; ι' := _; To := unifSpec + (MPrimG ℓ X25519Pt + BhG S ℓ)
  I₁ := e2eAdapterIface S ℓ BHDRCtlQuery.startDR; I₂ := e2eBhAdapterIface S ℓ X25519Pt
  H := adapterOpsHom ℓ x25519DecT x25519EncT; HI := adapterIfaceHom S ℓ X25519Pt
  PLeft := IsPureLeftOp ℓ
  fLeftOp := fun o ho => match o, ho with | .inl p, _ => ιPureOp p | .inr _, ho => False.elim ho
  hLeftOp := fLeftOp_h_local ℓ
  ofDen := fun b y => cast (mapTy_ιSort_denote ℓ X25519Pt (.base b)) y
  ofDen_toDen := fun b x => cast_toVal_ιSort ℓ X25519Pt (.base b) x
  toDen_ofDen := toDen_ofDen_aux_local ℓ
  fS := atomicSampFn ℓ X25519Pt w hw0; Emb := modelE ℓ X25519Pt (BhG S ℓ)
  tbl := modelAdapterTbl (BhG S ℓ) (adapterBaseMP ℓ); stbl := noStbl (e2eBhAdapterIfaceR S ℓ X25519Pt w hw0)
  Rt := adapterRest ℓ X25519Pt (BhG S ℓ)
  hTblNone := fun o ho => by rcases o with _ | _ <;> [rfl; exact nomatch ho]
  hPostInl := fun c => liftRestC_isInlOp S ℓ w hw0 c

private noncomputable def liftAdapterPureC (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ X25519Pt))} {t : Ty (atomicSig ℓ X25519Pt)}
    (c : Comp (atomicAdapterOps ℓ x25519DecT x25519EncT) (e2eBhAdapterIface S ℓ X25519Pt) Γ t) :
    Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w hw0) Γ t :=
  compUnInl (liftAdapterWrap S ℓ w hw0 c) (liftRestC_isInlOp S ℓ w hw0 c)

/-- Full 5-stage lowering from `e2eAdapterOps` / `e2eAdapterIface` into
`atomicPureOps` / `adapterCompileIfaceR`. -/
noncomputable def fullLiftC (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT) (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) Γ t) :
    Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w hw0)
      (Γ.map (mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort))
      (mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort t) :=
  liftAdapterPureC S ℓ w hw0 (mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt) c)

theorem valFitsW_toAtomicVal_iff (ℓ w : ℕ) (t : Ty (e2eSig ℓ)) (x : t.denote) :
    ValFitsW w (@sEnc (atomicSig ℓ X25519Pt) _)
      (mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort t) (toAtomicVal ℓ X25519Pt t x) ↔
    ValFitsW w (e2eEnc ℓ) t x :=
  (cliHop1KeygenPipeline ⟨0, 0, 0, 0, 0, 0⟩ ℓ 64 (by decide)).valFitsW_toVal_iff
    (w := w) (enc₁ := e2eEnc ℓ) (enc₂ := @sEnc (atomicSig ℓ X25519Pt) _) (fun _ _ => rfl) t x

private theorem ty_io_toAtomicVal_local (ℓ : ℕ) :
    ∀ (t : Ty (e2eSig ℓ)) (x : t.denote),
      (mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort t).io (toAtomicVal ℓ X25519Pt t x) = t.io x
  | .base b₀, _ => by cases b₀ <;> rfl
  | .unit, _ | .bool, _ | .nat, _ | .tbl _, _ | .opt _, none => rfl
  | .opt t, some a => congrArg (1 + ·) (ty_io_toAtomicVal_local ℓ t a)
  | .prod t u, (a, b) =>
    congrArg₂ (fun x y => 1 + x + y) (ty_io_toAtomicVal_local ℓ t a) (ty_io_toAtomicVal_local ℓ u b)
  | .sum t _, .inl a => congrArg (1 + ·) (ty_io_toAtomicVal_local ℓ t a)
  | .sum _ u, .inr b => congrArg (1 + ·) (ty_io_toAtomicVal_local ℓ u b)
  | .list t, xs => by
      dsimp only [mapTy, toAtomicVal, toVal, Ty.io]
      rw [List.map_map]
      exact congrArg (fun l => 1 + l.sum) (List.map_congr_left fun a _ => ty_io_toAtomicVal_local ℓ t a)

private theorem ty_io_castDen_local {S₀ : Sig} {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (x : t₁.denote) :
    t₂.io (castDen h x) = t₁.io x := by
      cases h
      rfl

theorem pureOp_ioW_eq (ℓ : ℕ) (p : E2EPureOp) (x : ((e2ePureOps ℓ).dom p).denote) :
    (atomicPureOps ℓ X25519Pt).ioW (ιPureOp p)
      (castDen (pureOp_dom_eq ℓ X25519Pt p) (toAtomicVal ℓ X25519Pt _ x)) =
    (e2ePureOps ℓ).ioW p x := by
  let x' := castDen (pureOp_dom_eq ℓ X25519Pt p) (toAtomicVal ℓ X25519Pt _ x)
  change ((atomicPureOps ℓ X25519Pt).dom (ιPureOp p)).io x' +
    ((atomicPureOps ℓ X25519Pt).cod (ιPureOp p)).io ((atomicPureOps ℓ X25519Pt).eval (ιPureOp p) x') = _
  rw [pureOp_eval_eq ℓ X25519Pt p x]
  dsimp only [x']
  rw [ty_io_castDen_local, ty_io_toAtomicVal_local, ty_io_castDen_local, ty_io_toAtomicVal_local]
  rfl

private theorem pipeline_hIoW_local (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    (o : (cliHop1KeygenPipeline S ℓ w hw0).O₁.Op) (ho : (cliHop1KeygenPipeline S ℓ w hw0).PLeft o)
    (x : ((cliHop1KeygenPipeline S ℓ w hw0).O₁.dom o).denote) :
    (cliHop1KeygenPipeline S ℓ w hw0).O₂.ioW ((cliHop1KeygenPipeline S ℓ w hw0).fLeftOp o ho)
      (castDen ((cliHop1KeygenPipeline S ℓ w hw0).leftOp_dom_eq o ho)
        (toVal (cliHop1KeygenPipeline S ℓ w hw0).H.fSort (cliHop1KeygenPipeline S ℓ w hw0).H.toDen _ x)) =
    (cliHop1KeygenPipeline S ℓ w hw0).O₁.ioW o x :=
  match o, ho with
  | .inl p, _ => pureOp_ioW_eq ℓ p x
  | .inr _, ho => False.elim ho

private theorem pipeline_hOpW_local (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    (wq : ∀ g : (adapterCompileIfaceR S ℓ w hw0).Tag, ((adapterCompileIfaceR S ℓ w hw0).dom g).denote → ℕ)
    (o : (cliHop1KeygenPipeline S ℓ w hw0).O₁.Op) (ho : (cliHop1KeygenPipeline S ℓ w hw0).PLeft o)
    (x : ((cliHop1KeygenPipeline S ℓ w hw0).O₁.dom o).denote) :
    (SiteD.ofSize 1600 1600 (compSz ℓ X25519Pt w) (fun _ _ => 6) wq).f
      ((cliHop1KeygenPipeline S ℓ w hw0).fLeftOp o ho)
      (castDen ((cliHop1KeygenPipeline S ℓ w hw0).leftOp_dom_eq o ho)
        (toVal (cliHop1KeygenPipeline S ℓ w hw0).H.fSort (cliHop1KeygenPipeline S ℓ w hw0).H.toDen _ x)) =
    e2eOpWeight ℓ w o x :=
  match o, ho with
  | .inl _, _ => rfl
  | .inr _, ho => False.elim ho

@[expose] def toAtTag : E2EAdapterTag → _root_.ReductionDsl.E2EAdapterTag
  | .ki => .ki | .ctl => .ctl | .tr => .tr | .ch => .ch | .dl => .dl | .ij => .ij | .cr => .cr

@[expose] def toCompTag (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (g : E2EAdapterTag) :
    (adapterCompileIfaceR S ℓ w hw0).Tag := .inl (.inr (.inr (toAtTag g)))

theorem toCompTag_dom_eq (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (g : E2EAdapterTag) :
    mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort ((e2eAdapterIface S ℓ BHDRCtlQuery.startDR).dom g) =
    (adapterCompileIfaceR S ℓ w hw0).dom (toCompTag S ℓ w hw0 g) := by cases g <;> rfl

theorem toCompTag_cod_eq (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (g : E2EAdapterTag) :
    mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort ((e2eAdapterIface S ℓ BHDRCtlQuery.startDR).cod g) =
    (adapterCompileIfaceR S ℓ w hw0).cod (toCompTag S ℓ w hw0 g) := by cases g <;> rfl

@[expose] noncomputable def e2eAnsPred (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (adapterCompileIfaceR S ℓ w hw0)) : AnsPred (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) :=
  fun g x y => A (toCompTag S ℓ w hw0 g)
    (castDen (toCompTag_dom_eq S ℓ w hw0 g) (toAtomicVal ℓ X25519Pt _ x))
    (castDen (toCompTag_cod_eq S ℓ w hw0 g) (toAtomicVal ℓ X25519Pt _ y))

@[expose] noncomputable def e2eQDom (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    (Q : ∀ g : (adapterCompileIfaceR S ℓ w hw0).Tag, ((adapterCompileIfaceR S ℓ w hw0).dom g).denote → Prop) :
    ∀ g : E2EAdapterTag, ((e2eAdapterIface S ℓ BHDRCtlQuery.startDR).dom g).denote → Prop :=
  fun g x => Q (toCompTag S ℓ w hw0 g) (castDen (toCompTag_dom_eq S ℓ w hw0 g) (toAtomicVal ℓ X25519Pt _ x))

@[expose] noncomputable def e2eSiteD (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    (wq : (g : (adapterCompileIfaceR S ℓ w hw0).Tag) → ((adapterCompileIfaceR S ℓ w hw0).dom g).denote → ℕ) :
    SiteD (e2eAdapterOps ℓ x25519DecT x25519EncT) (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) where
  f := e2eOpWeight ℓ w; s := fun _ _ => 6
  q := fun g x => wq (toCompTag S ℓ w hw0 g) (castDen (toCompTag_dom_eq S ℓ w hw0 g) (toAtomicVal ℓ X25519Pt _ x))

theorem e2eAnsPred_ki_iff (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (A : AnsPred (adapterCompileIfaceR S ℓ w hw0)) (x y) :
    e2eAnsPred S ℓ w hw0 A .ki x y ↔ A (.inl (.inr (.inr .ki))) x y :=
  iff_of_eq (congrArg₂ (A (.inl (.inr (.inr .ki)))) (castDen_toAtomicVal_eq_local
    (toCompTag_dom_eq S ℓ w hw0 .ki) rfl x) (castDen_toAtomicVal_eq_local (toCompTag_cod_eq S ℓ w hw0 .ki) rfl y))
theorem e2eAnsPred_ctl_iff (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (A : AnsPred (adapterCompileIfaceR S ℓ w hw0)) (x y) :
    e2eAnsPred S ℓ w hw0 A .ctl x y ↔ A (.inl (.inr (.inr .ctl))) x y :=
  iff_of_eq (congrArg₂ (A (.inl (.inr (.inr .ctl)))) (castDen_toAtomicVal_eq_local
    (toCompTag_dom_eq S ℓ w hw0 .ctl) rfl x) (castDen_toAtomicVal_eq_local (toCompTag_cod_eq S ℓ w hw0 .ctl) rfl y))
theorem e2eAnsPred_tr_iff (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (A : AnsPred (adapterCompileIfaceR S ℓ w hw0)) (x y) :
    e2eAnsPred S ℓ w hw0 A .tr x y ↔ A (.inl (.inr (.inr .tr))) x y :=
  iff_of_eq (congrArg₂ (A (.inl (.inr (.inr .tr)))) (castDen_toAtomicVal_eq_local
    (toCompTag_dom_eq S ℓ w hw0 .tr) rfl x) (castDen_toAtomicVal_eq_local (toCompTag_cod_eq S ℓ w hw0 .tr) rfl y))
theorem e2eAnsPred_ch_iff (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (A : AnsPred (adapterCompileIfaceR S ℓ w hw0)) (x y) :
    e2eAnsPred S ℓ w hw0 A .ch x y ↔ A (.inl (.inr (.inr .ch))) x y :=
  iff_of_eq (congrArg₂ (A (.inl (.inr (.inr .ch)))) (castDen_toAtomicVal_eq_local
    (toCompTag_dom_eq S ℓ w hw0 .ch) rfl x) (castDen_toAtomicVal_eq_local (toCompTag_cod_eq S ℓ w hw0 .ch) rfl y))
theorem e2eAnsPred_dl_iff (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (A : AnsPred (adapterCompileIfaceR S ℓ w hw0)) (x y) :
    e2eAnsPred S ℓ w hw0 A .dl x y ↔ A (.inl (.inr (.inr .dl))) x y :=
  iff_of_eq (congrArg₂ (A (.inl (.inr (.inr .dl)))) (castDen_toAtomicVal_eq_local
    (toCompTag_dom_eq S ℓ w hw0 .dl) rfl x) (castDen_toAtomicVal_eq_local (toCompTag_cod_eq S ℓ w hw0 .dl) rfl y))
theorem e2eAnsPred_ij_iff (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (A : AnsPred (adapterCompileIfaceR S ℓ w hw0)) (x y) :
    e2eAnsPred S ℓ w hw0 A .ij x y ↔ A (.inl (.inr (.inr .ij))) x y :=
  iff_of_eq (congrArg₂ (A (.inl (.inr (.inr .ij)))) (castDen_toAtomicVal_eq_local
    (toCompTag_dom_eq S ℓ w hw0 .ij) rfl x) (castDen_toAtomicVal_eq_local (toCompTag_cod_eq S ℓ w hw0 .ij) rfl y))
theorem e2eAnsPred_cr_iff (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (A : AnsPred (adapterCompileIfaceR S ℓ w hw0)) (x y) :
    e2eAnsPred S ℓ w hw0 A .cr x y ↔ A (.inl (.inr (.inr .cr))) x y :=
  iff_of_eq (congrArg₂ (A (.inl (.inr (.inr .cr)))) (castDen_toAtomicVal_eq_local
    (toCompTag_dom_eq S ℓ w hw0 .cr) rfl x) (castDen_toAtomicVal_eq_local (toCompTag_cod_eq S ℓ w hw0 .cr) rfl y))

theorem e2eQDom_ki_iff (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (Q) (x) : e2eQDom S ℓ w hw0 Q .ki x ↔
    Q (.inl (.inr (.inr .ki))) x :=
  iff_of_eq (congrArg (Q (.inl (.inr (.inr .ki)))) (castDen_toAtomicVal_eq_local
    (toCompTag_dom_eq S ℓ w hw0 .ki) rfl x))
theorem e2eQDom_ctl_iff (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (Q) (x) : e2eQDom S ℓ w hw0 Q .ctl x ↔
    Q (.inl (.inr (.inr .ctl))) x :=
  iff_of_eq (congrArg (Q (.inl (.inr (.inr .ctl)))) (castDen_toAtomicVal_eq_local
    (toCompTag_dom_eq S ℓ w hw0 .ctl) rfl x))
theorem e2eQDom_tr_iff (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (Q) (x) : e2eQDom S ℓ w hw0 Q .tr x ↔
    Q (.inl (.inr (.inr .tr))) x :=
  iff_of_eq (congrArg (Q (.inl (.inr (.inr .tr)))) (castDen_toAtomicVal_eq_local
    (toCompTag_dom_eq S ℓ w hw0 .tr) rfl x))
theorem e2eQDom_ch_iff (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (Q) (x) : e2eQDom S ℓ w hw0 Q .ch x ↔
    Q (.inl (.inr (.inr .ch))) x :=
  iff_of_eq (congrArg (Q (.inl (.inr (.inr .ch)))) (castDen_toAtomicVal_eq_local
    (toCompTag_dom_eq S ℓ w hw0 .ch) rfl x))
theorem e2eQDom_dl_iff (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (Q) (x) : e2eQDom S ℓ w hw0 Q .dl x ↔
    Q (.inl (.inr (.inr .dl))) x :=
  iff_of_eq (congrArg (Q (.inl (.inr (.inr .dl)))) (castDen_toAtomicVal_eq_local
    (toCompTag_dom_eq S ℓ w hw0 .dl) rfl x))
theorem e2eQDom_ij_iff (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (Q) (x) : e2eQDom S ℓ w hw0 Q .ij x ↔
    Q (.inl (.inr (.inr .ij))) x :=
  iff_of_eq (congrArg (Q (.inl (.inr (.inr .ij)))) (castDen_toAtomicVal_eq_local
    (toCompTag_dom_eq S ℓ w hw0 .ij) rfl x))
theorem e2eQDom_cr_iff (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (Q) (x) : e2eQDom S ℓ w hw0 Q .cr x ↔
    Q (.inl (.inr (.inr .cr))) x :=
  iff_of_eq (congrArg (Q (.inl (.inr (.inr .cr)))) (castDen_toAtomicVal_eq_local
    (toCompTag_dom_eq S ℓ w hw0 .cr) rfl x))

theorem e2eSiteD_ki_eq (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (wq) (x) : (e2eSiteD S ℓ w hw0 wq).q .ki x =
    wq (.inl (.inr (.inr .ki))) x :=
  congrArg (wq (.inl (.inr (.inr .ki)))) (castDen_toAtomicVal_eq_local (toCompTag_dom_eq S ℓ w hw0 .ki) rfl x)
theorem e2eSiteD_ctl_eq (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (wq) (x) : (e2eSiteD S ℓ w hw0 wq).q .ctl x =
    wq (.inl (.inr (.inr .ctl))) x :=
  congrArg (wq (.inl (.inr (.inr .ctl)))) (castDen_toAtomicVal_eq_local (toCompTag_dom_eq S ℓ w hw0 .ctl) rfl x)
theorem e2eSiteD_tr_eq (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (wq) (x) : (e2eSiteD S ℓ w hw0 wq).q .tr x =
    wq (.inl (.inr (.inr .tr))) x :=
  congrArg (wq (.inl (.inr (.inr .tr)))) (castDen_toAtomicVal_eq_local (toCompTag_dom_eq S ℓ w hw0 .tr) rfl x)
theorem e2eSiteD_ch_eq (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (wq) (x) : (e2eSiteD S ℓ w hw0 wq).q .ch x =
    wq (.inl (.inr (.inr .ch))) x :=
  congrArg (wq (.inl (.inr (.inr .ch)))) (castDen_toAtomicVal_eq_local (toCompTag_dom_eq S ℓ w hw0 .ch) rfl x)
theorem e2eSiteD_dl_eq (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (wq) (x) : (e2eSiteD S ℓ w hw0 wq).q .dl x =
    wq (.inl (.inr (.inr .dl))) x :=
  congrArg (wq (.inl (.inr (.inr .dl)))) (castDen_toAtomicVal_eq_local (toCompTag_dom_eq S ℓ w hw0 .dl) rfl x)
theorem e2eSiteD_ij_eq (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (wq) (x) : (e2eSiteD S ℓ w hw0 wq).q .ij x =
    wq (.inl (.inr (.inr .ij))) x :=
  congrArg (wq (.inl (.inr (.inr .ij)))) (castDen_toAtomicVal_eq_local (toCompTag_dom_eq S ℓ w hw0 .ij) rfl x)
theorem e2eSiteD_cr_eq (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (wq) (x) : (e2eSiteD S ℓ w hw0 wq).q .cr x =
    wq (.inl (.inr (.inr .cr))) x :=
  congrArg (wq (.inl (.inr (.inr .cr)))) (castDen_toAtomicVal_eq_local (toCompTag_dom_eq S ℓ w hw0 .cr) rfl x)

@[expose] def clampSatGq {S : Setup} {ℓ : ℕ} (w : ℕ) : (BhCliGA S ℓ).Domain → (BhCliGA S ℓ).Domain
  | .inl q => .inl q
  | .inr ⟨i, sq⟩ => .inr ⟨min i (2 ^ (w - 2)), sq⟩

theorem qenc_sat_eq_toAtomicVal (S : Setup) (ℓ w : ℕ) (gq : (BhCliGA S ℓ).Domain) :
    (e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq =
      toAtomicVal ℓ X25519Pt (e2eAdapterCodec S ℓ bhCtlUnStart).Q
        ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)) := by
  have hsat : (e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq =
      (e2eBhAdapterCodec S ℓ X25519Pt).qenc (clampSatGq w gq) := by cases gq <;> rfl
  have h0 := (adapterCodecHom S ℓ X25519Pt).qenc_eq (clampSatGq w gq)
  rw [Subsingleton.elim (adapterCodecHom S ℓ X25519Pt).Q_eq rfl] at h0
  exact hsat.trans h0

theorem rdec_sat_toAtomicVal (S : Setup) (ℓ w : ℕ) (gq : (BhCliGA S ℓ).Domain)
    (r : (e2eAdapterCodec S ℓ bhCtlUnStart).R.denote) :
    (e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq (toAtomicVal ℓ X25519Pt (e2eAdapterCodec S ℓ bhCtlUnStart).R r) =
    (e2eAdapterCodec S ℓ bhCtlUnStart).rdec gq r := by
  have h0 := (adapterCodecHom S ℓ X25519Pt).rdec_eq gq r
  rw [Subsingleton.elim (adapterCodecHom S ℓ X25519Pt).R_eq rfl] at h0
  exact h0

theorem pSatKeygen_init_eq_fullLiftC (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ) (hw0 : 0 < w) :
    (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).init =
      fullLiftC S ℓ w hw0 (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).init := by rfl

theorem pSatKeygen_handle_eq_fullLiftC (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ) (hw0 : 0 < w) :
    (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).handle =
      fullLiftC S ℓ w hw0 (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle := by
  have hAt : (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT).handle =
      mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt)
        (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle := by
    dsimp only [cliAdapterHop1KeygenAtomic, mapCostedReduction]
    exact castCompCtx_eq_self_local _ _ _
  change liftAdapterPureC S ℓ w hw0 (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT).handle = _
  rw [hAt]
  rfl

theorem pSatKeygen_finish_eq_fullLiftC (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ) (hw0 : 0 < w) :
    (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).finish =
      fullLiftC S ℓ w hw0 (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).finish := by rfl

end PureDefs

/-! ## §2. `.sample`-Aware `SimpleCompWithSamp` & `fullLiftC` Transfer Layer -/

section SampleAwareTransfer

private theorem qFree_of_untabled_local {S₀ : Sig} {O : Ops S₀} {P : O.Op → Prop}
    {ι' : Type} {T' : OracleSpec ι'} {tbl : OpQTbl O T'}
    (htbl : ∀ o, P o → (tbl o).isSome = false) {Γ : List (Ty S₀)} {t : Ty S₀} {e : Expr O Γ t} (he : ExprOps P e) :
    qFree tbl e = true := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ ih => simp [qFree, htbl o he.1, ih he.2]
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih he
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
  | letE _ _ ih1 ih2 => simp [qFree, ih1 he.1, ih2 he.2]
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 => simp [qFree, ih1 he.1, ih2 he.2.1, ih3 he.2.2]

private theorem liftE_eq_ret_of_qFree_local {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S₀ T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') {Γ : List (Ty S₀)} {t : Ty S₀} {e : Expr O Γ t} (hq : qFree tbl e = true) :
    liftE I Emb tbl stbl e = .ret e := by
  cases e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a =>
      have ho : (tbl o).isSome = false := by
        simp only [qFree, Bool.and_eq_true, Bool.not_eq_true'] at hq
        exact hq.1
      simp [liftE, ho, guardQ, hq]
  | _ => simp [liftE, guardQ, hq]

private theorem compUnInl_congr_local {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {t : Ty S₀} {c₁ c₂ : Comp (Ops.sum O₁ O₂) I Γ t} (hc : c₁ = c₂)
    (h₁ : CompOps IsInlOp c₁) (h₂ : CompOps IsInlOp c₂) : compUnInl c₁ h₁ = compUnInl c₂ h₂ := by
  subst hc
  rfl

private theorem qFree_modelAdapterTbl_local {S : Setup} {ℓ : ℕ}
    {Γ : List (Ty (atomicSig ℓ X25519Pt))} {t : Ty (atomicSig ℓ X25519Pt)}
    (e : Expr (atomicAdapterOps ℓ x25519DecT x25519EncT) Γ t) (he : ExprOps IsInlOp e) :
    qFree (modelAdapterTbl (BhG S ℓ) (adapterBaseMP ℓ)) e = true :=
  qFree_of_untabled_local (by rintro (_ | _) h <;> [rfl; exact nomatch h]) he

private theorem liftAdapterPureC_castComp_local (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ X25519Pt))} {t₁ t₂ : Ty (atomicSig ℓ X25519Pt)} (ht : t₁ = t₂)
    (c : Comp (atomicAdapterOps ℓ x25519DecT x25519EncT) (e2eBhAdapterIface S ℓ X25519Pt) Γ t₁) :
    liftAdapterPureC S ℓ w hw0 (castComp ht c) = castComp ht (liftAdapterPureC S ℓ w hw0 c) := by
  cases ht
  rfl

private theorem liftAdapterPureC_ret_local (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ X25519Pt))} {t : Ty (atomicSig ℓ X25519Pt)}
    (e : Expr (atomicAdapterOps ℓ x25519DecT x25519EncT) Γ t) (he : ExprOps IsInlOp e) :
    liftAdapterPureC S ℓ w hw0 (.ret e) = .ret (exprUnInl e he) := by
  have hstep : liftAdapterWrap S ℓ w hw0 (.ret e) =
      (Comp.ret e : Comp (atomicAdapterOps ℓ x25519DecT x25519EncT) (adapterCompileIfaceR S ℓ w hw0) Γ t) := by
    dsimp only [liftAdapterWrap, reSampC, liftC]
    rw [liftE_eq_ret_of_qFree_local _ _ _ _ (qFree_modelAdapterTbl_local (S := S) e he)]
    rfl
  exact compUnInl_congr_local hstep _ he

private theorem liftAdapterPureC_query_local (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ X25519Pt))} (g : _root_.ReductionDsl.E2EAdapterTag)
    (e : Expr (atomicAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2eBhAdapterIface S ℓ X25519Pt).dom g))
      (he : ExprOps IsInlOp e) :
    liftAdapterPureC S ℓ w hw0 (.query g e) =
      Comp.query (I := adapterCompileIfaceR S ℓ w hw0) (.inl (.inr (.inr g))) (exprUnInl e he) := by
  have hstep : liftAdapterWrap S ℓ w hw0 (.query g e) =
      Comp.query (O := atomicAdapterOps ℓ (adapterBaseMP ℓ).sp.decT (adapterBaseMP ℓ).sp.encT)
        (I := adapterCompileIfaceR S ℓ w hw0) (.inl (.inr (.inr g)))
        (show Expr (atomicAdapterOps ℓ (adapterBaseMP ℓ).sp.decT (adapterBaseMP ℓ).sp.encT) Γ _ from e) := by
    dsimp only [liftAdapterWrap, reSampC, liftC]
    exact congrArg (Comp.inlR _ _) (ite_eq_left (qFree_modelAdapterTbl_local (S := S) e he))
  exact compUnInl_congr_local hstep (liftRestC_isInlOp S ℓ w hw0 (.query g e)) he

private theorem liftAdapterPureC_sample_local (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ X25519Pt))} (s : (e2eBhAdapterIface S ℓ X25519Pt).smp.Samp)
    (e : Expr (atomicAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2eBhAdapterIface S ℓ X25519Pt).smp.sDom s))
      (he : ExprOps IsInlOp e) :
    liftAdapterPureC S ℓ w hw0 (.sample s e) =
      Comp.sample (I := adapterCompileIfaceR S ℓ w hw0) s (exprUnInl e he) := by
  have hstep : liftAdapterWrap S ℓ w hw0 (.sample s e) =
      Comp.sample (O := atomicAdapterOps ℓ (adapterBaseMP ℓ).sp.decT (adapterBaseMP ℓ).sp.encT)
        (I := adapterCompileIfaceR S ℓ w hw0) s
        (show Expr (atomicAdapterOps ℓ (adapterBaseMP ℓ).sp.decT (adapterBaseMP ℓ).sp.encT) Γ _ from e) := by
    dsimp only [liftAdapterWrap, reSampC, liftC, noStbl]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceDIte]
    exact congrArg (Comp.inlR _ _) (ite_eq_left (qFree_modelAdapterTbl_local (S := S) e he))
  exact compUnInl_congr_local hstep (liftRestC_isInlOp S ℓ w hw0 (.sample s e)) he

private theorem liftAdapterPureC_ite_local (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ X25519Pt))} {t : Ty (atomicSig ℓ X25519Pt)}
    (b : Expr (atomicAdapterOps ℓ x25519DecT x25519EncT) Γ .bool) (hb : ExprOps IsInlOp b)
    (c d : Comp (atomicAdapterOps ℓ x25519DecT x25519EncT) (e2eBhAdapterIface S ℓ X25519Pt) Γ t) :
    liftAdapterPureC S ℓ w hw0 (.ite b c d) =
      .ite (exprUnInl b hb) (liftAdapterPureC S ℓ w hw0 c) (liftAdapterPureC S ℓ w hw0 d) :=
  compUnInl_congr_local (c₂ := .ite b (liftAdapterWrap S ℓ w hw0 c) (liftAdapterWrap S ℓ w hw0 d))
    (by dsimp only [liftAdapterWrap, reSampC, liftC]; simp only [qFree_modelAdapterTbl_local (S := S) b hb, ↓reduceIte]; rfl)
    (liftRestC_isInlOp S ℓ w hw0 (.ite b c d)) ⟨hb, liftRestC_isInlOp S ℓ w hw0 c, liftRestC_isInlOp S ℓ w hw0 d⟩

private theorem liftAdapterPureC_caseOpt_local (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ X25519Pt))} {u t : Ty (atomicSig ℓ X25519Pt)}
    (e : Expr (atomicAdapterOps ℓ x25519DecT x25519EncT) Γ (.opt u)) (he : ExprOps IsInlOp e)
    (n : Comp (atomicAdapterOps ℓ x25519DecT x25519EncT) (e2eBhAdapterIface S ℓ X25519Pt) Γ t)
    (s : Comp (atomicAdapterOps ℓ x25519DecT x25519EncT) (e2eBhAdapterIface S ℓ X25519Pt) (u :: Γ) t) :
    liftAdapterPureC S ℓ w hw0 (.caseOpt e n s) =
      .caseOpt (exprUnInl e he) (liftAdapterPureC S ℓ w hw0 n) (liftAdapterPureC S ℓ w hw0 s) :=
  compUnInl_congr_local (c₂ := .caseOpt e (liftAdapterWrap S ℓ w hw0 n) (liftAdapterWrap S ℓ w hw0 s))
    (by dsimp only [liftAdapterWrap, reSampC, liftC]; simp only [qFree_modelAdapterTbl_local (S := S) e he, ↓reduceIte]; rfl)
    (liftRestC_isInlOp S ℓ w hw0 (.caseOpt e n s)) ⟨he, liftRestC_isInlOp S ℓ w hw0 n, liftRestC_isInlOp S ℓ w hw0 s⟩

private theorem liftAdapterPureC_caseSum_local (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ X25519Pt))} {u₁ u₂ t : Ty (atomicSig ℓ X25519Pt)}
    (e : Expr (atomicAdapterOps ℓ x25519DecT x25519EncT) Γ (.sum u₁ u₂)) (he : ExprOps IsInlOp e)
    (l : Comp (atomicAdapterOps ℓ x25519DecT x25519EncT) (e2eBhAdapterIface S ℓ X25519Pt) (u₁ :: Γ) t)
    (r : Comp (atomicAdapterOps ℓ x25519DecT x25519EncT) (e2eBhAdapterIface S ℓ X25519Pt) (u₂ :: Γ) t) :
    liftAdapterPureC S ℓ w hw0 (.caseSum e l r) =
      .caseSum (exprUnInl e he) (liftAdapterPureC S ℓ w hw0 l) (liftAdapterPureC S ℓ w hw0 r) :=
  compUnInl_congr_local (c₂ := .caseSum e (liftAdapterWrap S ℓ w hw0 l) (liftAdapterWrap S ℓ w hw0 r))
    (by dsimp only [liftAdapterWrap, reSampC, liftC]; simp only [qFree_modelAdapterTbl_local (S := S) e he, ↓reduceIte]; rfl)
    (liftRestC_isInlOp S ℓ w hw0 (.caseSum e l r)) ⟨he, liftRestC_isInlOp S ℓ w hw0 l, liftRestC_isInlOp S ℓ w hw0 r⟩

private theorem exprOps_isInlOp_castExpr_local {S₀ : Sig} {O₁ O₂ : Ops S₀}
    {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (ht : t₁ = t₂) (e : Expr (Ops.sum O₁ O₂) Γ t₁) :
    ExprOps IsInlOp (castExpr ht e) ↔ ExprOps IsInlOp e := by
      cases ht
      exact Iff.rfl

private theorem mapExpr_isInlOp_local {ℓ : ℕ} {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ t) (he : ExprOps (IsPureLeftOp ℓ) e) :
    ExprOps IsInlOp (mapExpr (adapterOpsHom ℓ x25519DecT x25519EncT) e) := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op o _ ih =>
      refine (exprOps_isInlOp_castExpr_local _ _).2 ⟨?_, (exprOps_isInlOp_castExpr_local _ _).2 (ih he.2)⟩
      exact match o, he.1 with | .inl p, _ => by cases p <;> trivial | .inr _, h => nomatch h
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih he
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
  | letE _ _ ih1 ih2 => exact ⟨ih1 he.1, ih2 he.2⟩
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 => exact ⟨ih1 he.1, ih2 he.2.1, ih3 he.2.2⟩

private theorem exprUnInl_castExpr_local {S₀ : Sig} {O₁ O₂ : Ops S₀} {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀}
    (ht : t₁ = t₂) (e : Expr (Ops.sum O₁ O₂) Γ t₁) (he : ExprOps IsInlOp (castExpr ht e)) :
    exprUnInl (castExpr ht e) he = castExpr ht (exprUnInl e ((exprOps_isInlOp_castExpr_local ht e).1 he)) := by
  cases ht
  rfl

private theorem exprFitsW_castExpr_local {S₀ : Sig} {O : Ops S₀} {w : ℕ}
    {enc : (b : S₀.Base) → S₀.den b → List Bool} {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀}
    (ht : t₁ = t₂) (e : Expr O Γ t₁) (ρ : Env Γ) : exprFitsW w enc (castExpr ht e) ρ ↔ exprFitsW w enc e ρ := by
  cases ht
  exact Iff.rfl

private theorem exprWork_castExpr_local {S₀ : Sig} {O : Ops S₀} {f : (o : O.Op) → (O.dom o).denote → ℕ}
    {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (ht : t₁ = t₂) (e : Expr O Γ t₁) (ρ : Env Γ) :
    exprWork f (castExpr ht e) ρ = exprWork f e ρ := by
      cases ht
      rfl

private theorem option_elim_map_eq_local {α β γ : Type} {f : α → β} {o : Option α} {o' : Option β}
    (ho : o' = o.map f) (z : γ) (g : β → γ) : Option.elim o' z g = Option.elim o z (fun a => g (f a)) := by
  rw [ho]
  cases o <;> rfl

private theorem sum_elim_map_eq_local {α₁ α₂ β₁ β₂ γ : Type} {f₁ : α₁ → β₁} {f₂ : α₂ → β₂}
    {s : α₁ ⊕ α₂} {s' : β₁ ⊕ β₂} (hs : s' = Sum.map f₁ f₂ s) (g₁ : β₁ → γ) (g₂ : β₂ → γ) :
    Sum.elim g₁ g₂ s' = Sum.elim (fun a => g₁ (f₁ a)) (fun b => g₂ (f₂ b)) s := by
  rw [hs]
  cases s <;> rfl

private def liftPureExpr {ℓ : ℕ} {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ t) (he : ExprOps (IsPureLeftOp ℓ) e) :
    Expr (atomicPureOps ℓ X25519Pt)
      (Γ.map (mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort))
      (mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort t) :=
  exprUnInl (mapExpr (adapterOpsHom ℓ x25519DecT x25519EncT) e) (mapExpr_isInlOp_local e he)

private theorem fullLiftC_ret_local (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ t) (he : ExprOps (IsPureLeftOp ℓ) e) :
    fullLiftC S ℓ w hw0 (.ret e) = .ret (liftPureExpr e he) :=
  liftAdapterPureC_ret_local S ℓ w hw0 _ (mapExpr_isInlOp_local e he)

private theorem liftPureExpr_eval {ℓ : ℕ} {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ t) (he : ExprOps (IsPureLeftOp ℓ) e) (ρ : Env Γ) :
    (liftPureExpr e he).eval (mapEnv (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (toDen ℓ X25519Pt) ρ) =
      toAtomicVal ℓ X25519Pt t (e.eval ρ) :=
  (cliHop1KeygenPipeline ⟨0, 0, 0, 0, 0, 0⟩ ℓ 64 (by decide)).liftExpr_eval e he ρ

private theorem exprFitsW_liftPureExpr_iff {ℓ w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ t) (he : ExprOps (IsPureLeftOp ℓ) e) (ρ : Env Γ) :
    exprFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) (liftPureExpr e he)
        (mapEnv (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (toDen ℓ X25519Pt) ρ) ↔
      exprFitsW w (e2eEnc ℓ) e ρ :=
  (cliHop1KeygenPipeline ⟨0, 0, 0, 0, 0, 0⟩ ℓ w hw0).exprFitsW_liftExpr_iff
    (fun _ _ => rfl) (pipeline_hIoW_local ⟨0, 0, 0, 0, 0, 0⟩ ℓ w hw0) e he ρ

private theorem exprWork_liftPureExpr_eq (ℓ w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ t) (he : ExprOps (IsPureLeftOp ℓ) e) (ρ : Env Γ) :
    exprWork (SiteD.ofSize (O := atomicPureOps ℓ X25519Pt) (I := adapterCompileIfaceR ⟨0, 0, 0, 0, 0, 0⟩ ℓ w hw0)
        1600 1600 (compSz ℓ X25519Pt w) (fun _ _ => 6) (fun _ _ => 0)).f
      (liftPureExpr e he) (mapEnv (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (toDen ℓ X25519Pt) ρ) =
    exprWork (e2eOpWeight ℓ w) e ρ :=
  (cliHop1KeygenPipeline ⟨0, 0, 0, 0, 0, 0⟩ ℓ w hw0).exprWork_liftExpr_eq
    (e2eOpWeight ℓ w) _ (pipeline_hOpW_local ⟨0, 0, 0, 0, 0, 0⟩ ℓ w hw0 (fun _ _ => 0)) e he ρ

private theorem fullLiftC_bind_local (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty (e2eSig ℓ))} {u t : Ty (e2eSig ℓ)}
    (c : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT) (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) Γ u)
    (k : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT) (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) (u :: Γ) t) :
    fullLiftC S ℓ w hw0 (.bind c k) = .bind (fullLiftC S ℓ w hw0 c) (fullLiftC S ℓ w hw0 k) := rfl

private theorem fullLiftC_ite_local (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (b : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ .bool) (hb : ExprOps (IsPureLeftOp ℓ) b)
    (c d : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT) (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) Γ t) :
    fullLiftC S ℓ w hw0 (.ite b c d) = .ite (liftPureExpr b hb) (fullLiftC S ℓ w hw0 c) (fullLiftC S ℓ w hw0 d) :=
  liftAdapterPureC_ite_local S ℓ w hw0 _ (mapExpr_isInlOp_local b hb) _ _

private theorem fullLiftC_caseOpt_local (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty (e2eSig ℓ))} {u t : Ty (e2eSig ℓ)}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (.opt u)) (he : ExprOps (IsPureLeftOp ℓ) e)
    (n : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT) (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) Γ t)
    (s : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT) (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) (u :: Γ) t) :
    fullLiftC S ℓ w hw0 (.caseOpt e n s) =
      .caseOpt (liftPureExpr e he) (fullLiftC S ℓ w hw0 n) (fullLiftC S ℓ w hw0 s) :=
  liftAdapterPureC_caseOpt_local S ℓ w hw0 _ (mapExpr_isInlOp_local e he) _ _

private theorem fullLiftC_caseSum_local (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty (e2eSig ℓ))} {u₁ u₂ t : Ty (e2eSig ℓ)}
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (.sum u₁ u₂)) (he : ExprOps (IsPureLeftOp ℓ) e)
    (l : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT) (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) (u₁ :: Γ) t)
    (r : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT) (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) (u₂ :: Γ) t) :
    fullLiftC S ℓ w hw0 (.caseSum e l r) =
      .caseSum (liftPureExpr e he) (fullLiftC S ℓ w hw0 l) (fullLiftC S ℓ w hw0 r) :=
  liftAdapterPureC_caseSum_local S ℓ w hw0 _ (mapExpr_isInlOp_local e he) _ _

private def implDlProbe_local (S : Setup) (ℓ : ℕ) :
    QueryImpl (unifSpec + CryptoVerification.E2E.bhTargetGameSpec S ℓ (BitVec 512)) Option
  | .inr (.inr (_, .inl (.inl (.inr _)))) => some none
  | _ => none

private def isDlQueryComp_local {S : Setup} {ℓ : ℕ} {α : Type}
    (oa : OracleComp (unifSpec + CryptoVerification.E2E.bhTargetGameSpec S ℓ (BitVec 512)) α) : Bool :=
  (simulateQ (implDlProbe_local S ℓ) oa).isSome

private def atCodRank_local {ℓ : ℕ} : Ty (atomicSig ℓ X25519Pt) → ℕ
  | .sum _ _ => 0 | .opt .nat => 1 | .opt (.base (.bytes _)) => 2
  | .opt (.sum _ _) => 3 | .opt (.base .ghostSt) => 4 | _ => 5

private def atDomRank_local {ℓ : ℕ} : Ty (atomicSig ℓ X25519Pt) → ℕ
  | .prod .nat (.prod .bool (.prod (.base .plain) (.opt _))) => 1
  | .prod .nat (.prod .bool (.prod (.base .plain) (.prod _ _))) => 2 | _ => 0

private theorem adapterIfaceHom_fTag_eq_local (S : Setup) (ℓ : ℕ) (g : E2EAdapterTag) :
    (adapterIfaceHom S ℓ X25519Pt).fTag g = toAtTag g := by
  have hd := congrArg atDomRank_local ((adapterIfaceHom S ℓ X25519Pt).qDom_eq g)
  have hc := congrArg atCodRank_local ((adapterIfaceHom S ℓ X25519Pt).qCod_eq g)
  cases g with
  | ki => cases h : (adapterIfaceHom S ℓ X25519Pt).fTag .ki <;> (rw [h] at hc; first | rfl | exact nomatch hc)
  | ctl => cases h : (adapterIfaceHom S ℓ X25519Pt).fTag .ctl <;> (rw [h] at hc; first | rfl | exact nomatch hc)
  | cr => cases h : (adapterIfaceHom S ℓ X25519Pt).fTag .cr <;> (rw [h] at hc; first | rfl | exact nomatch hc)
  | tr => cases h : (adapterIfaceHom S ℓ X25519Pt).fTag .tr <;> (rw [h] at hd; first | rfl | exact nomatch hd)
  | ch => cases h : (adapterIfaceHom S ℓ X25519Pt).fTag .ch <;> (rw [h] at hd; first | rfl | exact nomatch hd)
  | dl =>
      cases h : (adapterIfaceHom S ℓ X25519Pt).fTag .dl
      case dl => rfl
      case ij =>
        have hq := congrArg isDlQueryComp_local ((adapterIfaceHom S ℓ X25519Pt).query_eq .dl ((0 : ℕ), (false,
          ([] : Bytes))))
        generalize (adapterIfaceHom S ℓ X25519Pt).qDom_eq .dl = hd' at hq
        generalize (adapterIfaceHom S ℓ X25519Pt).qCod_eq .dl = hc' at hq
        revert hd' hc' hq
        rw [h]
        intro hd' _ hq
        rw [Subsingleton.elim hd' rfl] at hq
        dsimp only [isDlQueryComp_local, e2eBhAdapterIface, _root_.ReductionDsl.e2eAdapterIface, e2eAdapterIface] at hq
        simp only [simulateQ_map, simulateQ_query, implDlProbe_local] at hq
        exact nomatch hq
      all_goals (rw [h] at hc; exact nomatch hc)
  | ij =>
      cases h : (adapterIfaceHom S ℓ X25519Pt).fTag .ij
      case ij => rfl
      case dl =>
        have hq := congrArg isDlQueryComp_local ((adapterIfaceHom S ℓ X25519Pt).query_eq .ij ((0 : ℕ), (false,
          ([] : Bytes))))
        generalize (adapterIfaceHom S ℓ X25519Pt).qDom_eq .ij = hd' at hq
        generalize (adapterIfaceHom S ℓ X25519Pt).qCod_eq .ij = hc' at hq
        revert hd' hc' hq
        rw [h]
        intro hd' _ hq
        rw [Subsingleton.elim hd' rfl] at hq
        dsimp only [isDlQueryComp_local, e2eBhAdapterIface, _root_.ReductionDsl.e2eAdapterIface, e2eAdapterIface] at hq
        simp only [simulateQ_map, simulateQ_query, implDlProbe_local] at hq
        exact nomatch hq
      all_goals (rw [h] at hc; exact nomatch hc)

private theorem fullLiftC_query_local (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty (e2eSig ℓ))} (g : E2EAdapterTag)
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2eAdapterIface S ℓ BHDRCtlQuery.startDR).dom g))
    (he : ExprOps (IsPureLeftOp ℓ) e) :
    fullLiftC S ℓ w hw0 (.query g e) =
      castComp (toCompTag_cod_eq S ℓ w hw0 g).symm
        (Comp.query (I := adapterCompileIfaceR S ℓ w hw0) (toCompTag S ℓ w hw0 g)
          (castExpr (toCompTag_dom_eq S ℓ w hw0 g) (liftPureExpr e he))) := by
  let H := adapterOpsHom ℓ x25519DecT x25519EncT
  let HI := adapterIfaceHom S ℓ X25519Pt
  change liftAdapterPureC S ℓ w hw0
    (castComp (HI.qCod_eq g).symm (.query (HI.fTag g) (castExpr (HI.qDom_eq g) (mapExpr H e)))) = _
  generalize HI.qDom_eq g = hDom
  generalize HI.qCod_eq g = hCod
  revert hDom hCod
  rw [adapterIfaceHom_fTag_eq_local S ℓ g]
  intro hDom hCod
  rw [Subsingleton.elim hDom (toCompTag_dom_eq S ℓ w hw0 g), Subsingleton.elim hCod (toCompTag_cod_eq S ℓ w hw0 g)]
  exact (liftAdapterPureC_castComp_local S ℓ w hw0 _ _).trans (congrArg (castComp _)
    ((liftAdapterPureC_query_local S ℓ w hw0 (toAtTag g) _ ((exprOps_isInlOp_castExpr_local _ _).2
      (mapExpr_isInlOp_local e he))).trans
      (congrArg (Comp.query _) (exprUnInl_castExpr_local _ _ _))))

private theorem fullLiftC_sample_eq (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty (e2eSig ℓ))} (s : (e2eAdapterIface S ℓ BHDRCtlQuery.startDR).smp.Samp)
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ ((e2eAdapterIface S ℓ BHDRCtlQuery.startDR).smp.sDom s))
    (he : ExprOps (IsPureLeftOp ℓ) e) :
    fullLiftC S ℓ w hw0 (.sample s e) =
      castComp ((adapterIfaceHom S ℓ X25519Pt).sTy_eq s).symm
        (Comp.sample (I := adapterCompileIfaceR S ℓ w hw0) ((adapterIfaceHom S ℓ X25519Pt).fSamp s)
          (castExpr ((adapterIfaceHom S ℓ X25519Pt).sDom_eq s) (liftPureExpr e he))) :=
  (liftAdapterPureC_castComp_local S ℓ w hw0 _ _).trans (congrArg (castComp _)
    ((liftAdapterPureC_sample_local S ℓ w hw0 ((adapterIfaceHom S ℓ X25519Pt).fSamp s) _
      ((exprOps_isInlOp_castExpr_local _ _).2 (mapExpr_isInlOp_local e he))).trans
      (congrArg (Comp.sample _) (exprUnInl_castExpr_local _ _ _))))

private theorem simpleCompWithSamp_castComp {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (ht : t₁ = t₂) (c : Comp O I Γ t₁) :
    SimpleCompWithSamp (castComp ht c) ↔ SimpleCompWithSamp c := by
      cases ht
      exact Iff.rfl

theorem simpleCompWithSamp_fullLiftC (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (c : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT) (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) Γ t),
      SimpleCompWithSamp c → CompOps (IsPureLeftOp ℓ) c → SimpleCompWithSamp (fullLiftC S ℓ w hw0 c)
  | _, _, .ret e, _, hc => by
    rw [fullLiftC_ret_local S ℓ w hw0 e hc]
    trivial
  | _, _, .query g e, _, hc =>
    by rw [fullLiftC_query_local S ℓ w hw0 g e hc]; exact (simpleCompWithSamp_castComp _ _).2 trivial
  | _, _, .sample s e, _, hc =>
    by rw [fullLiftC_sample_eq S ℓ w hw0 s e hc]; exact (simpleCompWithSamp_castComp _ _).2 trivial
  | _, _, .bind c k, hs, hc =>
    ⟨simpleCompWithSamp_fullLiftC S ℓ w hw0 c hs.1 hc.1, simpleCompWithSamp_fullLiftC S ℓ w hw0 k hs.2 hc.2⟩
  | _, _, .ite b c d, hs, hc =>
    by rw [fullLiftC_ite_local S ℓ w hw0 b hc.1]; exact ⟨simpleCompWithSamp_fullLiftC S ℓ w hw0 c hs.1 hc.2.1,
      simpleCompWithSamp_fullLiftC S ℓ w hw0 d hs.2 hc.2.2⟩
  | _, _, .caseOpt e n s, hs, hc =>
    by rw [fullLiftC_caseOpt_local S ℓ w hw0 e hc.1]; exact ⟨simpleCompWithSamp_fullLiftC S ℓ w hw0 n hs.1 hc.2.1,
      simpleCompWithSamp_fullLiftC S ℓ w hw0 s hs.2 hc.2.2⟩
  | _, _, .caseSum e l r, hs, hc =>
    by rw [fullLiftC_caseSum_local S ℓ w hw0 e hc.1]; exact ⟨simpleCompWithSamp_fullLiftC S ℓ w hw0 l hs.1 hc.2.1,
      simpleCompWithSamp_fullLiftC S ℓ w hw0 r hs.2 hc.2.2⟩
  | _, _, .iter _ _ _, hs, _ | _, _, .findM _ _ _, hs, _ | _, _, .anyM _ _ _, hs, _
  | _, _, .mapM _ _ _, hs, _ | _, _, .consumeFirstM _ _ _ _, hs, _ | _, _, .foldM _ _ _ _, hs, _ => nomatch hs

private theorem comp_queries_castComp_local {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (ht : t₁ = t₂) (c : Comp O I Γ t₁) :
    (castComp ht c).queries (fun _ => 1) (fun _ => 0) = c.queries (fun _ => 1) (fun _ => 0) := by
      cases ht
      rfl

/-- Query count preservation across `fullLiftC` on the `SimpleCompWithSamp` fragment. -/
theorem fullLiftC_queries_of_simple (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (c : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT) (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) Γ t),
      SimpleCompWithSamp c → CompOps (IsPureLeftOp ℓ) c →
      (fullLiftC S ℓ w hw0 c).queries (fun _ => 1) (fun _ => 0) = c.queries (fun _ => 1) (fun _ => 0)
  | _, _, .ret e, _, hc => by
    rw [fullLiftC_ret_local S ℓ w hw0 e hc]
    rfl
  | _, _, .query g e, _, hc => by
    rw [fullLiftC_query_local S ℓ w hw0 g e hc, comp_queries_castComp_local]
    rfl
  | _, _, .sample s e, _, hc => by
    erw [fullLiftC_sample_eq S ℓ w hw0 s e hc, comp_queries_castComp_local]
    rfl
  | _, _, .bind c k, hs, hc =>
    by simp only [fullLiftC_bind_local, Comp.queries, fullLiftC_queries_of_simple S ℓ w hw0 c hs.1 hc.1,
      fullLiftC_queries_of_simple S ℓ w hw0 k hs.2 hc.2]
  | _, _, .ite b c d, hs, hc =>
    by rw [fullLiftC_ite_local S ℓ w hw0 b hc.1]; simp only [Comp.queries,
      fullLiftC_queries_of_simple S ℓ w hw0 c hs.1 hc.2.1, fullLiftC_queries_of_simple S ℓ w hw0 d hs.2 hc.2.2]
  | _, _, .caseOpt e n s, hs, hc =>
    by rw [fullLiftC_caseOpt_local S ℓ w hw0 e hc.1]; simp only [Comp.queries,
      fullLiftC_queries_of_simple S ℓ w hw0 n hs.1 hc.2.1, fullLiftC_queries_of_simple S ℓ w hw0 s hs.2 hc.2.2]
  | _, _, .caseSum e l r, hs, hc =>
    by rw [fullLiftC_caseSum_local S ℓ w hw0 e hc.1]; simp only [Comp.queries,
      fullLiftC_queries_of_simple S ℓ w hw0 l hs.1 hc.2.1, fullLiftC_queries_of_simple S ℓ w hw0 r hs.2 hc.2.2]
  | _, _, .iter _ _ _, hs, _ | _, _, .findM _ _ _, hs, _ | _, _, .anyM _ _ _, hs, _
  | _, _, .mapM _ _ _, hs, _ | _, _, .consumeFirstM _ _ _ _, hs, _ | _, _, .foldM _ _ _ _, hs, _ => nomatch hs

/-- `.sample`-aware version of `compFitsW_gsupp_valFitsW`. -/
theorem compFitsW_gsupp_valFitsW_samp {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t), SimpleCompWithSamp c → ∀ (ρ : Env Γ),
      EnvFitsW w enc ρ → compFitsW w enc A c ρ → ∀ y ∈ gsupp I A (wireEval c ρ), ValFitsW w enc t y
  | _, _, .ret e, _, ρ, hρ, hF, _, hy => by
    cases mem_gsupp_pure hy
    exact exprFitsW_val w enc e ρ hρ hF
  | _, _, .query g e, _, ρ, _, hF, y, hy => hF.2 y (gsupp_query_inr_subset A g (e.eval ρ) hy)
  | _, _, .sample s e, _, ρ, _, hF, y, hy => by
      have h1 : some y ∈ support (wireEvalA I A (.sample s e) ρ) := hy
      rw [wireEvalA_sample, support_map] at h1
      obtain ⟨_, hz, hzy⟩ := h1
      cases hzy
      exact hF.2 y ((Computational.Proofs.WordRAM.Compile.UnifSamp.support_simulateQ_wireCoins I _) ▸ hz)
  | _, _, .bind c k, hc, ρ, hρ, hF, y, hy => by
      obtain ⟨x, hx, hyk⟩ := mem_gsupp_bind hy
      obtain ⟨hxV, hkF⟩ := hF.2 x hx
      exact compFitsW_gsupp_valFitsW_samp k hc.2 (.cons x ρ) ⟨hxV, hρ⟩ hkF y hyk
  | _, _, .ite b c d, hc, ρ, hρ, hF, y, hy => by
      dsimp only [wireEval] at hy
      dsimp only [compFitsW] at hF
      split at hy
      · next hbt =>
          rw [ite_eq_left hbt] at hF
          exact compFitsW_gsupp_valFitsW_samp c hc.1 ρ hρ hF.2 y hy
      · next hbf =>
          rw [ite_eq_right hbf] at hF
          exact compFitsW_gsupp_valFitsW_samp d hc.2 ρ hρ hF.2 y hy
  | _, _, .caseOpt e n s, hc, ρ, hρ, hF, y, hy => by
      have heV := exprFitsW_val w enc e ρ hρ hF.1
      have h2 := hF.2
      dsimp only [wireEval] at hy
      cases he : e.eval ρ with
      | none =>
        rw [he] at h2 hy
        exact compFitsW_gsupp_valFitsW_samp n hc.1 ρ hρ h2 y hy
      | some x =>
        rw [he] at heV h2 hy
        exact compFitsW_gsupp_valFitsW_samp s hc.2 (.cons x ρ) ⟨heV, hρ⟩ h2 y hy
  | _, _, .caseSum e l r, hc, ρ, hρ, hF, y, hy => by
      have heV := exprFitsW_val w enc e ρ hρ hF.1
      have h2 := hF.2
      dsimp only [wireEval] at hy
      cases he : e.eval ρ with
      | inl x =>
        rw [he] at heV h2 hy
        exact compFitsW_gsupp_valFitsW_samp l hc.1 (.cons x ρ) ⟨heV, hρ⟩ h2 y hy
      | inr x =>
        rw [he] at heV h2 hy
        exact compFitsW_gsupp_valFitsW_samp r hc.2 (.cons x ρ) ⟨heV, hρ⟩ h2 y hy
  | _, _, .iter _ _ _, hc, _, _, _, _, _ | _, _, .findM _ _ _, hc, _, _, _, _, _
  | _, _, .anyM _ _ _, hc, _, _, _, _, _ | _, _, .mapM _ _ _, hc, _, _, _, _, _
  | _, _, .consumeFirstM _ _ _ _, hc, _, _, _, _, _ | _, _, .foldM _ _ _ _, hc, _, _, _, _, _ => nomatch hc

private theorem gsupp_sample_iff {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) {Γ : List (Ty S₀)} (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s))
    (ρ : Env Γ) (y : (I.smp.sTy s).denote) :
    y ∈ gsupp I A (wireEval (.sample s e) ρ) ↔ y ∈ support (I.smp.samp s (e.eval ρ)) := by
  change some y ∈ support (wireEvalA I A (.sample s e) ρ) ↔ _
  rw [wireEvalA_sample, support_map]
  exact ⟨fun ⟨_, hz,
    hzy⟩ => by cases hzy; exact (Computational.Proofs.WordRAM.Compile.UnifSamp.support_simulateQ_wireCoins I _) ▸ hz,
    fun hy => ⟨y, (Computational.Proofs.WordRAM.Compile.UnifSamp.support_simulateQ_wireCoins I _).symm ▸ hy, rfl⟩⟩

private theorem support_adapterCompileIfaceR_samp_eq (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    (s : (e2eAdapterIface S ℓ BHDRCtlQuery.startDR).smp.Samp)
    (x : ((e2eAdapterIface S ℓ BHDRCtlQuery.startDR).smp.sDom s).denote) :
    support ((adapterCompileIfaceR S ℓ w hw0).smp.samp ((adapterIfaceHom S ℓ X25519Pt).fSamp s)
        (castDen ((adapterIfaceHom S ℓ X25519Pt).sDom_eq s) (toAtomicVal ℓ X25519Pt _ x))) =
      (fun y => castDen ((adapterIfaceHom S ℓ X25519Pt).sTy_eq s) (toAtomicVal ℓ X25519Pt _ y)) ''
        support ((e2eAdapterIface S ℓ BHDRCtlQuery.startDR).smp.samp s x) := by
  have hdeq :
      (adapterCompileIfaceR S ℓ w hw0).smp.samp ((adapterIfaceHom S ℓ X25519Pt).fSamp s)
          (castDen ((adapterIfaceHom S ℓ X25519Pt).sDom_eq s) (toAtomicVal ℓ X25519Pt _ x)) =ᵈ
        (e2eBhAdapterIface S ℓ X25519Pt).smp.samp ((adapterIfaceHom S ℓ X25519Pt).fSamp s)
          (castDen ((adapterIfaceHom S ℓ X25519Pt).sDom_eq s) (toAtomicVal ℓ X25519Pt _ x)) :=
    atomicSampFn_deq ℓ X25519Pt w hw0 _ _
  rw [OracleComp.support_eq_of_evalDistEq hdeq]
  exact (congrArg support ((adapterIfaceHom S ℓ X25519Pt).samp_eq s x)).trans (support_map _ _)

private theorem castDen_symm_cancel_local {S₀ : Sig} {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (y : t₂.denote) :
    castDen h (castDen h.symm y) = y := by
      cases h
      rfl

private theorem wireEval_castComp_local {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (ht : t₁ = t₂) (c : Comp O I Γ t₁) (ρ : Env Γ) :
    wireEval (castComp ht c) ρ = castDen ht <$> wireEval c ρ := by
      cases ht
      exact (id_map _).symm

private theorem mem_gsupp_castDen_map_iff_local {S₀ : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {t₁ t₂ : Ty S₀} (ht : t₁ = t₂)
    (oa : OracleComp (unifSpec + wireSpec I) t₁.denote) (y : t₂.denote) :
    y ∈ gsupp I A (castDen ht <$> oa) ↔ castDen ht.symm y ∈ gsupp I A oa := by
  cases ht
  change y ∈ gsupp I A (id <$> oa) ↔ y ∈ gsupp I A oa
  rw [id_map]

private theorem compFitsW_castComp_local {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (ht : t₁ = t₂) (c : Comp O I Γ t₁) (ρ : Env Γ) :
    compFitsW w enc A (castComp ht c) ρ ↔ compFitsW w enc A c ρ := by
      cases ht
      exact Iff.rfl

private theorem wireQDom_castDen_map_iff_local {S₀ : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {t₁ t₂ : Ty S₀} (ht : t₁ = t₂) (oa : OracleComp (unifSpec + wireSpec I) t₁.denote) :
    WireQDom I A Q (castDen ht <$> oa) ↔ WireQDom I A Q oa := by
  cases ht
  change WireQDom I A Q (id <$> oa) ↔ _
  rw [id_map]

private theorem dynX_castComp_local {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀}
    (ht : t₁ = t₂) (c : Comp O I Γ t₁) (ρ : Env Γ) : dynX A W (castComp ht c) ρ = dynX A W c ρ := by
  cases ht
  rfl

private theorem gsupp_query_iff_local {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (A : AnsPred I) (g : I.Tag) (x : (I.dom g).denote) (y : (I.cod g).denote) :
    y ∈ gsupp I A (query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩)) ↔ A g x y := by
  classical
  refine ⟨fun hy => gsupp_query_inr_subset A g x hy, fun hA => ?_⟩
  show (some y : Option ((unifSpec + wireSpec I).Range (.inr ⟨g, x⟩))) ∈
    support (simulateQ (Computational.Proofs.WordRAM.Compile.Interface.ansGuard I A)
      (query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩))).run
  rw [simulateQ_HasQuery_query]
  simp only [Computational.Proofs.WordRAM.Compile.Interface.ansGuard, OptionT.run_bind,
    OptionT.run_lift, Option.elimM, bind_assoc, pure_bind, Option.elim_some, mem_support_bind_iff]
  refine ⟨y, by change y ∈ support (liftM (OracleSpec.query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩))); rw [support_liftM]; exact ⟨y, rfl⟩, ?_⟩
  rw [ite_eq_left hA]
  change (some y : Option (wireSpec I ⟨g, x⟩)) ∈ support (pure (some y))
  rw [support_pure]
  rfl

private theorem wireQDom_simulateQ_wireCoins {S₀ : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) {α : Type} (p : ProbComp α) :
    WireQDom I A Q (simulateQ (wireCoins I) p) := by
  induction p using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind _ _ ih =>
    simp only [simulateQ_bind]
    exact ih

/-- `.sample`-aware `gsupp_fullLiftC_iff`. -/
theorem gsupp_fullLiftC_samp_iff (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (adapterCompileIfaceR S ℓ w hw0)) :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (c : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT) (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) Γ t),
      SimpleCompWithSamp c → CompOps (IsPureLeftOp ℓ) c → ∀ (ρ : Env Γ) (y' : _),
      y' ∈ gsupp (adapterCompileIfaceR S ℓ w hw0) A
        (wireEval (fullLiftC S ℓ w hw0 c)
          (mapEnv (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (toDen ℓ X25519Pt) ρ)) ↔
      ∃ y ∈ gsupp _ (e2eAnsPred S ℓ w hw0 A) (wireEval c ρ), y' = toAtomicVal ℓ X25519Pt t y
  | _, _, .ret e, _, hc, ρ, y' => by
      rw [fullLiftC_ret_local S ℓ w hw0 e hc]
      dsimp only [wireEval]
      rw [mem_gsupp_pure_iff, liftPureExpr_eval e hc ρ]
      exact ⟨fun h => ⟨e.eval ρ, (mem_gsupp_pure_iff _ _).2 rfl, h⟩, fun ⟨_, hy,
        h⟩ => h.trans (congrArg _ ((mem_gsupp_pure_iff _ _).1 hy))⟩
  | _, _, .query g e, _, hc, ρ, y' => by
      let he : ExprOps (IsPureLeftOp ℓ) e := hc
      erw [fullLiftC_query_local S ℓ w hw0 g e he, wireEval_castComp_local, mem_gsupp_castDen_map_iff_local]
      dsimp only [wireEval]
      erw [gsupp_query_iff_local, Computational.Proofs.E2E.Dsl.AtomicLiftDefs.castExpr_eval, liftPureExpr_eval e he ρ]
      erw [show ∀ z,
        castDen (toCompTag_cod_eq S ℓ w hw0 g).symm.symm z = castDen (toCompTag_cod_eq S ℓ w hw0 g) z from fun _ => rfl]
      refine ⟨fun hy' => ⟨ofAtomicVal ℓ X25519Pt _ y', ?_, (toAtomicVal_ofAtomicVal ℓ X25519Pt _ y').symm⟩,
        fun ⟨_, hy, h⟩ => by subst h; erw [gsupp_query_iff_local] at hy; exact hy⟩
      erw [gsupp_query_iff_local]
      dsimp only [e2eAnsPred]
      erw [toAtomicVal_ofAtomicVal]
      exact hy'
  | _, _, .sample s e, _, hc, ρ, y' => by
      let he : ExprOps (IsPureLeftOp ℓ) e := hc
      erw [fullLiftC_sample_eq S ℓ w hw0 s e he, wireEval_castComp_local, mem_gsupp_castDen_map_iff_local,
        gsupp_sample_iff]
      erw [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.castExpr_eval, liftPureExpr_eval e he ρ,
        support_adapterCompileIfaceR_samp_eq S ℓ w hw0 s (e.eval ρ)]
      exact ⟨fun ⟨y, hy, hyEq⟩ => ⟨y, (gsupp_sample_iff _ _ _ _ _).2 hy, by
          simpa [castDen_symm_cancel_local] using (congrArg (castDen ((adapterIfaceHom S ℓ X25519Pt).sTy_eq s).symm) hyEq).symm⟩,
        fun ⟨y, hy, h⟩ => by subst h; exact ⟨y, (gsupp_sample_iff _ _ _ _ _).1 hy, rfl⟩⟩
  | _, _, .bind c k, hs, hc, ρ, y' => by
      rw [fullLiftC_bind_local]
      dsimp only [wireEval]
      simp only [mem_gsupp_bind_iff]
      exact ⟨fun ⟨x', hx', hy'⟩ => by
          obtain ⟨x, hx, rfl⟩ := (gsupp_fullLiftC_samp_iff S ℓ w hw0 A c hs.1 hc.1 ρ x').1 hx'
          obtain ⟨y, hy, rfl⟩ := (gsupp_fullLiftC_samp_iff S ℓ w hw0 A k hs.2 hc.2 (.cons x ρ) y').1 hy'
          exact ⟨y, ⟨x, hx, hy⟩, rfl⟩,
        fun ⟨y, ⟨x, hx, hy⟩, h⟩ => by
          subst h; exact ⟨toAtomicVal ℓ X25519Pt _ x,
            (gsupp_fullLiftC_samp_iff S ℓ w hw0 A c hs.1 hc.1 ρ _).2 ⟨x, hx, rfl⟩,
            (gsupp_fullLiftC_samp_iff S ℓ w hw0 A k hs.2 hc.2 (.cons x ρ) _).2 ⟨y, hy, rfl⟩⟩⟩
  | _, _, .ite b c d, hs, hc, ρ, y' => by
      rw [fullLiftC_ite_local S ℓ w hw0 b hc.1]
      dsimp only [wireEval]
      rw [show (liftPureExpr b hc.1).eval _ = b.eval ρ from liftPureExpr_eval b hc.1 ρ]
      cases b.eval ρ <;>
        [exact gsupp_fullLiftC_samp_iff S ℓ w hw0 A d hs.2 hc.2.2 ρ y'; exact gsupp_fullLiftC_samp_iff S ℓ w hw0 A c hs.1 hc.2.1 ρ y']
  | _, _, .caseOpt e n s, hs, hc, ρ, y' => by
      rw [fullLiftC_caseOpt_local S ℓ w hw0 e hc.1]
      have hev := liftPureExpr_eval e hc.1 ρ
      cases h2 : e.eval ρ with
      | none => simp only [wireEval, h2, show (liftPureExpr e hc.1).eval _ = none by rw [hev, h2]; rfl]
                exact gsupp_fullLiftC_samp_iff S ℓ w hw0 A n hs.1 hc.2.1 ρ y'
      | some x => simp only [wireEval, h2, show (liftPureExpr e hc.1).eval _ = some (toAtomicVal ℓ X25519Pt _ x) by rw [hev, h2]; rfl]
                  exact gsupp_fullLiftC_samp_iff S ℓ w hw0 A s hs.2 hc.2.2 (.cons x ρ) y'
  | _, _, .caseSum e l r, hs, hc, ρ, y' => by
      rw [fullLiftC_caseSum_local S ℓ w hw0 e hc.1]
      have hev := liftPureExpr_eval e hc.1 ρ
      cases h2 : e.eval ρ with
      | inl x => simp only [wireEval, h2, show (liftPureExpr e hc.1).eval _ = .inl (toAtomicVal ℓ X25519Pt _ x) by rw [hev, h2]; rfl]
                 exact gsupp_fullLiftC_samp_iff S ℓ w hw0 A l hs.1 hc.2.1 (.cons x ρ) y'
      | inr x => simp only [wireEval, h2, show (liftPureExpr e hc.1).eval _ = .inr (toAtomicVal ℓ X25519Pt _ x) by rw [hev, h2]; rfl]
                 exact gsupp_fullLiftC_samp_iff S ℓ w hw0 A r hs.2 hc.2.2 (.cons x ρ) y'
  | _, _, .iter _ _ _, hs, _, _, _ | _, _, .findM _ _ _, hs, _, _, _ | _, _, .anyM _ _ _, hs, _, _, _
  | _, _, .mapM _ _ _, hs, _, _, _ | _, _, .consumeFirstM _ _ _ _, hs, _, _, _ | _, _, .foldM _ _ _ _, hs, _, _, _ =>
    nomatch hs

/-- `.sample`-aware `compFitsW_fullLiftC_iff`. -/
theorem compFitsW_fullLiftC_samp_iff (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (adapterCompileIfaceR S ℓ w hw0)) :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (c : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT) (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) Γ t),
      SimpleCompWithSamp c → CompOps (IsPureLeftOp ℓ) c → ∀ (ρ : Env Γ),
      compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) A (fullLiftC S ℓ w hw0 c)
        (mapEnv (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (toDen ℓ X25519Pt) ρ) ↔
      compFitsW w (e2eEnc ℓ) (e2eAnsPred S ℓ w hw0 A) c ρ
  | _, _, .ret e, _, hc, ρ => by
    rw [fullLiftC_ret_local S ℓ w hw0 e hc]
    exact exprFitsW_liftPureExpr_iff hw0 e hc ρ
  | _, _, .query g e, _, hc, ρ => by
      let he : ExprOps (IsPureLeftOp ℓ) e := hc
      erw [fullLiftC_query_local S ℓ w hw0 g e he, compFitsW_castComp_local]
      dsimp only [compFitsW]
      erw [exprFitsW_castExpr_local, exprFitsW_liftPureExpr_iff (w := w) hw0 e he ρ,
        Computational.Proofs.E2E.Dsl.AtomicLiftDefs.castExpr_eval, liftPureExpr_eval e he ρ]
      let hCod := toCompTag_cod_eq S ℓ w hw0 g
      refine and_congr_right fun _ =>
        ⟨fun h y hy => (valFitsW_toAtomicVal_iff ℓ w _ y).1 ((valFitsW_castDen hCod _).1 (h _ hy)), fun h y' hy' => ?_⟩
      have hy : e2eAnsPred S ℓ w hw0 A g (e.eval ρ) (ofAtomicVal ℓ X25519Pt _ (castDen hCod.symm y')) := by
        dsimp only [e2eAnsPred]
        erw [toAtomicVal_ofAtomicVal, castDen_symm_cancel_local hCod y']
        exact hy'
      have hv := (valFitsW_castDen hCod _).2 ((valFitsW_toAtomicVal_iff ℓ w _ _).2 (h _ hy))
      erw [toAtomicVal_ofAtomicVal, castDen_symm_cancel_local hCod y'] at hv
      exact hv
  | _, _, .sample s e, _, hc, ρ => by
      let he : ExprOps (IsPureLeftOp ℓ) e := hc
      erw [fullLiftC_sample_eq S ℓ w hw0 s e he, compFitsW_castComp_local]
      dsimp only [compFitsW]
      erw [exprFitsW_castExpr_local, exprFitsW_liftPureExpr_iff (w := w) hw0 e he ρ,
        Computational.Proofs.E2E.Dsl.AtomicLiftDefs.castExpr_eval, liftPureExpr_eval e he ρ,
        support_adapterCompileIfaceR_samp_eq S ℓ w hw0 s (e.eval ρ)]
      let hTy := (adapterIfaceHom S ℓ X25519Pt).sTy_eq s
      exact and_congr_right fun _ =>
        ⟨fun h y hy => (valFitsW_toAtomicVal_iff ℓ w _ y).1 ((valFitsW_castDen hTy _).1 (h _ ⟨y, hy, rfl⟩)),
        fun h _ ⟨y, hy, hEq⟩ => hEq ▸ (valFitsW_castDen hTy _).2 ((valFitsW_toAtomicVal_iff ℓ w _ y).2 (h y hy))⟩
  | _, _, .bind c k, hs, hc, ρ => by
      have hgs := gsupp_fullLiftC_samp_iff S ℓ w hw0 A c hs.1 hc.1 ρ
      rw [fullLiftC_bind_local]
      dsimp only [compFitsW]
      refine and_congr (compFitsW_fullLiftC_samp_iff S ℓ w hw0 A c hs.1 hc.1 ρ) ⟨fun h x hx => ?_, fun h x' hx' => ?_⟩
      · obtain ⟨hxV, hkF⟩ := h (toAtomicVal ℓ X25519Pt _ x) ((hgs _).2 ⟨x, hx, rfl⟩)
        exact ⟨(valFitsW_toAtomicVal_iff ℓ w _ x).1 hxV,
          (compFitsW_fullLiftC_samp_iff S ℓ w hw0 A k hs.2 hc.2 (.cons x ρ)).1 hkF⟩
      · obtain ⟨x, hx, rfl⟩ := (hgs x').1 hx'
        obtain ⟨hxV, hkF⟩ := h x hx
        exact ⟨(valFitsW_toAtomicVal_iff ℓ w _ x).2 hxV,
          (compFitsW_fullLiftC_samp_iff S ℓ w hw0 A k hs.2 hc.2 (.cons x ρ)).2 hkF⟩
  | _, _, .ite b c d, hs, hc, ρ => by
      rw [fullLiftC_ite_local S ℓ w hw0 b hc.1]
      have hb := liftPureExpr_eval b hc.1 ρ
      have hbf := exprFitsW_liftPureExpr_iff (w := w) hw0 b hc.1 ρ
      cases h2 : b.eval ρ <;>
        (simp only [compFitsW, h2, show (liftPureExpr b hc.1).eval _ = _ by rw [hb, h2], Bool.false_eq_true, ↓reduceIte]
         first | exact and_congr hbf (compFitsW_fullLiftC_samp_iff S ℓ w hw0 A d hs.2 hc.2.2 ρ)
               | exact and_congr hbf (compFitsW_fullLiftC_samp_iff S ℓ w hw0 A c hs.1 hc.2.1 ρ))
  | _, _, .caseOpt e n s, hs, hc, ρ => by
      rw [fullLiftC_caseOpt_local S ℓ w hw0 e hc.1]
      have hev := liftPureExpr_eval e hc.1 ρ
      have hef := exprFitsW_liftPureExpr_iff (w := w) hw0 e hc.1 ρ
      cases h2 : e.eval ρ with
      | none => simp only [compFitsW, h2, show (liftPureExpr e hc.1).eval _ = none by rw [hev, h2]; rfl]
                exact and_congr hef (compFitsW_fullLiftC_samp_iff S ℓ w hw0 A n hs.1 hc.2.1 ρ)
      | some x => simp only [compFitsW, h2, show (liftPureExpr e hc.1).eval _ = some (toAtomicVal ℓ X25519Pt _ x) by rw [hev, h2]; rfl]
                  exact and_congr hef (compFitsW_fullLiftC_samp_iff S ℓ w hw0 A s hs.2 hc.2.2 (.cons x ρ))
  | _, _, .caseSum e l r, hs, hc, ρ => by
      rw [fullLiftC_caseSum_local S ℓ w hw0 e hc.1]
      have hev := liftPureExpr_eval e hc.1 ρ
      have hef := exprFitsW_liftPureExpr_iff (w := w) hw0 e hc.1 ρ
      cases h2 : e.eval ρ with
      | inl x => simp only [compFitsW, h2, show (liftPureExpr e hc.1).eval _ = .inl (toAtomicVal ℓ X25519Pt _ x) by rw [hev, h2]; rfl]
                 exact and_congr hef (compFitsW_fullLiftC_samp_iff S ℓ w hw0 A l hs.1 hc.2.1 (.cons x ρ))
      | inr x => simp only [compFitsW, h2, show (liftPureExpr e hc.1).eval _ = .inr (toAtomicVal ℓ X25519Pt _ x) by rw [hev, h2]; rfl]
                 exact and_congr hef (compFitsW_fullLiftC_samp_iff S ℓ w hw0 A r hs.2 hc.2.2 (.cons x ρ))
  | _, _, .iter _ _ _, hs, _, _ | _, _, .findM _ _ _, hs, _, _ | _, _, .anyM _ _ _, hs, _, _
  | _, _, .mapM _ _ _, hs, _, _ | _, _, .consumeFirstM _ _ _ _, hs, _, _ | _, _, .foldM _ _ _ _, hs, _, _ => nomatch hs

/-- `.sample`-aware `wireQDom_fullLiftC_iff`. -/
theorem wireQDom_fullLiftC_samp_iff (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (adapterCompileIfaceR S ℓ w hw0))
    (Q : ∀ g : (adapterCompileIfaceR S ℓ w hw0).Tag, ((adapterCompileIfaceR S ℓ w hw0).dom g).denote → Prop) :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (c : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT) (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) Γ t),
      SimpleCompWithSamp c → CompOps (IsPureLeftOp ℓ) c → ∀ (ρ : Env Γ),
      WireQDom (adapterCompileIfaceR S ℓ w hw0) A Q
        (wireEval (fullLiftC S ℓ w hw0 c)
          (mapEnv (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (toDen ℓ X25519Pt) ρ)) ↔
      WireQDom _ (e2eAnsPred S ℓ w hw0 A) (e2eQDom S ℓ w hw0 Q) (wireEval c ρ)
  | _, _, .ret e, _, hc, _ => by
    rw [fullLiftC_ret_local S ℓ w hw0 e hc]
    exact Iff.rfl
  | _, _, .query g e, _, hc, ρ => by
      let he : ExprOps (IsPureLeftOp ℓ) e := hc
      erw [fullLiftC_query_local S ℓ w hw0 g e he, wireEval_castComp_local, wireQDom_castDen_map_iff_local]
      dsimp only [wireEval]
      erw [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.castExpr_eval, liftPureExpr_eval e he ρ]
      change (Q _ _ ∧ ∀ a, A _ _ a → True) ↔ (e2eQDom S ℓ w hw0 Q g (e.eval ρ) ∧ ∀ a, _ → True)
      simp [e2eQDom]
  | _, _, .sample s e, _, hc, _ => by
      let he : ExprOps (IsPureLeftOp ℓ) e := hc
      erw [fullLiftC_sample_eq S ℓ w hw0 s e he, wireEval_castComp_local, wireQDom_castDen_map_iff_local]
      dsimp only [wireEval]
      exact ⟨fun _ => wireQDom_simulateQ_wireCoins _ _ _, fun _ => wireQDom_simulateQ_wireCoins _ _ _⟩
  | _, _, .bind c k, hs, hc, ρ => by
      have hgs := gsupp_fullLiftC_samp_iff S ℓ w hw0 A c hs.1 hc.1 ρ
      rw [fullLiftC_bind_local]
      dsimp only [wireEval]
      rw [wireQDom_bind_iff, wireQDom_bind_iff]
      exact and_congr (wireQDom_fullLiftC_samp_iff S ℓ w hw0 A Q c hs.1 hc.1 ρ)
        ⟨fun h x hx => (wireQDom_fullLiftC_samp_iff S ℓ w hw0 A Q k hs.2 hc.2 (.cons x ρ)).1 (h _ ((hgs _).2 ⟨x,
          hx, rfl⟩)),
         fun h x' hx' => by obtain ⟨x, hx, rfl⟩ := (hgs x').1 hx'; exact (wireQDom_fullLiftC_samp_iff S ℓ w hw0 A Q k hs.2 hc.2 (.cons x ρ)).2 (h x hx)⟩
  | _, _, .ite b c d, hs, hc, ρ => by
      rw [fullLiftC_ite_local S ℓ w hw0 b hc.1]
      dsimp only [wireEval]
      rw [show (liftPureExpr b hc.1).eval _ = b.eval ρ from liftPureExpr_eval b hc.1 ρ]
      cases b.eval ρ <;>
        [exact wireQDom_fullLiftC_samp_iff S ℓ w hw0 A Q d hs.2 hc.2.2 ρ; exact wireQDom_fullLiftC_samp_iff S ℓ w hw0 A Q c hs.1 hc.2.1 ρ]
  | _, _, .caseOpt e n s, hs, hc, ρ => by
      rw [fullLiftC_caseOpt_local S ℓ w hw0 e hc.1]
      have hev := liftPureExpr_eval e hc.1 ρ
      cases h2 : e.eval ρ with
      | none => simp only [wireEval, h2, show (liftPureExpr e hc.1).eval _ = none by rw [hev, h2]; rfl]
                exact wireQDom_fullLiftC_samp_iff S ℓ w hw0 A Q n hs.1 hc.2.1 ρ
      | some x => simp only [wireEval, h2, show (liftPureExpr e hc.1).eval _ = some (toAtomicVal ℓ X25519Pt _ x) by rw [hev, h2]; rfl]
                  exact wireQDom_fullLiftC_samp_iff S ℓ w hw0 A Q s hs.2 hc.2.2 (.cons x ρ)
  | _, _, .caseSum e l r, hs, hc, ρ => by
      rw [fullLiftC_caseSum_local S ℓ w hw0 e hc.1]
      have hev := liftPureExpr_eval e hc.1 ρ
      cases h2 : e.eval ρ with
      | inl x => simp only [wireEval, h2, show (liftPureExpr e hc.1).eval _ = .inl (toAtomicVal ℓ X25519Pt _ x) by rw [hev, h2]; rfl]
                 exact wireQDom_fullLiftC_samp_iff S ℓ w hw0 A Q l hs.1 hc.2.1 (.cons x ρ)
      | inr x => simp only [wireEval, h2, show (liftPureExpr e hc.1).eval _ = .inr (toAtomicVal ℓ X25519Pt _ x) by rw [hev, h2]; rfl]
                 exact wireQDom_fullLiftC_samp_iff S ℓ w hw0 A Q r hs.2 hc.2.2 (.cons x ρ)
  | _, _, .iter _ _ _, hs, _, _ | _, _, .findM _ _ _, hs, _, _ | _, _, .anyM _ _ _, hs, _, _
  | _, _, .mapM _ _ _, hs, _, _ | _, _, .consumeFirstM _ _ _ _, hs, _, _ | _, _, .foldM _ _ _ _, hs, _, _ => nomatch hs

/-- `.sample`-aware `dynX_fullLiftC_eq`. -/
theorem dynX_fullLiftC_samp_eq (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (adapterCompileIfaceR S ℓ w hw0))
    (wq : (g : (adapterCompileIfaceR S ℓ w hw0).Tag) → ((adapterCompileIfaceR S ℓ w hw0).dom g).denote → ℕ) :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (c : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT) (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) Γ t),
      SimpleCompWithSamp c → CompOps (IsPureLeftOp ℓ) c → ∀ (ρ : Env Γ),
      dynX A (SiteD.ofSize 1600 1600 (compSz ℓ X25519Pt w) (fun _ _ => 6) wq) (fullLiftC S ℓ w hw0 c)
        (mapEnv (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (toDen ℓ X25519Pt) ρ) =
      dynX (e2eAnsPred S ℓ w hw0 A) (e2eSiteD S ℓ w hw0 wq) c ρ
  | _, _, .ret e, _, hc, ρ => by
    rw [fullLiftC_ret_local S ℓ w hw0 e hc]
    exact exprWork_liftPureExpr_eq ℓ w hw0 e hc ρ
  | _, _, .query g e, _, hc, ρ => by
      let he : ExprOps (IsPureLeftOp ℓ) e := hc
      erw [fullLiftC_query_local S ℓ w hw0 g e he, dynX_castComp_local]
      dsimp only [dynX, SiteD.ofSize, e2eSiteD]
      erw [exprWork_castExpr_local, exprWork_liftPureExpr_eq ℓ w hw0 e he ρ,
        Computational.Proofs.E2E.Dsl.AtomicLiftDefs.castExpr_eval, liftPureExpr_eval e he ρ]
  | _, _, .sample s e, _, hc, ρ => by
      let he : ExprOps (IsPureLeftOp ℓ) e := hc
      erw [fullLiftC_sample_eq S ℓ w hw0 s e he, dynX_castComp_local]
      dsimp only [dynX, SiteD.ofSize, e2eSiteD]
      erw [exprWork_castExpr_local, exprWork_liftPureExpr_eq ℓ w hw0 e he ρ]
  | _, _, .bind c k, hs, hc, ρ => by
      have hgs := gsupp_fullLiftC_samp_iff S ℓ w hw0 A c hs.1 hc.1 ρ
      rw [fullLiftC_bind_local]
      dsimp only [dynX]
      refine congrArg₂ (· + ·) (dynX_fullLiftC_samp_eq S ℓ w hw0 A wq c hs.1 hc.1 ρ) (congrArg sSup ?_)
      ext v
      simp only [Set.mem_image]
      exact ⟨fun ⟨x', hx',
        h⟩ => by subst h; obtain ⟨x, hx, rfl⟩ := (hgs x').1 hx'; exact ⟨x, hx, (dynX_fullLiftC_samp_eq S ℓ w hw0 A wq k hs.2 hc.2 (.cons x ρ)).symm⟩,
        fun ⟨x, hx, h⟩ => by subst h; exact ⟨toAtomicVal ℓ X25519Pt _ x, (hgs _).2 ⟨x, hx, rfl⟩, dynX_fullLiftC_samp_eq S ℓ w hw0 A wq k hs.2 hc.2 (.cons x ρ)⟩⟩
  | _, _, .ite b c d, hs, hc, ρ => by
      rw [fullLiftC_ite_local S ℓ w hw0 b hc.1]
      have hbw := exprWork_liftPureExpr_eq ℓ w hw0 b hc.1 ρ
      dsimp only [dynX, SiteD.ofSize, e2eSiteD] at hbw ⊢
      rw [show (liftPureExpr b hc.1).eval _ = b.eval ρ from liftPureExpr_eval b hc.1 ρ, hbw]
      refine congrArg (exprWork (e2eOpWeight ℓ w) b ρ + ·) ?_
      cases b.eval ρ <;>
        [exact dynX_fullLiftC_samp_eq S ℓ w hw0 A wq d hs.2 hc.2.2 ρ; exact dynX_fullLiftC_samp_eq S ℓ w hw0 A wq c hs.1 hc.2.1 ρ]
  | _, _, .caseOpt e n s, hs, hc, ρ => by
      rw [fullLiftC_caseOpt_local S ℓ w hw0 e hc.1]
      dsimp only [dynX, SiteD.ofSize, e2eSiteD]
      refine congrArg₂ (· +
        ·) (exprWork_liftPureExpr_eq ℓ w hw0 e hc.1 ρ)
        ((option_elim_map_eq_local (liftPureExpr_eval e hc.1 ρ) _ _).trans ?_)
      cases e.eval ρ with
      | none => exact dynX_fullLiftC_samp_eq S ℓ w hw0 A wq n hs.1 hc.2.1 ρ
      | some x => exact dynX_fullLiftC_samp_eq S ℓ w hw0 A wq s hs.2 hc.2.2 (.cons x ρ)
  | _, _, .caseSum e l r, hs, hc, ρ => by
      rw [fullLiftC_caseSum_local S ℓ w hw0 e hc.1]
      dsimp only [dynX, SiteD.ofSize, e2eSiteD]
      refine congrArg₂ (· +
        ·) (exprWork_liftPureExpr_eq ℓ w hw0 e hc.1 ρ)
        ((sum_elim_map_eq_local (liftPureExpr_eval e hc.1 ρ) _ _).trans ?_)
      cases e.eval ρ with
      | inl x => exact dynX_fullLiftC_samp_eq S ℓ w hw0 A wq l hs.1 hc.2.1 (.cons x ρ)
      | inr x => exact dynX_fullLiftC_samp_eq S ℓ w hw0 A wq r hs.2 hc.2.2 (.cons x ρ)
  | _, _, .iter _ _ _, hs, _, _ | _, _, .findM _ _ _, hs, _, _ | _, _, .anyM _ _ _, hs, _, _
  | _, _, .mapM _ _ _, hs, _, _ | _, _, .consumeFirstM _ _ _ _, hs, _, _ | _, _, .foldM _ _ _ _, hs, _, _ => nomatch hs

/-- `SitesOK A (fun _ _ => True)` holds on every `SimpleCompWithSamp` computation. -/
theorem sitesOK_true_of_simpleCompWithSamp {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t), SimpleCompWithSamp c →
      ∀ (ρ : Env Γ), SitesOK A (fun _ _ => True) c ρ
  | _, _, .ret _, _, _ | _, _, .query _ _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .bind c k, hs, ρ =>
    ⟨sitesOK_true_of_simpleCompWithSamp A c hs.1 ρ, fun x _ => sitesOK_true_of_simpleCompWithSamp A k hs.2 (.cons x ρ)⟩
  | _, _, .ite _ c d, hs, ρ =>
    ⟨trivial, fun _ => sitesOK_true_of_simpleCompWithSamp A c hs.1 ρ,
      fun _ => sitesOK_true_of_simpleCompWithSamp A d hs.2 ρ⟩
  | _, _, .caseOpt e n s, hs, ρ =>
    ⟨trivial, by cases e.eval ρ with | none => exact sitesOK_true_of_simpleCompWithSamp A n hs.1 ρ | some x => exact sitesOK_true_of_simpleCompWithSamp A s hs.2 (.cons x ρ)⟩
  | _, _, .caseSum e l r, hs, ρ =>
    ⟨trivial, by cases e.eval ρ with | inl x => exact sitesOK_true_of_simpleCompWithSamp A l hs.1 (.cons x ρ) | inr x => exact sitesOK_true_of_simpleCompWithSamp A r hs.2 (.cons x ρ)⟩
  | _, _, .iter _ _ _, hs, _ | _, _, .findM _ _ _, hs, _ | _, _, .anyM _ _ _, hs, _
  | _, _, .mapM _ _ _, hs, _ | _, _, .consumeFirstM _ _ _ _, hs, _ | _, _, .foldM _ _ _ _, hs, _ => nomatch hs

end SampleAwareTransfer

/-! ## §3. Distributional Equivalence (`deqOnAnsPred`) for `cliAdapterHop1KeygenPureSat` -/

section DistributionalEquiv

private theorem liftC_eval_of_untabled_any {S₀ : Sig} {O : Ops S₀} {P : O.Op → Prop}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (htbl : ∀ o, P o → (tbl o).isSome = false) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t), CompOps P c →
      ∀ ρ : Env Γ, (liftC I Emb tbl (noStbl I) c).eval ρ = simulateQ Emb.impl (c.eval ρ)
  | _, _, .ret e, hp, _ =>
    by rw [liftC, liftE_eq_ret_of_qFree_local I Emb tbl (noStbl I) (qFree_of_untabled_local htbl hp)]; simp [Comp.eval]
  | _, _, .sample s e, hp, ρ => by
      have hq := qFree_of_untabled_local htbl hp
      dsimp only [liftC, noStbl]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceDIte, hq, ↓reduceIte, Comp.eval]
      have hLift : ∀ {α : Type} (c : OracleComp unifSpec α), (withOpQ I Emb tbl (noStbl I)).liftP c =
        simulateQ Emb.impl (I.liftP c) := by
        intro α c
        induction c using OracleComp.inductionOn with
        | pure _ => simp [_root_.ReductionDsl.Iface.liftP]
        | query_bind _ _ ih =>
          simp only [_root_.ReductionDsl.Iface.liftP, simulateQ_bind, simulateQ_query, simulateQ_map, withOpQ]
          exact bind_congr ih
      exact hLift (I.smp.samp s (e.eval ρ))
  | _, _, .query _ e, hp, _ => by
      simp only [liftC, qFree_of_untabled_local htbl hp, ↓reduceIte, Comp.eval, withOpQ, simulateQ_map,
        TEmbed.impl, simulateQ_query]
      simp [Functor.map_map]
  | _, _, .bind c k, hp, ρ => by
      simp only [liftC, Comp.eval, simulateQ_bind, liftC_eval_of_untabled_any I Emb tbl htbl c hp.1 ρ]
      exact bind_congr fun x => liftC_eval_of_untabled_any I Emb tbl htbl k hp.2 (.cons x ρ)
  | _, _, .ite b c d, hp, ρ => by
      simp only [liftC, qFree_of_untabled_local htbl hp.1, ↓reduceIte, Comp.eval]
      cases b.eval ρ <;>
        [exact liftC_eval_of_untabled_any I Emb tbl htbl d hp.2.2 ρ; exact liftC_eval_of_untabled_any I Emb tbl htbl c hp.2.1 ρ]
  | _, _, .caseOpt e n s, hp, ρ => by
      simp only [liftC, qFree_of_untabled_local htbl hp.1, ↓reduceIte, Comp.eval]
      cases e.eval ρ with
      | none => exact liftC_eval_of_untabled_any I Emb tbl htbl n hp.2.1 ρ
      | some x => exact liftC_eval_of_untabled_any I Emb tbl htbl s hp.2.2 (.cons x ρ)
  | _, _, .caseSum e l r, hp, ρ => by
      simp only [liftC, qFree_of_untabled_local htbl hp.1, ↓reduceIte, Comp.eval]
      cases e.eval ρ with
      | inl x => exact liftC_eval_of_untabled_any I Emb tbl htbl l hp.2.1 (.cons x ρ)
      | inr y => exact liftC_eval_of_untabled_any I Emb tbl htbl r hp.2.2 (.cons y ρ)
  | _, _, .iter n e body, hp, ρ => by
      simp only [liftC, qFree_of_untabled_local htbl hp.1, ↓reduceIte, Comp.eval]
      rw [show (fun a => (liftC I Emb tbl (noStbl I) body).eval (.cons a ρ)) = fun a =>
        simulateQ Emb.impl (body.eval (.cons a ρ)) from
        funext fun a => liftC_eval_of_untabled_any I Emb tbl htbl body hp.2 (.cons a ρ)]
      clear hp
      generalize e.eval ρ = a
      induction n generalizing a with
      | zero => simp [_root_.ReductionDsl.iterM]
      | succ _ ih =>
        simp only [_root_.ReductionDsl.iterM, simulateQ_bind]
        exact bind_congr ih
  | _, _, .findM K l p, hp, ρ => by
      simp only [liftC, qFree_of_untabled_local htbl hp.1, ↓reduceIte, Comp.eval]
      rw [show (fun x => (liftC I Emb tbl (noStbl I) p).eval (.cons x ρ)) = fun x =>
        simulateQ Emb.impl (p.eval (.cons x ρ)) from
        funext fun x => liftC_eval_of_untabled_any I Emb tbl htbl p hp.2 (.cons x ρ)]
      clear hp
      generalize (l.eval ρ).take K = xs
      induction xs with
      | nil => simp [_root_.ReductionDsl.findML]
      | cons _ _ ih =>
        simp only [_root_.ReductionDsl.findML, simulateQ_bind]
        exact bind_congr fun b => by cases b <;> [exact ih; simp]
  | _, _, .anyM K l p, hp, ρ => by
      simp only [liftC, qFree_of_untabled_local htbl hp.1, ↓reduceIte, Comp.eval]
      rw [show (fun x => (liftC I Emb tbl (noStbl I) p).eval (.cons x ρ)) = fun x =>
        simulateQ Emb.impl (p.eval (.cons x ρ)) from
        funext fun x => liftC_eval_of_untabled_any I Emb tbl htbl p hp.2 (.cons x ρ)]
      clear hp
      generalize (l.eval ρ).take K = xs
      induction xs with
      | nil => simp [_root_.ReductionDsl.anyML]
      | cons _ _ ih =>
        simp only [_root_.ReductionDsl.anyML, simulateQ_bind]
        exact bind_congr fun b => by cases b <;> [exact ih; simp]
  | _, _, .mapM K l f, hp, ρ => by
      simp only [liftC, qFree_of_untabled_local htbl hp.1, ↓reduceIte, Comp.eval]
      rw [show (fun x => (liftC I Emb tbl (noStbl I) f).eval (.cons x ρ)) = fun x =>
        simulateQ Emb.impl (f.eval (.cons x ρ)) from
        funext fun x => liftC_eval_of_untabled_any I Emb tbl htbl f hp.2 (.cons x ρ)]
      clear hp
      generalize (l.eval ρ).take K = xs
      induction xs with
      | nil => simp [_root_.ReductionDsl.mapML]
      | cons _ _ ih =>
        simp only [_root_.ReductionDsl.mapML, simulateQ_bind]
        exact bind_congr fun _ => by simp [ih]
  | _, _, .consumeFirstM K l p mk, hp, ρ => by
      have hq : (qFree tbl l && qFree tbl mk) = true := by
        simp [qFree_of_untabled_local htbl hp.1, qFree_of_untabled_local htbl hp.2.2]
      simp only [liftC, hq, ↓reduceIte, Comp.eval]
      rw [show (fun x => (liftC I Emb tbl (noStbl I) p).eval (.cons x ρ)) = fun x =>
        simulateQ Emb.impl (p.eval (.cons x ρ)) from
        funext fun x => liftC_eval_of_untabled_any I Emb tbl htbl p hp.2.1 (.cons x ρ)]
      clear hp hq
      generalize (l.eval ρ).take K = xs
      induction xs with
      | nil => simp [_root_.ReductionDsl.consumeFirstML]
      | cons _ _ ih =>
        simp only [_root_.ReductionDsl.consumeFirstML, simulateQ_bind]
        exact bind_congr fun b => by cases b <;> simp [ih, simulateQ_map]
  | _, _, .foldM K l z f, hp, ρ => by
      have hq : (qFree tbl l && qFree tbl z) = true := by
        simp [qFree_of_untabled_local htbl hp.1, qFree_of_untabled_local htbl hp.2.1]
      simp only [liftC, hq, ↓reduceIte, Comp.eval]
      simp only [show (fun x acc => (liftC I Emb tbl (noStbl I) f).eval (.cons x (.cons acc ρ))) = fun x acc =>
        simulateQ Emb.impl (f.eval (.cons x (.cons acc ρ))) from
        funext fun x => funext fun acc => liftC_eval_of_untabled_any I Emb tbl htbl f hp.2.2 (.cons x (.cons acc ρ))]
      clear hp hq
      generalize (l.eval ρ).take K = xs
      generalize z.eval ρ = acc
      induction xs generalizing acc with
      | nil => simp [_root_.ReductionDsl.foldML]
      | cons _ _ ih =>
        simp only [_root_.ReductionDsl.foldML, simulateQ_bind]
        exact bind_congr ih

private theorem liftRed_eval_of_untabled_any {S₀ : Sig} {O : Ops S₀} {P : O.Op → Prop}
    {ι ι' κ : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    (I : Iface S₀ T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (htbl : ∀ o, P o → (tbl o).isSome = false)
    (R : CostedReduction O I G Cd .unit .unit .bool .bool) (hOp : RedOps P R)
    (Adv : Unit → OracleComp (unifSpec + G) Bool) (x : Unit) :
    (liftRed I Emb tbl (noStbl I) R).eval Adv x = simulateQ Emb.impl (R.eval Adv x) := by
  dsimp only [liftRed, CostedReduction.eval, CostedReduction.impl]
  rw [simulateQ_bind, liftC_eval_of_untabled_any I Emb tbl htbl R.init hOp.1]
  refine bind_congr fun p => ?_; rw [simulateQ_bind]
  have hRun : ∀ {α : Type} (oa : OracleComp (unifSpec + G) α) (s : R.σ.denote),
      (simulateQ (handlerImpl (liftC I Emb tbl (noStbl I) R.handle)) oa).run s =
      simulateQ Emb.impl ((simulateQ (handlerImpl R.handle) oa).run s) := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ =>
      intro _
      simp
    | query_bind q _ ih =>
        intro s
        simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
        rcases q with _ | _
        · simp only [handlerImpl, withOpQ, StateT.run_lift, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
          exact bind_congr fun r => ih r s
        · simp only [handlerImpl, StateT.run_mk, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind,
            liftC_eval_of_untabled_any I Emb tbl htbl R.handle hOp.2.1]
          exact bind_congr fun res => ih _ res.2
  rw [hRun]
  exact bind_congr fun _ => liftC_eval_of_untabled_any I Emb tbl htbl R.finish hOp.2.2 _

/-- Exact `OracleComp` equality: `pureAdapterRedOf` evaluates identically to `Emb.impl` applied to
`reSampR (atomicSampFn ...) R_orig` (no `NoSamples` needed!). -/
theorem pureAdapterRedOf_eval_eq_reSampR (S : Setup) (ℓ : ℕ)
    (MP₀ : CryptoVerification.E2E.RAM.ModelPrimArgs ℓ X25519Pt) (w : ℕ) (hw0 : 0 < w)
    (R_orig : CostedReduction (atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT)
      (e2eBhAdapterIface S ℓ X25519Pt) (BhCliG S ℓ) (e2eBhAdapterCodec S ℓ X25519Pt) .unit .unit .bool .bool)
    (hOp : RedOps IsInlOp R_orig) (Adv : Unit → OracleComp (unifSpec + BhCliG S ℓ) Bool) (x : Unit) :
    (pureAdapterRedOf S ℓ MP₀ w hw0 R_orig).eval Adv x =
      simulateQ (modelE ℓ X25519Pt (BhG S ℓ)).impl
        ((reSampR (I := e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0) R_orig).eval Adv x) := by
  dsimp only [pureAdapterRedOf]
  rw [redUnInl_eval]
  let R₀ := reSampR (I := e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0) R_orig
  exact (inlRed_eval _ _ _).trans (liftRed_eval_of_untabled_any _ _ _
    (by rintro (_ | _) h <;> [rfl; exact nomatch h]) R₀
    ⟨(Computational.Proofs.WordRAM.Compile.ReSamp.compOps_reSampC _ _ R_orig.init).2 hOp.1,
     (Computational.Proofs.WordRAM.Compile.ReSamp.compOps_reSampC _ _ R_orig.handle).2 hOp.2.1,
     (Computational.Proofs.WordRAM.Compile.ReSamp.compOps_reSampC _ _ R_orig.finish).2 hOp.2.2⟩ Adv x)

private theorem inlR_eval_eq_local {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (I' : Iface S₀ T') (Rt : Computational.Proofs.ReductionDsl.OpQuery.RestQ S₀ T') :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I' Γ t) (ρ : Env Γ), (Comp.inlR I' Rt c).eval ρ = c.eval ρ
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => rfl
  | _, _, .bind c k, ρ => by
    simp only [Comp.inlR, Comp.eval, inlR_eval_eq_local I' Rt c ρ]
    exact bind_congr fun x => inlR_eval_eq_local I' Rt k (.cons x ρ)
  | _, _, .ite b c d, ρ => by
    simp only [Comp.inlR, Comp.eval]
    cases b.eval ρ <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact inlR_eval_eq_local I' Rt d ρ
    · exact inlR_eval_eq_local I' Rt c ρ
  | _, _, .caseOpt e n s, ρ => by
    simp only [Comp.inlR, Comp.eval]
    cases e.eval ρ with
    | none => exact inlR_eval_eq_local I' Rt n ρ
    | some x => exact inlR_eval_eq_local I' Rt s (.cons x ρ)
  | _, _, .caseSum e l r, ρ => by
    simp only [Comp.inlR, Comp.eval]
    cases e.eval ρ with
    | inl x => exact inlR_eval_eq_local I' Rt l (.cons x ρ)
    | inr y => exact inlR_eval_eq_local I' Rt r (.cons y ρ)
  | _, _, .iter _ _ b, ρ | _, _, .findM _ _ b, ρ | _, _, .anyM _ _ b, ρ | _, _, .mapM _ _ b, ρ => by
    simp only [Comp.inlR, Comp.eval]
    congr 1
    funext x
    exact inlR_eval_eq_local I' Rt b (.cons x ρ)
  | _, _, .consumeFirstM _ _ p _, ρ => by
    simp only [Comp.inlR, Comp.eval]
    rw [show (fun x => (Comp.inlR I' Rt p).eval (.cons x ρ)) = fun x => p.eval (.cons x ρ) from
      funext fun x => inlR_eval_eq_local I' Rt p (.cons x ρ)]
  | _, _, .foldM _ _ _ f, ρ => by
    simp only [Comp.inlR, Comp.eval]
    congr 1
    funext x acc
    exact inlR_eval_eq_local I' Rt f (.cons x (.cons acc ρ))

private theorem pureAdapterRedOf_handle_eval_eq_reSamp (S : Setup) (ℓ : ℕ)
    (MP₀ : CryptoVerification.E2E.RAM.ModelPrimArgs ℓ X25519Pt) (w : ℕ) (hw0 : 0 < w)
    (R_orig : CostedReduction (atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT)
      (e2eBhAdapterIface S ℓ X25519Pt) (BhCliG S ℓ) (e2eBhAdapterCodec S ℓ X25519Pt) .unit .unit .bool .bool)
    (hOpH : CompOps IsInlOp R_orig.handle) (ρ : Env [R_orig.σ, (e2eBhAdapterCodec S ℓ X25519Pt).Q]) :
    (pureAdapterRedOf S ℓ MP₀ w hw0 R_orig).handle.eval ρ =
      simulateQ (modelE ℓ X25519Pt (BhG S ℓ)).impl
        ((reSampC (I := e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0) R_orig.handle).eval ρ) :=
  (Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.compUnInl_eval _ _ ρ).trans
    ((inlR_eval_eq_local _ (adapterRest ℓ X25519Pt (BhG S ℓ)) _ ρ).trans
      (liftC_eval_of_untabled_any _ _ _ (by rintro (_ | _) h <;> [rfl; exact nomatch h]) _
        ((Computational.Proofs.WordRAM.Compile.ReSamp.compOps_reSampC _ _ R_orig.handle).2 hOpH) ρ))

/-- Saturating-`idx` invariance of `cliAdapterHop1KeygenPureSat` on `.eval` whenever `qStart ≤ 2 ^ (w - 2)`. -/
theorem cliAdapterHop1KeygenPureSat_eval_eq_pureR (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    {qStart w : ℕ} (hw0 : 0 < w) (hq : qStart ≤ 2 ^ (w - 2))
    (Adv : Unit → OracleComp (unifSpec + BhCliG S ℓ) Bool) (x : Unit) :
    (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).eval Adv x =
      (cliAdapterHop1KeygenPureR S ℓ b qStart w hw0).eval Adv x := by
  obtain ⟨_, opH, _⟩ := redOps_isInl_cliAdapterHop1KeygenAtomic S ℓ b qStart
  have hAtH : (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT).handle =
      mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt)
        (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle := by
    dsimp only [cliAdapterHop1KeygenAtomic, mapCostedReduction]
    exact castCompCtx_eq_self_local _ _ _
  dsimp only [cliAdapterHop1KeygenPureSat, withAdapterCodecSat, CostedReduction.eval, CostedReduction.impl]
  refine bind_congr fun _ => ?_
  have hHandler : handlerImpl (C :=
    e2eBhAdapterCodecSat S ℓ X25519Pt w) (cliAdapterHop1KeygenPureR S ℓ b qStart w hw0).handle =
      handlerImpl (C := e2eBhAdapterCodec S ℓ X25519Pt) (cliAdapterHop1KeygenPureR S ℓ b qStart w hw0).handle := by
    funext q
    rcases q with _ | ((_ | _) | ⟨idx, sq⟩)
    · rfl
    · rfl
    · rfl
    · dsimp only [handlerImpl, e2eBhAdapterCodecSat]
      apply congrArg StateT.mk
      funext s
      apply congrArg (· >>= _)
      by_cases hlt : idx < qStart
      · rw [Nat.min_eq_left (by omega)]
      · have hOut : ∀ (s0 : (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT).σ.denote) (j : ℕ),
          ¬ (j < qStart) →
            (reSampC (I := e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0)
              (mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt)
                (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle)).eval
              (.cons s0 (.cons (.inr (j, smQenc sq)) .nil)) =
            pure ((Sum.inr (none, (none, none)) : (e2eBhAdapterCodec S ℓ X25519Pt).R.denote), s0) := fun s0 j hj => by
          dsimp only [cliAdapterHop1KeygenProg, cliAdapterHop1KeygenHandle, mapComp, mapExpr, reSampC,
            Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapVar, adapterNoneSmRespExpr, Comp.eval, Expr.eval,
              Expr.v0, Expr.v1, Var.vz, Var.vs, Env.get]
          change (if decide (j < qStart) = true then _ else pure ((Sum.inr (none, (none,
            none)) : (e2eBhAdapterCodec S ℓ X25519Pt).R.denote), s0)) = _
          rw [decide_eq_false hj]
          rfl
        let s0 : (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT).σ.denote := s
        let ρSat : Env [_, _] := .cons s0 (.cons ((e2eBhAdapterCodec S ℓ X25519Pt).qenc (.inr ⟨min idx (2 ^ (w - 2)),
          sq⟩)) .nil)
        let ρRaw : Env [_, _] := .cons s0 (.cons ((e2eBhAdapterCodec S ℓ X25519Pt).qenc (.inr ⟨idx, sq⟩)) .nil)
        have hCore : (reSampC (I := e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0)
              (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT).handle).eval ρSat =
            (reSampC (I := e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0)
              (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT).handle).eval ρRaw := by
          dsimp only [ρSat, ρRaw]
          rw [hAtH]
          exact (hOut s0 _ (by omega)).trans (hOut s0 idx hlt).symm
        exact (pureAdapterRedOf_handle_eval_eq_reSamp S ℓ (adapterBaseMP ℓ) w hw0 _ opH ρSat).trans
          ((congrArg (simulateQ (modelE ℓ X25519Pt (BhG S ℓ)).impl) hCore).trans
            (pureAdapterRedOf_handle_eval_eq_reSamp S ℓ (adapterBaseMP ℓ) w hw0 _ opH ρRaw).symm)
  rw [hHandler]

/-- Exact simulation identity: simulating `cliAdapterHop1KeygenPureSat` under `simMPrimAdv` equals
the re-sampled `cliAdapterHop1KeygenAtomic` computation. -/
theorem simulateQ_simMPrimAdv_cliAdapterHop1KeygenPureSat_eq_reSampR
    (S : Setup) (ℓ : ℕ) (b : QueryBudget) {qStart w : ℕ} (hw0 : 0 < w)
    (hq : qStart ≤ 2 ^ (w - 2)) (MP : ModelPrimBundle ℓ X25519Pt) (A : CliGameAdversary S ℓ (BitVec 512)) :
    simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
        ((cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).eval (fun _ => cliGameAdversaryReassoc A) ()) =
      (reSampR (I := e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0)
        (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT)).eval (fun _ =>
          cliGameAdversaryReassoc A) () := by
  rw [cliAdapterHop1KeygenPureSat_eval_eq_pureR S ℓ b hw0 hq]
  dsimp only [cliAdapterHop1KeygenPureR]
  rw [pureAdapterRedOf_eval_eq_reSampR S ℓ (adapterBaseMP ℓ) w hw0 _
    (redOps_isInl_cliAdapterHop1KeygenAtomic S ℓ b qStart)]
  have hSimId : ∀ {α : Type} (m : OracleComp (unifSpec + BhG S ℓ) α),
      simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ)) (simulateQ (modelE ℓ X25519Pt (BhG S ℓ)).impl m) = m := by
    intro α m
    induction m using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q _ ih =>
        simp only [simulateQ_bind]
        have hq' : simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ)) ((modelE ℓ X25519Pt (BhG S ℓ)).impl q) =
            liftM (OracleSpec.query q) := by
          rcases q with _ | _ <;> (dsimp only [TEmbed.impl, modelE, TEmbed.mid]; rw [id_map, simulateQ_query]; rfl)
        change (simulateQ _ ((modelE ℓ X25519Pt (BhG S ℓ)).impl q) >>= _) = liftM (OracleSpec.query q) >>= _
        rw [hq']
        exact bind_congr ih
  exact hSimId _

/-- **Distributional `deqOnAnsPred` equivalence** for `cliAdapterHop1KeygenPureSat` vs
`cliDslBA_hop1Keygen` under every `MP : ModelPrimBundle ℓ X25519Pt` and every answer predicate `P`,
bridging the macro-free `w`-bit `.rand` draw for `Comp.sample (.base .bv256) .unit`. -/
theorem deqOnAnsPred_cliDslBA_hop1Keygen_pureSat
    (S : Setup) (ℓ : ℕ) (b : QueryBudget) {qStart w : ℕ} (hw0 : 0 < w)
    (hq : qStart ≤ 2 ^ (w - 2)) (MP : ModelPrimBundle ℓ X25519Pt)
    (A : CliGameAdversary S ℓ (BitVec 512)) (P : (q : (BhG S ℓ).Domain) → (BhG S ℓ).Range q → Prop) :
    deqOnAnsPred (spec := BhG S ℓ) P (cliDslBA_hop1Keygen S ℓ b qStart A)
      (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
        ((cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).eval (fun _ => cliGameAdversaryReassoc A) ())) := by
  rw [simulateQ_simMPrimAdv_cliAdapterHop1KeygenPureSat_eq_reSampR S ℓ b hw0 hq MP A]
  have hDEq := eval_reSampR (atomicSampFn ℓ X25519Pt w hw0) (atomicSampFn_deq ℓ X25519Pt w hw0)
    (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT) (fun _ => cliGameAdversaryReassoc A) ()
  intro σ impl hCoin s
  let impl' : QueryImpl (unifSpec + BhG S ℓ) (StateT σ ProbComp) := fun q =>
    simulateQ impl (restrictAnsPred (spec := BhG S ℓ) P q)
  have hCoin' : CoinUnif (fun n => (e2eBhAdapterIface S ℓ X25519Pt).fwdU n) impl' := fun n st => by
    have hEq : simulateQ impl' ((e2eBhAdapterIface S ℓ X25519Pt).fwdU n) =
      simulateQ impl (advCoin (specAnsPred (BhG S ℓ) P) n) := by
      change simulateQ impl' (query (spec := unifSpec + BhG S ℓ) (Sum.inl n)) =
        simulateQ impl (query (spec := unifSpec + specAnsPred (BhG S ℓ) P) (Sum.inl n))
      rw [simulateQ_HasQuery_query]
      rfl
    rw [hEq]
    exact hCoin n st
  have hSim : ∀ {α : Type} (oa : OracleComp (unifSpec + BhG S ℓ) α),
      simulateQ impl (simulateQ (restrictAnsPred (spec := BhG S ℓ) P) oa) = simulateQ impl' oa := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ => simp | query_bind _ _ ih => simp only [simulateQ_bind, simulateQ_spec_query, impl']; exact bind_congr ih
  rw [hSim, hSim]
  exact (hDEq σ impl' hCoin' s).symm

end DistributionalEquiv


/-! ## §4. `.sample`-Aware Total Compilation (`totalGenCF_sample`, `simpleCompWithSamp_totalGenOKCF`) -/

section TotalCompileWithSamp

private theorem none_notMem_sim_obind_local {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁}
    {spec₂ : OracleSpec ι₂} (impl : QueryImpl spec₁ (OracleComp spec₂)) {α β : Type}
    {m : OracleComp spec₁ (Option α)} {k : α → OracleComp spec₁ (Option β)}
    (hm : none ∉ support (simulateQ impl m)) (hk : ∀ x, none ∉ support (simulateQ impl (k x))) :
    none ∉ support (simulateQ impl (obind m k)) := by
  unfold obind
  rw [simulateQ_bind, mem_support_bind_iff]
  rintro ⟨_ | x, ho, hcont⟩
  · exact hm ho
  · exact hk x hcont

private theorem rightQueriesWithin_pure {ι : Type} {spec : OracleSpec ι} {α : Type} (a : α) (n : ℕ) :
    RightQueriesWithin (pure a : OracleComp (unifSpec + spec) α) n := by simp [RightQueriesWithin]

private theorem rightQueriesWithin_mono_local {ι₂ : Type} {S₂ : OracleSpec ι₂}
    {α : Type} {oa : OracleComp (unifSpec + S₂) α} {m n : ℕ} (hle : m ≤ n) (h : RightQueriesWithin oa m) :
    RightQueriesWithin oa n := by
  induction oa using OracleComp.inductionOn generalizing m n with
  | pure _ => exact rightQueriesWithin_pure _ n
  | query_bind q _ ih =>
      rcases q with u | t
      · simp only [RightQueriesWithin, construct_query_bind] at h ⊢
        exact fun r => ih r hle (h r)
      · simp only [RightQueriesWithin, construct_query_bind] at h ⊢
        exact ⟨by omega, fun r => ih r (by omega) (h.2 r)⟩

private theorem rightQueriesWithin_sim_obind_local {ι₁ ι₃ : Type} {spec₁ : OracleSpec ι₁}
    {S₂ : OracleSpec ι₃} (impl : QueryImpl spec₁ (OracleComp (unifSpec + S₂))) {α β : Type}
    {m : OracleComp spec₁ (Option α)} {k : α → OracleComp spec₁ (Option β)} {q₁ q₂ : ℕ}
    (hm : RightQueriesWithin (simulateQ impl m) q₁) (hk : ∀ x, RightQueriesWithin (simulateQ impl (k x)) q₂) :
    RightQueriesWithin (simulateQ impl (obind m k)) (q₁ + q₂) := by
  unfold obind
  rw [simulateQ_bind]
  refine rightQueriesWithin_bind hm fun o _ => ?_
  rcases o with _ | x
  · rw [simulateQ_pure]
    exact rightQueriesWithin_pure _ q₂
  · exact hk x

private theorem rightQueriesWithin_sim_obind_pure_local {ι₁ ι₃ : Type} {spec₁ : OracleSpec ι₁}
    {S₂ : OracleSpec ι₃} (impl : QueryImpl spec₁ (OracleComp (unifSpec + S₂))) {α β : Type}
    {m : OracleComp spec₁ (Option α)} {f : α → Option β} {q : ℕ}
    (hm : RightQueriesWithin (simulateQ impl m) q) :
    RightQueriesWithin (simulateQ impl (obind m (fun x => pure (f x)))) q :=
  rightQueriesWithin_mono_local (by omega : q + 0 ≤ q)
    (rightQueriesWithin_sim_obind_local impl hm fun _ => by rw [simulateQ_pure]; exact rightQueriesWithin_pure _ 0)

private theorem TotalGenOKCF.mono_local {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {g : Computational.Proofs.WordRAM.Compile.ExprCompile.Gen}
    {len req : ℕ} {F₁ F₂ : Env Γ → ℕ} {cm : Comp O I Γ t} {Q₁ Q₂ : ℕ}
    (h : TotalGenOKCF P w enc A g len req F₁ cm Q₁) (hF : ∀ ρ, F₁ ρ ≤ F₂ ρ) (hQ : Q₁ ≤ Q₂) :
    TotalGenOKCF P w enc A g len req F₂ cm Q₂ := by
  obtain ⟨hl, time, htb, hok⟩ := h
  exact ⟨hl, time, fun ρ => (htb ρ).trans (hF ρ), fun p offs dst room o hr hblk ρ hb =>
    let ⟨F, hAt, hnn, hRQ⟩ := hok p offs dst room o hr hblk ρ hb
    ⟨F, hAt, hnn, fun c => rightQueriesWithin_mono_local hQ (hRQ c)⟩⟩

private theorem no_none_and_zero_rightQ_of_guardRun_map
    {S₀ : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S₀ T} {A : AnsPred I}
    {α β : Type} (f : α → β) (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (m : OracleComp (unifSpec + wireSpec I) (Option α))
    (hNN : none ∉ support (Option.map f <$> guardRun I A m))
    (hRQ : RightQueriesWithin (Option.map f <$> guardRun I A m) 0) :
    none ∉ support (simulateQ (implWhere P) m) ∧ RightQueriesWithin (simulateQ (implWhere P) m) 0 := by
  induction m using OracleComp.inductionOn with
  | pure o =>
      rcases o with _ | a
      · exact absurd (by simp [guardRun]) hNN
      · exact ⟨by simp [simulateQ_pure], by rw [simulateQ_pure]; exact rightQueriesWithin_pure _ 0⟩
  | query_bind q k ih =>
      rcases q with u | t
      · have hEq : Option.map f <$> guardRun I A (liftM (OracleSpec.query (spec := unifSpec +
          wireSpec I) (.inl u)) >>= k) =
            (liftM (OracleSpec.query (spec := unifSpec + wireSpec I) (.inl u)) >>= fun r =>
              Option.map f <$> guardRun I A (k r)) := by
          simp [guardRun, simulateQ_bind, OptionT.run_bind, map_bind,
            Computational.Proofs.WordRAM.Compile.Interface.ansGuard]
        rw [hEq] at hNN hRQ
        have hSub : ∀ r, none ∉ support (Option.map f <$> guardRun I A (k r)) ∧
            RightQueriesWithin (Option.map f <$> guardRun I A (k r)) 0 := fun r =>
          ⟨fun hmem => hNN (by rw [mem_support_bind_iff]; exact ⟨r, by rw [support_liftM]; exact ⟨r, rfl⟩, hmem⟩),
           by simp only [RightQueriesWithin, construct_query_bind] at hRQ; exact hRQ r⟩
        have hSim : simulateQ (implWhere P) (liftM (OracleSpec.query (spec := unifSpec + wireSpec I) (.inl u)) >>= k) =
            (liftM (OracleSpec.query (spec := unifSpec +
              Computational.Proofs.WordRAM.Form1.RestrictSupport.specWhere (wireSpec I) P) (.inl u)) >>=
              fun r => simulateQ (implWhere P) (k r)) := by simp [simulateQ_bind, implWhere]
        rw [hSim]
        exact ⟨by rw [mem_support_bind_iff]; rintro ⟨r, _, hmem⟩; exact (ih r (hSub r).1 (hSub r).2).1 hmem,
          fun r => (ih r (hSub r).1 (hSub r).2).2⟩
      · exfalso
        classical
        have hEq : Option.map f <$> guardRun I A (liftM (OracleSpec.query (spec := unifSpec +
          wireSpec I) (.inr t)) >>= k) =
            (liftM (OracleSpec.query (spec := unifSpec + wireSpec I) (.inr t)) >>= fun ans =>
              if A t.1 t.2 ans then Option.map f <$> guardRun I A (k ans) else pure none) := by
          simp only [guardRun, simulateQ_bind, OptionT.run_bind, map_bind, simulateQ_spec_query,
            Computational.Proofs.WordRAM.Compile.Interface.ansGuard, OptionT.run_lift, Option.elimM, bind_assoc,
              pure_bind, map_pure]
          refine bind_congr fun ans => ?_
          by_cases hA : A t.1 t.2 ans
          · simp only [hA, ↓reduceIte, OptionT.run_pure, pure_bind, Option.elim_some]
          · simp only [Option.elim_some, hA, ↓reduceIte, OptionT.run_failure, pure_bind, Option.elim_none,
              Option.join_none, Option.map_none]
        rw [hEq] at hRQ
        simp only [RightQueriesWithin, construct_query_bind] at hRQ
        omega

private theorem rightQueriesWithin_map_wireCoins {S₀ : Sig} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S₀ T} {α β : Type} (g : α → β) (p : ProbComp α) :
    RightQueriesWithin (g <$> simulateQ (wireCoins I) p) 0 := by
  induction p using OracleComp.inductionOn with
  | pure _ =>
    rw [simulateQ_pure, map_pure]
    exact rightQueriesWithin_pure _ 0
  | query_bind _ _ ih =>
    simp only [simulateQ_bind, map_bind]
    exact ih

private theorem totalGenCF_ret_of_genOK_local {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w B : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t)
    {ge : Computational.Proofs.WordRAM.Compile.ExprCompile.Gen} {le re : ℕ} {Xe : Env Γ → ℕ}
    (hE : Computational.Proofs.WordRAM.Compile.ExprCompile.GenOK w RAMMacros.none enc B ge le re Xe e) :
    TotalGenOKCF P w enc A ge le re (fun ρ => B * e.cost + Xe ρ) (Comp.ret e) 0 := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE
  refine ⟨hlE, tE, hbE, fun p offs dst room o hr hblk ρ hb => ?_⟩
  obtain ⟨gE, hgE⟩ := okE p offs dst room o hr hblk ρ hb (spec := wireSpec I)
  exact ⟨fun c => pure (some (e.eval ρ, gE c)), CompOKG_ret_of e ρ hb hgE,
    fun _ => by simp, fun _ => by rw [simulateQ_pure]; exact rightQueriesWithin_pure _ 0⟩

private theorem totalGenCF_codePrim_local {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S₀)} {u t : Ty S₀} (e : Expr O Γ u)
    (cmPrim : Comp O I (u :: Γ) t) (cmTarget : Comp O I Γ t)
    {ge gP : Computational.Proofs.WordRAM.Compile.ExprCompile.Gen} {le re lP rP Q : ℕ}
    {Fe : Env Γ → ℕ} {FP : Env (u :: Γ) → ℕ}
    (hRet : TotalGenOKCF P w enc A ge le re Fe (Comp.ret e) 0)
    (hPrim : TotalGenOKCF P w enc A gP lP rP FP cmPrim Q)
    (hWE : ∀ ρ, wireEval (Comp.bind (Comp.ret e) cmPrim) ρ = wireEval cmTarget ρ)
    (hFits : ∀ ρ, compFitsW w enc A cmTarget ρ → exprFitsW w enc e ρ ∧ compFitsW w enc A cmPrim (.cons (e.eval ρ) ρ)) :
    TotalGenOKCF P w enc A (Computational.Proofs.WordRAM.Compile.CompGen.codePrim ge le gP)
      (le + lP + 6) (max 3 (max (re + 1) (rP + 2)))
      (fun ρ => Fe ρ + FP (.cons (e.eval ρ) ρ) + 6) cmTarget Q := by
  obtain ⟨hlC, tc, hbC, okC⟩ := hRet
  obtain ⟨hlK, tk, hbK, okK⟩ := hPrim
  let Y : Env Γ → ℕ := fun ρ => FP (.cons (e.eval ρ) ρ)
  refine ⟨fun offs dst o => by simp [codePrim, hlC, hlK, copyFin_length]; omega,
    fun ρ => tc ρ + Y ρ + 6, fun ρ => by
      have := hbC ρ
      dsimp only [Y]
      omega,
    fun p offs dst room o hr hblk ρ hb => ?_⟩
  simp only [codePrim] at hblk
  have h1 := hblk.left.left
  have h2 := blockAt_cast (o + le) hblk.left.right (by rw [hlC])
  have h3 := blockAt_cast (o + le + lP) hblk.right (by simp only [List.length_append, hlC, hlK]; omega)
  obtain ⟨Fc_m, hcAt, hcNN, hcRQ⟩ := okC p offs (dst + 1) (room - 1) o (by omega) h1 ρ hb
  choose Fk_m hkAll using fun x : u.denote =>
    okK p ((dst + 1) :: offs) (dst + 2) (room - 2) (o + le) (by omega) h2 (.cons x ρ) hb
  have hBindAt := CompOKG_bind_of (Comp.ret e) cmPrim offs dst room o le lP tc tk Y (by omega)
    (fun ρ' x hx => by obtain rfl := eq_of_mem_gsupp_ret hx; exact hbK (.cons (e.eval ρ') ρ')) ρ hb hcAt (fun x =>
      (hkAll x).1) h3
  have hWA : wireEvalA I A (Comp.bind (Comp.ret e) cmPrim) ρ = wireEvalA I A cmTarget ρ := by
    unfold wireEvalA
    rw [hWE ρ]
  refine ⟨bindModel dst Fc_m Fk_m,
    ⟨fun c => (hBindAt.1 c).trans hWA, hBindAt.2.mono
      (fun c ⟨hFP, hfit⟩ => let ⟨hef, hpf⟩ := hFits ρ hfit; ⟨hFP, ⟨hef, fun x hx => by
        obtain rfl := eq_of_mem_gsupp_ret hx; exact ⟨exprFitsW_val w enc e ρ hFP.2.2.2.2.2.2 hef, hpf⟩⟩⟩)
      (fun _ _ _ _ ⟨hd, hv⟩ => ⟨hd, hWE ρ ▸ hv⟩) le_rfl⟩,
    fun c₀ => none_notMem_sim_obind_local (implWhere P) (hcNN c₀) (fun ac =>
      none_notMem_sim_obind_local (implWhere P) ((hkAll ac.1).2.1 ac.2) (fun _ => by simp)),
    fun c₀ => rightQueriesWithin_mono_local (by omega : 0 + Q ≤ Q)
      (rightQueriesWithin_sim_obind_local (implWhere P) (hcRQ c₀) (fun ac =>
        rightQueriesWithin_sim_obind_pure_local (implWhere P) ((hkAll ac.1).2.2 ac.2)))⟩

/-- Total compilation for `.sample s e`, derived directly from `SampCodeOK` (0 `.inr` queries). -/
theorem totalGenCF_sample {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w B : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S₀)} (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s))
    {ge : Computational.Proofs.WordRAM.Compile.ExprCompile.Gen} {le re : ℕ} {Xe : Env Γ → ℕ}
    (sc : SampCode I)
    (hE : Computational.Proofs.WordRAM.Compile.ExprCompile.GenOK w RAMMacros.none enc B ge le re Xe e)
    (hsc : SampCodeOK (O := O) w RAMMacros.none enc A B sc) :
    TotalGenOKCF P w enc A
      (Computational.Proofs.WordRAM.Compile.CompGen.codePrim ge le (sc.gS s))
      (le + sc.lS s + 6) (max 3 (max (re + 1) (sc.rS s + 2)))
      (fun ρ => B * (Comp.sample s e).cost + (Xe ρ + (sc.XS s (e.eval ρ) + 6)))
      (Comp.sample s e) 0 := by
  obtain ⟨hlS, hSΓ⟩ := hsc s
  obtain ⟨tS, hbS, okS⟩ := hSΓ Γ
  have hPrimGen : TotalGenOKCF P w enc A (sc.gS s) (sc.lS s) (sc.rS s)
      (fun ρ' => B * I.smp.sCost s + sc.XS s (envHead ρ')) (Comp.sample s (.var .zero) : Comp O I (_ :: Γ) _) 0 :=
    ⟨hlS, tS, fun ρ' => by cases ρ' with | cons x ρ'' => exact hbS x ρ'',
     fun p offs dst room o hr hblk ρ' hb => by
       obtain ⟨F, hEq, hJ⟩ := okS p offs dst room o hr hblk ρ' hb
       have hBoth : ∀ c, none ∉ support (simulateQ (implWhere P) (F c)) ∧ RightQueriesWithin (simulateQ
         (implWhere P) (F c)) 0 :=
         fun c => no_none_and_zero_rightQ_of_guardRun_map Prod.fst P (F c)
           (by rw [hEq c, wireEvalA_sample, support_map]; rintro ⟨_, _, h⟩; cases h)
           (by rw [hEq c, wireEvalA_sample]; exact rightQueriesWithin_map_wireCoins some _)
       exact ⟨F, ⟨hEq, hJ⟩, fun c => (hBoth c).1, fun c => (hBoth c).2⟩⟩
  refine TotalGenOKCF.mono_local (totalGenCF_codePrim_local P e _ (Comp.sample s e)
    (totalGenCF_ret_of_genOK_local P e hE) hPrimGen (fun _ => by simp only [wireEval, Expr.eval]; rfl)
    (fun _ h => ⟨h.1, trivial, h.2⟩)) ?_ le_rfl
  intro ρ
  dsimp only [Comp.cost, envHead]
  simp only [Nat.mul_add]
  omega

/-- **`.sample`-aware total compilation (`simpleCompWithSamp_totalGenOKCF`)**: extends
`CliHop1QueryTotal.simpleComp_totalGenOKCF` to `SimpleCompWithSamp` via `totalGenCF_sample`
(`Q = cm.queries (fun _ => 1) (fun _ => 0)` — `.sample` contributes `0` oracle queries). -/
theorem simpleCompWithSamp_totalGenOKCF {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {U_op : {_ : O.Op} → Prop} (U_tag : I.Tag → Prop)
    {w B : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (hE : ExtOKOn (@U_op) w RAMMacros.none enc B E)
    (hB : 28 ≤ B) (hwB : 23 * w + 30 ≤ 128 * B)
    (hsc : SampCodeOK (O := O) w RAMMacros.none enc A B sc)
    (hQTot : ∀ g, U_tag g →
      TotalPrimOKC (O := O) P w enc A (qc.gQ g) (qc.lQ g) (qc.rQ g)
        (fun _ => Comp.query g (.var .zero)) (fun x => B * I.qCost g + qc.XQ g x))
    {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hSimple : SimpleCompWithSamp cm)
    (hX : CompXB A E (asmExtCodeC sc qc concreteCompMapCfmCode) cm X)
    (hO : CompOps (@U_op) cm) (hQ : QueriesIn U_tag cm) :
    let EC := asmExtCodeC (O := O) sc qc concreteCompMapCfmCode
    TotalGenOKCF P w enc A (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm)
      (fun ρ => B * cm.cost + X ρ) cm (cm.queries (fun _ => 1) (fun _ => 0)) ∧
    TotalGenOKCF P w enc A (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm)
      (fun ρ => B * costAtS cm ρ + X ρ) cm (cm.queries (fun _ => 1) (fun _ => 0)) := by
  intro EC
  have hExpr : ∀ {Γ' : List (Ty S₀)} {t' : Ty S₀} (e : Expr O Γ' t'), ExprOps (@U_op) e →
      Computational.Proofs.WordRAM.Compile.ExprCompile.GenOK w RAMMacros.none enc B
        (compileExpr w E e) (exprLen E e) (exprReq E e) (exprExtra E e) e :=
    fun e he => compileExpr_okOn E hE hB hwB e he
  induction hX with
  | ret e X h =>
      have hR : TotalGenOKCF P w enc A (compileExpr w E e) (exprLen E e) (exprReq E e)
          (fun ρ => B * (Comp.ret (I := I) e).cost + X ρ) (Comp.ret e) 0 :=
        TotalGenOKCF.mono_local (totalGenCF_ret_of_genOK_local P e (hExpr e hO))
          (fun ρ => by have := h ρ; dsimp only [Comp.cost]; rw [Nat.mul_add, Nat.mul_one]; omega) le_rfl
      exact ⟨hR, hR⟩
  | sample s e X h =>
      have hS := TotalGenOKCF.mono_local (F₂ := fun ρ => B * (Comp.sample s e).cost + X ρ)
        (totalGenCF_sample P s e sc (hExpr e hO) hsc) (fun ρ => by
        have h1 := h ρ
        dsimp only [EC, asmExtCodeC, Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles.mkExtCodeC] at h1; omega) le_rfl
      exact ⟨hS, hS⟩
  | query g e X h =>
      obtain ⟨hlQ, hQΓ⟩ := hQTot g hQ
      obtain ⟨tQ, hbQ, okQ⟩ := hQΓ _
      have hPrim : TotalGenOKCF P w enc A (qc.gQ g) (qc.lQ g) (qc.rQ g)
          (fun ρ' => B * I.qCost g + qc.XQ g (envHead ρ')) (Comp.query g (.var .zero) : Comp O I (_ :: _) _) 1 :=
        ⟨hlQ, tQ, fun ρ' => by cases ρ' with | cons x ρ'' => simpa only [envHead_cons] using hbQ x ρ'', okQ⟩
      have hQ1 := TotalGenOKCF.mono_local (F₂ := fun ρ => B * (Comp.query g e).cost + X ρ)
        (totalGenCF_codePrim_local P e _ (Comp.query g e)
          (totalGenCF_ret_of_genOK_local P e (hExpr e hO)) hPrim (fun _ => by simp only [wireEval, Expr.eval]; rfl)
          (fun _ h => ⟨h.1, trivial, h.2⟩))
        (fun ρ => by
          have h1 := h ρ
          dsimp only [EC, asmExtCodeC, Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles.mkExtCodeC,
            Comp.cost, envHead] at h1 ⊢
          simp only [Nat.mul_add]; omega) le_rfl
      exact ⟨hQ1, hQ1⟩
  | bind c k Xc Xk X _ _ h ihc ihk =>
      obtain ⟨ihcS, ihcA⟩ := ihc hSimple.1 hO.1 hQ.1
      obtain ⟨ihkS, ihkA⟩ := ihk hSimple.2 hO.2 hQ.2
      have mkBind : ∀ {Fc Fk : Env _ → ℕ} (Y : Env _ → ℕ)
          (hC : TotalGenOKCF P w enc A (compileComp w E EC c) (compLen E EC c) (compReq E EC c) Fc c (c.queries
            (fun _ => 1) (fun _ => 0)))
          (hK : TotalGenOKCF P w enc A (compileComp w E EC k) (compLen E EC k) (compReq E EC k) Fk k (k.queries
            (fun _ => 1) (fun _ => 0)))
          (_ : ∀ ρ, ∀ x ∈ gsupp I A (wireEval c ρ), Fk (.cons x ρ) ≤ Y ρ),
          TotalGenOKCF P w enc A
            (codeLet (compileComp w E EC c) (compileComp w E EC k) (compLen E EC c) (compLen E EC k))
            (compLen E EC c + compLen E EC k + 6) (max 3 (max (compReq E EC c + 1) (compReq E EC k + 2)))
            (fun ρ => Fc ρ + Y ρ + 6) (Comp.bind c k) (c.queries (fun _ => 1) (fun _ => 0) + k.queries (fun _ =>
              1) (fun _ => 0)) := by
        intro Fc Fk Y hC hK hY
        obtain ⟨hlC, tc, hbC, okC⟩ := hC
        obtain ⟨hlK, tk, hbK, okK⟩ := hK
        refine ⟨fun offs dst o => by simp [codeLet, hlC, hlK, copyFin_length]; omega,
          fun ρ => tc ρ + Y ρ + 6, fun ρ => by
            have := hbC ρ
            dsimp only
            omega,
          fun p offs dst room o hr hblk ρ hb => ?_⟩
        simp only [codeLet] at hblk
        have h1 := hblk.left.left
        have h2 := blockAt_cast (o + compLen E EC c) hblk.left.right (by rw [hlC])
        have h3 := blockAt_cast (o + compLen E EC c +
          compLen E EC k) hblk.right (by simp only [List.length_append, hlC, hlK]; omega)
        obtain ⟨Fc_m, hcAt, hcNN, hcRQ⟩ := okC p offs (dst + 1) (room - 1) o (by omega) h1 ρ hb
        choose Fk_m hkAll using fun x =>
          okK p ((dst + 1) :: offs) (dst + 2) (room - 2) (o + compLen E EC c) (by omega) h2 (.cons x ρ) hb
        exact ⟨bindModel dst Fc_m Fk_m,
          CompOKG_bind_of c k offs dst room o (compLen E EC c) (compLen E EC k) tc tk Y (by omega)
            (fun ρ' x hx => (hbK (.cons x ρ')).trans (hY ρ' x hx)) ρ hb hcAt (fun x => (hkAll x).1) h3,
          fun c₀ => none_notMem_sim_obind_local (implWhere P) (hcNN c₀) (fun ac =>
            none_notMem_sim_obind_local (implWhere P) ((hkAll ac.1).2.1 ac.2) (fun _ => by simp)),
          fun c₀ => rightQueriesWithin_sim_obind_local (implWhere P) (hcRQ c₀) (fun ac =>
            rightQueriesWithin_sim_obind_pure_local (implWhere P) ((hkAll ac.1).2.2 ac.2))⟩
      refine ⟨TotalGenOKCF.mono_local (mkBind (fun ρ => B * k.cost +
        (X ρ - Xc ρ)) ihcS ihkS (fun ρ x hx => by have := (h ρ).2 x hx; omega))
          (fun ρ => by have := (h ρ).1; dsimp only [Comp.cost]; simp only [Nat.mul_add, Nat.mul_one]; omega) le_rfl,
        TotalGenOKCF.mono_local (mkBind (fun ρ =>
          B * (match c.pureEval? ρ with | some x => costAtS k (.cons x ρ) | none => k.cost) + (X ρ - Xc ρ))
          ihcA ihkA (fun ρ x hx => by
            have h2 := (h ρ).2 x hx
            rcases hp : c.pureEval? ρ with _ | x0
            · have := Nat.mul_le_mul_left B (costAtS_le_cost k (.cons x ρ))
              dsimp only
              omega
            · obtain rfl := Computational.Proofs.WordRAM.Form1.GenOKCAt.eq_of_mem_gsupp_of_pureEval? A hp hx; dsimp only; omega))
          (fun ρ => by have h1 := (h ρ).1; dsimp only [costAtS]; rcases c.pureEval? ρ with _ | x0 <;> simp only [Nat.mul_add, Nat.mul_one] <;> omega) le_rfl⟩
  | ite b c d Xc Xd X _ _ h ihc ihd =>
      obtain ⟨ihcS, ihcA⟩ := ihc hSimple.1 hO.2.1 hQ.1
      obtain ⟨ihdS, ihdA⟩ := ihd hSimple.2 hO.2.2 hQ.2
      have mkIte : ∀ {Fc Fd : Env _ → ℕ}
          (hC : TotalGenOKCF P w enc A (compileComp w E EC c) (compLen E EC c) (compReq E EC c) Fc c (c.queries
            (fun _ => 1) (fun _ => 0)))
          (hD : TotalGenOKCF P w enc A (compileComp w E EC d) (compLen E EC d) (compReq E EC d) Fd d (d.queries
            (fun _ => 1) (fun _ => 0))),
          TotalGenOKCF P w enc A
            (codeIte (compileExpr w E b) (compileComp w E EC c) (compileComp w E EC d) (exprLen E b)
            (compLen E EC c) (compLen E EC d))
            (exprLen E b + 4 + (compLen E EC d + 2 + compLen E EC c)) (max 2 (max (exprReq E b +
              1) (max (compReq E EC c) (compReq E EC d))))
            (fun ρ => B * b.cost + exprExtra E b ρ + (if b.eval ρ then Fc ρ else Fd ρ) + B)
            (Comp.ite b c d) (max (c.queries (fun _ => 1) (fun _ => 0)) (d.queries (fun _ => 1) (fun _ => 0))) := by
        intro Fc Fd hC hD
        obtain ⟨hlB, tB, hbB, okB⟩ := hExpr b hO.1
        obtain ⟨hlC, tC, hbC, okC⟩ := hC
        obtain ⟨hlD, tD, hbD, okD⟩ := hD
        refine ⟨fun offs dst o => by simp [codeIte, hlB, hlC, hlD, iteHead_length]; omega,
          fun ρ => tB ρ + (if b.eval ρ then tC ρ else tD ρ) + 6,
          fun ρ => by
            have := hbB ρ
            have := hbC ρ
            have := hbD ρ
            dsimp only
            split_ifs <;> omega,
          fun p offs dst room o hr hblk ρ hb => ?_⟩
        simp only [codeIte] at hblk
        have hB' := hblk.left.left.left.left.left
        have hH := blockAt_cast (o + exprLen E b) hblk.left.left.left.left.right (by rw [hlB])
        have hbr := BlockAt.singleton (blockAt_cast (o + (exprLen E b +
          4)) hblk.left.left.left.right (by simp only [List.length_append, hlB, iteHead_length]))
        have hD' := blockAt_cast (o + (exprLen E b + 4) +
          1) hblk.left.left.right (by simp only [List.length_append, List.length_cons, List.length_nil, hlB, iteHead_length]; omega)
        have hj := BlockAt.singleton (blockAt_cast (o + (exprLen E b + 4) + 1 +
          compLen E EC d)
          hblk.left.right (by simp only [List.length_append, List.length_cons, List.length_nil, hlB, hlD, iteHead_length]; omega))
        have hC' := blockAt_cast (o + (exprLen E b + 4) + compLen E EC d +
          2) hblk.right (by simp only [List.length_append, List.length_cons, List.length_nil, hlB, hlD, iteHead_length]; omega)
        obtain ⟨gX, hgX⟩ := okB p offs (dst + 1) (room - 1) o (by omega) hB' ρ hb (spec := wireSpec I)
        obtain ⟨FC, hCAt, hCNN, hCRQ⟩ := okC p offs dst room _ (by omega) hC' ρ hb
        obtain ⟨FD, hDAt, hDNN, hDRQ⟩ := okD p offs dst room _ (by omega) hD' ρ hb
        exact ⟨iteModel dst o (exprLen E b) (compLen E EC c) (compLen E EC d) (b.eval ρ) gX FC FD,
          CompOKG_ite_of b c d offs dst room o (exprLen E b) (compLen E EC c) (compLen E EC d) tB tC tD
            (by omega) ρ hb hgX hH hbr hDAt hj hCAt,
          fun _ => by
            unfold iteModel
            cases b.eval ρ
            exact none_notMem_sim_obind_local (implWhere P) (hDNN _) (fun _ => by simp)
            exact hCNN _,
          fun _ => by
            unfold iteModel
            cases b.eval ρ
            · exact rightQueriesWithin_mono_local (le_max_right _ _) (rightQueriesWithin_sim_obind_pure_local
                (implWhere P) (hDRQ _))
            · exact rightQueriesWithin_mono_local (le_max_left _ _) (hCRQ _)⟩
      exact ⟨TotalGenOKCF.mono_local (mkIte ihcS ihdS) (fun ρ => by
          have h1 := h ρ
          have hcM := Nat.mul_le_mul_left B (le_max_left c.cost d.cost)
          have hdM := Nat.mul_le_mul_left B (le_max_right c.cost d.cost)
          dsimp only [Comp.cost]; split_ifs at h1 ⊢ <;> simp only [Nat.mul_add, Nat.mul_one] <;> omega) le_rfl,
        TotalGenOKCF.mono_local (mkIte ihcA ihdA) (fun ρ => by
          have h1 := h ρ; dsimp only [costAtS]; split_ifs at h1 ⊢ <;> simp only [Nat.mul_add, Nat.mul_one] <;> omega) le_rfl⟩
  | caseOpt e n s Xn Xs X _ _ h ihn ihs =>
      obtain ⟨ihnS, ihnA⟩ := ihn hSimple.1 hO.2.1 hQ.1
      obtain ⟨ihsS, ihsA⟩ := ihs hSimple.2 hO.2.2 hQ.2
      have mkOpt : ∀ {Fn Fs : Env _ → ℕ}
          (hN : TotalGenOKCF P w enc A (compileComp w E EC n) (compLen E EC n) (compReq E EC n) Fn n (n.queries
            (fun _ => 1) (fun _ => 0)))
          (hS : TotalGenOKCF P w enc A (compileComp w E EC s) (compLen E EC s) (compReq E EC s) Fs s (s.queries
            (fun _ => 1) (fun _ => 0))),
          TotalGenOKCF P w enc A
            (codeCaseOpt (compileExpr w E e) (compileComp w E EC n) (compileComp w E EC s) (exprLen E e)
            (compLen E EC n) (compLen E EC s))
            (exprLen E e + 4 + (compLen E EC n + 2 + (9 + compLen E EC s + 6))) (max 4 (max (exprReq E e +
              1) (max (compReq E EC n) (compReq E EC s + 3))))
            (fun ρ => B * e.cost + exprExtra E e ρ + Option.elim (e.eval ρ) (Fn ρ) (fun v => Fs (.cons v ρ)) + B)
            (Comp.caseOpt e n s) (max (n.queries (fun _ => 1) (fun _ => 0)) (s.queries (fun _ => 1) (fun _ => 0))) := by
        intro Fn Fs hN hS
        obtain ⟨hlE, tE, hbE, okE⟩ := hExpr e hO.1
        obtain ⟨hlN, tN, hbN, okN⟩ := hN
        obtain ⟨hlS, tS, hbS, okS⟩ := hS
        refine ⟨fun offs dst
          o => by simp [codeCaseOpt, hlE, hlN, hlS, iteHead_length, payloadCopy_length, copyFin_length]; omega,
          fun ρ => tE ρ + (4 + (caseOptArm e tN tS ρ + 2)),
          fun ρ => by
            have harm : caseOptArm e tN tS ρ ≤ Option.elim (e.eval ρ) (Fn ρ) (fun v => Fs (.cons v ρ)) + 15 := by
              unfold caseOptArm
              cases e.eval ρ with
              | none =>
                have := hbN ρ
                simp only [Option.elim]
                omega
              | some v =>
                have := hbS (.cons v ρ)
                simp only [Option.elim]
                omega
            have := hbE ρ
            dsimp only
            omega,
          fun p offs dst room o hr hblk ρ hb => ?_⟩
        simp only [codeCaseOpt] at hblk
        have hE' := hblk.left.left.left.left.left.left.left
        have hH := blockAt_cast (o + exprLen E e) hblk.left.left.left.left.left.left.right (by rw [hlE])
        have hbr := BlockAt.singleton (blockAt_cast (o + (exprLen E e +
          4)) hblk.left.left.left.left.left.right (by simp only [List.length_append, hlE, iteHead_length]))
        have hN' := blockAt_cast (o + (exprLen E e + 4) +
          1) hblk.left.left.left.left.right (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, iteHead_length]; omega)
        have hj := BlockAt.singleton (blockAt_cast (o + (exprLen E e + 4) + 1 +
          compLen E EC n)
          hblk.left.left.left.right (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlN, iteHead_length]; omega))
        have hpc := blockAt_cast (o + (exprLen E e + 4) + compLen E EC n +
          2) hblk.left.left.right (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlN, iteHead_length]; omega)
        have hS' := blockAt_cast (o + (exprLen E e + 4) + compLen E EC n + 2 +
          9) hblk.left.right (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlN, iteHead_length, payloadCopy_length]; omega)
        have hfin :=
          blockAt_cast (o + (exprLen E e + 4) + compLen E EC n + 2 + 9 +
          compLen E EC s)
          hblk.right (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlN, hlS, iteHead_length, payloadCopy_length]; omega)
        obtain ⟨gS, hgS⟩ := okE p offs (dst + 1) (room - 1) o (by omega) hE' ρ hb (spec := wireSpec I)
        obtain ⟨FN, hNAt, hNNN, hNRQ⟩ := okN p offs dst room _ (by omega) hN' ρ hb
        choose FB hSAll using fun v => okS p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) hS' (.cons v ρ) hb
        exact ⟨caseOptModel dst o (exprLen E e) (compLen E EC n) (compLen E EC s) (e.eval ρ) gS FN FB,
          CompOKG_caseOpt_of e n s offs dst room o (exprLen E e) (compLen E EC n) (compLen E EC s) tE tN tS
            (by omega) ρ hb hgS hH hbr hNAt hj hpc (fun v => (hSAll v).1) hfin,
          fun _ => by
            unfold caseOptModel caseGenModel armBindModel
            cases e.eval ρ with
            | none => exact none_notMem_sim_obind_local (implWhere P) (hNNN _) (fun _ => by simp)
            | some v => exact none_notMem_sim_obind_local (implWhere P) ((hSAll v).2.1 _) (fun _ => by simp),
          fun _ => by
            unfold caseOptModel caseGenModel armBindModel
            cases e.eval ρ with
            | none =>
              exact rightQueriesWithin_mono_local (le_max_left _ _) (rightQueriesWithin_sim_obind_pure_local
                (implWhere P) (hNRQ _))
            | some v => exact rightQueriesWithin_mono_local (le_max_right _ _) (rightQueriesWithin_sim_obind_pure_local (implWhere P) ((hSAll v).2.2 _))⟩
      exact ⟨TotalGenOKCF.mono_local (mkOpt ihnS ihsS) (fun ρ => by
          have h1 := h ρ
          have hnM := Nat.mul_le_mul_left B (le_max_left n.cost s.cost)
          have hsM := Nat.mul_le_mul_left B (le_max_right n.cost s.cost)
          dsimp only [Comp.cost]; cases hEv : e.eval ρ <;> simp only [hEv, Option.elim] at h1 ⊢ <;> simp only [Nat.mul_add, Nat.mul_one] <;> omega) le_rfl,
        TotalGenOKCF.mono_local (mkOpt ihnA ihsA) (fun ρ => by
          have h1 := h ρ; dsimp only [costAtS]; cases hEv : e.eval ρ <;> simp only [hEv, Option.elim] at h1 ⊢ <;> simp only [Nat.mul_add, Nat.mul_one] <;> omega) le_rfl⟩
  | caseSum e l r Xl Xr X _ _ h ihl ihr =>
      obtain ⟨ihlS, ihlA⟩ := ihl hSimple.1 hO.2.1 hQ.1
      obtain ⟨ihrS, ihrA⟩ := ihr hSimple.2 hO.2.2 hQ.2
      have mkSum : ∀ {Fl Fr : Env _ → ℕ}
          (hL : TotalGenOKCF P w enc A (compileComp w E EC l) (compLen E EC l) (compReq E EC l) Fl l (l.queries
            (fun _ => 1) (fun _ => 0)))
          (hR : TotalGenOKCF P w enc A (compileComp w E EC r) (compLen E EC r) (compReq E EC r) Fr r (r.queries
            (fun _ => 1) (fun _ => 0))),
          TotalGenOKCF P w enc A
            (codeCaseSum (compileExpr w E e) (compileComp w E EC l) (compileComp w E EC r) (exprLen E e)
            (compLen E EC l) (compLen E EC r))
            (exprLen E e + 7 + ((9 + compLen E EC l + 6) + 2 + (9 + compLen E EC r + 6))) (max 4 (max (exprReq E e +
              1) (max (compReq E EC l + 3) (compReq E EC r + 3))))
            (fun ρ => B * e.cost + exprExtra E e ρ + Sum.elim (fun a => Fl (.cons a ρ)) (fun b =>
              Fr (.cons b ρ)) (e.eval ρ) + B)
            (Comp.caseSum e l r) (max (l.queries (fun _ => 1) (fun _ => 0)) (r.queries (fun _ => 1) (fun _ => 0))) := by
        intro Fl Fr hL hR
        obtain ⟨hlE, tE, hbE, okE⟩ := hExpr e hO.1
        obtain ⟨hlL, tL, hbL, okL⟩ := hL
        obtain ⟨hlR, tR, hbR, okR⟩ := hR
        refine ⟨fun offs dst
          o => by simp [codeCaseSum, hlE, hlL, hlR, sumHead_length, payloadCopy_length, copyFin_length]; omega,
          fun ρ => tE ρ + (7 + (caseSumArm e tL tR ρ + 2)),
          fun ρ => by
            have harm : caseSumArm e tL tR ρ ≤ Sum.elim (fun a => Fl (.cons a ρ)) (fun b => Fr (.cons b ρ)) (e.eval ρ) + 15 := by
              unfold caseSumArm
              cases e.eval ρ with
              | inl a =>
                have := hbL (.cons a ρ)
                simp only [Sum.elim_inl]
                omega
              | inr b =>
                have := hbR (.cons b ρ)
                simp only [Sum.elim_inr]
                omega
            have := hbE ρ
            dsimp only
            omega,
          fun p offs dst room o hr hblk ρ hb => ?_⟩
        simp only [codeCaseSum] at hblk
        have hE' := hblk.left.left.left.left.left.left.left.left.left
        have hH := blockAt_cast (o + exprLen E e) hblk.left.left.left.left.left.left.left.left.right (by rw [hlE])
        have hbr := BlockAt.singleton (blockAt_cast (o + (exprLen E e +
          7)) hblk.left.left.left.left.left.left.left.right (by simp only [List.length_append, hlE, sumHead_length]))
        have hpcL :=
          blockAt_cast (o + (exprLen E e + 7) +
          1) hblk.left.left.left.left.left.left.right (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, sumHead_length]; omega)
        have hL' := blockAt_cast (o + (exprLen E e + 7) + 1 +
          9) hblk.left.left.left.left.left.right (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, sumHead_length, payloadCopy_length]; omega)
        have hfinL :=
          blockAt_cast (o + (exprLen E e + 7) + 1 + 9 +
          compLen E EC l)
          hblk.left.left.left.left.right (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL, sumHead_length, payloadCopy_length]; omega)
        have hj := BlockAt.singleton (blockAt_cast (o + (exprLen E e + 7) + 1 + (9 + compLen E EC l +
          6)) hblk.left.left.left.right (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL, sumHead_length, payloadCopy_length, copyFin_length]; omega))
        have hpcR :=
          blockAt_cast (o + (exprLen E e + 7) + (9 + compLen E EC l + 6) +
          2) hblk.left.left.right (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL, sumHead_length, payloadCopy_length, copyFin_length]; omega)
        have hR' := blockAt_cast (o + (exprLen E e + 7) + (9 + compLen E EC l + 6) + 2 +
          9) hblk.left.right (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL, sumHead_length, payloadCopy_length, copyFin_length]; omega)
        have hfinR :=
          blockAt_cast (o + (exprLen E e + 7) + (9 + compLen E EC l + 6) + 2 + 9 +
          compLen E EC r)
          hblk.right (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL, hlR, sumHead_length, payloadCopy_length, copyFin_length]; omega)
        obtain ⟨gS, hgS⟩ := okE p offs (dst + 1) (room - 1) o (by omega) hE' ρ hb (spec := wireSpec I)
        choose FL hLAll using fun a => okL p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) hL' (.cons a ρ) hb
        choose FR hRAll using fun b => okR p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) hR' (.cons b ρ) hb
        exact ⟨caseSumModel dst o (exprLen E e) (compLen E EC l) (compLen E EC r) (e.eval ρ) gS FL FR,
          CompOKG_caseSum_of e l r offs dst room o (exprLen E e) (compLen E EC l) (compLen E EC r) tE tL tR
            (by omega) ρ hb hgS hH hbr hpcL (fun a => (hLAll a).1) hfinL hj hpcR (fun b => (hRAll b).1) hfinR,
          fun _ => by
            unfold caseSumModel caseGenModel armBindModel
            cases e.eval ρ with
            | inl a =>
              exact none_notMem_sim_obind_local (implWhere P) (none_notMem_sim_obind_local (implWhere P)
                ((hLAll a).2.1 _) (fun _ => by simp)) (fun _ => by simp)
            | inr b => exact none_notMem_sim_obind_local (implWhere P) ((hRAll b).2.1 _) (fun _ => by simp),
          fun _ => by
            unfold caseSumModel caseGenModel armBindModel
            cases e.eval ρ with
            | inl a =>
              exact rightQueriesWithin_mono_local (le_max_left _ _) (rightQueriesWithin_sim_obind_pure_local
                (implWhere P) (rightQueriesWithin_sim_obind_pure_local (implWhere P) ((hLAll a).2.2 _)))
            | inr b => exact rightQueriesWithin_mono_local (le_max_right _ _) (rightQueriesWithin_sim_obind_pure_local (implWhere P) ((hRAll b).2.2 _))⟩
      exact ⟨TotalGenOKCF.mono_local (mkSum ihlS ihrS) (fun ρ => by
          have h1 := h ρ
          have hlM := Nat.mul_le_mul_left B (le_max_left l.cost r.cost)
          have hrM := Nat.mul_le_mul_left B (le_max_right l.cost r.cost)
          dsimp only [Comp.cost]; cases hEv : e.eval ρ <;> simp only [hEv, Sum.elim_inl, Sum.elim_inr] at h1 ⊢ <;> simp only [Nat.mul_add, Nat.mul_one] <;> omega) le_rfl,
        TotalGenOKCF.mono_local (mkSum ihlA ihrA) (fun ρ => by
          have h1 := h ρ; dsimp only [costAtS]; cases hEv : e.eval ρ <;> simp only [hEv, Sum.elim_inl, Sum.elim_inr] at h1 ⊢ <;> simp only [Nat.mul_add, Nat.mul_one] <;> omega) le_rfl⟩
  | iter _ _ _ _ _ _ _ _ | findM _ _ _ _ _ _ _ | anyM _ _ _ _ _ _ _
  | mapM _ _ _ _ _ _ _ | consumeFirstM _ _ _ _ _ _ _ _ | foldM _ _ _ _ _ _ _ _ _ => exact nomatch hSimple

end TotalCompileWithSamp

/-! ## §5. Exact Metrics, `costAtS ≤ 200` on `.roQuery`, Size, Cost, & Per-Kind Time Bounds -/

section MetricsAndBudgets

private theorem reSampC_compSize_costAtS_any {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (f : SampFn I) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t),
      compSize (reSampC f c) = compSize c ∧ ∀ ρ, costAtS (reSampC f c) ρ = costAtS c ρ
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => ⟨rfl, fun _ => rfl⟩
  | _, _, .bind c k => by
      obtain ⟨cs1, ca1⟩ := reSampC_compSize_costAtS_any f c
      obtain ⟨cs2, ca2⟩ := reSampC_compSize_costAtS_any f k
      refine ⟨by simp only [reSampC, compSize, cs1, cs2], fun ρ => ?_⟩
      simp only [reSampC, costAtS, ca1 ρ, Computational.Proofs.WordRAM.Compile.ReSamp.pureEval?_reSampC_apply f c ρ,
        Computational.Proofs.WordRAM.Compile.ReSamp.cost_reSampC f k]
      cases c.pureEval? ρ with | none => rfl | some x => simp only [ca2 (.cons x ρ)]
  | _, _, .ite b c d => by
      obtain ⟨cs1, ca1⟩ := reSampC_compSize_costAtS_any f c
      obtain ⟨cs2, ca2⟩ := reSampC_compSize_costAtS_any f d
      exact ⟨by simp only [reSampC, compSize, cs1, cs2], fun ρ => by simp only [reSampC, costAtS]; cases b.eval ρ <;> simp [ca1 ρ, ca2 ρ]⟩
  | _, _, .caseOpt e n s => by
      obtain ⟨cs1, ca1⟩ := reSampC_compSize_costAtS_any f n
      obtain ⟨cs2, ca2⟩ := reSampC_compSize_costAtS_any f s
      exact ⟨by simp only [reSampC, compSize, cs1, cs2], fun ρ => by simp only [reSampC, costAtS]; cases e.eval ρ with | none => simp [ca1 ρ] | some x => simp [ca2 (.cons x ρ)]⟩
  | _, _, .caseSum e l r => by
      obtain ⟨cs1, ca1⟩ := reSampC_compSize_costAtS_any f l
      obtain ⟨cs2, ca2⟩ := reSampC_compSize_costAtS_any f r
      exact ⟨by simp only [reSampC, compSize, cs1, cs2], fun ρ => by simp only [reSampC, costAtS]; cases e.eval ρ with | inl x => simp [ca1 (.cons x ρ)] | inr y => simp [ca2 (.cons y ρ)]⟩
  | _, _, .iter _ _ body | _, _, .findM _ _ body | _, _, .anyM _ _ body
  | _, _, .mapM _ _ body | _, _, .consumeFirstM _ _ body _ | _, _, .foldM _ _ _ body =>
      ⟨by simp only [reSampC, compSize, (reSampC_compSize_costAtS_any f body).1],
       fun _ => by simp only [reSampC, costAtS, Comp.cost, Computational.Proofs.WordRAM.Compile.ReSamp.cost_reSampC f body]⟩

private theorem liftC_preserves_of_untabled_any {S₀ : Sig} {O : Ops S₀} {P : O.Op → Prop}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (htbl : ∀ o, P o → (tbl o).isSome = false) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t), CompOps P c →
      (liftC I Emb tbl (noStbl I) c).cost = c.cost ∧ (liftC I Emb tbl (noStbl I) c).size = c.size ∧
      compSize (liftC I Emb tbl (noStbl I) c) = compSize c ∧
      (∀ ρ, (liftC I Emb tbl (noStbl I) c).pureEval? ρ = c.pureEval? ρ) ∧
      (∀ ρ, costAtS (liftC I Emb tbl (noStbl I) c) ρ = costAtS c ρ)
  | _, _, .ret e, hp => by
      rw [liftC, liftE_eq_ret_of_qFree_local I Emb tbl (noStbl I) (qFree_of_untabled_local htbl hp)]
      exact ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  | _, _, .sample _ _, hp => by
      have hq := qFree_of_untabled_local htbl hp
      dsimp only [liftC, noStbl]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceDIte, hq, ↓reduceIte]
      exact ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  | _, _, .query _ _, hp => by
      simp only [liftC, qFree_of_untabled_local htbl hp, ↓reduceIte]
      exact ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  | _, _, .bind c k, hp => by
      obtain ⟨c1, s1, cs1, pe1, ca1⟩ := liftC_preserves_of_untabled_any I Emb tbl htbl c hp.1
      obtain ⟨c2, s2, cs2, pe2, ca2⟩ := liftC_preserves_of_untabled_any I Emb tbl htbl k hp.2
      exact ⟨by simp [liftC, Comp.cost, c1, c2], by simp [liftC, Comp.size, s1, s2], by simp [liftC, compSize, cs1, cs2],
        fun ρ => by
          simp only [liftC, Comp.pureEval?, pe1 ρ]
          cases c.pureEval? ρ with | none => rfl | some x => exact pe2 (.cons x ρ),
        fun ρ => by simp only [liftC, costAtS, ca1 ρ, pe1 ρ, c2]; cases c.pureEval? ρ with | none => rfl | some x => simp only [ca2 (.cons x ρ)]⟩
  | _, _, .ite b c d, hp => by
      have hq := qFree_of_untabled_local htbl hp.1
      obtain ⟨c1, s1, cs1, pe1, ca1⟩ := liftC_preserves_of_untabled_any I Emb tbl htbl c hp.2.1
      obtain ⟨c2, s2, cs2, pe2, ca2⟩ := liftC_preserves_of_untabled_any I Emb tbl htbl d hp.2.2
      exact ⟨by simp [liftC, hq, Comp.cost, c1, c2], by simp [liftC, hq, Comp.size, s1, s2], by simp [liftC, hq, compSize, cs1, cs2],
        fun ρ => by
          simp only [liftC, hq, ↓reduceIte, Comp.pureEval?]
          cases b.eval ρ <;> [exact pe2 ρ; exact pe1 ρ],
        fun ρ => by simp only [liftC, hq, ↓reduceIte, costAtS]; cases b.eval ρ <;> simp [ca1 ρ, ca2 ρ]⟩
  | _, _, .caseOpt e n s, hp => by
      have hq := qFree_of_untabled_local htbl hp.1
      obtain ⟨c1, s1, cs1, pe1, ca1⟩ := liftC_preserves_of_untabled_any I Emb tbl htbl n hp.2.1
      obtain ⟨c2, s2, cs2, pe2, ca2⟩ := liftC_preserves_of_untabled_any I Emb tbl htbl s hp.2.2
      exact ⟨by simp [liftC, hq, Comp.cost, c1, c2], by simp [liftC, hq, Comp.size, s1, s2], by simp [liftC, hq, compSize, cs1, cs2],
        fun ρ => by
          simp only [liftC, hq, ↓reduceIte, Comp.pureEval?]
          cases e.eval ρ with | none => exact pe1 ρ | some x => exact pe2 (.cons x ρ),
        fun ρ => by simp only [liftC, hq, ↓reduceIte, costAtS]; cases e.eval ρ with | none => simp [ca1 ρ] | some x => simp [ca2 (.cons x ρ)]⟩
  | _, _, .caseSum e l r, hp => by
      have hq := qFree_of_untabled_local htbl hp.1
      obtain ⟨c1, s1, cs1, pe1, ca1⟩ := liftC_preserves_of_untabled_any I Emb tbl htbl l hp.2.1
      obtain ⟨c2, s2, cs2, pe2, ca2⟩ := liftC_preserves_of_untabled_any I Emb tbl htbl r hp.2.2
      exact ⟨by simp [liftC, hq, Comp.cost, c1, c2], by simp [liftC, hq, Comp.size, s1, s2], by simp [liftC, hq, compSize, cs1, cs2],
        fun ρ => by
          simp only [liftC, hq, ↓reduceIte, Comp.pureEval?]
          cases e.eval ρ with | inl x => exact pe1 (.cons x ρ) | inr y => exact pe2 (.cons y ρ),
        fun ρ => by simp only [liftC, hq, ↓reduceIte, costAtS]; cases e.eval ρ with | inl x => simp [ca1 (.cons x ρ)] | inr y => simp [ca2 (.cons y ρ)]⟩
  | _, _, .iter _ _ body, hp | _, _, .findM _ _ body, hp | _, _, .anyM _ _ body, hp | _, _, .mapM _ _ body, hp => by
      have hq := qFree_of_untabled_local htbl hp.1
      obtain ⟨c1, s1, cs1, _, _⟩ := liftC_preserves_of_untabled_any I Emb tbl htbl body hp.2
      exact ⟨by simp [liftC, hq, Comp.cost, c1], by simp [liftC, hq, Comp.size, s1], by simp [liftC, hq, compSize, cs1],
        fun _ => by simp [liftC, hq, Comp.pureEval?], fun _ => by simp [liftC, hq, costAtS, Comp.cost, c1]⟩
  | _, _, .consumeFirstM _ l p mk, hp => by
      have hq : (qFree tbl l && qFree tbl mk) = true := by
        simp [qFree_of_untabled_local htbl hp.1, qFree_of_untabled_local htbl hp.2.2]
      obtain ⟨c1, s1, cs1, _, _⟩ := liftC_preserves_of_untabled_any I Emb tbl htbl p hp.2.1
      exact ⟨by simp [liftC, hq, Comp.cost, c1], by simp [liftC, hq, Comp.size, s1], by simp [liftC, hq, compSize, cs1],
        fun _ => by simp [liftC, hq, Comp.pureEval?], fun _ => by simp [liftC, hq, costAtS, Comp.cost, c1]⟩
  | _, _, .foldM _ l z f, hp => by
      have hq : (qFree tbl l && qFree tbl z) = true := by
        simp [qFree_of_untabled_local htbl hp.1, qFree_of_untabled_local htbl hp.2.1]
      obtain ⟨c1, s1, cs1, _, _⟩ := liftC_preserves_of_untabled_any I Emb tbl htbl f hp.2.2
      exact ⟨by simp [liftC, hq, Comp.cost, c1], by simp [liftC, hq, Comp.size, s1], by simp [liftC, hq, compSize, cs1],
        fun _ => by simp [liftC, hq, Comp.pureEval?], fun _ => by simp [liftC, hq, costAtS, Comp.cost, c1]⟩

private theorem inlR_preserves_local {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (I' : Iface S₀ T') (Rt : Computational.Proofs.ReductionDsl.OpQuery.RestQ S₀ T') :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I' Γ t),
      (Comp.inlR I' Rt c).cost = c.cost ∧ (Comp.inlR I' Rt c).size = c.size ∧
      compSize (Comp.inlR I' Rt c) = compSize c ∧ (∀ ρ, (Comp.inlR I' Rt c).pureEval? ρ = c.pureEval? ρ) ∧
      (∀ ρ, costAtS (Comp.inlR I' Rt c) ρ = costAtS c ρ)
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  | _, _, .bind c k => by
      obtain ⟨c1, s1, cs1, pe1, ca1⟩ := inlR_preserves_local I' Rt c
      obtain ⟨c2, s2, cs2, pe2, ca2⟩ := inlR_preserves_local I' Rt k
      exact ⟨by simp [Comp.inlR, Comp.cost, c1, c2], by simp [Comp.inlR, Comp.size, s1, s2], by simp [Comp.inlR, compSize, cs1, cs2],
        fun ρ => by
          simp only [Comp.inlR, Comp.pureEval?, pe1 ρ]
          cases c.pureEval? ρ with | none => rfl | some x => exact pe2 (.cons x ρ),
        fun ρ => by simp only [Comp.inlR, costAtS, ca1 ρ, pe1 ρ, c2]; cases c.pureEval? ρ with | none => rfl | some x => simp only [ca2 (.cons x ρ)]⟩
  | _, _, .ite b c d => by
      obtain ⟨c1, s1, cs1, pe1, ca1⟩ := inlR_preserves_local I' Rt c
      obtain ⟨c2, s2, cs2, pe2, ca2⟩ := inlR_preserves_local I' Rt d
      exact ⟨by simp [Comp.inlR, Comp.cost, c1, c2], by simp [Comp.inlR, Comp.size, s1, s2], by simp [Comp.inlR, compSize, cs1, cs2],
        fun ρ => by
          simp only [Comp.inlR, Comp.pureEval?]
          cases b.eval ρ <;> [exact pe2 ρ; exact pe1 ρ],
        fun ρ => by simp only [Comp.inlR, costAtS]; cases b.eval ρ <;> simp [ca1 ρ, ca2 ρ]⟩
  | _, _, .caseOpt e n s => by
      obtain ⟨c1, s1, cs1, pe1, ca1⟩ := inlR_preserves_local I' Rt n
      obtain ⟨c2, s2, cs2, pe2, ca2⟩ := inlR_preserves_local I' Rt s
      exact ⟨by simp [Comp.inlR, Comp.cost, c1, c2], by simp [Comp.inlR, Comp.size, s1, s2], by simp [Comp.inlR, compSize, cs1, cs2],
        fun ρ => by
          simp only [Comp.inlR, Comp.pureEval?]
          cases e.eval ρ with | none => exact pe1 ρ | some x => exact pe2 (.cons x ρ),
        fun ρ => by simp only [Comp.inlR, costAtS]; cases e.eval ρ with | none => simp [ca1 ρ] | some x => simp [ca2 (.cons x ρ)]⟩
  | _, _, .caseSum e l r => by
      obtain ⟨c1, s1, cs1, pe1, ca1⟩ := inlR_preserves_local I' Rt l
      obtain ⟨c2, s2, cs2, pe2, ca2⟩ := inlR_preserves_local I' Rt r
      exact ⟨by simp [Comp.inlR, Comp.cost, c1, c2], by simp [Comp.inlR, Comp.size, s1, s2], by simp [Comp.inlR, compSize, cs1, cs2],
        fun ρ => by
          simp only [Comp.inlR, Comp.pureEval?]
          cases e.eval ρ with | inl x => exact pe1 (.cons x ρ) | inr y => exact pe2 (.cons y ρ),
        fun ρ => by simp only [Comp.inlR, costAtS]; cases e.eval ρ with | inl x => simp [ca1 (.cons x ρ)] | inr y => simp [ca2 (.cons y ρ)]⟩
  | _, _, .iter _ _ body | _, _, .findM _ _ body | _, _, .anyM _ _ body
  | _, _, .mapM _ _ body | _, _, .consumeFirstM _ _ body _ | _, _, .foldM _ _ _ body => by
      obtain ⟨c1, s1, cs1, _, _⟩ := inlR_preserves_local I' Rt body
      exact ⟨by simp [Comp.inlR, Comp.cost, c1], by simp [Comp.inlR, Comp.size, s1], by simp [Comp.inlR, compSize, cs1],
        fun _ => by simp [Comp.inlR, Comp.pureEval?], fun _ => by simp [Comp.inlR, costAtS, Comp.cost, c1]⟩

private theorem exprUnInl_exprSize_local {S₀ : Sig} {O₁ O₂ : Ops S₀} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr (Ops.sum O₁ O₂) Γ t) (he : ExprOps IsInlOp e),
      exprSize (exprUnInl e he) = exprSize e
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _ | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .op (Sum.inl _) a, he =>
    by simp only [exprUnInl, exprSize]; exact congrArg (1 + ·) (exprUnInl_exprSize_local a he.2)
  | _, _, .op (Sum.inr _) _, he => nomatch he.1
  | _, _, .mulK _ a, he | _, _, .divK _ a, he | _, _, .modK _ a, he | _, _, .not a, he | _, _, .fst a, he
  | _, _, .snd a, he | _, _, .inl a, he | _, _, .inr a, he | _, _, .some a, he | _, _, .len a, he | _, _, .tconst a, he => by
      simp only [exprUnInl, exprSize, exprUnInl_exprSize_local a he]
  | _, _, .add a b, he | _, _, .sub a b, he | _, _, .lt a b, he | _, _, .eqN a b, he | _, _, .and a b, he
  | _, _, .pair a b, he | _, _, .cons a b, he | _, _, .take a b, he | _, _, .appendL _ a b, he | _, _, .findB _ a b, he
  | _, _, .anyB _ a b, he | _, _, .mapB _ a b, he | _, _, .tget a b, he | _, _, .letE a b, he => by
      simp only [exprUnInl, exprSize, exprUnInl_exprSize_local a he.1, exprUnInl_exprSize_local b he.2]
  | _, _, .ite a b c, he | _, _, .caseOpt a b c, he | _, _, .caseSum a b c, he | _, _, .foldrB _ a b c, he | _, _, .tset a b c, he => by
      simp only [exprUnInl, exprSize, exprUnInl_exprSize_local a he.1, exprUnInl_exprSize_local b he.2.1,
        exprUnInl_exprSize_local c he.2.2]

private theorem compUnInl_metrics_local {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp (Ops.sum O₁ O₂) I Γ t) (hc : CompOps IsInlOp c),
      compSize (compUnInl c hc) = compSize c ∧ (∀ ρ, (compUnInl c hc).pureEval? ρ = c.pureEval? ρ) ∧
      (∀ ρ, costAtS (compUnInl c hc) ρ = costAtS c ρ)
  | _, _, .ret e, hc =>
      ⟨by simp only [compUnInl, compSize, exprUnInl_exprSize_local e hc],
       fun ρ => by
         simp only [compUnInl, Comp.pureEval?,
           Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl_eval e hc ρ],
       fun _ => by simp only [compUnInl, costAtS, Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl_cost e hc]⟩
  | _, _, .sample _ e, hc | _, _, .query _ e, hc =>
      ⟨by simp only [compUnInl, compSize, exprUnInl_exprSize_local e hc], fun _ => rfl,
       fun _ => by simp only [compUnInl, costAtS, Comp.cost, Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl_cost e hc]⟩
  | _, _, .bind c k, hc => by
      obtain ⟨cs1, pe1, ca1⟩ := compUnInl_metrics_local c hc.1
      obtain ⟨cs2, pe2, ca2⟩ := compUnInl_metrics_local k hc.2
      exact ⟨by simp only [compUnInl, compSize, cs1, cs2],
        fun ρ => by
          simp only [compUnInl, Comp.pureEval?, pe1 ρ]
          cases c.pureEval? ρ with | none => rfl | some x => exact pe2 (.cons x ρ),
        fun ρ => by simp only [compUnInl, costAtS, ca1 ρ, pe1 ρ, compUnInl_cost k hc.2]; cases c.pureEval? ρ with | none => rfl | some x => simp only [ca2 (.cons x ρ)]⟩
  | _, _, .ite b c d, hc => by
      obtain ⟨cs1, pe1, ca1⟩ := compUnInl_metrics_local c hc.2.1
      obtain ⟨cs2, pe2, ca2⟩ := compUnInl_metrics_local d hc.2.2
      exact ⟨by simp only [compUnInl, compSize, exprUnInl_exprSize_local b hc.1, cs1, cs2],
        fun ρ => by
          simp only [compUnInl, Comp.pureEval?, Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl_eval b hc.1 ρ]
          cases b.eval ρ <;> [exact pe2 ρ; exact pe1 ρ],
        fun ρ => by simp only [compUnInl, costAtS, Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl_eval b hc.1 ρ, Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl_cost b hc.1]; cases b.eval ρ <;> simp [ca1 ρ, ca2 ρ]⟩
  | _, _, .caseOpt e n s, hc => by
      obtain ⟨cs1, pe1, ca1⟩ := compUnInl_metrics_local n hc.2.1
      obtain ⟨cs2, pe2, ca2⟩ := compUnInl_metrics_local s hc.2.2
      exact ⟨by simp only [compUnInl, compSize, exprUnInl_exprSize_local e hc.1, cs1, cs2],
        fun ρ => by
          simp only [compUnInl, Comp.pureEval?, Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl_eval e hc.1 ρ]
          cases e.eval ρ with | none => exact pe1 ρ | some x => exact pe2 (.cons x ρ),
        fun ρ => by simp only [compUnInl, costAtS, Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl_eval e hc.1 ρ, Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl_cost e hc.1]; cases e.eval ρ with | none => simp [ca1 ρ] | some x => simp [ca2 (.cons x ρ)]⟩
  | _, _, .caseSum e l r, hc => by
      obtain ⟨cs1, pe1, ca1⟩ := compUnInl_metrics_local l hc.2.1
      obtain ⟨cs2, pe2, ca2⟩ := compUnInl_metrics_local r hc.2.2
      exact ⟨by simp only [compUnInl, compSize, exprUnInl_exprSize_local e hc.1, cs1, cs2],
        fun ρ => by
          simp only [compUnInl, Comp.pureEval?, Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl_eval e hc.1 ρ]
          cases e.eval ρ with | inl x => exact pe1 (.cons x ρ) | inr y => exact pe2 (.cons y ρ),
        fun ρ => by simp only [compUnInl, costAtS, Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl_eval e hc.1 ρ, Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl_cost e hc.1]; cases e.eval ρ with | inl x => simp [ca1 (.cons x ρ)] | inr y => simp [ca2 (.cons y ρ)]⟩
  | _, _, .iter _ e b, hc | _, _, .findM _ e b, hc | _, _, .anyM _ e b, hc | _, _, .mapM _ e b, hc =>
      ⟨by simp only [compUnInl, compSize, exprUnInl_exprSize_local e hc.1, (compUnInl_metrics_local b hc.2).1], fun _ => rfl,
       fun _ => by simp only [compUnInl, costAtS, Comp.cost, Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl_cost e hc.1, compUnInl_cost b hc.2]⟩
  | _, _, .consumeFirstM _ l p mk, hc =>
      ⟨by simp only [compUnInl, compSize, exprUnInl_exprSize_local l hc.1, (compUnInl_metrics_local p hc.2.1).1, exprUnInl_exprSize_local mk hc.2.2], fun _ => rfl,
       fun _ => by simp only [compUnInl, costAtS, Comp.cost, Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl_cost l hc.1, compUnInl_cost p hc.2.1, Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl_cost mk hc.2.2]⟩
  | _, _, .foldM _ l z f, hc =>
      ⟨by simp only [compUnInl, compSize, exprUnInl_exprSize_local l hc.1, exprUnInl_exprSize_local z hc.2.1, (compUnInl_metrics_local f hc.2.2).1], fun _ => rfl,
       fun _ => by simp only [compUnInl, costAtS, Comp.cost, Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl_cost l hc.1, Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl_cost z hc.2.1, compUnInl_cost f hc.2.2]⟩

/-- Exact preservation of phase `.cost`, `.size`, `compSize`, and `costAtS` under `pureAdapterRedOf`
even when `R_orig` contains `.sample` nodes. -/
theorem pureAdapterRedOf_metrics_any (S : Setup) (ℓ : ℕ)
    (MP₀ : CryptoVerification.E2E.RAM.ModelPrimArgs ℓ X25519Pt) (w : ℕ) (hw0 : 0 < w)
    (R_orig : CostedReduction (atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT)
      (e2eBhAdapterIface S ℓ X25519Pt) (BhCliG S ℓ) (e2eBhAdapterCodec S ℓ X25519Pt) .unit .unit .bool .bool)
    (hOp : RedOps IsInlOp R_orig) :
    let P_sat := withAdapterCodecSat w (pureAdapterRedOf S ℓ MP₀ w hw0 R_orig)
    P_sat.init.cost = R_orig.init.cost ∧ P_sat.handle.cost = R_orig.handle.cost ∧
    P_sat.finish.cost = R_orig.finish.cost ∧ P_sat.size = R_orig.size ∧
    compSize P_sat.init = compSize R_orig.init ∧ compSize P_sat.handle = compSize R_orig.handle ∧
    compSize P_sat.finish = compSize R_orig.finish ∧ ∀ ρ, costAtS P_sat.handle ρ = costAtS R_orig.handle ρ := by
  intro P_sat
  obtain ⟨opI, opH, opF⟩ := hOp
  let R₀ := reSampR (I := e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0) R_orig
  let I_r := e2eBhAdapterIfaceR S ℓ X25519Pt w hw0
  let Emb := modelE ℓ X25519Pt (BhG S ℓ)
  let Tbl := modelAdapterTbl (BhG S ℓ) MP₀
  have hTbl : ∀ o, IsInlOp o → (Tbl o).isSome = false := by rintro (_ | _) h <;> [rfl; exact nomatch h]
  have hPhase : ∀ {Γ t} (c : Comp _ (e2eBhAdapterIface S ℓ X25519Pt) Γ t) (hc : CompOps IsInlOp c) (hInl),
      let c' := compUnInl (Comp.inlR (withOpQ I_r Emb Tbl (noStbl I_r)) (adapterRest ℓ X25519Pt (BhG S ℓ))
        (liftC I_r Emb Tbl (noStbl I_r) (reSampC (atomicSampFn ℓ X25519Pt w hw0) c))) hInl
      c'.cost = c.cost ∧ c'.size = c.size ∧ compSize c' = compSize c ∧ ∀ ρ, costAtS c' ρ = costAtS c ρ := by
    intro Γ t c hc hInl
    have hRe := (Computational.Proofs.WordRAM.Compile.ReSamp.compOps_reSampC
      (atomicSampFn ℓ X25519Pt w hw0) IsInlOp c).2 hc
    obtain ⟨lc, ls, lcs, _, lca⟩ := liftC_preserves_of_untabled_any I_r Emb Tbl hTbl _ hRe
    obtain ⟨ic, is, ics, _,
      ica⟩ := inlR_preserves_local (withOpQ I_r Emb Tbl (noStbl I_r)) (adapterRest ℓ X25519Pt (BhG S ℓ)) _
    obtain ⟨ucs, _, uca⟩ := compUnInl_metrics_local _ hInl
    obtain ⟨rcs, rca⟩ := reSampC_compSize_costAtS_any (atomicSampFn ℓ X25519Pt w hw0) c
    exact ⟨(compUnInl_cost _ _).trans (ic.trans (lc.trans
      (Computational.Proofs.WordRAM.Compile.ReSamp.cost_reSampC _ c))),
      (compUnInl_size _ _).trans (is.trans (ls.trans (Computational.Proofs.WordRAM.Compile.ReSamp.size_reSampC _ c))),
      ucs.trans (ics.trans (lcs.trans rcs)), fun ρ => (uca ρ).trans ((ica ρ).trans ((lca ρ).trans (rca ρ)))⟩
  obtain ⟨cI, sI, csI, _⟩ := hPhase R_orig.init opI _
  obtain ⟨cH, sH, csH, caH⟩ := hPhase R_orig.handle opH _
  obtain ⟨cF, sF, csF, _⟩ := hPhase R_orig.finish opF _
  exact ⟨cI, cH, cF, by
    change P_sat.init.size + P_sat.handle.size + P_sat.finish.size = R_orig.init.size + R_orig.handle.size + R_orig.finish.size
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) sI sH) sF, csI, csH, csF, caH⟩

private theorem mapExpr_preserves_local {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    (H : OpsHom S₁ S₂ O₁ O₂) {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t) :
    (mapExpr H e).cost = e.cost ∧ (mapExpr H e).size = e.size ∧ exprSize (mapExpr H e) = exprSize e := by
  have hCS : ∀ {Δ} {u₁ u₂ : Ty S₂} (hu : u₁ = u₂) (x : Expr O₂ Δ u₁), (castExpr hu x).size = x.size ∧
    exprSize (castExpr hu x) = exprSize x :=
    fun hu _ => by
      cases hu
      exact ⟨rfl, rfl⟩
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact ⟨rfl, rfl, rfl⟩
  | op _ _ ih => exact ⟨by simp only [mapExpr, Computational.Proofs.E2E.Dsl.AtomicLiftDefs.castExpr_cost, Expr.cost, ih.1, H.cost_eq],
      by simp only [mapExpr, (hCS _ _).1, Expr.size, ih.2.1, H.opSize_eq], by simp only [mapExpr, (hCS _ _).2, exprSize, ih.2.2]⟩
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      exact ⟨by simp [mapExpr, Expr.cost, ih.1], by simp [mapExpr, Expr.size, ih.2.1], by simp [mapExpr, exprSize, ih.2.2]⟩
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2 | pair _ _ ih1 ih2
  | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2 | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2
  | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2 | letE _ _ ih1 ih2 =>
      exact ⟨by simp [mapExpr, Expr.cost, ih1.1, ih2.1], by simp [mapExpr, Expr.size, ih1.2.1, ih2.2.1], by simp [mapExpr, exprSize, ih1.2.2, ih2.2.2]⟩
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3 | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
      exact ⟨by simp [mapExpr, Expr.cost, ih1.1, ih2.1, ih3.1], by simp [mapExpr, Expr.size, ih1.2.1, ih2.2.1, ih3.2.1], by simp [mapExpr, exprSize, ih1.2.2, ih2.2.2, ih3.2.2]⟩

private theorem mapComp_preserves_local {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (H : OpsHom S₁ S₂ O₁ O₂) (HI : IfaceHom S₁ S₂ I₁ I₂ H.fSort H.toDen)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) :
    (mapComp H HI c).cost = c.cost ∧ (mapComp H HI c).size = c.size ∧ compSize (mapComp H HI c) = compSize c ∧
    ∀ ρ, costAtS (mapComp H HI c) (mapEnv H.fSort H.toDen ρ) = costAtS c ρ := by
  have hCC : ∀ {Δ} {u₁ u₂ : Ty S₂} (hu : u₁ = u₂) (x : Comp O₂ I₂ Δ u₁),
      (castComp hu x).cost = x.cost ∧ (castComp hu x).size = x.size ∧ compSize (castComp hu x) = compSize x ∧
        ∀ ρ, costAtS (castComp hu x) ρ = costAtS x ρ :=
    fun hu _ => by
      cases hu
      exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  have hCE : ∀ {Δ} {u₁ u₂ : Ty S₂} (hu : u₁ = u₂) (x : Expr O₂ Δ u₁), (castExpr hu x).size = x.size ∧
    exprSize (castExpr hu x) = exprSize x :=
    fun hu _ => by
      cases hu
      exact ⟨rfl, rfl⟩
  induction c with
  | ret e =>
      obtain ⟨c1, s1, cs1⟩ := mapExpr_preserves_local H e
      exact ⟨by simp [mapComp, Comp.cost, c1], by simp [mapComp, Comp.size, s1], by simp [mapComp, compSize, cs1],
        fun _ => by simp only [mapComp, costAtS, c1]⟩
  | sample s e =>
      obtain ⟨c1, s1, cs1⟩ := mapExpr_preserves_local H e
      exact ⟨by simp [mapComp, (hCC _ _).1, Comp.cost, Computational.Proofs.E2E.Dsl.AtomicLiftDefs.castExpr_cost, c1, HI.sCost_eq],
        by simp [mapComp, (hCC _ _).2.1, Comp.size, (hCE _ _).1, s1], by simp [mapComp, (hCC _ _).2.2.1, compSize, (hCE _ _).2, cs1],
        fun _ => by simp [mapComp, (hCC _ _).2.2.2, costAtS, Comp.cost, Computational.Proofs.E2E.Dsl.AtomicLiftDefs.castExpr_cost, c1, HI.sCost_eq]⟩
  | query g e =>
      obtain ⟨c1, s1, cs1⟩ := mapExpr_preserves_local H e
      exact ⟨by simp [mapComp, (hCC _ _).1, Comp.cost, Computational.Proofs.E2E.Dsl.AtomicLiftDefs.castExpr_cost, c1, HI.qCost_eq],
        by simp [mapComp, (hCC _ _).2.1, Comp.size, (hCE _ _).1, s1], by simp [mapComp, (hCC _ _).2.2.1, compSize, (hCE _ _).2, cs1],
        fun _ => by simp [mapComp, (hCC _ _).2.2.2, costAtS, Comp.cost, Computational.Proofs.E2E.Dsl.AtomicLiftDefs.castExpr_cost, c1, HI.qCost_eq]⟩
  | bind c _ ih1 ih2 =>
      exact ⟨by simp [mapComp, Comp.cost, ih1.1, ih2.1], by simp [mapComp, Comp.size, ih1.2.1, ih2.2.1], by simp [mapComp, compSize, ih1.2.2.1, ih2.2.2.1],
        fun ρ => by
          simp only [mapComp, costAtS, Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapComp_pureEval? H HI c ρ, ih1.2.2.2 ρ, ih2.1]
          cases c.pureEval? ρ with | none => rfl | some x => exact congrArg (fun m => costAtS c ρ + m + 1) (ih2.2.2.2 (.cons x ρ))⟩
  | ite b _ _ ih1 ih2 =>
      obtain ⟨c1, s1, cs1⟩ := mapExpr_preserves_local H b
      exact ⟨by simp [mapComp, Comp.cost, c1, ih1.1, ih2.1], by simp [mapComp, Comp.size, s1, ih1.2.1, ih2.2.1], by simp [mapComp, compSize, cs1, ih1.2.2.1, ih2.2.2.1],
        fun ρ => by
          simp only [mapComp, costAtS, Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapExpr_eval H b ρ, c1]
          change b.cost + (if b.eval ρ then _ else _) + 1 = _; split_ifs <;> [rw [ih1.2.2.2 ρ]; rw [ih2.2.2.2 ρ]]⟩
  | caseOpt e _ _ ih1 ih2 =>
      obtain ⟨c1, s1, cs1⟩ := mapExpr_preserves_local H e
      exact ⟨by simp [mapComp, Comp.cost, c1, ih1.1, ih2.1], by simp [mapComp, Comp.size, s1, ih1.2.1, ih2.2.1], by simp [mapComp, compSize, cs1, ih1.2.2.1, ih2.2.2.1],
        fun ρ => by
          simp only [mapComp, costAtS, Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapExpr_eval H e ρ, c1]
          cases e.eval ρ with | none => exact congrArg (fun m => e.cost + m + 1) (ih1.2.2.2 ρ) | some x => exact congrArg (fun m => e.cost + m + 1) (ih2.2.2.2 (.cons x ρ))⟩
  | caseSum e _ _ ih1 ih2 =>
      obtain ⟨c1, s1, cs1⟩ := mapExpr_preserves_local H e
      exact ⟨by simp [mapComp, Comp.cost, c1, ih1.1, ih2.1], by simp [mapComp, Comp.size, s1, ih1.2.1, ih2.2.1], by simp [mapComp, compSize, cs1, ih1.2.2.1, ih2.2.2.1],
        fun ρ => by
          simp only [mapComp, costAtS, Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapExpr_eval H e ρ, c1]
          cases e.eval ρ with | inl x => exact congrArg (fun m => e.cost + m + 1) (ih1.2.2.2 (.cons x ρ)) | inr y => exact congrArg (fun m => e.cost + m + 1) (ih2.2.2.2 (.cons y ρ))⟩
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      obtain ⟨c1, s1, cs1⟩ := mapExpr_preserves_local H e
      exact ⟨by simp [mapComp, Comp.cost, c1, ih.1], by simp [mapComp, Comp.size, s1, ih.2.1], by simp [mapComp, compSize, cs1, ih.2.2.1],
        fun _ => by simp [mapComp, costAtS, Comp.cost, c1, ih.1]⟩
  | consumeFirstM _ l _ mk ih =>
      obtain ⟨c1, s1, cs1⟩ := mapExpr_preserves_local H l
      obtain ⟨c2, s2, cs2⟩ := mapExpr_preserves_local H mk
      exact ⟨by simp [mapComp, Comp.cost, c1, c2, ih.1], by simp [mapComp, Comp.size, s1, s2, ih.2.1], by simp [mapComp, compSize, cs1, cs2, ih.2.2.1],
        fun _ => by simp [mapComp, costAtS, Comp.cost, c1, c2, ih.1]⟩
  | foldM _ l z _ ih =>
      obtain ⟨c1, s1, cs1⟩ := mapExpr_preserves_local H l
      obtain ⟨c2, s2, cs2⟩ := mapExpr_preserves_local H z
      exact ⟨by simp [mapComp, Comp.cost, c1, c2, ih.1], by simp [mapComp, Comp.size, s1, s2, ih.2.1], by simp [mapComp, compSize, cs1, cs2, ih.2.2.1],
        fun _ => by simp [mapComp, costAtS, Comp.cost, c1, c2, ih.1]⟩

/-- Exact preservation of phase `.cost`, `.size`, and `compSize` from `cliAdapterHop1KeygenProg`
all the way to `cliAdapterHop1KeygenPureSat`. -/
theorem cliAdapterHop1KeygenPureSat_exact_metrics (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w) :
    let P_sat := cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0
    let R_prog := cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT
    P_sat.init.cost = R_prog.init.cost ∧ P_sat.handle.cost = R_prog.handle.cost ∧
    P_sat.finish.cost = R_prog.finish.cost ∧ P_sat.size = R_prog.size ∧
    compSize P_sat.init = compSize R_prog.init ∧ compSize P_sat.handle = compSize R_prog.handle ∧
    compSize P_sat.finish = compSize R_prog.finish := by
  intro P_sat R_prog
  obtain ⟨cI, cH, cF, szEq, csI, csH, csF, _⟩ := pureAdapterRedOf_metrics_any S ℓ (adapterBaseMP ℓ)
    w hw0 (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT)
      (redOps_isInl_cliAdapterHop1KeygenAtomic S ℓ b qStart)
  obtain ⟨mcI, msI, mcsI,
    _⟩ := mapComp_preserves_local (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt) R_prog.init
  obtain ⟨mcH, msH, mcsH,
    _⟩ := mapComp_preserves_local (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt) R_prog.handle
  obtain ⟨mcF, msF, mcsF,
    _⟩ := mapComp_preserves_local (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt) R_prog.finish
  have hAtH : (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT).handle =
      mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt) R_prog.handle := by
    dsimp only [cliAdapterHop1KeygenAtomic, mapCostedReduction]
    exact castCompCtx_eq_self_local _ _ _
  have szAt : (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT).size = R_prog.size := by
    change _ + _ + _ = R_prog.init.size + R_prog.handle.size + R_prog.finish.size
    rw [hAtH]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) msI msH) msF
  exact ⟨cI.trans mcI, cH.trans ((congrArg Comp.cost hAtH).trans mcH), cF.trans mcF, szEq.trans szAt,
    csI.trans mcsI, csH.trans ((congrArg compSize hAtH).trans mcsH), csF.trans mcsF⟩

/-- Input-specialized `costAtS ≤ 200` on `cliAdapterHop1KeygenPureSat.handle` for `.roQuery`. -/
theorem cliAdapterHop1KeygenPureSat_costAtS_roQuery_le (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w)
    (s : (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).σ.denote) (sec : SignalPqxdh.Bytes) :
    costAtS (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).handle
      (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤ 200 := by
  obtain ⟨_, _, _, _, _, _, _, hCostAtS⟩ := pureAdapterRedOf_metrics_any S ℓ (adapterBaseMP ℓ)
    w hw0 (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT)
      (redOps_isInl_cliAdapterHop1KeygenAtomic S ℓ b qStart)
  have hAtH : (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT).handle =
      mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt)
        (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle := by
    dsimp only [cliAdapterHop1KeygenAtomic, mapCostedReduction]
    exact castCompCtx_eq_self_local _ _ _
  let s₀ : (mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (cliAdapterKeygenStateTy S ℓ)).denote := s
  obtain ⟨s_e2e, hs_e2e⟩ :=
    Computational.Proofs.E2E.Dsl.AtomicLiftDefs.toAtomicVal_surjective ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s₀
  let q_e2e := (e2eAdapterCodec S ℓ bhCtlUnStart).qenc (.inl (.inl (.roQuery sec)))
  have hq_raw : (e2eBhAdapterCodec S ℓ X25519Pt).qenc (.inl (.inl (.roQuery sec))) =
      Computational.Proofs.E2E.Dsl.AtomicLiftDefs.toVal (S₁ := e2eSig ℓ) (S₂ :=
        atomicSig ℓ X25519Pt) ιSort (toDen ℓ X25519Pt)
        (e2eAdapterCodec S ℓ bhCtlUnStart).Q q_e2e := by
    have h0 := (adapterCodecHom S ℓ X25519Pt).qenc_eq (.inl (.inl (.roQuery sec)))
    rw [show (adapterCodecHom S ℓ X25519Pt).Q_eq = rfl from Subsingleton.elim _ _] at h0
    exact h0
  let ρ₀ : Env [mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (cliAdapterKeygenStateTy S ℓ),
      mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (e2eAdapterCodec S ℓ bhCtlUnStart).Q] :=
    .cons s₀ (.cons ((e2eBhAdapterCodec S ℓ X25519Pt).qenc (.inl (.inl (.roQuery sec)))) .nil)
  have hMapEq : costAtS (mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt)
      (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle) ρ₀ =
      costAtS (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle
        (.cons s_e2e (.cons q_e2e .nil)) := by
    rw [show ρ₀ = mapEnv (adapterOpsHom ℓ x25519DecT x25519EncT).fSort (adapterOpsHom ℓ x25519DecT x25519EncT).toDen
      (.cons s_e2e (.cons q_e2e .nil)) from
      congrArg₂ Env.cons hs_e2e.symm (congrArg (Env.cons · .nil) hq_raw)]
    exact (mapComp_preserves_local (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt) _).2.2.2 _
  have hE2E : costAtS (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle
    (.cons s_e2e (.cons q_e2e .nil)) ≤ 200 := by
    dsimp only [q_e2e, cliAdapterHop1KeygenProg, cliAdapterHop1KeygenHandle, cliAdapterKiOrCtlArmHop1Keygen,
      isRoQueryExpr, cliQuery,
      Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface, e2eAdapterIface, e2eAdapterCodec,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndQenc, Expr.v0, Expr.v1,
        Expr.v2, Expr.v3, Var.vz, Var.vs]
    simp only [costAtS, Comp.pureEval?, Comp.cost, Expr.cost, Expr.eval, Env.get, ↓reduceIte]
    norm_num
  exact ((hCostAtS ρ₀).trans ((congrArg (fun c => costAtS c ρ₀) hAtH).trans hMapEq)).trans_le hE2E

private theorem expr_size_cost_rename {S₀ : Sig} {O : Ops S₀}
    {Γ Δ : List (Ty S₀)} (ρ : ∀ {t}, Var Γ t → Var Δ t) {t : Ty S₀} (e : Expr O Γ t) :
    (e.rename ρ).size = e.size ∧ (e.rename ρ).cost = e.cost := by
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => exact ⟨rfl, rfl⟩
  | op _ _ ih | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      exact ⟨by simp only [Expr.rename, Expr.size, (ih ρ).1], by simp only [Expr.rename, Expr.cost, (ih ρ).2]⟩
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2 | pair _ _ ih1 ih2
  | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2 | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2
  | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2 | letE _ _ ih1 ih2 =>
      exact ⟨by simp only [Expr.rename, Expr.size, (ih1 _).1, (ih2 _).1], by simp only [Expr.rename, Expr.cost, (ih1 _).2, (ih2 _).2]⟩
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3 | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
      exact ⟨by simp only [Expr.rename, Expr.size, (ih1 _).1, (ih2 _).1, (ih3 _).1], by simp only [Expr.rename, Expr.cost, (ih1 _).2, (ih2 _).2, (ih3 _).2]⟩

private theorem expr_size_rename {S₀ : Sig} {O : Ops S₀} {Γ Δ : List (Ty S₀)} (ρ : ∀ {t},
    Var Γ t → Var Δ t) {t : Ty S₀} (e : Expr O Γ t) :
    (e.rename ρ).size = e.size := (expr_size_cost_rename ρ e).1

private theorem expr_cost_rename {S₀ : Sig} {O : Ops S₀} {Γ Δ : List (Ty S₀)} (ρ : ∀ {t},
    Var Γ t → Var Δ t) {t : Ty S₀} (e : Expr O Γ t) :
    (e.rename ρ).cost = e.cost := (expr_size_cost_rename ρ e).2

private theorem bits_le_of_lt_pow {k n : ℕ} (h : n < 2 ^ k) : bits n ≤ k + 1 := by
  unfold bits
  by_cases h0 : n = 0
  · subst h0
    simp
  · have := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) h0).2 h
    omega

private theorem bits_M_bounds {S : Setup} (hS : SetupFits32 S) (b : QueryBudget) :
    bits (M_id_on S b) ≤ 33 ∧ bits (M_spk_on S b) ≤ 65 ∧ bits (M_opk_on S b) ≤ 97 ∧ bits (M_send_on S b) ≤ 66 := by
  obtain ⟨hId, hRecv, hOpk, _, hSOpk, hSNo⟩ := hS
  have hSpkTot : S.N_spk_tot ≤ 2 ^ 64 := le_trans (Nat.mul_le_mul hId hRecv) (by norm_num)
  have hOpkTot : S.N_opk_tot ≤ 2 ^ 96 := le_trans (Nat.mul_le_mul hSpkTot hOpk) (by norm_num)
  have hSendTot : S.N_send_tot ≤ 2 ^ 65 := by
    unfold Setup.N_send_tot Setup.N_send_opk_tot Setup.N_send_no_opk_tot
    rw [← Nat.mul_add]
    exact le_trans (Nat.mul_le_mul hId (Nat.add_le_add hSOpk hSNo)) (by norm_num)
  have hbp : ∀ k, bits (2 ^ k) = k + 1 := fun k => by rw [bits, Nat.log_pow (by decide : 1 < 2)]
  exact ⟨(bits_mono (le_trans (Nat.min_le_right _ _) hId)).trans (by rw [hbp]),
    (bits_mono (le_trans (Nat.min_le_right _ _) hSpkTot)).trans (by rw [hbp]),
    (bits_mono (le_trans (Nat.min_le_right _ _) hOpkTot)).trans (by rw [hbp]),
    (bits_mono (le_trans (Nat.min_le_right _ _) hSendTot)).trans (by rw [hbp])⟩

/-- AST size bound `≤ 50,000` (actual `≈ 4,660`) for `cliAdapterHop1KeygenProg`. -/
theorem cliAdapterHop1KeygenProg_size_le_50000 {S : Setup} (hS : SetupFits32 S) (ℓ : ℕ)
    (b : QueryBudget) {qStart : ℕ} (hq192 : qStart < 2 ^ 192) :
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).size ≤ 50000 := by
  obtain ⟨hbId, hbSpk, hbOpk, hbSend⟩ := bits_M_bounds hS b
  have hbq : bits qStart ≤ 193 := bits_le_of_lt_pow hq192
  have hBCap : bits stdinCapBytes = 21 := by
    unfold stdinCapBytes bits
    rw [show (1 <<< 20 : ℕ) = 2 ^ 20 by norm_num, Nat.log_pow (by decide : 1 < 2)]
  have hCr := adapterCrArm_size S ℓ BHDRCtlQuery.startDR
    (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.bhCtlUnStart (S :=
    S)) x25519DecT x25519EncT (drvMirrorKeygenTy S ℓ)
  have hB : bits 0 = 1 ∧ bits 1 = 1 ∧ bits 2 = 2 ∧ bits 3 = 2 ∧ bits 8 = 4 ∧ bits 31 = 5 ∧ bits 32 = 6 ∧
    bits 64 = 7 ∧ bits 256 = 9 := by
    decide
  dsimp only [CostedReduction.size, cliAdapterHop1KeygenProg, cliAdapterHop1KeygenHandle,
    cliAdapterKiOrCtlArmHop1Keygen, cliAdapterSmDispatchKeygen,
    cliAdapterTrArmKeygen, cliAdapterChArmKeygen, cliAdapterDlArmKeygen, cliAdapterIjArmKeygen, isRoQueryExpr,
      isUninitGenOpkExpr, sidInitPrinExpr,
    stepBaseMirrorKeygenNonInitExpr, guardPromoteKeygenExpr, translateKeyIndQDownExpr, translateKeyIndRUpExpr,
      clampScalar25519Expr, bv256LowU32Expr,
    byteAt32ToNatExpr, natToByte1Expr, shiftBundleUpExpr, shiftBundleDownExpr, shiftHdrUpExpr, shiftHdrDownExpr,
      shiftPu32UpExpr, shiftPu32DownExpr,
    cliBobUpdateStateKeygenExpr, cliAliceUpdateStateKeygenExpr, sidEqExpr, initRegIdExpr, adapterNoneSmRespExpr,
      isEmptyBytesExpr, capOkBytesExpr,
    byte1ToNatE, cliQuery, Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
  rw [hCr]
  simp only [expr_size_rename]
  dsimp only [adapterPureOp, e2eAdapterOps, Ops.sum, Sum.elim,
    Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2ePureOps, E2EPureOp.opSize, Expr.size]
  simp only [expr_size_rename, Expr.size, List.length_cons, List.length_nil, hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1,
    hB.2.2.2.2.1, hB.2.2.2.2.2.1, hB.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2, hBCap]
  omega

private theorem dslExprSize_le_size_local {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) :
    Computational.Proofs.WordRAM.Compile.CodeSizeDepth.dslExprSize e ≤ e.size := by
  induction e with
  | var _ | unit | bool _ | none | nil => exact le_rfl
  | nat _ | op _ _ _ | mulK _ _ _ | divK _ _ _ | modK _ _ _ | not _ _ | fst _ _ | snd _ _ | inl _ _ | inr _ _ | some _ _ | len _ _ | tconst _ _
  | add _ _ _ _ | sub _ _ _ _ | lt _ _ _ _ | eqN _ _ _ _ | and _ _ _ _ | pair _ _ _ _ | cons _ _ _ _ | take _ _ _ _ | appendL _ _ _ _ _
  | findB _ _ _ _ _ | anyB _ _ _ _ _ | mapB _ _ _ _ _ | tget _ _ _ _ | letE _ _ _ _
  | ite _ _ _ _ _ _ | caseOpt _ _ _ _ _ _ | caseSum _ _ _ _ _ _ | foldrB _ _ _ _ _ _ _ | tset _ _ _ _ _ _ =>
      dsimp only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.dslExprSize, Expr.size]
      omega

private theorem dslCompSize_le_size_local {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) :
    Computational.Proofs.WordRAM.Compile.CodeSizeDepth.dslCompSize c ≤ c.size := by
  induction c with
  | ret e | sample _ e | query _ e =>
    have := dslExprSize_le_size_local e
    dsimp only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.dslCompSize, Comp.size]
    omega
  | bind _ _ _ _ =>
    dsimp only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.dslCompSize, Comp.size]
    omega
  | ite b _ _ _ _ | caseOpt b _ _ _ _ | caseSum b _ _ _ _ | iter _ b _ _ | findM _ b _ _ | anyM _ b _ _ | mapM _ b _ _ =>
      have := dslExprSize_le_size_local b
      dsimp only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.dslCompSize, Comp.size]
      omega
  | consumeFirstM _ l _ mk _ =>
      have := dslExprSize_le_size_local l
      have := dslExprSize_le_size_local mk
      dsimp only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.dslCompSize, Comp.size]
      omega
  | foldM _ l z _ _ =>
      have := dslExprSize_le_size_local l
      have := dslExprSize_le_size_local z
      dsimp only [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.dslCompSize, Comp.size]
      omega

private theorem compOps_and_local {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {P Q : O.Op → Prop} {Γ : List (Ty S₀)} {t : Ty S₀} {c : Comp O I Γ t}
    (h1 : CompOps P c) (h2 : CompOps Q c) : CompOps (fun o => P o ∧ Q o) c := by
  have hE : ∀ {Γ' t'} {e : Expr O Γ' t'}, ExprOps P e → ExprOps Q e → ExprOps (fun o => P o ∧ Q o) e :=
    fun {Γ' t' e} h1 h2 => by
    induction e with
    | var _ | unit | bool _ | nat _ | none | nil => trivial
    | op _ _ ih => exact ⟨⟨h1.1, h2.1⟩, ih h1.2 h2.2⟩
    | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      exact ih h1 h2
    | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2 | pair _ _ ih1 ih2
    | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2 | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2
    | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2 | letE _ _ ih1 ih2 => exact ⟨ih1 h1.1 h2.1, ih2 h1.2 h2.2⟩
    | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3 | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
        exact ⟨ih1 h1.1 h2.1, ih2 h1.2.1 h2.2.1, ih3 h1.2.2 h2.2.2⟩
  induction c with
  | ret _ | sample _ _ | query _ _ => exact hE h1 h2
  | bind _ _ ih1 ih2 => exact ⟨ih1 h1.1 h2.1, ih2 h1.2 h2.2⟩
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    exact ⟨hE h1.1 h2.1, ih1 h1.2.1 h2.2.1, ih2 h1.2.2 h2.2.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih => exact ⟨hE h1.1 h2.1, ih h1.2 h2.2⟩
  | consumeFirstM _ _ _ _ ih => exact ⟨hE h1.1 h2.1, ih h1.2.1 h2.2.1, hE h1.2.2 h2.2.2⟩
  | foldM _ _ _ _ ih => exact ⟨hE h1.1 h2.1, hE h1.2.1 h2.2.1, ih h1.2.2 h2.2.2⟩

private theorem pureAdapterRedOf_noSpqr_any (S : Setup) (ℓ : ℕ)
    (MP₀ : CryptoVerification.E2E.RAM.ModelPrimArgs ℓ X25519Pt) (w : ℕ) (hw0 : 0 < w)
    (R_orig : CostedReduction (atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT)
      (e2eBhAdapterIface S ℓ X25519Pt) (BhCliG S ℓ) (e2eBhAdapterCodec S ℓ X25519Pt) .unit .unit .bool .bool)
    (hNo : RedOps (Sum.elim (fun o : AtomicPureOp => o ≠ .spqrStateSplit) (fun _ => False)) R_orig) :
    RedOps (fun o : AtomicPureOp =>
      o ≠ .spqrStateSplit) (withAdapterCodecSat w (pureAdapterRedOf S ℓ MP₀ w hw0 R_orig)) := by
  let R₀ := reSampR (I := e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0) R_orig
  exact redOps_redUnInl _ (redOps_isInl_liftRestAdapter S ℓ MP₀ w hw0 R₀)
    (redOps_inlRed _ _ _ (Computational.Proofs.WordRAM.Compile.LiftOpsOn.redOps_liftRed
      (tblPostOps_of_opFree fun o e he => by
        rcases o with _ | o₂
        · simp [modelAdapterTbl, Computational.Proofs.ReductionDsl.OpQuerySess.adapterTbl,
            Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum, Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none'] at he
        · cases o₂ <;> cases he <;> rfl) R₀
      ⟨Computational.Proofs.WordRAM.Compile.LiftOpsOn.CompOps.mono (fun _ h =>
        Or.inr h) _ ((Computational.Proofs.WordRAM.Compile.ReSamp.compOps_reSampC (I :=
        e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0) _ _).2 hNo.1),
       Computational.Proofs.WordRAM.Compile.LiftOpsOn.CompOps.mono (fun _ h =>
         Or.inr h) _ ((Computational.Proofs.WordRAM.Compile.ReSamp.compOps_reSampC (I :=
         e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0) _ _).2 hNo.2.1),
       Computational.Proofs.WordRAM.Compile.LiftOpsOn.CompOps.mono (fun _ h =>
         Or.inr h) _ ((Computational.Proofs.WordRAM.Compile.ReSamp.compOps_reSampC (I :=
         e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0) _ _).2 hNo.2.2)⟩))

private theorem pureAdapterRedOf_static_bounds_any (S : Setup) (ℓ : ℕ)
    (MP₀ : CryptoVerification.E2E.RAM.ModelPrimArgs ℓ X25519Pt) (w : ℕ) (hw0 : 0 < w)
    (R_orig : CostedReduction (atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT)
      (e2eBhAdapterIface S ℓ X25519Pt) (BhCliG S ℓ) (e2eBhAdapterCodec S ℓ X25519Pt) .unit .unit .bool .bool)
    (hNo : RedOps (Sum.elim (fun o : AtomicPureOp => o ≠ .spqrStateSplit) (fun _ => False)) R_orig)
    (hSz50k : (withAdapterCodecSat w (pureAdapterRedOf S ℓ MP₀ w hw0 R_orig)).size ≤ 50000) :
    let P_sat := withAdapterCodecSat w (pureAdapterRedOf S ℓ MP₀ w hw0 R_orig)
    RedOps (hop1PureOpOK ℓ) P_sat ∧ compNodes P_sat.init + compNodes P_sat.handle + compNodes P_sat.finish ≤
      100000 ∧ P_sat.size ≤ 50000 := by
  intro P_sat
  change P_sat.size ≤ 50000 at hSz50k
  have hNoSpqrPure : RedOps (fun o : AtomicPureOp => o ≠ .spqrStateSplit) P_sat :=
    pureAdapterRedOf_noSpqr_any S ℓ MP₀ w hw0 R_orig hNo
  have hOpSz : RedOps (fun o => (atomicPureOps ℓ X25519Pt).opSize o ≤ compOpSizeCap) P_sat :=
    redOps_opSize_le P_sat (hSz50k.trans (by unfold compOpSizeCap _root_.ReductionDsl.reductionSizeBudget; norm_num))
  have nI := (compNodes_le P_sat.init).trans
    ((compSize_le_two_dslCompSize P_sat.init).trans (Nat.mul_le_mul_left 2 (dslCompSize_le_size_local P_sat.init)))
  have nH := (compNodes_le P_sat.handle).trans
    ((compSize_le_two_dslCompSize P_sat.handle).trans (Nat.mul_le_mul_left 2 (dslCompSize_le_size_local P_sat.handle)))
  have nF := (compNodes_le P_sat.finish).trans
    ((compSize_le_two_dslCompSize P_sat.finish).trans (Nat.mul_le_mul_left 2 (dslCompSize_le_size_local P_sat.finish)))
  have hSum : P_sat.init.size + P_sat.handle.size + P_sat.finish.size = P_sat.size := rfl
  exact ⟨⟨compOps_and_local hNoSpqrPure.1 hOpSz.1, compOps_and_local hNoSpqrPure.2.1 hOpSz.2.1,
    compOps_and_local hNoSpqrPure.2.2 hOpSz.2.2⟩, by omega, hSz50k⟩

/-- Static op-restriction + AST bounds for `cliAdapterHop1KeygenPureSat`. -/
theorem cliAdapterHop1KeygenPureSat_static_bounds {S : Setup} (hS : SetupFits32 S) (ℓ : ℕ)
    (b : QueryBudget) {qStart w : ℕ} (hw0 : 0 < w) (hq192 : qStart < 2 ^ 192) :
    let P_sat := cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0
    RedOps (hop1PureOpOK ℓ) P_sat ∧ compNodes P_sat.init + compNodes P_sat.handle + compNodes P_sat.finish ≤
      100000 ∧ P_sat.size ≤ 50000 := by
  obtain ⟨_, _, _, hSzEq, _, _, _⟩ := cliAdapterHop1KeygenPureSat_exact_metrics S ℓ b qStart w hw0
  have hSz50k : (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).size ≤ 50000 :=
    hSzEq.trans_le (cliAdapterHop1KeygenProg_size_le_50000 hS ℓ b hq192)
  have hNoSpqrAtomic : RedOps (Sum.elim (fun o : AtomicPureOp => o ≠ .spqrStateSplit) (fun _ => False))
      (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT) := by
    refine redOps_mapCostedReduction_local (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt)
      (adapterCodecHom S ℓ X25519Pt) (fun o ho => ?_) (redOps_isLeft_cliAdapterHop1KeygenProg S ℓ b qStart)
    rcases o with p | _
    · cases p <;> first | (intro h; cases h; done) | exact nomatch ho
    · exact nomatch ho
  exact pureAdapterRedOf_static_bounds_any S ℓ (adapterBaseMP ℓ) w hw0
    (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT) hNoSpqrAtomic hSz50k

private theorem cliAdapterSmDispatchKeygen_cost_le (S : Setup) (ℓ : ℕ) :
    (cliAdapterSmDispatchKeygen S ℓ x25519DecT x25519EncT).cost ≤ 226100 + 8 * (ℓ / 32) := by
  have hB : bits 0 = 1 ∧ bits 32 = 6 := by decide
  have hBCap : bits stdinCapBytes = 21 := by
    unfold stdinCapBytes bits
    rw [show (1 <<< 20 : ℕ) = 2 ^ 20 by norm_num, Nat.log_pow (by decide : 1 < 2)]
  have h2 : (cliAdapterTrArmKeygen S ℓ x25519DecT x25519EncT).cost ≤ 512 + 4 * (ℓ / 32) := by
    dsimp only [cliAdapterTrArmKeygen, cliQuery, Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface,
      e2eAdapterIface,
      adapterNoneSmRespExpr, adapterPureOp, e2eAdapterOps, Ops.sum, Sum.elim,
        Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2ePureOps,
      E2EPureOp.cost, Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]; omega
  have h3 : (cliAdapterChArmKeygen S ℓ x25519DecT x25519EncT).cost ≤ 512 + 5 * (ℓ / 32) := by
    dsimp only [cliAdapterChArmKeygen, cliQuery, Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface,
      e2eAdapterIface,
      adapterNoneSmRespExpr, adapterPureOp, e2eAdapterOps, Ops.sum, Sum.elim,
        Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2ePureOps,
      E2EPureOp.cost, Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]; omega
  have h4 : (cliAdapterDlArmKeygen S ℓ x25519DecT x25519EncT).cost ≤ 2048 + 4 * (ℓ / 32) := by
    dsimp only [cliAdapterDlArmKeygen, cliBobUpdateStateKeygenExpr, cliAliceUpdateStateKeygenExpr,
      isEmptyBytesExpr, cliQuery,
      Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface, e2eAdapterIface, adapterNoneSmRespExpr,
        Comp.cost, Expr.cost,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
    simp only [expr_cost_rename]
    dsimp only [adapterPureOp, e2eAdapterOps, Ops.sum, Sum.elim,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2ePureOps, E2EPureOp.cost, Expr.cost]
    simp only [expr_cost_rename, Expr.cost, PNat.val_ofNat, hB.1, hB.2]
    omega
  have h5 : (cliAdapterIjArmKeygen S ℓ x25519DecT x25519EncT).cost ≤ 2048 + 4 * (ℓ / 32) := by
    dsimp only [cliAdapterIjArmKeygen, cliAliceUpdateStateKeygenExpr, isEmptyBytesExpr, capOkBytesExpr, cliQuery,
      Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface, e2eAdapterIface, adapterNoneSmRespExpr,
        adapterPureOp, e2eAdapterOps,
      Ops.sum, Sum.elim, Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2ePureOps,
        E2EPureOp.cost, Comp.cost, Expr.cost,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
    simp only [PNat.val_ofNat, hB.1, hB.2, hBCap]
    omega
  have h6 := adapterCrArm_cost S ℓ BHDRCtlQuery.startDR
    (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.bhCtlUnStart (S :=
    S)) x25519DecT x25519EncT (drvMirrorKeygenTy S ℓ)
  dsimp only [cliAdapterSmDispatchKeygen, Comp.cost, Expr.cost, Expr.v0]
  generalize (cliAdapterTrArmKeygen S ℓ x25519DecT x25519EncT).cost = c2 at h2 ⊢
  generalize (cliAdapterChArmKeygen S ℓ x25519DecT x25519EncT).cost = c3 at h3 ⊢
  generalize (cliAdapterDlArmKeygen S ℓ x25519DecT x25519EncT).cost = c4 at h4 ⊢
  generalize (cliAdapterIjArmKeygen S ℓ x25519DecT x25519EncT).cost = c5 at h5 ⊢
  generalize (adapterCrArm S ℓ BHDRCtlQuery.startDR (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.bhCtlUnStart
    (S := S)) x25519DecT x25519EncT (drvMirrorKeygenTy S ℓ)).cost = c6 at h6 ⊢
  omega

private theorem clampScalar25519Expr_cost_le {ℓ : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    (sk : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (CryptoVerification.E2E.Costed.PB 32)) :
    (clampScalar25519Expr sk).cost ≤ sk.cost + 800 := by
  have hB : bits 0 = 1 ∧ bits 1 = 1 ∧ bits 3 = 2 ∧ bits 8 = 4 ∧ bits 31 = 5 ∧ bits 32 = 6 ∧ bits 64 = 7 := by
    decide
  dsimp only [clampScalar25519Expr, byteAt32ToNatExpr, natToByte1Expr, byte1ToNatE, adapterPureOp, e2eAdapterOps,
    Ops.sum, Sum.elim,
    Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2ePureOps, E2EPureOp.cost, Expr.cost,
      Expr.v0, Expr.v1]
  simp only [PNat.val_ofNat, List.length_cons, List.length_nil, hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1,
    hB.2.2.2.2.2.1, hB.2.2.2.2.2.2]
  omega

private theorem bv256LowU32Expr_cost_le {ℓ : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    (r : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ CryptoVerification.E2E.Costed.BV256) :
    (bv256LowU32Expr r).cost ≤ r.cost + 800 := by
  have hB : bits 0 = 1 ∧ bits 1 = 1 ∧ bits 2 = 2 ∧ bits 3 = 2 ∧ bits 256 = 9 := by decide
  dsimp only [bv256LowU32Expr, byteAt32ToNatExpr, byte1ToNatE, adapterPureOp, e2eAdapterOps, Ops.sum, Sum.elim,
    Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2ePureOps, E2EPureOp.cost, Expr.cost,
      Expr.v0]
  simp only [PNat.val_ofNat, List.length_cons, List.length_nil, hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2]
  omega

private theorem expr_caseSum_cost_le {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {t u v : Ty S₀}
    {e : Expr O Γ (.sum t u)} {l : Expr O (t :: Γ) v} {r : Expr O (u :: Γ) v} {B : ℕ}
    (hl : e.cost + l.cost + 1 ≤ B) (hr : e.cost + r.cost + 1 ≤ B) : (Expr.caseSum e l r).cost ≤ B := by
      dsimp only [Expr.cost]
      omega

private theorem comp_caseSum_cost_le {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {Γ : List (Ty S₀)} {t u v : Ty S₀} {e : Expr O Γ (.sum t u)} {l : Comp O I (t :: Γ) v} {r : Comp O I (u :: Γ) v}
      {B : ℕ}
    (hl : e.cost + l.cost + 1 ≤ B) (hr : e.cost + r.cost + 1 ≤ B) : (Comp.caseSum e l r).cost ≤ B := by
      dsimp only [Comp.cost]
      omega

private theorem comp_ite_cost_le {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {Γ : List (Ty S₀)} {v : Ty S₀} {b : Expr O Γ .bool} {c d : Comp O I Γ v} {B : ℕ}
    (hc : b.cost + c.cost + 1 ≤ B) (hd : b.cost + d.cost + 1 ≤ B) : (Comp.ite b c d).cost ≤ B := by
      dsimp only [Comp.cost]
      omega

private theorem comp_caseOpt_cost_le {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {Γ : List (Ty S₀)} {t v : Ty S₀} {e : Expr O Γ (.opt t)} {n : Comp O I Γ v} {s : Comp O I (t :: Γ) v} {B : ℕ}
    (hn : e.cost + n.cost + 1 ≤ B) (hs : e.cost + s.cost + 1 ≤ B) : (Comp.caseOpt e n s).cost ≤ B := by
      dsimp only [Comp.cost]
      omega

private theorem add_add_le_of_mid_local {a x c B B' : ℕ} (hx : x ≤ B') (h : a + B' + c ≤ B) : a + x + c ≤ B := by
  omega

private theorem translateKeyIndQDownExpr_cost_le {S : Setup} {ℓ : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    (kq : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (keyIndQT S)) : (translateKeyIndQDownExpr kq).cost ≤
      kq.cost + 200 := by
  unfold translateKeyIndQDownExpr
  refine expr_caseSum_cost_le (by dsimp [Expr.cost, Expr.v0]; omega) ?_
  refine add_add_le_of_mid_local (B' := 190) (expr_caseSum_cost_le (by dsimp [Expr.cost, Expr.v0]; omega) ?_) (by omega)
  refine add_add_le_of_mid_local (B' :=
    180) (expr_caseSum_cost_le (by dsimp [Expr.cost, Expr.v0]; omega) ?_) (by dsimp [Expr.cost, Expr.v0]; omega)
  refine add_add_le_of_mid_local (B' :=
    170) (expr_caseSum_cost_le (by dsimp [Expr.cost, Expr.v0]; omega) ?_) (by dsimp [Expr.cost, Expr.v0]; omega)
  refine add_add_le_of_mid_local (B' := 160) (expr_caseSum_cost_le ?_ ?_) (by dsimp [Expr.cost, Expr.v0]; omega)
  · dsimp only [shiftBundleDownExpr, shiftPu32DownExpr, adapterPureOp, e2eAdapterOps, Ops.sum, Sum.elim,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2ePureOps, E2EPureOp.cost,
      Expr.cost, Expr.v0]
    omega
  refine add_add_le_of_mid_local (B' := 155) (expr_caseSum_cost_le ?_ ?_) (by dsimp [Expr.cost, Expr.v0]; omega)
  · dsimp only [shiftBundleDownExpr, shiftPu32DownExpr, adapterPureOp, e2eAdapterOps, Ops.sum, Sum.elim,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2ePureOps, E2EPureOp.cost,
      Expr.cost, Expr.v0]
    omega
  refine add_add_le_of_mid_local (B' := 150) (expr_caseSum_cost_le ?_ ?_) (by dsimp [Expr.cost, Expr.v0]; omega)
  · dsimp only [shiftHdrDownExpr, shiftPu32DownExpr, adapterPureOp, e2eAdapterOps, Ops.sum, Sum.elim,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2ePureOps, E2EPureOp.cost,
      Expr.cost, Expr.v0]
    omega
  refine add_add_le_of_mid_local (B' :=
    145) (expr_caseSum_cost_le ?_ (by dsimp [Expr.cost, Expr.v0]; omega)) (by dsimp [Expr.cost, Expr.v0]; omega)
  dsimp only [shiftHdrDownExpr, shiftPu32DownExpr, adapterPureOp, e2eAdapterOps, Ops.sum, Sum.elim,
    Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2ePureOps, E2EPureOp.cost, Expr.cost,
    Expr.v0]
  omega

private theorem translateKeyIndRUpExpr_cost_le {ℓ : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    (kr : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ keyIndRT) : (translateKeyIndRUpExpr kr).cost ≤ kr.cost +
      1700 := by
  have hPair : ∀ {Δ} {t₁ t₂ t₃ t₄ : Ty (e2eSig ℓ)}
    (a b : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Δ (CryptoVerification.E2E.Costed.PB 32)),
      (Expr.inr (t := t₁) (Expr.inr (t := t₂) (Expr.inr (t := t₃) (Expr.inl (u := t₄)
        (Expr.pair (clampScalar25519Expr a) (clampScalar25519Expr b)))))).cost ≤ a.cost + b.cost + 1610 := fun a b => by
    have h1 := clampScalar25519Expr_cost_le a
    have h2 := clampScalar25519Expr_cost_le b
    dsimp only [Expr.cost]
    omega
  have hInr10 : ∀ {Δ} {t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ : Ty (e2eSig ℓ)}
    (a : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Δ (CryptoVerification.E2E.Costed.PB 32)),
      (Expr.inr (t := t₁) (Expr.inr (t := t₂) (Expr.inr (t := t₃) (Expr.inr (t := t₄) (Expr.inr (t := t₅)
        (Expr.inr (t := t₆) (Expr.inr (t := t₇) (Expr.inr (t := t₈) (Expr.inr (t := t₉) (Expr.inr (t := t₁₀)
          (clampScalar25519Expr a))))))))))).cost ≤ a.cost + 820 := fun a => by
    have h1 := clampScalar25519Expr_cost_le a
    dsimp only [Expr.cost]
    omega
  unfold translateKeyIndRUpExpr
  refine expr_caseSum_cost_le (by dsimp [Expr.cost, Expr.v0]; omega) ?_
  refine add_add_le_of_mid_local (B' :=
    1690) (expr_caseSum_cost_le (by dsimp [Expr.cost, Expr.v0]; omega) ?_) (by omega)
  refine add_add_le_of_mid_local (B' :=
    1680) (expr_caseSum_cost_le (by dsimp [Expr.cost, Expr.v0]; omega) ?_) (by dsimp [Expr.cost, Expr.v0]; omega)
  refine add_add_le_of_mid_local (B' := 1670) (expr_caseSum_cost_le ?_ ?_) (by dsimp [Expr.cost, Expr.v0]; omega)
  · exact add_add_le_of_mid_local (hPair _ _) (by dsimp only [Expr.cost, Expr.v0]; omega)
  refine add_add_le_of_mid_local (B' := 1000) (expr_caseSum_cost_le ?_ ?_) (by dsimp [Expr.cost, Expr.v0]; omega)
  · dsimp only [shiftBundleUpExpr, shiftPu32UpExpr, adapterPureOp, e2eAdapterOps, Ops.sum, Sum.elim,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2ePureOps, E2EPureOp.cost,
      Expr.cost, Expr.v0]
    omega
  refine add_add_le_of_mid_local (B' := 990) (expr_caseSum_cost_le ?_ ?_) (by dsimp [Expr.cost, Expr.v0]; omega)
  · dsimp only [shiftHdrUpExpr, shiftPu32UpExpr, adapterPureOp, e2eAdapterOps, Ops.sum, Sum.elim,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2ePureOps, E2EPureOp.cost,
      Expr.cost, Expr.v0]
    omega
  refine add_add_le_of_mid_local (B' := 980) (expr_caseSum_cost_le ?_ ?_) (by dsimp [Expr.cost, Expr.v0]; omega)
  · dsimp only [shiftHdrUpExpr, shiftPu32UpExpr, adapterPureOp, e2eAdapterOps, Ops.sum, Sum.elim,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2ePureOps, E2EPureOp.cost,
      Expr.cost, Expr.v0]
    omega
  refine add_add_le_of_mid_local (B' :=
    970) (expr_caseSum_cost_le (by dsimp [Expr.cost, Expr.v0]; omega) ?_) (by dsimp [Expr.cost, Expr.v0]; omega)
  refine add_add_le_of_mid_local (B' :=
    960) (expr_caseSum_cost_le (by dsimp [Expr.cost, Expr.v0]; omega) ?_) (by dsimp [Expr.cost, Expr.v0]; omega)
  refine add_add_le_of_mid_local (B' :=
    950) (expr_caseSum_cost_le (by dsimp [Expr.cost, Expr.v0]; omega) ?_) (by dsimp [Expr.cost, Expr.v0]; omega)
  exact add_add_le_of_mid_local (hInr10 _) (by dsimp only [Expr.cost, Expr.v0]; omega)

private theorem keygen_stepBaseMirror_cost_le (S : Setup) (ℓ : ℕ) (b : QueryBudget) {Γ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (drvMirrorKeygenTy S ℓ))
    (kq : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (keyIndQT S))
    (kr : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ keyIndRT) :
    (stepBaseMirrorKeygenNonInitExpr S b drv kq kr).cost ≤
      drv.cost + kq.cost + kr.cost + bits (M_spk_on S b) + bits (M_opk_on S b) + 2 * bits (M_send_on S b) + 300 := by
  dsimp [stepBaseMirrorKeygenNonInitExpr, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
  omega

private theorem keygen_guardPromote_cost_le (S : Setup) (ℓ : ℕ) (b : QueryBudget) {Γ₀ : List (Ty (e2eSig ℓ))}
    (drv : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ₀ (drvMirrorKeygenTy S ℓ))
    (sid : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ₀ (sidT S)) :
    (guardPromoteKeygenExpr S b drv sid).cost ≤
      drv.cost + sid.cost + 64 * M_send_on S b + 3300 * M_spk_on S b + 112 * M_id_on S b + 160 * M_opk_on S b +
        400 := by
  have hS0 : (sidEqExpr (S := S) (ℓ := ℓ) (decT := x25519DecT) (encT := x25519EncT)
      (Γ := .prod (sidT S) (.prod Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.bundleT
        Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.hdrT) :: .prod (drvMirrorKeygenTy S ℓ)
          (sidT S) :: Γ₀)
      (.fst .v0) (.snd .v1)).cost ≤ 52 := by
    dsimp only [sidEqExpr, adapterPureOp, e2eAdapterOps, Ops.sum, Sum.elim,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2ePureOps,
      E2EPureOp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3]; omega
  have hSendMul := Nat.mul_le_mul_left (M_send_on S b)
    (Nat.le_trans (Nat.add_le_add_right hS0 1) (by decide : 52 + 1 ≤ 64))
  rw [Nat.mul_comm (M_send_on S b) 64] at hSendMul
  have hR0 : (initRegIdExpr (S := S) (ℓ := ℓ) (decT := x25519DecT) (encT := x25519EncT)
      (Γ := .prod (CryptoVerification.E2E.Costed.FinT S.N_id) (.prod
        (CryptoVerification.E2E.Costed.PB 32) CryptoVerification.E2E.Costed.U32) ::
        .prod (.prod (CryptoVerification.E2E.Costed.FinT S.N_id) (CryptoVerification.E2E.Costed.FinT S.N_recv))
          (.prod (CryptoVerification.E2E.Costed.PB 32) (CryptoVerification.E2E.Costed.PB 1568)) ::
        .prod (sidT S) (.prod Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.bundleT
          Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.hdrT) :: .prod
            (drvMirrorKeygenTy S ℓ) (sidT S) :: Γ₀)
      (.snd .v3)).cost ≤ 24 := by
    dsimp only [initRegIdExpr, adapterPureOp, e2eAdapterOps, Ops.sum, Sum.elim,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2ePureOps,
      E2EPureOp.cost, Expr.cost, Expr.v0, Expr.v3]; omega
  dsimp only [guardPromoteKeygenExpr, sidInitPrinExpr, shiftHdrUpExpr, shiftPu32UpExpr, Expr.cost, Expr.v0,
    Expr.v1, Expr.v2, Expr.v3, Expr.v4] at hSendMul hR0 ⊢
  simp only [expr_cost_rename] at hSendMul hR0 ⊢
  dsimp only [adapterPureOp, e2eAdapterOps, Ops.sum, Sum.elim,
    Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2ePureOps, E2EPureOp.cost,
    Expr.cost] at hSendMul hR0 ⊢
  simp only [PNat.val_ofNat] at hSendMul hR0 ⊢
  omega

private theorem keygen_kiOrCtlArm_cost_le (S : Setup) (ℓ : ℕ) (b : QueryBudget) :
    (cliAdapterKiOrCtlArmHop1Keygen S ℓ b x25519DecT x25519EncT).cost ≤
      4000 + 64 * M_send_on S b + 3300 * M_spk_on S b + 112 * M_id_on S b + 160 * M_opk_on S b +
        bits (M_id_on S b) + bits (M_spk_on S b) + bits (M_opk_on S b) + 2 * bits (M_send_on S b) := by
  let B := 4000 + 64 * M_send_on S b + 3300 * M_spk_on S b + 112 * M_id_on S b + 160 * M_opk_on S b +
    bits (M_id_on S b) + bits (M_spk_on S b) + bits (M_opk_on S b) + 2 * bits (M_send_on S b)
  change (cliAdapterKiOrCtlArmHop1Keygen S ℓ b x25519DecT x25519EncT).cost ≤ B
  have hRo : (isRoQueryExpr (S := S) (ℓ := ℓ) (O := e2eAdapterOps ℓ x25519DecT x25519EncT)
      (Γ := [keyIndQT S, .sum (keyIndQT S) (sidT S), cliAdapterKeygenStateTy S ℓ,
        (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q]) .v0).cost ≤ 40 := by
    dsimp only [isRoQueryExpr, Expr.cost, Expr.v0]
    omega
  dsimp only [Expr.v0] at hRo
  have hUn : (isUninitGenOpkExpr S b (decT := x25519DecT) (encT := x25519EncT) (Γ := [keyIndQT S,
    .sum (keyIndQT S) (sidT S), cliAdapterKeygenStateTy S ℓ,
      (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q]) (.snd (.snd .v2)) .v0).cost ≤
        16 * M_id_on S b + 44 := by
    dsimp only [isUninitGenOpkExpr, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v4]
    simp only [expr_cost_rename]
    dsimp only [adapterPureOp, e2eAdapterOps, Ops.sum, Sum.elim,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2ePureOps, E2EPureOp.cost, Expr.cost]
    omega
  dsimp only [Expr.v0, Expr.v2] at hUn
  unfold cliAdapterKiOrCtlArmHop1Keygen
  refine comp_caseSum_cost_le ?_ ?_
  · refine add_add_le_of_mid_local (B' := B - 2) (comp_ite_cost_le ?_ ?_) (by dsimp only [Expr.cost, Expr.v0, B]; omega)
    · dsimp only [cliQuery, Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface, e2eAdapterIface,
        Comp.cost, Expr.cost, Expr.v0, Expr.v3, B]
      omega
    · refine add_add_le_of_mid_local (B' := B - 44) (comp_ite_cost_le ?_ ?_) (by dsimp only [Expr.v0, B]; omega)
      · dsimp only [Comp.cost, Expr.cost, Expr.v0, Expr.v2, B]
        omega
      · refine add_add_le_of_mid_local (B' := B - 46 - (16 * M_id_on S b +
          44)) (comp_caseSum_cost_le ?_ ?_) (by dsimp only [Expr.v0, Expr.v2, B]; omega)
        · refine add_add_le_of_mid_local (B' := 2400 +
            bits (M_id_on S b)) ?_ (by dsimp only [Expr.cost, Expr.v0, B]; omega)
          rw [Comp.cost]
          refine add_add_le_of_mid_local (B' := 2200 + bits (M_id_on S b)) (comp_caseSum_cost_le ?_ ?_)
            (by dsimp only [cliQuery, Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface, e2eAdapterIface, Comp.cost, Expr.cost, Expr.v0]; omega)
          · dsimp only [Comp.cost, Expr.cost, Expr.v0, Expr.v5]
            omega
          · refine add_add_le_of_mid_local (B' := 2190 +
              bits (M_id_on S b)) (comp_caseSum_cost_le ?_ ?_) (by dsimp only [Expr.cost, Expr.v0]; omega)
            · refine add_add_le_of_mid_local (B' := 2180 +
                bits (M_id_on S b)) ?_ (by dsimp only [Expr.cost, Expr.v0]; omega)
              have hBv : ∀ {Γ} {t1 t2 t3 t4 t5 t6 : Ty (e2eSig ℓ)} (M : ℕ)
                  (e1 : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ t1) (e2 : Expr _ Γ t2) (e3 : Expr _ Γ t3)
                  (e4 : Expr _ Γ t4) (e5 : Expr _ Γ t5) (r : Expr _ Γ CryptoVerification.E2E.Costed.BV256)
                  (e6 : Expr _ Γ (.list (.prod t4 (.prod t5 CryptoVerification.E2E.Costed.U32)))) (e7 : Expr _ Γ t6),
                  (Expr.pair e1 (.pair e2 (.pair e3 (.pair (.take (.nat M) (.cons (.pair e4 (.pair e5
                    (bv256LowU32Expr r))) e6)) e7)))).cost ≤
                    e1.cost + e2.cost + e3.cost + e4.cost + e5.cost + r.cost + e6.cost + e7.cost + bits M +
                      820 := fun _ e1 e2 e3 e4 e5 r e6 e7 => by
                have h := bv256LowU32Expr_cost_le r
                dsimp only [Expr.cost]
                omega
              dsimp only [Comp.cost, Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface,
                e2eAdapterIface]
              refine add_add_le_of_mid_local (Nat.add_le_add_right (hBv _ _ _ _ _ _ _ _ _) 1)
                (by dsimp only [Expr.cost, Expr.v0, Expr.v1, E2EUnifBase.cost]; omega)
            · refine add_add_le_of_mid_local (B' := 2180) ?_ (by dsimp only [Expr.cost, Expr.v0]; omega)
              have hRet : ∀ {Γ} {t1 t2 t3 : Ty (e2eSig ℓ)}
                (kr : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ keyIndRT) (s : Expr _ Γ t3),
                  (Expr.pair (Expr.inl (u := t2) (Expr.inl (u := t1) (translateKeyIndRUpExpr kr))) s).cost ≤
                    kr.cost + s.cost + 1705 := fun kr s => by
                have h := translateKeyIndRUpExpr_cost_le kr
                dsimp only [Expr.cost]
                omega
              dsimp only [Comp.cost]
              refine Nat.le_trans (Nat.add_le_add_right (hRet _ _) 1) ?_
              dsimp only [Expr.cost, Expr.v0, Expr.v2]
              omega
        · have hOth : ∀ {Γ} {t1 t2 : Ty (e2eSig ℓ)} (kq1 : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (keyIndQT S))
              (kq2 : Expr _ (keyIndRT :: Γ) (keyIndQT S)) (kr : Expr _ (keyIndRT :: Γ) keyIndRT)
              (s1 : Expr _ (keyIndRT :: Γ) (.tbl (.opt Computational.Proofs.E2E.Dsl.TablesHonest.adapterInstMetaT)))
              (s2 : Expr _ (keyIndRT :: Γ) (.tbl .bool)) (drv : Expr _ (keyIndRT :: Γ) (drvMirrorKeygenTy S ℓ)),
              (Comp.bind (cliQuery E2EAdapterTag.ki (translateKeyIndQDownExpr kq1))
                (.ret (.pair (Expr.inl (u := t2) (Expr.inl (u := t1) (translateKeyIndRUpExpr kr)))
                  (.pair s1 (.pair s2 (stepBaseMirrorKeygenNonInitExpr S b drv
                    (translateKeyIndQDownExpr kq2) kr)))))).cost ≤
                kq1.cost + kq2.cost + 2 * kr.cost + s1.cost + s2.cost + drv.cost +
                  bits (M_spk_on S b) + bits (M_opk_on S b) + 2 * bits (M_send_on S b) + 2600 :=
                    fun kq1 kq2 kr s1 s2 drv => by
            have hQ1 := translateKeyIndQDownExpr_cost_le kq1
            have hQ2 := translateKeyIndQDownExpr_cost_le kq2
            have hR := translateKeyIndRUpExpr_cost_le kr
            have hm := keygen_stepBaseMirror_cost_le S ℓ b drv (translateKeyIndQDownExpr kq2) kr
            dsimp only [cliQuery, Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface,
              e2eAdapterIface, Comp.cost, Expr.cost] at hQ1 hQ2 hR hm ⊢
            omega
          refine add_add_le_of_mid_local (hOth _ _ _ _ _ _)
            (by dsimp only [Expr.cost, Expr.v0, Expr.v1, Expr.v4, B]; omega)
  · refine add_add_le_of_mid_local (B' := B - 10) ?_ (by dsimp only [Expr.cost, Expr.v0, B]; omega)
    rw [Comp.cost]
    refine add_add_le_of_mid_local (B' := B - 20) (comp_caseOpt_cost_le ?_ ?_)
      (by dsimp only [cliQuery, Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface, e2eAdapterIface, Comp.cost, Expr.cost, Expr.v0, B]; omega)
    · dsimp only [Comp.cost, Expr.cost, Expr.v0, Expr.v3, B]
      omega
    · have hg := keygen_guardPromote_cost_le S ℓ b
        (Γ₀ := [.nat, .opt .nat, sidT S, .sum (keyIndQT S) (sidT S), cliAdapterKeygenStateTy S ℓ,
          (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q]) (.snd (.snd .v4)) .v2
      refine add_add_le_of_mid_local (B' :=
        B - 22) (comp_caseOpt_cost_le ?_ ?_) (by dsimp only [Expr.cost, Expr.v0, B]; omega)
      · dsimp only [Comp.cost, Expr.cost, Expr.v0, Expr.v2, Expr.v4, B] at hg ⊢
        omega
      · dsimp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v4, Expr.v5, B] at hg ⊢
        omega

/-- Unconditional `handle.cost ≤ 2 ^ 6 * P_inner` bound matching `bhAdapterCostBudgetByKind`. -/
theorem cliAdapterHop1KeygenHandle_cost_le_P_on (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) :
    (cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT).cost ≤
      2 ^ 6 * (2 * M_id_on S b + 56 * M_spk_on S b + 3 * M_opk_on S b + 2 * M_send_on S b +
        2 * Nat.log 2 S.N_id + 8 * Nat.log 2 S.N_spk_tot + 2 * Nat.log 2 S.N_opk_tot + 2 * Nat.log 2 S.N_send_tot +
          4 * qStart + 4 * ℓ + 2 ^ 12) := by
  have hKiC := keygen_kiOrCtlArm_cost_le S ℓ b
  have hSmC := cliAdapterSmDispatchKeygen_cost_le S ℓ
  have hBitsLog : ∀ x y : ℕ, x ≤ y → bits x ≤ Nat.log 2 y + 1 := fun _ _ h =>
    Nat.add_le_add_right (Nat.log_mono_right h) 1
  have hbId : bits (M_id_on S b) ≤ Nat.log 2 S.N_id + 1 := hBitsLog _ _ (Nat.min_le_right (M_on b) S.N_id)
  have hbSpk : bits (M_spk_on S b) ≤ Nat.log 2 S.N_spk_tot + 1 := hBitsLog _ _ (Nat.min_le_right (M_on b) S.N_spk_tot)
  have hbOpk : bits (M_opk_on S b) ≤ Nat.log 2 S.N_opk_tot + 1 := hBitsLog _ _ (Nat.min_le_right (M_on b) S.N_opk_tot)
  have hbSend : bits (M_send_on S b) ≤ Nat.log 2 S.N_send_tot + 1 :=
    hBitsLog _ _ (Nat.min_le_right (M_on b) S.N_send_tot)
  have hbq : bits qStart ≤ qStart + 1 := by
    unfold bits
    by_cases h0 : qStart = 0
    · subst h0
      decide
    · have := Nat.log_lt_self 2 h0
      omega
  dsimp only [cliAdapterHop1KeygenHandle, adapterNoneSmRespExpr, Comp.cost, Expr.cost, Expr.v0, Expr.v1]
  omega

private theorem split_cost_arith_local {ic fc hc c0 c1 qTot P_inner U_inner : ℕ}
    (hif : ic + fc ≤ 2 ^ 6 * P_inner) (hhc : hc ≤ 2 ^ 6 * P_inner) (hPpos : 2 ^ 12 ≤ P_inner)
    (hPU : P_inner ≤ U_inner) (hc0 : c0 ≤ qTot) (hc1 : c1 ≤ qTot) :
    (ic + fc) + c0 * hc + c1 * 200 ≤ 2 ^ 6 * (c0 + 1) * P_inner + 2 ^ 12 * c1 ∧
    (ic + fc) + c0 * hc + c1 * 200 ≤ 2 * (2 ^ 6 * (qTot + 1) * U_inner) := by
  refine ⟨Nat.add_le_add ((Nat.add_le_add hif (Nat.mul_le_mul_left c0 hhc)).trans (le_of_eq (by ring))) (by omega), ?_⟩
  have h200 : 200 ≤ 2 ^ 6 * P_inner := by omega
  refine le_trans ((Nat.add_le_add (Nat.add_le_add hif (Nat.mul_le_mul hc0 hhc)) (Nat.mul_le_mul hc1 h200)).trans ?_)
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hPU))
  exact (Nat.add_le_add_right (Nat.add_le_add_right (by omega : 2 ^ 6 * P_inner ≤ 2 * (2 ^ 6 * P_inner)) _) _).trans
    (le_of_eq (by ring))

/-- **Simultaneous uniform + split per-kind cost bound (`≤ 2 * cliAdapterStepCostMin`)** for
`cliAdapterHop1KeygenProg`. -/
theorem hop1Keygen_split_cost_le_two_stepCostMin (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart qDR : ℕ) :
    let R_prog := cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT
    let counts := bhKindCounts b qStart qDR
    (R_prog.init.cost + R_prog.finish.cost) + counts 0 * R_prog.handle.cost + counts 1 * 200 ≤
      2 * cliAdapterStepCostMin S ℓ b qStart qDR := by
  let mOn := min b.q_on b.q_total
  let P_inner := 2 * min mOn S.N_id + 56 * min mOn S.N_spk_tot + 3 * min mOn S.N_opk_tot + 2 * min mOn S.N_send_tot +
    2 * Nat.log 2 S.N_id + 8 * Nat.log 2 S.N_spk_tot + 2 * Nat.log 2 S.N_opk_tot + 2 * Nat.log 2 S.N_send_tot +
      4 * qStart + 4 * ℓ + 2 ^ 12
  let U_inner := 2 * min b.q_total S.N_id + 56 * min b.q_total S.N_spk_tot + 3 * min b.q_total S.N_opk_tot +
    2 * min b.q_total S.N_send_tot +
    2 * Nat.log 2 S.N_id + 8 * Nat.log 2 S.N_spk_tot + 2 * Nat.log 2 S.N_opk_tot + 2 * Nat.log 2 S.N_send_tot +
      4 * qStart + 4 * ℓ + 2 ^ 12
  have hPU : P_inner ≤ U_inner := by
    dsimp only [P_inner, U_inner, mOn]
    omega
  have hc0Eq : bhKindCounts b qStart qDR 0 = mOn + qStart + qDR := by simp [bhKindCounts, mOn]
  have hc1Eq : bhKindCounts b qStart qDR 1 = min b.q_ro b.q_total := by simp [bhKindCounts]
  have hc0 : mOn + qStart + qDR ≤ b.q_total + qStart + qDR := by
    dsimp only [mOn]
    omega
  have hc1 : min b.q_ro b.q_total ≤ b.q_total + qStart + qDR := by omega
  have hIF28 : (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).init.cost +
      (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).finish.cost ≤ 24 + 4 := by
    dsimp only [cliAdapterHop1KeygenProg, Comp.cost, Expr.cost]
    omega
  have hInitFin : (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).init.cost +
      (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).finish.cost ≤ 2 ^ 6 * P_inner :=
    hIF28.trans ((by norm_num : 24 + 4 ≤ 2 ^ 6 * 2 ^ 12).trans (Nat.mul_le_mul_left (2 ^ 6) (Nat.le_add_left
      (2 ^ 12) _)))
  have hHandleLe : (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle.cost ≤ 2 ^ 6 * P_inner :=
    cliAdapterHop1KeygenHandle_cost_le_P_on S ℓ b qStart
  obtain ⟨hLeByKind0, hLeTwoUnif0⟩ := split_cost_arith_local hInitFin hHandleLe (Nat.le_add_left _ _) hPU hc0 hc1
  show (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).init.cost +
      (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).finish.cost +
      bhKindCounts b qStart qDR 0 * (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle.cost +
      bhKindCounts b qStart qDR 1 * 200 ≤ 2 * cliAdapterStepCostMin S ℓ b qStart qDR
  rw [hc0Eq, hc1Eq]
  unfold cliAdapterStepCostMin
  rcases Nat.le_total (bhAdapterCostBudget S b qStart qDR ℓ) (bhAdapterCostBudgetByKind S b qStart qDR ℓ) with hle | hle
  · rw [Nat.min_eq_left hle]
    exact hLeTwoUnif0
  · rw [Nat.min_eq_right hle]
    exact le_trans hLeByKind0 (Nat.le_mul_of_pos_left _ (by norm_num))

private theorem stepMax_time_arith_local {k16 k65 tI tF icfc hc hc1 c0 c1 c_exec k840 k140 k1024 k0 qn kio : ℕ}
    (hk : 2 * k16 ≤ k65) (hCost2 : icfc + c0 * hc + c1 * hc1 ≤ 2 * c_exec)
    (hFix : tI + tF ≤ k16 * icfc + (qn + k0)) (hio : (qn + k0) + c0 * (k840 + kio) + c1 * (k140 + kio) ≤
      k1024 * qn + k0) :
    tI + (c0 * ((k16 * hc + k840) + kio) + c1 * ((k16 * hc1 + k140) + kio)) + tF ≤ k65 * c_exec + k1024 * qn + k0 := by
  have hCost16 : k16 * (icfc + c0 * hc + c1 * hc1) ≤ k65 * c_exec :=
    le_trans (Nat.mul_le_mul_left k16 hCost2) (le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right c_exec hk))
  have e0 : c0 * ((k16 * hc + k840) + kio) = k16 * (c0 * hc) + c0 * (k840 + kio) := by ring
  have e1 : c1 * ((k16 * hc1 + k140) + kio) = k16 * (c1 * hc1) + c1 * (k140 + kio) := by ring
  have eSum : k16 * icfc + k16 * (c0 * hc) + k16 * (c1 * hc1) = k16 * (icfc + c0 * hc + c1 * hc1) := by
    ring
  rw [e0, e1]
  omega

private theorem stepFuel_two_le_local {a b1 w nIO : ℕ} (P : OracleRAMTransducer) (S : Setup) (ℓ : ℕ)
    (gq : (BhCliGA S ℓ).Domain) (hioGq : runnerIOK * ((BitCodec.encode gq).length / w + 1) ≤ ramKindIO w nIO) :
    stepFuel w (withKindFuels P [a, b1]).tStep (withKindFuels P [a, b1]).tStepK (adapterWire S ℓ).game gq ≤
      (![a + ramKindIO w nIO, b1 + ramKindIO w nIO] : Fin 2 → ℕ) (bhQueryKind gq) := by
  dsimp only [withKindFuels]
  rw [stepFuel_cons]
  have hmin : min P.tStep ([a,
    b1].getD ((adapterWire S ℓ).game.kind gq) P.tStep + runnerIOK * (((adapterWire S ℓ).game.encQ gq).length / w + 1)) ≤
      [a, b1].getD ((adapterWire S ℓ).game.kind gq) P.tStep +
        runnerIOK * (((adapterWire S ℓ).game.encQ gq).length / w + 1) := min_le_right _ _
  have hKindEq : (adapterWire S ℓ).game.kind gq = (bhQueryKind gq).val := rfl
  have hEncEq : (adapterWire S ℓ).game.encQ gq = BitCodec.encode gq := rfl
  rw [hKindEq, hEncEq] at hmin ⊢
  rcases Fin.exists_fin_two.mp ⟨bhQueryKind gq, rfl⟩ with hki | hki
  · rw [hki] at hmin ⊢
    exact le_trans hmin (Nat.add_le_add_left hioGq a)
  · rw [hki] at hmin ⊢
    exact le_trans hmin (Nat.add_le_add_left hioGq b1)

private theorem vec2_sum_local {x y : ℕ} (counts : Fin 2 → ℕ) :
    (∑ k : Fin 2, counts k * (![x, y] : Fin 2 → ℕ) k) = counts 0 * x + counts 1 * y := by
  rw [Fin.sum_univ_two]
  rfl

/-- **Unconditional per-kind step-time, `stepFuel`, and query-sum closure** for
`cliAdapterHop1KeygenProg`. -/
theorem hop1Keygen_stepMax_and_time_bounds (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hw64 : 64 ≤ w) (P : OracleRAMTransducer)
    (hFix : P.tInit + P.tFin ≤ 16384 * ((cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).init.cost +
        (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).finish.cost) +
      (((b.q_total + qStart + qDR + 1) * (sessionIOBound ℓ qep n + 1)) + 1024)) :
    let nIO := sessionIOBound ℓ qep n
    let qTot := b.q_total + qStart + qDR
    let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let counts := bhKindCounts b qStart qDR
    let ks := [hop1KeygenKFuel0 S ℓ b qStart nIO, hop1KFuel1 nIO]
    let R := withKindFuels P ks
    let stepMax := hop1KeygenStepMax w S ℓ b qStart nIO
    R.tInit + (∑ k : Fin 2, counts k * stepMax k) + R.tFin ≤ ramTime c_exec qTot nIO ∧
    (0 + (∑ k : Fin 2, counts k * 1) + 0 ≤ 2 * qTot + c_exec) ∧
    (∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
      stepFuel w R.tStep R.tStepK (adapterWire S ℓ).game gq ≤ stepMax (bhQueryKind gq)) := by
  intro nIO qTot c_exec counts ks R stepMax
  have hnIO512 : 512 ≤ nIO := by
    dsimp only [nIO]
    unfold sessionIOBound sessionGameAnsBound sessionAnsSlack
    omega
  have hc0 : counts 0 ≤ qTot := by
    dsimp [counts, bhKindCounts, qTot]
    omega
  have hc1 : counts 1 ≤ qTot := by
    dsimp [counts, bhKindCounts, qTot]
    omega
  have hCost2 := hop1Keygen_split_cost_le_two_stepCostMin S ℓ b qStart qDR
  refine ⟨?_, by rw [Fin.sum_univ_two]; omega, fun gq hlen => ?_⟩
  · have hVec : (∑ k : Fin 2, counts k * stepMax k) =
        counts 0 * (hop1KeygenKFuel0 S ℓ b qStart nIO + ramKindIO w nIO) +
          counts 1 * (hop1KFuel1 nIO + ramKindIO w nIO) :=
      vec2_sum_local counts
    have htI : R.tInit = P.tInit := rfl
    have htF : R.tFin = P.tFin := rfl
    rw [hVec, htI, htF]
    have hio := hio_of_scaled w nIO qTot counts hw64 hnIO512 hc0 hc1
      (XF := (qTot + 1) * (nIO + 1) + 1024) (Xa := 600 * (nIO + 1)) (Xb := 380 * (nIO + 1))
      (kF := 1) (kF0 := 1024) (kA := 600) (kB := 380) (by simp) le_rfl le_rfl (by norm_num) le_rfl
    have eRam : ramTime c_exec qTot nIO = 65536 * c_exec + 1024 * ((qTot + 1) * (nIO + 1)) + 1024 := by
      simp only [ramTime, ramTimeK, ramQueryIOK, ramTime0]
    rw [eRam]
    dsimp only [hop1KeygenKFuel0, hop1KFuel1]
    exact stepMax_time_arith_local (by norm_num : 2 * 16384 ≤ 65536) hCost2 hFix hio
  · have hnLe : (BitCodec.encode gq).length ≤ nIO :=
      hlen.trans (by dsimp only [nIO]; unfold sessionIOBound sessionGameAnsBound; omega)
    have hioGq : runnerIOK * ((BitCodec.encode gq).length / w + 1) ≤ ramKindIO w nIO :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.div_le_div_right hnLe) 1)
    exact stepFuel_two_le_local P S ℓ gq hioGq

end MetricsAndBudgets

/-! ## §6. Shared Width, Codec, & Wire-Length Helpers (for `Hop1PureReach` / `Hop1PureWireStep`) -/

section SharedHop1Helpers

theorem encode_bytes_length (bs : Bytes) : (BitCodec.encode bs).length = 9 * bs.length + 1 := by
  rw [encode_eq_fl, List.length_append, fl_length, List.length_singleton]

private theorem lt_two_pow_natToBits_len_local : ∀ m : ℕ, m < 2 ^ (_root_.MainSecurity.natToBits m).length :=
    fun m => by
  induction m using Nat.strongRecOn with
  | ind m ih => cases m with
    | zero => simp [_root_.MainSecurity.natToBits]
    | succ l =>
        have ih0 := ih ((l + 1) / 2) (Nat.div_lt_self (Nat.succ_pos l) (by decide))
        unfold _root_.MainSecurity.natToBits
        simp only [List.length_cons, Nat.pow_succ]
        omega

theorem encode_nat_len_formula (k : ℕ) : (BitCodec.encode k).length = 2 * (_root_.MainSecurity.natToBits k).length +
    2 := by
  have hRaw : ∀ bs : List Bool, (Computational.Proofs.MainSecurity.BitCodecProofs.encodeRawBits bs).length =
    2 * bs.length + 2 := fun bs => by
    induction bs with
    | nil => rfl
    | cons _ _ ih =>
      simp only [Computational.Proofs.MainSecurity.BitCodecProofs.encodeRawBits, List.flatMap_cons,
        List.cons_append, List.nil_append, List.length_cons] at ih ⊢
      omega
  exact hRaw (_root_.MainSecurity.natToBits k)

theorem bits_lt_256_of_lt_two_pow_192 {k : ℕ} (hk : k < 2 ^ 192) : bits k / 256 = 0 := by
  by_cases hk0 : k = 0
  · subst hk0
    simp [bits]
  · have := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hk0).2 hk
    unfold bits
    omega

private theorem three_mul_nat_io_le_encode_local (k : ℕ) : 3 * (bits k / 256 + 1) ≤ (BitCodec.encode k).length + 1 := by
  have hb : bits k ≤ (_root_.MainSecurity.natToBits k).length + 1 := by
    by_cases hk0 : k = 0
    · subst hk0
      simp [bits, _root_.MainSecurity.natToBits]
    · have := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hk0).2 (lt_two_pow_natToBits_len_local k)
      unfold bits
      omega
  have he := encode_nat_len_formula k
  generalize (_root_.MainSecurity.natToBits k).length = L at hb he
  omega

private theorem mks_io_three_mul_le_local :
    ∀ mks : List MessageKeyGenerator, 1 ≤ (BitCodec.encode mks).length ∧
      3 * (mks.map fun mk => (mk.seed.length + 31) / 32 + 2).sum ≤ (BitCodec.encode mks).length
  | [] => by simp [encode_list_nil]
  | mk :: mks => by
      obtain ⟨_, ih⟩ := mks_io_three_mul_le_local mks
      rw [encode_list_cons, List.length_append, List.length_append, List.length_singleton, encode_messageKey_eq,
        List.length_append, List.length_append, fl_length, List.length_singleton]
      have hctr : (BitCodec.encode mk.counter).length = 32 := rfl
      rw [hctr]
      simp only [List.map_cons, List.sum_cons]
      omega

private theorem encode_opt_len_pos_local {α : Type} [BitCodec α] (o : Option α) : 1 ≤ (BitCodec.encode o).length := by
  cases o <;> [exact Nat.le_refl 1; exact Nat.succ_le_succ (Nat.zero_le _)]

private theorem rcs_io_and_count_le_local :
    ∀ rcs : List ReceiverChain, 258 * rcs.length ≤ (BitCodec.encode rcs).length ∧
      3 * (rcs.map fun rc => 8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum).sum ≤
        (BitCodec.encode rcs).length
  | [] => by simp [encode_list_nil]
  | rc :: rcs => by
      obtain ⟨ihC, ihS⟩ := rcs_io_and_count_le_local rcs
      obtain ⟨hmk1, hmk3⟩ := mks_io_three_mul_le_local rc.messageKeys
      have hck1 := encode_opt_len_pos_local rc.chainKey
      rw [encode_list_cons, List.length_append, List.length_append, List.length_singleton, encode_receiverChain_eq,
        List.length_append, List.length_append, encode_pk_len]
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega

private theorem ces_io_three_mul_le_local :
    ∀ ces : List ℕ, 3 * (ces.map fun e => bits e / 256 + 1).sum ≤ (BitCodec.encode ces).length
  | [] => by simp [encode_list_nil]
  | e :: ces => by
      have ih := ces_io_three_mul_le_local ces
      have he := three_mul_nat_io_le_encode_local e
      rw [encode_list_cons, List.length_append, List.length_append, List.length_singleton]
      simp only [List.map_cons, List.sum_cons]
      omega

theorem ghostStIo_three_mul_le (g : GhostState Bytes) : 3 * ghostStIo g ≤ (BitCodec.encode g).length + 60 := by
  have hrcs := (rcs_io_and_count_le_local g.session.receiverChains).2
  have hces := ces_io_three_mul_le_local g.chainEpochs
  have hep := three_mul_nat_io_le_encode_local g.epoch
  have hloc' : (BitCodec.encode g.session.localIdentity).length = 256 := encode_pk_len g.session.localIdentity.publicKey
  have henc := congrArg List.length (encode_ghostState_eq g)
  simp only [List.length_append, List.length_singleton, fl_length, hloc'] at henc
  unfold ghostStIo
  omega

private theorem encode_zip_srks_ces_le_local :
    ∀ (rcs : List ReceiverChain) (ces : List ℕ), (BitCodec.encode ((rcs.map (·.senderRatchetKey)).zip ces)).length ≤
      (BitCodec.encode rcs).length + (BitCodec.encode ces).length
  | [], _ => by
      simp only [List.map_nil, List.zip_nil_left, encode_list_nil, List.length_singleton]
      have : 1 ≤ (BitCodec.encode ([] : List ReceiverChain)).length := by simp [encode_list_nil]
      omega
  | _, [] => by
      simp only [List.zip_nil_right, encode_list_nil, List.length_singleton]
      have : 1 ≤ (BitCodec.encode ([] : List ℕ)).length := by simp [encode_list_nil]
      omega
  | rc :: rcs, e :: ces => by
      have ih := encode_zip_srks_ces_le_local rcs ces
      have hck1 := encode_opt_len_pos_local rc.chainKey
      have hmk1 := (mks_io_three_mul_le_local rc.messageKeys).1
      simp only [List.map_cons, List.zip_cons_cons]
      rw [encode_list_cons, List.length_append, List.length_append, List.length_singleton,
        show (BitCodec.encode (rc.senderRatchetKey, e)).length = 256 + (BitCodec.encode e).length by
          change (BitCodec.encode rc.senderRatchetKey ++ BitCodec.encode e).length = _
          rw [List.length_append, encode_pk_len],
        encode_list_cons (x := rc), encode_list_cons (x := e)]
      simp only [List.length_append, List.length_singleton]
      rw [encode_receiverChain_eq, List.length_append, List.length_append, encode_pk_len]
      omega

theorem encode_e2eEncodeSessionRecord_length_le {ℓ : ℕ} {Pt : Type}
    (inp : ((_root_.ReductionDsl.U32 (ℓ := ℓ) (Pt := Pt)).denote × (_root_.ReductionDsl.U32 (ℓ := ℓ) (Pt :=
      Pt)).denote ×
      (_root_.ReductionDsl.U32 (ℓ := ℓ) (Pt := Pt)).denote × (_root_.ReductionDsl.hdrT (ℓ := ℓ) (Pt :=
        Pt)).denote) × GhostState Bytes) :
    (BitCodec.encode (e2eEncodeSessionRecord inp)).length ≤ (BitCodec.encode inp.2).length + 6912002 := by
  rcases inp with ⟨⟨regIdA, regIdB, bobRemoteRegId, hdr⟩, g⟩
  let bs := e2eEncodeSessionRecord ((regIdA, (regIdB, (bobRemoteRegId, hdr))), g)
  have hp_len : (BitCodec.encode bs.party).length = 1 := by cases bs.party <;> rfl
  have hby_take : bs.bytes.length ≤ 32 * 24000 := List.length_take_le _ _
  have hzip := encode_zip_srks_ces_le_local g.session.receiverChains g.chainEpochs
  have hgh := congrArg List.length (encode_ghostState_eq g)
  simp only [List.length_append] at hgh
  have hbs_enc : (BitCodec.encode bs).length = (BitCodec.encode bs.party).length +
    ((BitCodec.encode bs.bytes).length + ((BitCodec.encode bs.epochs.epoch).length +
    (BitCodec.encode bs.epochs.chains).length)) := by
    change (BitCodec.encode bs.party ++ (BitCodec.encode bs.bytes ++ (BitCodec.encode bs.epochs.epoch ++
      BitCodec.encode bs.epochs.chains))).length = _
    simp only [List.length_append]
  change (BitCodec.encode bs).length ≤ (BitCodec.encode g).length + 6912002
  rw [hbs_enc, hp_len, encode_bytes_length bs.bytes]
  change _ + (_ + ((BitCodec.encode g.epoch).length +
    (BitCodec.encode ((g.session.receiverChains.map (·.senderRatchetKey)).zip g.chainEpochs)).length)) ≤ _
  omega

theorem binStIo_e2eEncodeSessionRecord_three_mul_le {ℓ : ℕ} {Pt : Type}
    (inp : ((_root_.ReductionDsl.U32 (ℓ := ℓ) (Pt := Pt)).denote × (_root_.ReductionDsl.U32 (ℓ := ℓ) (Pt :=
      Pt)).denote ×
      (_root_.ReductionDsl.U32 (ℓ := ℓ) (Pt := Pt)).denote × (_root_.ReductionDsl.hdrT (ℓ := ℓ) (Pt :=
        Pt)).denote) × GhostState Bytes) :
    3 * binStIo (e2eEncodeSessionRecord inp) ≤ (BitCodec.encode inp.2).length + 72030 := by
  rcases inp with ⟨⟨regIdA, regIdB, bobRemoteRegId, hdr⟩, g⟩
  have hzip : ∀ (rcs : List ReceiverChain) (ces : List ℕ), (((rcs.map (·.senderRatchetKey)).zip ces).map fun p =>
    3 + bits p.2 / 256).sum ≤ 3 * rcs.length + (ces.map fun e => bits e / 256 + 1).sum := by
    intro rcs
    induction rcs with
    | nil =>
      intro _
      simp
    | cons _ rcs ih =>
      intro ces
      cases ces with
      | nil => simp
      | cons _ ces =>
        have := ih ces
        simp only [List.map_cons, List.zip_cons_cons, List.sum_cons, List.length_cons]
        omega
  let bs := e2eEncodeSessionRecord ((regIdA, (regIdB, (bobRemoteRegId, hdr))), g)
  have hby_take : bs.bytes.length ≤ 32 * 24000 := List.length_take_le _ _
  have hz := hzip g.session.receiverChains g.chainEpochs
  have hrcs := (rcs_io_and_count_le_local g.session.receiverChains).1
  have hces := ces_io_three_mul_le_local g.chainEpochs
  have hep := three_mul_nat_io_le_encode_local g.epoch
  have hgh := congrArg List.length (encode_ghostState_eq g)
  simp only [List.length_append] at hgh
  change 3 * binStIo bs ≤ (BitCodec.encode g).length + 72030
  unfold binStIo
  change 3 * (4 + ((bs.bytes.length + 31) / 32 + 1) +
    (((g.session.receiverChains.map (·.senderRatchetKey)).zip g.chainEpochs).map fun p => 3 + bits p.2 / 256).sum +
    (bits g.epoch / 256 + 1)) ≤ _
  omega

theorem hop1WidthCore_bounds {w ℓ qep n bq qStart qDR : ℕ}
    (hwWin : RAMWordWindow w) (hWC : Hop1WidthCore w ℓ qep n bq qStart qDR) :
    let nIO := sessionIOBound ℓ qep n
    qStart ≤ 2 ^ (w - 2) ∧ Fits w nIO ∧ bq + qStart + qDR + 1 < 2 ^ w ∧
    n ≤ nIO ∧ 2 ^ 28 ≤ nIO ∧ nIO < 2 ^ (w - 20) ∧
    (∀ io, io ≤ 2 * nIO + 2 ^ 28 → Fits w (opFitsK * w * (io + 1))) ∧ (∀ L,
      L ≤ 2 * nIO + 2 ^ 28 → Fits w (9 * L + 1)) := by
  intro nIO
  obtain ⟨hqSub2, hqTotFit, hnIO_sub20⟩ := hWC
  have hw64 : 64 ≤ w := hwWin.1
  have hw192 : w ≤ 192 := hwWin.2
  have hpow20 : 2 ^ w = 1048576 * 2 ^ (w - 20) := by
    conv_lhs => rw [show w = 20 + (w - 20) by omega, Nat.pow_add, show (2 : ℕ) ^ 20 = 1048576 by norm_num]
  have hn_le_nIO : n ≤ nIO := by
    dsimp only [nIO]
    unfold sessionIOBound sessionGameAnsBound
    omega
  have h28_le_nIO : 2 ^ 28 ≤ nIO := by
    dsimp only [nIO]
    unfold sessionIOBound sessionGameAnsBound sessionAnsSlack
    generalize (2 : ℕ) ^ 28 = P28
    generalize (2 : ℕ) ^ 23 = P23
    omega
  have hnIOFit : Fits w nIO := by
    show nIO < 2 ^ w
    generalize 2 ^ (w - 20) = P at hpow20 hnIO_sub20
    omega
  refine ⟨hqSub2, hnIOFit, hqTotFit, hn_le_nIO, h28_le_nIO, hnIO_sub20, ?_, ?_⟩
  · intro io hio
    show opFitsK * w * (io + 1) < 2 ^ w
    have h3 := Nat.mul_le_mul (by unfold opFitsK; omega : opFitsK * w ≤ 3072)
      (by generalize (2 : ℕ) ^ 28 = P28 at h28_le_nIO hio; omega : io + 1 ≤ 3 * (nIO + 1))
    generalize 2 ^ (w - 20) = P at hpow20 hnIO_sub20
    omega
  · intro L hL
    show 9 * L + 1 < 2 ^ w
    have h1 : 9 * L + 1 ≤ 27 * (nIO + 1) := by
      generalize (2 : ℕ) ^ 28 = P28 at h28_le_nIO hL
      omega
    generalize 2 ^ (w - 20) = P at hpow20 hnIO_sub20
    omega

theorem hdr_io_le_of_bounded {ℓ : ℕ} {h : (CryptoVerification.E2E.Costed.hdrT (ℓ := ℓ)).denote}
    (hh : HdrBytesBounded 15000 h) : (CryptoVerification.E2E.Costed.hdrT (ℓ := ℓ)).io h ≤ 1500 := by
  obtain ⟨h1, h2, h3⟩ := hh
  have hopk : (Ty.opt CryptoVerification.E2E.Costed.PU32).io h.2.2.2.1 ≤ 2 := by
    cases h.2.2.2.1 <;> [exact Nat.le_succ 1; exact Nat.le_refl 2]
  dsimp only [CryptoVerification.E2E.Costed.hdrT, Ty.io, e2eSig, CryptoVerification.E2E.Costed.E2ESort.io] at hopk ⊢
  omega

private theorem bundleBytesBounded_of_encode_le_local {ℓ K : ℕ}
    (b : SignalPqxdh.PreKeyBundleInput) (hLen : (BitCodec.encode b).length ≤ 9 * K + 1) :
    BundleBytesBounded K (CryptoVerification.E2E.Costed.bundleV (ℓ := ℓ) b) := by
  have henc : (BitCodec.encode b).length = (BitCodec.encode b.ikB).length + (BitCodec.encode b.spkId).length +
      (BitCodec.encode b.spkB).length + (BitCodec.encode b.spkSig).length + (BitCodec.encode b.opkB?).length +
      (BitCodec.encode b.pqspkId).length + (BitCodec.encode b.pqspkB).length + (BitCodec.encode b.pqspkSig).length := by
    change (BitCodec.encode b.ikB ++ BitCodec.encode b.spkId ++ BitCodec.encode b.spkB ++ BitCodec.encode b.spkSig ++
      BitCodec.encode b.opkB? ++ BitCodec.encode b.pqspkId ++ BitCodec.encode b.pqspkB ++
        BitCodec.encode b.pqspkSig).length = _
    simp only [List.length_append]
  simp only [bytes_encode_length] at henc
  dsimp only [BundleBytesBounded, CryptoVerification.E2E.Costed.bundleV]
  refine ⟨by omega, by omega, by omega, fun p hp => ?_, by omega, by omega⟩
  rw [show b.opkB? = some p from hp] at henc
  have hopk_len : (BitCodec.encode (some p)).length = 1 + 32 + (9 * p.2.length + 1) := by
    change (true :: (BitCodec.encode p.1 ++ BitCodec.encode p.2)).length = _
    simp only [List.length_cons, List.length_append]
    have hp1 : (BitCodec.encode p.1).length = 32 := rfl
    have hp2 : (BitCodec.encode p.2).length = 9 * p.2.length + 1 := bytes_encode_length p.2
    omega
  rw [hopk_len] at henc
  omega

theorem qenc_clampSatGq_props {S : Setup} {ℓ w n : ℕ}
    (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hnFit : Fits w n) (hnSub20 : n ≤ 2 ^ (w - 20))
    (gq : (BhCliGA S ℓ).Domain) (hlen : (BitCodec.encode gq).length ≤ n) :
    ValFitsW w (e2eEnc ℓ) (e2eAdapterCodec S ℓ bhCtlUnStart).Q
      ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)) ∧
    (∀ q_ki, gq = .inl (.inl q_ki) →
      (∀ u i bnd, CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q_ki = .inr (.inr (.inr (.inr (.inl (u, (i,
        bnd)))))) → BundleBytesBounded (2 ^ (w - 20)) bnd) ∧
      (∀ u i bnd, CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q_ki = .inr (.inr (.inr (.inr (.inr (.inl (u,
        (i, bnd))))))) → BundleBytesBounded (2 ^ (w - 20)) bnd)) ∧
    (∀ idx sq, gq = .inr ⟨idx, sq⟩ →
      (∀ b c, CryptoVerification.E2E.Costed.smQenc (ℓ := ℓ) sq = .inr (.inr (.inl (b, c))) → 9 * c.length + 8 ≤ n) ∧
      (∀ b c, CryptoVerification.E2E.Costed.smQenc (ℓ := ℓ) sq = .inr (.inr (.inr (.inl (b,
        c)))) → 9 * c.length + 7 ≤ n)) := by
  have f64 : ∀ {k}, k < 2 ^ 64 → Fits w k := fun hk => lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hwWin.1)
  have f32 : Fits w 32 := f64 (by norm_num)
  have f512 : Fits w 512 := f64 (by norm_num)
  have fPlain : Fits w (8 * ℓ) := f64 (by have : 8 * 10 ^ 6 < 2 ^ 64 := by norm_num
                                          omega)
  have hFinFit : ∀ {m : ℕ} (k : Fin m), (BitCodec.encode k).length ≤ n →
    ValFitsW w (e2eEnc ℓ) (CryptoVerification.E2E.Costed.FinT m) k :=
    fun _ hk => lt_of_le_of_lt hk hnFit
  have fpb : ∀ {k : ℕ+} {pb : SignalPqxdh.Bytes}, (BitCodec.encode pb).length ≤ n →
    ValFitsW w (e2eEnc ℓ) (CryptoVerification.E2E.Costed.PB k) pb :=
    fun hpb => lt_of_le_of_lt hpb hnFit
  have hSidFit : ∀ (sid : SignalPqxdh.SessionId S), (BitCodec.encode sid).length ≤ n →
      ValFitsW w (e2eEnc ℓ) (CryptoVerification.E2E.Costed.sidT S) (CryptoVerification.E2E.Costed.sidV (ℓ :=
        ℓ) sid) := by
    intro sid hsid
    cases sid with
    | sendOPK u i | sendNoOPK u i =>
        change (_ ++ BitCodec.encode u ++ BitCodec.encode i).length ≤ n at hsid
        simp only [List.length_append] at hsid
        exact ⟨hFinFit u (by omega), hFinFit i (by omega)⟩
    | recvOPK k j o | recvNoOPK k j o =>
        change (_ ++ BitCodec.encode k ++ BitCodec.encode j ++ BitCodec.encode o).length ≤ n at hsid
        simp only [List.length_append] at hsid
        exact ⟨hFinFit k (by omega), hFinFit j (by omega), hFinFit o (by omega)⟩
  have hBndFit : ∀ (b0 : SignalPqxdh.PreKeyBundleInput), (BitCodec.encode b0).length ≤ n →
      ValFitsW w (e2eEnc ℓ) CryptoVerification.E2E.Costed.bundleT (CryptoVerification.E2E.Costed.bundleV (ℓ :=
        ℓ) b0) := by
    intro b0 hb0
    have henc : (BitCodec.encode b0).length = (BitCodec.encode b0.ikB).length + (BitCodec.encode b0.spkId).length +
        (BitCodec.encode b0.spkB).length + (BitCodec.encode b0.spkSig).length + (BitCodec.encode b0.opkB?).length +
        (BitCodec.encode b0.pqspkId).length + (BitCodec.encode b0.pqspkB).length +
          (BitCodec.encode b0.pqspkSig).length := by
      change (BitCodec.encode b0.ikB ++ BitCodec.encode b0.spkId ++ BitCodec.encode b0.spkB ++
        BitCodec.encode b0.spkSig ++
        BitCodec.encode b0.opkB? ++ BitCodec.encode b0.pqspkId ++ BitCodec.encode b0.pqspkB ++
          BitCodec.encode b0.pqspkSig).length = _
      simp only [List.length_append]
    dsimp only [CryptoVerification.E2E.Costed.bundleT, CryptoVerification.E2E.Costed.bundleV, ValFitsW]
    refine ⟨fpb (by omega), f32, fpb (by omega), fpb (by omega), ?_, f32, fpb (by omega), fpb (by omega)⟩
    cases hop : b0.opkB? with
    | none => trivial
    | some p =>
        rw [hop] at henc
        have hop_len : (BitCodec.encode (some p)).length = 1 + (BitCodec.encode p.1).length +
          (BitCodec.encode p.2).length := by
          change (true :: (BitCodec.encode p.1 ++ BitCodec.encode p.2)).length = _
          simp only [List.length_cons, List.length_append]
          omega
        exact ⟨f32, fpb (by omega)⟩
  have hHdrFit : ∀ (h0 : SignalPqxdh.HandshakeHdr), (BitCodec.encode h0).length ≤ n →
      ValFitsW w (e2eEnc ℓ) CryptoVerification.E2E.Costed.hdrT (CryptoVerification.E2E.Costed.hdrV (ℓ := ℓ) h0) := by
    intro h0 hh0
    have henc : (BitCodec.encode h0).length = (BitCodec.encode h0.ikAPk).length + (BitCodec.encode h0.ekAPk).length +
        (BitCodec.encode h0.spkId).length + (BitCodec.encode h0.opkId?).length + (BitCodec.encode h0.pqspkId).length +
          (BitCodec.encode h0.kemCt).length := by
      change (BitCodec.encode h0.ikAPk ++ BitCodec.encode h0.ekAPk ++ BitCodec.encode h0.spkId ++
        BitCodec.encode h0.opkId? ++ BitCodec.encode h0.pqspkId ++ BitCodec.encode h0.kemCt).length = _
      simp only [List.length_append]
    dsimp only [CryptoVerification.E2E.Costed.hdrT, CryptoVerification.E2E.Costed.hdrV, ValFitsW]
    refine ⟨fpb (by omega), fpb (by omega), f32, ?_, f32, fpb (by omega)⟩
    cases h0.opkId? <;> [trivial; exact f32]
  rcases gq with (q_ki | cq) | ⟨idx, sq⟩
  · have hq_len : (BitCodec.encode q_ki).length ≤
      n := by change (false :: false :: BitCodec.encode q_ki).length ≤ n at hlen; simp only [List.length_cons] at hlen; omega
    refine ⟨?_, ?_, fun _ _ h => nomatch h⟩
    · cases q_ki with
      | initPrin u | corruptIK u =>
          change (_ ++ BitCodec.encode u).length ≤ n at hq_len
          simp only [List.length_append] at hq_len
          exact hFinFit u (by omega)
      | genSPK u j | revealSpkSk u j =>
          change (_ ++ BitCodec.encode u ++ BitCodec.encode j).length ≤ n at hq_len
          simp only [List.length_append] at hq_len
          exact ⟨hFinFit u (by omega), hFinFit j (by omega)⟩
      | genOPK u j o =>
          change (_ ++ BitCodec.encode u ++ BitCodec.encode j ++ BitCodec.encode o).length ≤ n at hq_len
          simp only [List.length_append] at hq_len
          exact ⟨hFinFit u (by omega), hFinFit j (by omega), hFinFit o (by omega)⟩
      | initiateOPK u i b0 | initiateNoOPK u i b0 =>
          change (_ ++ BitCodec.encode u ++ BitCodec.encode i ++ BitCodec.encode b0).length ≤ n at hq_len
          simp only [List.length_append] at hq_len
          exact ⟨hFinFit u (by omega), hFinFit i (by omega), hBndFit b0 (by omega)⟩
      | acceptOPK k j o h0 | acceptNoOPK k j o h0 =>
          change (_ ++ BitCodec.encode k ++ BitCodec.encode j ++ BitCodec.encode o ++ BitCodec.encode h0).length ≤
            n at hq_len
          simp only [List.length_append] at hq_len
          exact ⟨hFinFit k (by omega), hFinFit j (by omega), hFinFit o (by omega), hHdrFit h0 (by omega)⟩
      | testSession sid | revealSessionKey sid =>
          change (_ ++ BitCodec.encode sid).length ≤ n at hq_len
          simp only [List.length_append] at hq_len
          exact hSidFit sid (by omega)
      | roQuery sec | registerKey sec =>
          change (_ ++ BitCodec.encode sec).length ≤ n at hq_len
          simp only [List.length_append] at hq_len
          exact fpb (by omega)
      | revealDhSecrets => trivial
    · intro q_ki' hEq
      cases hEq
      have hnSub : n ≤ 9 * 2 ^ (w - 20) + 1 := by
        generalize 2 ^ (w - 20) = P at hnSub20
        omega
      refine ⟨fun u i bnd hk => ?_, fun u i bnd hk => ?_⟩
      · cases q_ki with
        | initiateOPK u0 i0 b0 =>
            dsimp only [CryptoVerification.E2E.Costed.keyIndQenc] at hk
            injection hk with h1
            injection h1 with h2
            injection h2 with h3
            injection h3 with h4
            injection h4 with h5
            rw [← (Prod.mk.inj (Prod.mk.inj h5).2).2]
            have : (BitCodec.encode b0).length ≤ (BitCodec.encode (KeyIndQuery.initiateOPK u0 i0 b0)).length := by
              change _ ≤ (_ ++ BitCodec.encode u0 ++ BitCodec.encode i0 ++ BitCodec.encode b0).length
              simp only [List.length_append]
              omega
            exact bundleBytesBounded_of_encode_le_local (ℓ := ℓ) b0 (by generalize 2 ^ (w - 20) = P at hnSub; omega)
        | _ =>
          dsimp only [CryptoVerification.E2E.Costed.keyIndQenc] at hk
          cases hk
      · cases q_ki with
        | initiateNoOPK u0 i0 b0 =>
            dsimp only [CryptoVerification.E2E.Costed.keyIndQenc] at hk
            injection hk with h1
            injection h1 with h2
            injection h2 with h3
            injection h3 with h4
            injection h4 with h5
            injection h5 with h6
            rw [← (Prod.mk.inj (Prod.mk.inj h6).2).2]
            have : (BitCodec.encode b0).length ≤ (BitCodec.encode (KeyIndQuery.initiateNoOPK u0 i0 b0)).length := by
              change _ ≤ (_ ++ BitCodec.encode u0 ++ BitCodec.encode i0 ++ BitCodec.encode b0).length
              simp only [List.length_append]
              omega
            exact bundleBytesBounded_of_encode_le_local (ℓ := ℓ) b0 (by generalize 2 ^ (w - 20) = P at hnSub; omega)
        | _ =>
          dsimp only [CryptoVerification.E2E.Costed.keyIndQenc] at hk
          cases hk
  · cases cq with
    | startDR sid =>
        have hsid : (BitCodec.encode sid).length ≤ n := by
          change (false :: true :: BitCodec.encode sid).length ≤ n at hlen
          simp only [List.length_cons] at hlen
          omega
        exact ⟨hSidFit sid hsid, (fun _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  · have hidxFit : Fits w (min idx (2 ^ (w - 2))) :=
      lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.pow_lt_pow_right (by decide) (by have := hwWin.1; omega))
    have hidx_len : 2 ≤ (BitCodec.encode idx).length := by
      rw [encode_nat_len_formula]
      omega
    have hsq_top : 1 + (BitCodec.encode idx).length + (BitCodec.encode sq).length ≤ n := by
      change (true :: (BitCodec.encode idx ++ BitCodec.encode sq)).length ≤ n at hlen
      simp only [List.length_cons, List.length_append] at hlen
      omega
    have hPlainV : ∀ m : Plain ℓ, ValFitsW w (e2eEnc ℓ) CryptoVerification.E2E.Costed.PlainT m := fun m => by
      change Fits w (BitCodec.encode m).length
      rw [encode_plain_length]
      exact fPlain
    have hOpt512 : ∀ r : Option (BitVec 512), ValFitsW w (e2eEnc ℓ) (.opt CryptoVerification.E2E.Costed.BV512) r :=
      fun r => by
      cases r with
      | none => trivial
      | some v =>
        change Fits w (BitCodec.encode v).length
        rw [encode_bitVec_length]
        exact f512
    refine ⟨⟨hidxFit, ?_⟩, (fun _ h => nomatch h), ?_⟩
    · rcases sq with (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
      · exact ⟨trivial, hPlainV m, hOpt512 r⟩
      · exact ⟨trivial, hPlainV m0, hPlainV m1, hOpt512 r⟩
      · refine ⟨trivial, lt_of_le_of_lt ?_ hnFit⟩
        have hc : (BitCodec.encode (Sum.inl (Sum.inl (Sum.inr (p,
          c))) : (SessG ℓ).Domain)).length = 4 + (BitCodec.encode c).length := by
          cases p <;>
            (change (false :: false :: true :: _ :: BitCodec.encode c).length = _; simp only [List.length_cons]; omega)
        change (BitCodec.encode c).length ≤ n
        omega
      · refine ⟨trivial, lt_of_le_of_lt ?_ hnFit⟩
        have hc : (BitCodec.encode (Sum.inl (Sum.inr (p,
          c)) : (SessG ℓ).Domain)).length = 3 + (BitCodec.encode c).length := by
          cases p <;> (change (false :: true :: _ :: BitCodec.encode c).length = _; simp only [List.length_cons]; omega)
        change (BitCodec.encode c).length ≤ n
        omega
      · trivial
    · intro idx' sq' hEq
      cases hEq
      refine ⟨fun b c hk => ?_, fun b c hk => ?_⟩
      · rcases sq with (((_ | _) | ⟨p0, c0⟩) | _) | _
        all_goals dsimp only [CryptoVerification.E2E.Costed.smQenc] at hk
        any_goals cases hk
        have hc : (BitCodec.encode (Sum.inl (Sum.inl (Sum.inr (p0,
          c))) : (SessG ℓ).Domain)).length = 4 + (9 * c.length + 1) := by
          cases p0 <;>
            (change (false :: false :: true :: _ :: BitCodec.encode c).length = _; simp only [List.length_cons]; rw [encode_bytes_length c]; omega)
        omega
      · rcases sq with (((_ | _) | _) | ⟨p0, c0⟩) | _
        all_goals dsimp only [CryptoVerification.E2E.Costed.smQenc] at hk
        any_goals cases hk
        have hc : (BitCodec.encode (Sum.inl (Sum.inr (p0, c)) : (SessG ℓ).Domain)).length = 3 + (9 * c.length + 1) := by
          cases p0 <;>
            (change (false :: true :: _ :: BitCodec.encode c).length = _; simp only [List.length_cons]; rw [encode_bytes_length c]; omega)
        omega

theorem wrapWhisperWire_length_le {ℓ : ℕ} (ct : Bytes) :
    ((e2ePureOps ℓ).eval .wrapWhisperWire ct).length ≤ ct.length + 1 := by
  dsimp only [e2ePureOps, E2EPureOp.eval]
  split_ifs
  · simp
  · exact (List.length_take_le' _ _).trans (by simp)

theorem wrapPreKeyWire_length_le {ℓ : ℕ} (x : ((e2ePureOps ℓ).dom .wrapPreKeyWire).denote) :
    ((e2ePureOps ℓ).eval .wrapPreKeyWire x).length ≤ 2 * ℓ + 2688 := by
  rcases x with ⟨_, _, _⟩
  dsimp only [e2ePureOps, E2EPureOp.eval]
  split_ifs
  · simp
  · exact (List.length_take_le _ _).trans (by omega)

theorem splitWhisperWire_length_le {ℓ : ℕ} (c body : Bytes)
    (h : (e2ePureOps ℓ).eval .splitWhisperWire c = some body) : body.length ≤ c.length := by
  cases c with
  | nil => exact nomatch h
  | cons _ _ =>
    dsimp only [e2ePureOps, E2EPureOp.eval] at h
    split_ifs at h
    injection h with hEq
    subst hEq
    simp

theorem parsePreKeyWire_out_props {ℓ : ℕ} (c : Bytes)
    (out : ((CryptoVerification.E2E.Costed.U32 (ℓ := ℓ)).denote × (CryptoVerification.E2E.Costed.hdrT (ℓ :=
      ℓ)).denote × Bytes))
    (h : (e2ePureOps ℓ).eval .parsePreKeyWire c = some out) :
    HdrBytesBounded 15000 out.2.1 ∧ out.2.2.length ≤ c.length := by
  dsimp only [e2ePureOps, E2EPureOp.eval] at h
  obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨⟨by simp [CryptoVerification.E2E.Costed.hdrV, CryptoVerification.E2E.Costed.e2eHdrOfPreKeyMsg, CryptoVerification.E2E.vecU8, CryptoVerification.E2E.toU8],
    by simp [CryptoVerification.E2E.Costed.hdrV, CryptoVerification.E2E.Costed.e2eHdrOfPreKeyMsg, CryptoVerification.E2E.vecU8, CryptoVerification.E2E.toU8],
    by simp [CryptoVerification.E2E.Costed.hdrV, CryptoVerification.E2E.Costed.e2eHdrOfPreKeyMsg, CryptoVerification.E2E.vecU8, CryptoVerification.E2E.toU8]⟩, List.length_take_le _ _⟩

theorem partneredInnerBytes_length_le {ℓ : ℕ} (x : ((e2ePureOps ℓ).dom .partneredInnerBytes).denote) (out : Bytes)
    (h : (e2ePureOps ℓ).eval .partneredInnerBytes x = some out) : out.length ≤ x.2.2.2.length := by
  rcases x with ⟨bobAcc, regIdA, hdr, c⟩
  dsimp only [e2ePureOps, E2EPureOp.eval, CryptoVerification.E2E.Costed.e2ePartneredInnerBytes] at h
  cases bobAcc
  · simp only [Bool.not_false, ↓reduceIte] at h
    cases hm : CryptoVerification.E2E.Costed.e2eDecodePreKeyMsg c with
    | none =>
      rw [hm] at h
      exact nomatch h
    | some _ =>
      rw [hm] at h
      dsimp only at h
      split_ifs at h
      injection h with hEq
      rw [← hEq]
      exact List.length_take_le _ _
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hm : CryptoVerification.E2E.Costed.e2eDecodePreKeyMsg c with
    | some _ =>
      rw [hm] at h
      dsimp only at h
      split_ifs at h
      injection h with hEq
      rw [← hEq]
      exact List.length_take_le _ _
    | none => rw [hm] at h; cases c with
      | nil => exact nomatch h
      | cons _ _ =>
        dsimp only at h
        split_ifs at h
        injection h with hEq
        rw [← hEq]
        simp

end SharedHop1Helpers

end Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift
