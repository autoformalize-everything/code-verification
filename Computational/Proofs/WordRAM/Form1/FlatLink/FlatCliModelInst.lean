/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Composition.AbstractInSec
public import Computational.Specifications.LibsignalCli.CliBudgets
-- proof-setup: allow-public-import redsHalted appears in exported flat-linked Clause-2 advantage bounds
public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
-- proof-setup: allow-public-import cliDslBA_hop1 appears in exported flat-linked CLI Clause-2 advantage bound
public import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList
-- proof-setup: allow-public-import kiGameQueryGlue and KiInnerSub transitive types appear in exported flat-linked CLI Clause-2 signature
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstKindCore
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose1Exec
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose2Link
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.E2E.Dsl.M4ReductionsIface
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBundle
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat
import Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstAdapt
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstKind
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstStats
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore
import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight
import Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiFuelsT
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineClosed
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.PqxdhLink1Witness
import Computational.Proofs.WordRAM.Link.PqxdhLink2Witness
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Session.AbstractBoundCollapse
import ProofLib.Solvers

/-!
# Concrete Flat-Linked Clause-2 Handshake Bounds (`FlatCliModelInst`, Deliverables 2 & 3)

Instantiates the flat multi-stage KeyInd closers (`FlatKeyIndClose1Exec` + `FlatKeyIndClose2Link`)
with Composition `#66 kindRed` (`FlatCliModelInstKind`), CLI Hop-1 `adapter`
(`FlatCliModelInstAdapt`), and the concrete PQXDH `KeyInd` reductions (`CanonKiHeadlineClosed`),
achieving `ramLinkFactor * D_A + 2 ^ 31` (`256 MiB`, exponent `1` on `D_A`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInst

open scoped ENNReal BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit AllQueriesFit BitCodec Fits GameAdvRAMWithinAt
  GameAdvRAMWithinBudget LawfulBitCodec OracleRAMTransducer RAMMacros RAMProgram RAMSnapshot
  RAMTransducerMid RAMTwoStageTotalTime RAMWidthOK RAMWordWindow ShortAnsAt
  TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec ansBudgetSum capQ₀
  eqOnAnsAt evalOracleRAM evalRAMPhase linkOverhead natFieldBits ramInstrBits ramKindIO
  ramLinkFactor ramProgramBits ramQueryIOK ramTime ramTime0 ramTimeK ramWireMax restrictAnsAt
  routeUnifAssoc specAnsAt stepFuel supportAnsAt wordsFor)
open _root_.SignalPqxdh (BoundedAdv CryptoWellFormedPrimitivesδ GapDhWithSign GapDhWithSignAdv
  GapSigEufCma GapSigEufCmaAdv KemDeltaCorrect KemShCr KemShCrAdv KeyInd1KeyRoAdvantage
  KeyIndAdversary KeyIndQuery Primitives QueryBounded QueryBudget Setup gapDhOracleSpec
  gapDhWithSignExp gapSigEufCmaExp gdhPrimQueryBudget gdhQueryBudget isDdhChalQuery isPrimQuery
  isPrimQuery₀ isSigChalQuery keyIndSpec primBaseImpl primImpl primQueryBudget primSpec
  sampleRandom64 sigAndDdhSpec sigOracleSpec)
open _root_.SignalPqxdh.Security (keyIndKindCounts keyIndQueryKind stepCostBudgetRAM
  stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (gdhAdvOf gdhWire keyIndGame pqxdhRAMTime pqxdhRAMTimeSplit
  shcrAdvOf shcrWire sigAdvOf sigWire)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded pqxdhAddrBudget pqxdhTimeH
  primAnsBudget ramWireMin sigAndDdhAnsBudget)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState PublicKey)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Delta x25519Dh x25519EncPt x25519EncT)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.SignalSession (realPEParams)
open CryptoVerification.E2E (Bytes CliGameAdversary CliGameAdversaryPerInstanceBounded
  ModelAdversaryPerInstanceBounded UnreachedPqxdhPrimitives bhE2ECostBudgetByKindN
  bhE2ECostBudgetMin cliGameAdversaryReassoc composedSpec keyIndReductionBudget modelAdvRun
  modelPrims)
open CryptoVerification.E2E.Abstract (BhCliGA BhGA GapDhMPrimRAMWithin GapSigMPrimRAMWithin
  KemShCrMPrimRAMWithin MPrimGA ModelPrimBundle SessionGroupAndKemOK cliAdapterStepCostMin
  cliAddrBudget cliAdvKMPrimCap cliGameAnsBudget cliModelPrimsA cliTimeAdapted cliTimeKi cliWireMin
  modelAddrBudget modelAdvKMPrimCap modelGameAnsBudget modelStepCostMin modelTimeKi modelWireMin
  mprimAnsBudget pqxdhKeyIndMPrimInSecBoundδ sessionGameAnsBound sessionIOBound simMPrimAdv)
open CryptoVerification.E2E.RAM (BhG modelRAMTime modelRAMTimeByKind)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded
  bhTargetAdvPerInstanceBounded_modelAdvRun)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (TargetAdvPerInstanceBounded)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBundle
  (pqxdhKeyInd1KeyKindCostedSims_securityδ)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (answersFitAt_sum encode_bool_len
  encode_bytes_len modelPrims_spqrOutBounded primImpl_shortAnsAt shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff sigAndDdh_stateless_shortAnsAt sigSign_byte_len)
open Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge (cliRAMWidthOK_model_of_addrBudget
  lawful_x25519Pt realSessionGroupAndKemOK x25519Pt_fixed_width)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst (lawful_bhGADomain)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker (allBhKiQueriesFit_cliDslBA_hop1
  bhAnsBudgetTight_le_sessionGameAnsBound bhGoodAns)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (cliDslBA_hop1
  cliDslBA_hop1_allQueriesFit cliDslBA_hop1_perInstanceQueryBounds)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (AllBhKiQueriesFit
  allBhKiQueriesFit_of_allGameQueriesFit allGameQueriesFit_mono allGameQueriesFit_of_gameAdvRAMWithinAt
  bhAnsBudgetTight bhAnsBudgetTight_le_modelGameAnsBudget deqOnAnsPred eqOnAnsPred
  le_inSecGapDhMPrim le_inSecGapSigMPrim le_inSecKemShCrMPrim modelGameAnsBudget_le_sessionGameAnsBound
  n_le_sessionIOBound pqxdhKeyIndAdvantageBoundActiveδ_mono ramWidthOK_pqxdh_of_modelAddrBudget
  restrictAnsPred specAnsPred unboundedSide_of_pqxdhAddrBudget)
open Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat (evalRAMPhase_mem_supportAnsAt
  isQueryBoundP_evalKernel_exec_le isQueryBoundP_evalKernel_exec_le_split
  isQueryBoundP_evalRAMPhase_of_haltsAt)
open Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting (eqOnAnsAt_mono
  evalHonestProb shcrEncaps_honest_and_fit shcrKeyPair_honest_and_fit
  simulateQ_evalHonestProb_restrictHonest)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery (aflIsQueryBoundP_bind_add
  aflIsQueryBoundP_min)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstAdapt (kiInner_cliHop1_adapt)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstKind (kiInner_haltedKind)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstKindCore (kiGameQueryGlue)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstStats (advQH_sum_le_length
  keyInd_gdh_relocBitsTight_le keyInd_shcr_relocBitsTight_le keyInd_sig_relocBitsTight_le)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose1Exec (Ki1CloseCtx
  flatLink_gapDh_mprim flatLink_gapSig_mprim ki1PerK ki1PerUnif ki1TimeReq)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose2Link (flatLink_kemShCr_mprim
  ki2PerPostK ki2PerPostUnif ki2PerPreK ki2PerPreUnif ki2Stage1TimeReq ki2Stage2TimeReq)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore (KiInnerSub KiPrimEnv
  kiInner_of_advAt kiPrimEnv_shcr kiPrimEnv_sigDdh)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge (pqxdhRAMTimeMin_le_addrBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly (KeyIndReds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst
  (keyIndAdvLinkSpqr_of_canonKernelSimHT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineClosed (keyIndCanonExecHypsT_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT (clampBoundedAdvKeyIndT
  clampKeyIndFamilyT clampKeyIndFamilyT_securityδ keyIndPqMFRedsTOf keyIndPqMFRedsTOf_gdh_desc_le_35
  keyIndPqMFRedsTOf_r_le keyIndPqMFRedsTOf_shcr_desc_le_35 keyIndPqMFRedsTOf_sig_desc_le_35)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (clampBudget clampBudget_idem
  gdhPrimQueryBudget_clampBudget gdhQueryBudget_clampBudget keyIndAdvOK_clampBudget
  keyIndBudgetClamped_clampBudget keyIndKindCounts_clampBudget pqxdhRAMTimeSplit_clampBudget_ki
  res1ForAbstract_of_canonArm1 res2ForAbstract_of_canonArm2 two_pow_18_le_keyIndNIO
  unboundedSide_clampBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded GdhInHonest
  KeyIndAdvLinkSpqr KeyIndAdvOK RAMPhaseHaltsAt RAMRed2ForAbstract RAMRedForAbstract
  RAMStage1LoopHaltsByKind RAMStage2DoneHaltsByKind RAMStage2PostLoopHaltsByKind
  Res1ForAbstract Res2ForAbstract ShcrIn₁Honest ShcrIn₂Honest SigDdhAnsHonest SigInHonest
  UnboundedSide gdhChalPreds isGameKind isQueryBoundP_mono_pred keyIndBoundedAdv_advGameBounded
  keyIndNIO liftChalPred pqChalAnsBudget pqPrimAnsBudget sigChalPreds)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom bankSz immCapC liftGameToPrim rChain)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (targetRAMWithin_mono)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AllGameQueriesShortWhere stageUnitLen2
  stageUnitLen2_le_len)
open Computational.Proofs.WordRAM.Link.BankedChainStep (IsSavedMemBelow)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ShortAnsNonemptyAt fA
  isQueryBoundP_map_iff queryDispatchLen regALen regAOut regAPtr regRetIdx regSrcB regTmp1
  wordsFor_le_self wordsFor_mono)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (isQueryBoundP_mono_nat)
open Computational.Proofs.WordRAM.Link.PqxdhLink1Witness (assocDom capQ_simulateQ_routeUnifAssoc
  pqChalAnsBudget_eq_sigAndDdh primBaseImpl_liftTarget_inl_run primBaseImpl_liftTarget_inr_mem
  shortAnsNonemptyAt_primSpec sigPkGen_honest_and_fit simulateQ_routeUnifAssoc_split
  simulateQ_stateful_capQ_eq_of_restrictAnsAt simulateQ_unifBridge_toQueryImpl
  unifAssocBridge_toQueryImpl x25519Base_pair_honest_and_fit)
open Computational.Proofs.WordRAM.Link.PqxdhLink2Witness (isQueryBoundP_of_bind_left
  isQueryBoundP_of_bind_right_mem_support kemShCr_eq_of_primBaseImpl_coup
  pqPrimAnsBudget_eq_primAnsBudget simulateQ_capQ_eq_of_restrictAnsAt)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advDispFuel advQuerySitesAux compileAdvUnit
  compileAdvUnit_length_le)
open Computational.Proofs.WordRAM.Session.AbstractBoundCollapse (ramTime_mono ramWidthOK_mono)

attribute [local supp_simp] mem_support_bind_iff support_pure support_map Set.mem_singleton_iff Set.mem_image

/-! ## Public Concrete Power-of-2 Additive Description Caps -/

/-- Achieved flat 2-stage Model Clause-2 additive cap (`2 ^ 31 = 256 MiB`). -/
@[expose] def D_model_prim_flat : ℕ := 2 ^ 31

/-- Achieved flat 3-stage CLI Clause-2 additive cap (`2 ^ 31 = 256 MiB`, down from `2 ^ 72` = `4 PB`!). -/
@[expose] def D_cli_prim_flat : ℕ := 2 ^ 31

/-! ## §1. Generic Helpers: Monotonicity, `kiInner_weaken_ans_in`, `BankGeom`, & Cap Clamping -/

section Helpers
local notation:max "BS" => _root_.SignalPqxdh.Bytes
local notation:max "KK" => keyIndKindCounts
local notation:max "NIO" => keyIndNIO
local notation:max "SHW" => fun S => shcrWire (keyIndGame S)
section MonoD
variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
  {sP : CryptoVerification.E2E.Abstract.SessPrimBundle ℓ Pt} {w T D₁ D₂ q_sess : ℕ}

private theorem gapSigMPrimRAMWithin_mono_D {A : GapSigEufCmaAdv} (hD : D₁ ≤ D₂)
    (h : GapSigMPrimRAMWithin ℓ Pt sP w T D₁ q_sess A) :
    GapSigMPrimRAMWithin ℓ Pt sP w T D₂ q_sess A :=
  let ⟨g, hQ, hT, hEq⟩ := h; ⟨g, hQ, targetRAMWithin_mono hT le_rfl le_rfl hD, hEq⟩

private theorem gapDhMPrimRAMWithin_mono_D {A : GapDhWithSignAdv} (hD : D₁ ≤ D₂)
    (h : GapDhMPrimRAMWithin ℓ Pt sP w T D₁ q_sess A) :
    GapDhMPrimRAMWithin ℓ Pt sP w T D₂ q_sess A :=
  let ⟨g, hQ, hT, hEq⟩ := h; ⟨g, hQ, targetRAMWithin_mono hT le_rfl le_rfl hD, hEq⟩

private theorem kemShCrMPrimRAMWithin_mono_D {A : KemShCrAdv} (hD : D₁ ≤ D₂)
    (h : KemShCrMPrimRAMWithin ℓ Pt sP w T D₁ q_sess A) :
    KemShCrMPrimRAMWithin ℓ Pt sP w T D₂ q_sess A :=
  let ⟨cW, fW, hQ1, hQ2, ⟨r, p₁, p₂, dCh, dOut, enc, T₁, T₂, Sp, hT, hDesc, hRest⟩, h1, h2⟩ := h
  ⟨cW, fW, hQ1, hQ2, ⟨r, p₁, p₂, dCh, dOut, enc, T₁, T₂, Sp, hT, le_trans hDesc hD, hRest⟩, h1, h2⟩

end MonoD

private theorem shortAnsAt_mono {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ans₁ ans₂ : G.Domain → ℕ} (hLe : ∀ q, ans₂ q ≤ ans₁ q)
    {q : G.Domain} {a : G.Range q} (h : ShortAnsAt G ans₂ q a) : ShortAnsAt G ans₁ q a :=
  le_trans h (Nat.add_le_add_left (hLe q) _)

private theorem allGameQueriesShortWhere_weaken {ιP ιG : Type}
    {Prim : OracleSpec ιP} {G : OracleSpec ιG}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansP : Prim.Domain → ℕ} {ans₁ ans₂ : G.Domain → ℕ} {n₁ n₂ : ℕ} {qPred : G.Domain → Prop}
    (hAns : ∀ q, ans₂ q ≤ ans₁ q) (hN : n₁ ≤ n₂) :
    ∀ {α : Type} (oa : OracleComp (unifSpec + (Prim + G)) α),
      AllGameQueriesShortWhere Prim G ansP ans₁ n₁ qPred oa →
      AllGameQueriesShortWhere Prim G ansP ans₂ n₂ qPred oa := by
  intro α oa; induction oa using OracleComp.inductionOn with
  | pure _ => intro _; trivial
  | query_bind q _ ih =>
      intro h; rcases q with u | (pq | gq)
      · exact fun v => ih v (h v)
      · exact fun a ha => ih a (h a ha)
      · exact ⟨h.1, le_trans h.2.1 hN, fun a ha => ih a (h.2.2 a (shortAnsAt_mono hAns ha))⟩

/-- Shrink answer allowance `ans₂ ≤ ans₁` and widen query bound `n₁ ≤ n₂` on `KiInnerSub`. -/
private def kiInner_weaken_ans_in {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG ιOut : Type} {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP}
    {ans₁ ans₂ : G.Domain → ℕ} {n₁ n₂ : ℕ} {qPred : G.Domain → Prop}
    {aIn : Type} [BitCodec aIn] {r_A w slotWords : ℕ}
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop} {depth : ℕ}
    (hAns : ∀ q, ans₂ q ≤ ans₁ q) (hN : n₁ ≤ n₂)
    (sub : KiInnerSub PE ans₁ n₁ qPred aIn r_A w slotWords initP0 depth) :
    KiInnerSub PE ans₂ n₂ qPred aIn r_A w slotWords initP0 depth :=
  let liftA {gq} (x : { a // ShortAnsAt G ans₂ gq a }) : { a // ShortAnsAt G ans₁ gq a } :=
    ⟨x.1, shortAnsAt_mono hAns x.2⟩
  { sub with
    hShort := fun a => allGameQueriesShortWhere_weaken hAns hN (sub.comp a) (sub.hShort a)
    pausedContShort := fun hP a ha =>
      allGameQueriesShortWhere_weaken hAns hN _ (sub.pausedContShort hP a (shortAnsAt_mono hAns ha))
    execStart := fun hMode H hCF hProg Rel pRes pInv hPP stepG K_h hSG hEx =>
      sub.execStart hMode H hCF hProg Rel pRes pInv hPP
        (fun gq cont st K₁ => stepG gq cont st (fun x st' => K₁ (liftA x) st')) K_h
        (fun gq cont st caps' bRem ctx c_up K_a hQP hLen hGU hPU hPau hCU hpcU hOPU hOLU hUnpU hTU hCont =>
          hSG gq cont st caps' bRem ctx c_up (fun x st' => K_a (liftA x) st')
            hQP (le_trans hLen hN) hGU hPU hPau hCU hpcU hOPU hOLU hUnpU hTU
            (fun ans ansBits st' caps'' cRet hEnc hBLe =>
              hCont (liftA ans) ansBits st' caps'' cRet hEnc (le_trans hBLe (hAns gq)))) hEx
    execResume := fun hMode H hCF hProg Rel pRes pInv hPP stepG K_h hSG hEx gq cont bRem ctx
        ans ansBits st₀ caps cRet hEnc hBLe =>
      sub.execResume hMode H hCF hProg Rel pRes pInv hPP
        (fun gq' cont' st K₁ => stepG gq' cont' st (fun x st' => K₁ (liftA x) st')) K_h
        (fun gq' cont' st caps' bRem' ctx' c_up K_a hQP hLen hGU hPU hPau' hCU hpcU hOPU hOLU hUnpU hTU hCont =>
          hSG gq' cont' st caps' bRem' ctx' c_up (fun x st' => K_a (liftA x) st')
            hQP (le_trans hLen hN) hGU hPU hPau' hCU hpcU hOPU hOLU hUnpU hTU
            (fun ans' ansBits' st' caps'' cRet' hEnc' hBLe' =>
              hCont (liftA ans') ansBits' st' caps'' cRet' hEnc' (le_trans hBLe' (hAns gq'))))
        hEx gq cont bRem ctx (liftA ans) ansBits st₀ caps cRet hEnc (le_trans hBLe (hAns gq)) }

private theorem simulateQ_simMPrimAdv_liftGameToPrim {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ιG : Type} {G : OracleSpec ιG} (MP : ModelPrimBundle ℓ Pt) {α : Type}
    (oa : OracleComp (unifSpec + G) α) :
    simulateQ (simMPrimAdv ℓ Pt MP G) (simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G) oa) = oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q _ ih =>
      rw [simulateQ_bind, simulateQ_bind]
      rcases q with u | gq <;>
        · simp only [liftGameToPrim, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map, simMPrimAdv]
          exact bind_congr fun v => ih v

private theorem isQueryBoundP_zero_liftGameToPrim {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (ansG : G.Domain → ℕ) {α : Type} (oa : OracleComp (unifSpec + G) α) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + G) (ansBudgetSum (mprimAnsBudget ℓ) ansG))
        (simulateQ (liftGameToPrim (MPrimGA ℓ Pt) G) oa))
      (fun q => q matches .inr (.inl _)) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q _ ih =>
      rw [simulateQ_bind, simulateQ_bind]
      rcases q with u | gq
      · simp only [liftGameToPrim, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map, restrictAnsAt]
        change IsQueryBoundP (liftM ((unifSpec + specAnsAt (MPrimGA ℓ Pt + G)
          (ansBudgetSum (mprimAnsBudget ℓ) ansG)).query (.inl u)) >>= _) _ 0
        rw [isQueryBoundP_query_bind_iff]; simpa using ih
      · rw [simulateQ_query]
        simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, liftGameToPrim]
        rw [simulateQ_query]
        simp only [OracleQuery.input_query, OracleQuery.cont_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc]
        change IsQueryBoundP (liftM ((unifSpec + specAnsAt (MPrimGA ℓ Pt + G)
          (ansBudgetSum (mprimAnsBudget ℓ) ansG)).query (.inr (.inr gq))) >>= _) _ 0
        rw [isQueryBoundP_query_bind_iff]
        simp only [Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and]
        exact fun v => ih v.1

private theorem deqOnAnsPred_of_eqOnAnsAt_and {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansB : spec.Domain → ℕ} {Q : (q : spec.Domain) → spec.Range q → Prop}
    {α : Type} {X Y : OracleComp (unifSpec + spec) α}
    (hEq : eqOnAnsAt (spec := spec) ansB X Y) :
    deqOnAnsPred (spec := spec) (fun q a => ShortAnsAt spec ansB q a ∧ Q q a) X Y := by
  let P_pred := fun q a => ShortAnsAt spec ansB q a ∧ Q q a
  let f : QueryImpl (unifSpec + specAnsAt spec ansB) (OracleComp (unifSpec + specAnsPred spec P_pred))
    | .inl u => (OracleSpec.query (spec := unifSpec + specAnsPred spec P_pred) (.inl u) :
        OracleComp (unifSpec + specAnsPred spec P_pred) (unifSpec.Range u))
    | .inr q => (fun x : { a : spec.Range q // P_pred q a } => (⟨x.1, x.2.1⟩ : { a // ShortAnsAt spec ansB q a })) <$>
        (OracleSpec.query (spec := unifSpec + specAnsPred spec P_pred) (.inr q) :
          OracleComp (unifSpec + specAnsPred spec P_pred) { a : spec.Range q // P_pred q a })
  have hComp : ∀ Z : OracleComp (unifSpec + spec) α,
      simulateQ (restrictAnsPred (spec := spec) P_pred) Z =
      simulateQ f (simulateQ (restrictAnsAt (spec := spec) ansB) Z) := fun Z => by
    induction Z using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q _ ih =>
        rcases q with u | t
        · simp only [restrictAnsPred, restrictAnsAt, f, simulateQ_bind, simulateQ_query,
            OracleQuery.input_query, OracleQuery.cont_query, id_map]
          exact bind_congr fun v => ih v
        · rw [simulateQ_bind, simulateQ_bind, simulateQ_bind, simulateQ_query, simulateQ_query]
          simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, restrictAnsPred, restrictAnsAt]
          rw [simulateQ_map, show simulateQ f (query (spec := unifSpec + specAnsAt spec ansB) (.inr t)) = f (.inr t) from
            simulateQ_spec_query f (.inr t)]
          simp only [f, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
          exact bind_congr fun x => ih x.1
  exact deqOnAnsPred.of_eqOnAnsPred (by unfold eqOnAnsPred; rw [hComp X, hComp Y, hEq])

private theorem ramWidthOK_lt_two_pow {w M nIO : ℕ} (hW : RAMWidthOK w M nIO) :
    (M + nIO + 1) * (w + 1) < 2 ^ w :=
  (Nat.log_lt_iff_lt_pow (by decide : 1 < 2)
    (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))).1 (Nat.lt_of_succ_le hW)

private theorem bankGeom_of_nIO_ramWidthOK {w M ℓ qep n : ℕ} (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (16 * M) (sessionIOBound ℓ qep n)) :
    let nAns := sessionGameAnsBound ℓ qep n
    let nIO := sessionIOBound ℓ qep n
    let slotWords := max (wordsFor w (2 * nIO + 1)) (1 + wordsFor w ramWireMin)
    BankGeom w slotWords ∧ wordsFor w nIO ≤ slotWords ∧ wordsFor w (n + nAns + 1) ≤ slotWords ∧
    1 + wordsFor w ramWireMin ≤ slotWords ∧ wordsFor w n ≤ slotWords := by
  intro nAns nIO slotWords
  have ⟨hw64, hw192⟩ := hWin
  have hPow64 : 2 ^ 60 ≤ bankSz w := by unfold bankSz; bound_solve
  have hPowEq : 16 * bankSz w = 2 ^ w := by
    unfold bankSz; rw [show (16 : ℕ) = 2 ^ 4 by decide, ← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  have hWVal := ramWidthOK_lt_two_pow hW
  have hSlotLo : 4 ≤ slotWords := by
    have : 4 ≤ wordsFor w ramWireMin := by
      unfold wordsFor ramWireMin; simp only [show ¬ w = 0 by omega, ↓reduceIte]
      exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    dsimp only [slotWords]; omega
  have hWords2nIO : 32 * wordsFor w (2 * nIO + 1) ≤ nIO + 32 := by
    have h1 : wordsFor w (2 * nIO + 1) ≤ (2 * nIO + w) / w := by
      unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]; exact Nat.div_le_div_right (by omega)
    have h2 : (2 * nIO + w) / w = (2 * nIO) / w + 1 := Nat.add_div_right (2 * nIO) (by omega)
    have h3 : (2 * nIO) / w ≤ (2 * nIO) / 64 := Nat.div_le_div_left hw64 (by decide)
    omega
  have h32Slot : 32 * slotWords ≤ bankSz w := by
    have hA : 32 * wordsFor w (2 * nIO + 1) ≤ bankSz w := by
      have : 65 * (nIO + 1) < 16 * bankSz w := by
        rw [hPowEq]; exact lt_of_le_of_lt
          (show 65 * (nIO + 1) ≤ (16 * M + nIO + 1) * (w + 1) by rw [Nat.mul_comm 65]; bound_solve) hWVal
      omega
    have hB : 32 * (1 + wordsFor w ramWireMin) ≤ bankSz w := by
      have := wordsFor_le_self w ramWireMin; have : ramWireMin = 65536 := rfl; omega
    dsimp only [slotWords]
    rcases le_total (wordsFor w (2 * nIO + 1)) (1 + wordsFor w ramWireMin) with h | h
    · rw [max_eq_right h]; exact hB
    · rw [max_eq_left h]; exact hA
  have hnLeAns : n ≤ nAns := by dsimp [nAns, sessionGameAnsBound]; omega
  have hnAnsLeIO : nAns ≤ nIO := by dsimp [nIO, nAns, sessionIOBound]; omega
  refine ⟨⟨hw64, hw192, hSlotLo, h32Slot⟩, le_trans (wordsFor_mono w (by omega)) (le_max_left _ _),
    le_trans (wordsFor_mono w (by omega)) (le_max_left _ _), le_max_right _ _,
    le_trans (wordsFor_mono w (by omega)) (le_max_left _ _)⟩

/-! ### Clamping `RAMRedForAbstract` & `RAMRed2ForAbstract` query caps to `≤ Q_exec` -/

private theorem shortAnsNonemptyAt_pqPrim : ShortAnsNonemptyAt primSpec pqPrimAnsBudget := by
  rw [pqPrimAnsBudget_eq_primAnsBudget]; exact shortAnsNonemptyAt_primSpec

private theorem fin2_le_max (f : Fin 2 → ℕ) (k : Fin 2) : f k ≤ max (f 0) (f 1) := by
  fin_cases k <;> [exact Nat.le_max_left _ _; exact Nat.le_max_right _ _]

private theorem fin2_update_mul_add {rem qK : Fin 2 → ℕ} {k : Fin 2} (hPos : 0 < rem k) :
    qK k + (Function.update rem k (rem k - 1) 0 * qK 0 +
      Function.update rem k (rem k - 1) 1 * qK 1) = rem 0 * qK 0 + rem 1 * qK 1 := by
  fin_cases k <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] at hPos ⊢
     first | (cases h : rem 0 with | zero => omega | succ r0 => simp [Nat.succ_mul]; omega)
           | (cases h : rem 1 with | zero => omega | succ r1 => simp [Nat.succ_mul]; omega))

private theorem min_mul16_le {a b c d x y : ℕ}
    (ha : c + 16 * a + 64 ≤ x) (hb : d + 16 * b + 64 ≤ y) :
    16 * min a b + 64 ≤ min x y :=
  le_min (by have := Nat.min_le_left a b; omega) (by have := Nat.min_le_right a b; omega)

private theorem ramRedForAbstract_clamp_caps {In Out : Type} {ιT : Type} {T : OracleSpec ιT}
    {D_ki : ℕ} {S : Setup} {b : QueryBudget} {w n q₀ q₁ q₂ : ℕ}
    {honestIn : In → Prop} {ps : Fin 3 → (primSpec + sigAndDdhSpec).Domain → Bool}
    {wire : TransducerWireSpec (keyIndSpec S) (primSpec + sigAndDdhSpec) T In Unit Bool Out}
    {R : OracleRAMTransducer} (hGameEq : wire.game = keyIndGame S)
    (hAOutEnc : wire.cAOut.encode = BitCodec.encode) (hn1 : 1 ≤ n)
    (hRed : RAMRedForAbstract D_ki S b w n (NIO n) b.q_ro (KK b)
      pqChalAnsBudget honestIn SigDdhAnsHonest ps ![q₀, q₁, q₂] wire R (KeyIndAdvOK S b)) :
    ∃ Q_exec : ℕ,
      16 * Q_exec + 64 ≤
        min (pqxdhRAMTime S b (NIO n)) (pqxdhRAMTimeSplit S b b.q_ro (NIO n)) ∧
      RAMRedForAbstract D_ki S b w n (NIO n) b.q_ro (KK b)
        pqChalAnsBudget honestIn SigDdhAnsHonest ps
        ![min q₀ Q_exec, min q₁ Q_exec, min q₂ Q_exec] wire R (KeyIndAdvOK S b) := by
  obtain ⟨T_u, T_s, qInit, qFin, qKind, hTu, hTs, _, _, _, hChainH⟩ := hRed.res.budgetAndChain
  let Q_exec := min (qInit + b.q_total * max (qKind 0) (qKind 1) + qFin)
    (qInit + KK b 0 * qKind 0 + KK b 1 * qKind 1 + qFin)
  refine ⟨Q_exec, min_mul16_le hTu hTs, hRed.lawful_dom, hRed.canon_sig,
    { hRed.res with
      queryCaps := fun x hHx hx oa hAdvBnd hAdvOK cls => by
        have hOrig := hRed.res.queryCaps x hHx hx oa hAdvBnd hAdvOK cls
        have hExecCls : IsQueryBoundP
            (simulateQ (restrictAnsAt (spec := primSpec + sigAndDdhSpec) pqChalAnsBudget)
              (R.evalKernel w RAMMacros.none wire (fun _ => oa) x b.q_total))
            (fun q => liftChalPred (W := specAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget)
              (ps cls) q = true) Q_exec :=
          isQueryBoundP_mono_pred _ (fun q hq => by
              rcases q with _ | _
              · simp [liftChalPred] at hq
              · rfl)
            (aflIsQueryBoundP_min
              (isQueryBoundP_evalKernel_exec_le wire R hGameEq hAOutEnc hn1 hChainH hx hAdvBnd)
              (isQueryBoundP_evalKernel_exec_le_split wire R hGameEq hAOutEnc hn1 hChainH hx hAdvBnd))
        fin_cases cls <;> exact aflIsQueryBoundP_min hOrig hExecCls }⟩

section Clamp2
local notation:max "RP" => restrictAnsAt (spec := primSpec) pqPrimAnsBudget

private theorem isQueryBoundP_unif_prim_step {α : Type} {u B : ℕ}
    {k : Fin (u + 1) → OracleComp (unifSpec + primSpec) α}
    (hk : ∀ v, IsQueryBoundP (simulateQ RP (k v)) (fun t => t.isRight = true) B) :
    IsQueryBoundP (simulateQ RP ((liftM (OracleSpec.query (spec := unifSpec + primSpec) (.inl u)) :
        OracleComp _ _) >>= k)) (fun t => t.isRight = true) B := by
  rw [simulateQ_bind, simulateQ_query]
  simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, restrictAnsAt]
  change IsQueryBoundP (liftM ((unifSpec + specAnsAt primSpec pqPrimAnsBudget).query (.inl u)) >>= _) _ _
  rw [isQueryBoundP_query_bind_iff]; simpa using hk

section Clamp2S
variable {S : Setup}
local notation:max "W_sh" => shcrWire (keyIndGame S)

private theorem isQueryBoundP_finishP_decodeOut (R : TwoStageRAMTransducer)
    {w qFin S_R : ℕ} {snap : RAMSnapshot R.r} {bOut : Bool} {x₂ : BS × BS}
    {post : List Bool → RAMSnapshot R.r → Prop}
    (hFin : RAMPhaseHaltsAt primSpec w RAMMacros.none R.finishP R.tFin qFin S_R pqPrimAnsBudget post snap
      ((W_sh).cAOut.encode bOut ++ (W_sh).cIn₂.encode x₂)) :
    IsQueryBoundP
      (simulateQ RP (evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin snap
        ((W_sh).cAOut.encode bOut ++ (W_sh).cIn₂.encode x₂) >>=
        fun (outBits, _) => pure ((W_sh).cOut.decodeOut outBits)))
      (fun t => t.isRight = true) qFin := by
  have hMapEq : ∀ (m : OracleComp (unifSpec + primSpec) (List Bool × RAMSnapshot R.r)),
      (m >>= fun (outBits, _) => pure ((W_sh).cOut.decodeOut outBits)) =
      (fun q => (W_sh).cOut.decodeOut q.1) <$> m := fun m => by rw [map_eq_bind_pure_comp]; rfl
  rw [hMapEq, simulateQ_map]
  exact (isQueryBoundP_map_iff _ _ _ _).2 (isQueryBoundP_evalRAMPhase_of_haltsAt shortAnsNonemptyAt_pqPrim hFin)

private theorem isQueryBoundP_kiKind_step {α : Type} {kq : KeyIndQuery S}
    {k_oa : (keyIndSpec S).Range kq → OracleComp (unifSpec + keyIndSpec S) α} {rem : Fin 2 → ℕ}
    (hRem : ∀ k : Fin 2,
      IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr kq)) >>= k_oa)
        (fun q => isGameKind (keyIndGame S) k.val q = true) (rem k)) :
    0 < rem (keyIndQueryKind kq) ∧ ∀ r (k' : Fin 2),
      IsQueryBoundP (k_oa r) (fun q => isGameKind (keyIndGame S) k'.val q = true)
        (Function.update rem (keyIndQueryKind kq) (rem (keyIndQueryKind kq) - 1) k') := by
  let k := keyIndQueryKind kq
  have hkRem := hRem k; rw [isQueryBoundP_query_bind_iff] at hkRem
  have hIsK : isGameKind (keyIndGame S) k.val (.inr kq) = true := by
    simp [isGameKind, keyIndGame, MainSecurity.nativeGameCodec, k]
  simp only [hIsK, not_true_eq_false, false_or, ↓reduceIte] at hkRem
  refine ⟨hkRem.1, fun r k' => ?_⟩
  by_cases hkk : k' = k
  · subst hkk; simpa only [k, Function.update_self] using hkRem.2 r
  · rw [Function.update_of_ne hkk]
    have hk' := hRem k'; rw [isQueryBoundP_query_bind_iff] at hk'
    have hNotK : isGameKind (keyIndGame S) k'.val (.inr kq) = false := by
      simp only [isGameKind, decide_eq_false_iff_not]; exact fun h => hkk (Fin.ext h.symm)
    simpa only [hNotK, Bool.false_eq_true, ↓reduceIte] using hk'.2 r

private theorem isQueryBoundP_kiKind_unif {α : Type} {u : ℕ}
    {k_oa : Fin (u + 1) → OracleComp (unifSpec + keyIndSpec S) α} {rem : Fin 2 → ℕ}
    (hRem : ∀ k : Fin 2,
      IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u)) >>= k_oa)
        (fun q => isGameKind (keyIndGame S) k.val q = true) (rem k)) (v : Fin (u + 1)) (k : Fin 2) :
    IsQueryBoundP (k_oa v) (fun q => isGameKind (keyIndGame S) k.val q = true) (rem k) := by
  have hk := hRem k; rw [isQueryBoundP_query_bind_iff] at hk; simpa [isGameKind] using hk.2 v

private theorem stage2PostLoop_execQ_le_gen (R : TwoStageRAMTransducer)
    {w n S_R qFin : ℕ} {qPostK : Fin 2 → ℕ} (hn1 : 1 ≤ n) (splitMode : Bool) {x₂ : BS × BS} :
    ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (fuel : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r),
      (∀ k : Fin 2, IsQueryBoundP oa (fun q => isGameKind (keyIndGame S) k.val q = true) (rem k)) →
      AllGameQueriesFit n oa →
      RAMStage2PostLoopHaltsByKind W_sh R w RAMMacros.none 2 qPostK qFin n
        S_R pqPrimAnsBudget x₂ fuel rem snap →
      IsQueryBoundP (simulateQ RP
          (MainSecurity.runRAMHandleLoop w RAMMacros.none R.handlePostP
              (stepFuel w R.tPost R.tPostK (W_sh).game) (W_sh).game (W_sh).cAOut oa fuel snap >>=
            fun (bOut, snap₁) => evalRAMPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin snap₁
              ((W_sh).cAOut.encode bOut ++ (W_sh).cIn₂.encode x₂) >>=
              fun (outBits, _) => pure ((W_sh).cOut.decodeOut outBits)))
        (fun t => t.isRight = true)
        (if splitMode then rem 0 * qPostK 0 + rem 1 * qPostK 1 + qFin
         else fuel * max (qPostK 0) (qPostK 1) + qFin) := by
  have hcAOut : ∀ bOut : Bool, ((W_sh).cAOut.encode bOut).length ≤ n :=
    fun bOut => by cases bOut <;> (change [_].length ≤ n; omega)
  intro oa; induction oa using OracleComp.inductionOn with
  | pure bOut =>
      intro fuel rem snap _ _ hLoop
      have hFin := match fuel, hLoop with | 0, h => h bOut (hcAOut bOut) | _ + 1, h => h.1 bOut (hcAOut bOut)
      dsimp only [MainSecurity.runRAMHandleLoop]; simp only [OracleComp.construct_pure, pure_bind]
      exact isQueryBoundP_mono_nat (isQueryBoundP_finishP_decodeOut R hFin)
        (by cases splitMode <;> exact Nat.le_add_left _ _)
  | query_bind q _ ih =>
      intro fuel rem snap hRem hFit hLoop
      rcases q with u | kq
      · dsimp only [MainSecurity.runRAMHandleLoop]; rw [OracleComp.construct_query_bind, bind_assoc]
        exact isQueryBoundP_unif_prim_step fun v =>
          ih v fuel rem snap (isQueryBoundP_kiKind_unif hRem v) (hFit v) hLoop
      · cases fuel with
        | zero =>
            dsimp only [MainSecurity.runRAMHandleLoop]; simp only [OracleComp.construct_query_bind, pure_bind]
            exact isQueryBoundP_mono_nat (isQueryBoundP_finishP_decodeOut R (hLoop false (hcAOut false)))
              (by cases splitMode <;> exact Nat.le_add_left _ _)
        | succ fuel' =>
            let k := keyIndQueryKind kq; obtain ⟨hKPos, hRemUpd⟩ := isQueryBoundP_kiKind_step hRem
            have hPost := hLoop.2 kq k rfl hKPos hFit.1
            dsimp only [MainSecurity.runRAMHandleLoop]; rw [OracleComp.construct_query_bind, bind_assoc, simulateQ_bind]
            refine isQueryBoundP_mono_nat
              (aflIsQueryBoundP_bind_add (isQueryBoundP_evalRAMPhase_of_haltsAt shortAnsNonemptyAt_pqPrim hPost)
                fun p hp => ih ((W_sh).game.decR kq p.1) fuel'
                  (Function.update rem k (rem k - 1)) p.2 (hRemUpd _) (hFit.2 _)
                  (evalRAMPhase_mem_supportAnsAt hPost hp).2.2) ?_
            cases splitMode
            · have := fin2_le_max qPostK k; simp only [Bool.false_eq_true, ↓reduceIte, Nat.succ_mul]; omega
            · have := fin2_update_mul_add (qK := qPostK) (k := k) hKPos; simp only [↓reduceIte]; omega

private theorem stage1Loop_eval2_execQ_le_gen (R : TwoStageRAMTransducer)
    {w n nIO S_R qFuel₂ qCD qRes qFin : ℕ} {qPreK qPostK : Fin 2 → ℕ}
    (hn1 : 1 ≤ n) (splitMode : Bool) {x₂ : BS × BS}
    (hx₂ : ((W_sh).cIn₂.encode x₂).length ≤ nIO) :
    ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (fuel : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R.r),
      (∀ k : Fin 2, IsQueryBoundP oa (fun q => isGameKind (keyIndGame S) k.val q = true) (rem k)) →
      AllGameQueriesFit n oa →
      RAMStage1LoopHaltsByKind W_sh R w RAMMacros.none 2 qFuel₂
        qCD qRes qFin qPreK qPostK n nIO S_R pqPrimAnsBudget pqPrimAnsBudget (fun _ => True)
        fuel rem snap →
      IsQueryBoundP (simulateQ RP
          (MainSecurity.runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none R.handlePreP
              (stepFuel w R.tPre R.tPreK (W_sh).game) R.chDoneP R.tCD
              (W_sh).game (W_sh).cCh (W_sh).cAOut oa fuel snap >>= fun (_, mid) =>
            R.eval2Kernel w RAMMacros.none W_sh mid x₂ qFuel₂))
        (fun t => t.isRight = true)
        (if splitMode then rem 0 * max (qPreK 0) (qPostK 0) + rem 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin
         else fuel * max (qPreK 0) (qPreK 1) + qCD + qRes + qFuel₂ * max (qPostK 0) (qPostK 1) + qFin) := by
  have hcAOut : ∀ bOut : Bool, ((W_sh).cAOut.encode bOut).length ≤ n :=
    fun bOut => by cases bOut <;> (change [_].length ≤ n; omega)
  have hCDDone : ∀ {P : List Bool → RAMSnapshot R.r → Prop} (bOut : Bool) (snap : RAMSnapshot R.r) (M : ℕ),
      qCD + qFin ≤ M →
      RAMPhaseHaltsAt primSpec w RAMMacros.none R.chDoneP R.tCD qCD S_R pqPrimAnsBudget P snap
        ((W_sh).cAOut.encode bOut) →
      (∀ chBits snap₁, P chBits snap₁ →
        RAMStage2DoneHaltsByKind W_sh R w RAMMacros.none qFin nIO S_R pqPrimAnsBudget bOut snap₁) →
      IsQueryBoundP (simulateQ RP
          ((evalRAMPhase (spec := primSpec) w RAMMacros.none R.chDoneP R.tCD snap
              ((W_sh).cAOut.encode bOut) >>= fun p =>
            pure ((W_sh).cCh.decodeOut p.1, MainSecurity.RAMTransducerMid.done bOut p.2)) >>=
            fun (_, mid) => R.eval2Kernel w RAMMacros.none W_sh mid x₂ qFuel₂))
        (fun t => t.isRight = true) M := fun {_} bOut snap M hLe hCD hImp => by
    rw [bind_assoc, simulateQ_bind]
    refine isQueryBoundP_mono_nat
      (aflIsQueryBoundP_bind_add (isQueryBoundP_evalRAMPhase_of_haltsAt shortAnsNonemptyAt_pqPrim hCD) fun p hp => by
        simp only [pure_bind, TwoStageRAMTransducer.eval2Kernel]
        exact isQueryBoundP_finishP_decodeOut R (hImp p.1 p.2 (evalRAMPhase_mem_supportAnsAt hCD hp) x₂ hx₂)) hLe
  intro oa; induction oa using OracleComp.inductionOn with
  | pure bOut =>
      intro fuel rem snap _ _ hLoop
      have hCD := match fuel, hLoop with | 0, h => h bOut (hcAOut bOut) | _ + 1, h => h.1 bOut (hcAOut bOut)
      exact hCDDone bOut snap _ (by cases splitMode <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)
        hCD (fun _ _ h => h.2.2)
  | query_bind q k_oa ih =>
      intro fuel rem snap hRem hFit hLoop
      rcases q with u | kq
      · dsimp only [MainSecurity.runRAMStage1Loop]; rw [OracleComp.construct_query_bind, bind_assoc]
        exact isQueryBoundP_unif_prim_step fun v =>
          ih v fuel rem snap (isQueryBoundP_kiKind_unif hRem v) (hFit v) hLoop
      · cases fuel with
        | zero =>
            exact hCDDone false snap _ (by cases splitMode <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)
              (hLoop false (hcAOut false)) (fun _ _ h => h.2.2)
        | succ fuel' =>
            let k := keyIndQueryKind kq; obtain ⟨hKPos, hRemUpd⟩ := isQueryBoundP_kiKind_step hRem
            have hPre := hLoop.2 kq k rfl hKPos hFit.1
            dsimp only [MainSecurity.runRAMStage1Loop]; rw [OracleComp.construct_query_bind, bind_assoc, simulateQ_bind]
            let rem' := Function.update rem k (rem k - 1)
            let Bnext := if splitMode then
                rem' 0 * max (qPreK 0) (qPostK 0) + rem' 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin
              else fuel' * max (qPreK 0) (qPreK 1) + qCD + qRes + qFuel₂ * max (qPostK 0) (qPostK 1) + qFin
            refine isQueryBoundP_mono_nat
              (aflIsQueryBoundP_bind_add (n₂ := Bnext)
                (isQueryBoundP_evalRAMPhase_of_haltsAt shortAnsNonemptyAt_pqPrim hPre) fun p hp => ?_) ?_
            · have hpPost := evalRAMPhase_mem_supportAnsAt hPre hp
              rcases hOut : p.1 with _ | ⟨_ | _, tl⟩ <;> rw [hOut] at hpPost
              · exact False.elim hpPost.2
              · exact ih ((W_sh).game.decR kq tl) fuel' rem' p.2 (hRemUpd _) (hFit.2 _) hpPost.2.2
              · simp only [pure_bind, TwoStageRAMTransducer.eval2Kernel]
                have hRes := hpPost.2.2 x₂ hx₂; rw [simulateQ_bind]
                refine isQueryBoundP_mono_nat
                  (aflIsQueryBoundP_bind_add (isQueryBoundP_evalRAMPhase_of_haltsAt shortAnsNonemptyAt_pqPrim hRes)
                    fun pr hpr => stage2PostLoop_execQ_le_gen R hn1 splitMode
                      (k_oa ((W_sh).game.decR kq pr.1)) qFuel₂ rem' pr.2
                      (hRemUpd _) (hFit.2 _) (evalRAMPhase_mem_supportAnsAt hRes hpr).2.2) ?_
                cases splitMode
                · simp only [Bnext, Bool.false_eq_true, ↓reduceIte]; omega
                · have := Nat.mul_le_mul_left (rem' 0) (Nat.le_max_right (qPreK 0) (qPostK 0))
                  have := Nat.mul_le_mul_left (rem' 1) (Nat.le_max_right (qPreK 1) (qPostK 1))
                  simp only [Bnext, ↓reduceIte]; omega
            · cases splitMode
              · have := fin2_le_max qPreK k; simp only [Bnext, Bool.false_eq_true, ↓reduceIte, Nat.succ_mul]; omega
              · have := fin2_update_mul_add (qK := fun i => max (qPreK i) (qPostK i)) (k := k) hKPos
                have := Nat.le_max_left (qPreK k) (qPostK k); simp only [Bnext, rem', ↓reduceIte]; omega

private theorem ramRed2ForAbstract_clamp_cap {D_ki : ℕ} {b : QueryBudget}
    {w n q_prim : ℕ} {R : TwoStageRAMTransducer} (hn1 : 1 ≤ n)
    (hRed : RAMRed2ForAbstract D_ki S b w n (NIO n) b.q_ro (KK b)
      ShcrIn₁Honest ShcrIn₂Honest q_prim W_sh R (fun _ => True) (KeyIndAdvOK S b)) :
    ∃ Q_exec : ℕ,
      16 * Q_exec + 64 ≤
        min (pqxdhRAMTime S b (NIO n)) (pqxdhRAMTimeSplit S b b.q_ro (NIO n)) ∧
      RAMRed2ForAbstract D_ki S b w n (NIO n) b.q_ro (KK b)
        ShcrIn₁Honest ShcrIn₂Honest (min q_prim Q_exec) W_sh R (fun _ => True) (KeyIndAdvOK S b) := by
  obtain ⟨T_u, T_s, qInit, qCD, qRes, qFin, qPreK, qPostK, hTu, hTs, _, _, _, _, hChainH⟩ := hRed.res.budgetAndChain
  let Q_unif := qInit + b.q_total * max (qPreK 0) (qPreK 1) + qCD + qRes + b.q_total * max (qPostK 0) (qPostK 1) + qFin
  let Q_split := qInit + KK b 0 * max (qPreK 0) (qPostK 0) +
    KK b 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin
  refine ⟨min Q_unif Q_split, min_mul16_le hTu hTs, hRed.lawful_dom, hRed.canon_sig,
    { hRed.res with
      queryCaps := fun x₁ x₂ hx₁ hx₂ oa hAdvBnd hAdvOK => by
        have hInit := hChainH x₁ hx₁
        have hExec : ∀ splitMode : Bool, IsQueryBoundP (simulateQ RP
              (R.eval1Kernel w RAMMacros.none W_sh (fun _ => oa) x₁ b.q_total >>=
                fun (_, mid) => R.eval2Kernel w RAMMacros.none W_sh mid x₂ b.q_total))
            (fun q => q.isRight = true) (if splitMode then Q_split else Q_unif) := fun splitMode => by
          unfold TwoStageRAMTransducer.eval1Kernel; rw [bind_assoc, simulateQ_bind]
          refine isQueryBoundP_mono_nat
            (aflIsQueryBoundP_bind_add (isQueryBoundP_evalRAMPhase_of_haltsAt shortAnsNonemptyAt_pqPrim hInit)
              fun p₀ hp₀ => stage1Loop_eval2_execQ_le_gen R hn1 splitMode hx₂ oa b.q_total (KK b)
                p₀.2 hAdvBnd.2.1 hAdvBnd.2.2 (evalRAMPhase_mem_supportAnsAt hInit hp₀).2.2) ?_
          cases splitMode <;> simp only [Q_unif, Q_split, Bool.false_eq_true, ↓reduceIte] <;> omega
        exact aflIsQueryBoundP_min (hRed.res.queryCaps x₁ x₂ hx₁ hx₂ oa hAdvBnd hAdvOK)
          (aflIsQueryBoundP_min (hExec false) (hExec true)) }⟩

end Clamp2S
end Clamp2

private theorem res1ForAbstract_unclamp_ki_local {ι ιW ιT In Out : Type} {G : OracleSpec ι}
    {W : OracleSpec ιW} {T : OracleSpec ιT} [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {D_red : ℕ} {S : Setup} {b : QueryBudget} {w n nIO : ℕ} {ansW : W.Domain → ℕ}
    {honestIn : In → Prop} {honestW : (q : W.Domain) → W.Range q → Prop}
    {numClasses : ℕ} {ps : Fin numClasses → W.Domain → Bool} {caps : Fin numClasses → ℕ}
    {wire : TransducerWireSpec G W T In Unit Bool Out} {R : OracleRAMTransducer}
    {advOK : QueryBudget → OracleComp (unifSpec + G) Bool → Prop}
    (hAdv : ∀ oa, advOK b oa → advOK (clampBudget b) oa)
    (h : Res1ForAbstract D_red S (clampBudget b) w n nIO (clampBudget b).q_ro
      (KK (clampBudget b)) ansW honestIn honestW ps caps wire R (advOK (clampBudget b))) :
    Res1ForAbstract D_red S b w n nIO b.q_ro (KK b) ansW honestIn honestW ps caps wire R (advOK b) := by
  rw [keyIndKindCounts_clampBudget] at h
  obtain ⟨hD, hR, ⟨Tu, Ts, qI, qF, qK, hU, hSp, h1, h2, h3, h4⟩, hHR, hQC⟩ := h
  rw [pqxdhRAMTimeSplit_clampBudget_ki] at hSp
  exact ⟨hD, hR, ⟨Tu, Ts, qI, qF, qK, hU, hSp, h1, h2, h3, h4⟩, hHR, fun x hHx hx oa hB hOK => hQC x hHx hx oa hB (hAdv oa hOK)⟩

private theorem res2ForAbstract_unclamp_ki_local {ι ιT In₁ Ch In₂ Out : Type} {G : OracleSpec ι}
    {T : OracleSpec ιT} [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    {D_red : ℕ} {S : Setup} {b : QueryBudget} {w n nIO : ℕ} {honestIn₁ : In₁ → Prop}
    {honestIn₂ : Ch → In₂ → Prop} {q_prim : ℕ}
    {wire : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out} {R : TwoStageRAMTransducer}
    {chOK : Ch → Prop} {advOK : QueryBudget → OracleComp (unifSpec + G) Bool → Prop}
    (hAdv : ∀ oa, advOK b oa → advOK (clampBudget b) oa)
    (h : Res2ForAbstract D_red S (clampBudget b) w n nIO (clampBudget b).q_ro
      (KK (clampBudget b)) honestIn₁ honestIn₂ q_prim wire R chOK (advOK (clampBudget b))) :
    Res2ForAbstract D_red S b w n nIO b.q_ro (KK b) honestIn₁ honestIn₂ q_prim wire R chOK (advOK b) := by
  rw [keyIndKindCounts_clampBudget] at h
  obtain ⟨hD, hR, ⟨Tu, Ts, qI, qCD, qRes, qF, qPre, qPost, hU, hSp, h1, h2, h3, h4, h5⟩, hHR, hQC⟩ := h
  rw [pqxdhRAMTimeSplit_clampBudget_ki] at hSp
  exact ⟨hD, hR, ⟨Tu, Ts, qI, qCD, qRes, qF, qPre, qPost, hU, hSp, h1, h2, h3, h4, h5⟩, hHR,
    fun x₁ x₂ hx₁ hx₂ oa hB hOK => hQC x₁ x₂ hx₁ hx₂ oa hB (hAdv oa hOK)⟩

private theorem sigAndDdhAnsBudget_eq_sum :
    sigAndDdhAnsBudget = ansBudgetSum (W₁ := sigOracleSpec) (W₂ := gapDhOracleSpec) (fun _ => 2 ^ 17) (fun _ => 2 ^ 17) := by
  funext x; rcases x with _ | _ <;> rfl

private theorem sigDdh_queryCaps_assoc {D_ki : ℕ} {S : Setup} {b : QueryBudget} {w n : ℕ}
    {In Out : Type} {ιT : Type} {T : OracleSpec ιT} {honestIn : In → Prop}
    {ps : Fin 3 → (primSpec + sigAndDdhSpec).Domain → Bool}
    {psA : Fin 3 → ((unifSpec + primSpec) + sigAndDdhSpec).Domain → Bool} {caps : Fin 3 → ℕ}
    {wire : TransducerWireSpec (keyIndSpec S) (primSpec + sigAndDdhSpec) T In Unit Bool Out}
    (hGame : wire.game = keyIndGame S)
    {R : OracleRAMTransducer} (B : BoundedAdv (KeyIndAdversary S) b) (hFitB : AllQueriesFit n B.1.run)
    (hRed : RAMRedForAbstract D_ki S b w n (NIO n) b.q_ro (KK b)
      pqChalAnsBudget honestIn SigDdhAnsHonest ps caps wire R (KeyIndAdvOK S b))
    {x : In} (hHx : honestIn x) (hx : (wire.cIn.encode x).length ≤ NIO n)
    (hMap : ∀ (j : Fin 3) (q : (primSpec + sigAndDdhSpec).Domain),
      psA j (assocDom (.inr q)) = true → ps j q = true)
    (hInl : ∀ (j : Fin 3) u, psA j (assocDom (.inl u)) = false) (j : Fin 3) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec + sigAndDdhSpec) (ansBudgetSum primAnsBudget sigAndDdhAnsBudget))
        (R.evalKernel w RAMMacros.none wire (fun _ => B.1.run) x b.q_total))
      (fun t => psA j (assocDom t) = true) (caps j) := by
  have hQ0 := hRed.res.queryCaps x hHx hx B.1.run (hGame ▸ keyIndBoundedAdv_advGameBounded B hFitB) B.2 j
  rw [pqChalAnsBudget_eq_sigAndDdh] at hQ0
  refine isQueryBoundP_mono_pred _ (fun t ht => ?_) hQ0
  rcases t with u | q
  · rw [hInl j u] at ht; cases ht
  · exact hMap j q ht

private theorem sigAdvOf_gapSig_eq_uncapped {D_ki : ℕ} {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    {b : QueryBudget} {w n q_sig q_ddh q_prim : ℕ} (B : BoundedAdv (KeyIndAdversary S) b)
    (hFitB : AllQueriesFit n B.1.run) {R_sig : OracleRAMTransducer}
    (hRed : RAMRedForAbstract D_ki S b w n (NIO n) b.q_ro (KK b)
      pqChalAnsBudget SigInHonest SigDdhAnsHonest sigChalPreds ![q_sig, q_ddh, q_prim]
      (sigWire (keyIndGame S)) R_sig (KeyIndAdvOK S b)) :
    GapSigEufCma P P.isValidDhTriple (sigAdvOf w R_sig (keyIndGame S) B.1.run b.q_total q_sig q_ddh q_prim) =
      GapSigEufCma P P.isValidDhTriple
        { run := fun pk => R_sig.eval w RAMMacros.none (sigWire (keyIndGame S)) (fun _ => B.1.run) pk b.q_total
          q_sig := 0, q_ddh := 0, q_prim := 0 } := by
  unfold GapSigEufCma gapSigEufCmaExp; congr 1; congr 1
  refine bind_congr_of_forall_mem_support _ fun sk _ => ?_
  set pk := P.sigPkGen sk; obtain ⟨hHonPk, hFitPk⟩ := sigPkGen_honest_and_fit hP sk
  let M := StateT (List BS) ProbComp
  set sigImpl : QueryImpl sigOracleSpec M :=
    fun (.sign m) => do let r ← liftM sampleRandom64; let sig := P.sigSign sk m r; modify (m :: ·); return sig
  set ddhImpl : QueryImpl gapDhOracleSpec M := fun (X, Y, Z) => pure (P.isValidDhTriple X Y Z)
  let chalS : QueryImpl sigAndDdhSpec M := sigImpl + ddhImpl
  let chalOrig : QueryImpl (primSpec + sigAndDdhSpec) M :=
    (fun q₁ => ((primBaseImpl P).liftTarget M) (.inr q₁)) + chalS
  have hHonOrig : ∀ (s : List BS), True →
      ∀ (q : (primSpec + sigAndDdhSpec).Domain) out, out ∈ support ((chalOrig q).run s) →
        ShortAnsAt (primSpec + sigAndDdhSpec) (ansBudgetSum primAnsBudget sigAndDdhAnsBudget) q out.1 ∧ True := by
    intro s _ q out hout; refine ⟨?_, trivial⟩
    rcases q with q₁ | (sq | ⟨X, Y, Z⟩)
    · exact (shortAnsAt_sum_inl_iff primSpec sigAndDdhSpec _ _ q₁ out.1).2
        (primImpl_shortAnsAt hP hSpqr q₁ out.1 (primBaseImpl_liftTarget_inr_mem hout).1)
    · cases sq with | sign m =>
      change out ∈ support ((sigImpl (.sign m)).run s) at hout
      simp only [sigImpl, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind] at hout
      supp_norm; rename_i r _ _
      rw [shortAnsAt_sum_inr_iff, sigAndDdhAnsBudget_eq_sum, shortAnsAt_sum_inl_iff]
      unfold ShortAnsAt
      change (BitCodec.encode (_root_.SignalPqxdh.SigQuery.sign m) ++ BitCodec.encode (P.sigSign sk m r)).length ≤ _
      rw [List.length_append, encode_bytes_len, sigSign_byte_len hP sk m r]; exact Nat.add_le_add_left (by dsimp; decide) _
    · change out ∈ support ((ddhImpl (X, Y, Z)).run s) at hout
      simp only [ddhImpl, StateT.run_pure] at hout; supp_norm
      rw [shortAnsAt_sum_inr_iff, sigAndDdhAnsBudget_eq_sum, shortAnsAt_sum_inr_iff]
      unfold ShortAnsAt; change (BitCodec.encode (X, Y, Z) ++ BitCodec.encode (P.isValidDhTriple X Y Z)).length ≤ _
      rw [List.length_append, encode_bool_len]; exact Nat.add_le_add_left (by dsimp; decide) _
  have hRunEq :
      (simulateQ (((primBaseImpl P).liftTarget M) + chalS)
        ((sigAdvOf w R_sig (keyIndGame S) B.1.run b.q_total q_sig q_ddh q_prim).run pk)).run [] =
      (simulateQ (((primBaseImpl P).liftTarget M) + chalS)
        (R_sig.eval w RAMMacros.none (sigWire (keyIndGame S)) (fun _ => B.1.run) pk b.q_total)).run [] := by
    dsimp only [sigAdvOf, OracleRAMTransducer.eval]
    rw [show (sigWire (keyIndGame S)).bridge.toQueryImpl = routeUnifAssoc primSpec sigAndDdhSpec from
      unifAssocBridge_toQueryImpl primSpec sigAndDdhSpec]
    unfold capQ₀; rw [capQ_simulateQ_routeUnifAssoc, simulateQ_routeUnifAssoc_split]
    rw [simulateQ_stateful_capQ_eq_of_restrictAnsAt _ _ _ (primBaseImpl_liftTarget_inl_run P) hHonOrig _
      (sigDdh_queryCaps_assoc rfl B hFitB hRed hHonPk
        (by dsimp [sigWire, keyIndNIO]; exact le_trans hFitPk (by unfold ramWireMin; omega))
        (fun j q h => by fin_cases j <;> rcases q with _ | (_ | _) <;>
          simp [assocDom, isSigChalQuery, isDdhChalQuery, isPrimQuery, sigChalPreds] at h ⊢)
        (fun j u => by fin_cases j <;> rfl)) [] trivial,
      ← simulateQ_routeUnifAssoc_split]
  dsimp only; rw [hRunEq]

private theorem gdhAdvOf_gapDh_eq_uncapped {D_ki : ℕ} {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    {b : QueryBudget} {w n q_ddh q_sig q_prim : ℕ} (B : BoundedAdv (KeyIndAdversary S) b)
    (hFitB : AllQueriesFit n B.1.run) {R_gdh : OracleRAMTransducer}
    (hRed : RAMRedForAbstract D_ki S b w n (NIO n) b.q_ro (KK b)
      pqChalAnsBudget GdhInHonest SigDdhAnsHonest gdhChalPreds ![q_ddh, q_sig, q_prim]
      (gdhWire (keyIndGame S)) R_gdh (KeyIndAdvOK S b)) :
    GapDhWithSign P P.isValidDhTriple P.pow8 (gdhAdvOf w R_gdh (keyIndGame S) B.1.run b.q_total q_ddh q_sig q_prim) =
      GapDhWithSign P P.isValidDhTriple P.pow8
        { run := fun U V => R_gdh.eval w RAMMacros.none (gdhWire (keyIndGame S)) (fun _ => B.1.run) (U, V) b.q_total
          q_ddh := 0, q_sig := 0, q_prim := 0 } := by
  unfold GapDhWithSign gapDhWithSignExp; congr 1; congr 1
  refine bind_congr_of_forall_mem_support _ fun u _ => bind_congr_of_forall_mem_support _ fun v _ => ?_
  set U := P.x25519Base u; set V := P.x25519Base v
  obtain ⟨hHonUV, hFitUV⟩ := x25519Base_pair_honest_and_fit hP u v
  set sigImpl : QueryImpl sigOracleSpec ProbComp := fun (.sign m) => do let r ← sampleRandom64; return P.sigSign u m r
  set ddhImpl : QueryImpl gapDhOracleSpec ProbComp := fun (X, Y, Z) => pure (P.isValidDhTriple X Y Z)
  let chalImpl : QueryImpl sigAndDdhSpec ProbComp := sigImpl + ddhImpl
  have hSplitEq : ((fun u0 => primBaseImpl P (.inl u0)) + ((fun q₁ => primBaseImpl P (.inr q₁)) + chalImpl)) =
      (QueryImpl.ofLift unifSpec ProbComp + (primImpl P + chalImpl)) := rfl
  have hRunEq : simulateQ (primBaseImpl P + chalImpl)
        ((gdhAdvOf w R_gdh (keyIndGame S) B.1.run b.q_total q_ddh q_sig q_prim).run U V) =
      simulateQ (primBaseImpl P + chalImpl)
        (R_gdh.eval w RAMMacros.none (gdhWire (keyIndGame S)) (fun _ => B.1.run) (U, V) b.q_total) := by
    dsimp only [gdhAdvOf, OracleRAMTransducer.eval]
    rw [show (gdhWire (keyIndGame S)).bridge.toQueryImpl = routeUnifAssoc primSpec sigAndDdhSpec from
      unifAssocBridge_toQueryImpl primSpec sigAndDdhSpec]
    unfold capQ₀; rw [capQ_simulateQ_routeUnifAssoc, simulateQ_routeUnifAssoc_split, hSplitEq]
    rw [simulateQ_capQ_eq_of_restrictAnsAt _ _ _
      (answersFitAt_sum (primImpl_shortAnsAt hP hSpqr) (sigAndDdh_stateless_shortAnsAt hP u P.isValidDhTriple)) _
      (sigDdh_queryCaps_assoc rfl B hFitB hRed hHonUV
        (by dsimp [gdhWire, keyIndNIO]; exact le_trans hFitUV (by unfold ramWireMin; omega))
        (fun j q h => by fin_cases j <;> rcases q with _ | (_ | _) <;>
          simp [assocDom, isSigChalQuery, isDdhChalQuery, isPrimQuery, gdhChalPreds] at h ⊢)
        (fun j u => by fin_cases j <;> rfl)),
      ← hSplitEq, ← simulateQ_routeUnifAssoc_split]
  dsimp only; rw [hRunEq]

private theorem simulateQ_prim_capQ0_eq {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    {α : Type} {q_prim : ℕ} (comp : OracleComp (unifSpec + primSpec) α)
    (hQ : IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget) comp)
      (fun q => q.isRight = true) q_prim) :
    simulateQ (primBaseImpl P)
        (capQ₀ ![isPrimQuery₀] ![q_prim] (simulateQ (MainSecurity.unifBridge primSpec).toQueryImpl comp)) =
      simulateQ (primBaseImpl P) comp := by
  rw [simulateQ_unifBridge_toQueryImpl]; unfold capQ₀
  have hBaseEq : primBaseImpl P = QueryImpl.ofLift unifSpec ProbComp + primImpl P := rfl
  rw [hBaseEq, simulateQ_capQ_eq_of_restrictAnsAt _ _ _ (primImpl_shortAnsAt hP hSpqr) _ fun j => by
    fin_cases j; exact isQueryBoundP_mono_pred _ (fun t ht => by cases t <;> simp [isPrimQuery₀] at ht ⊢) hQ]

private theorem shcrAdvOf_kemShCr_eq_uncapped {D_ki : ℕ} {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    {b : QueryBudget} {w n q_prim : ℕ} (B : BoundedAdv (KeyIndAdversary S) b)
    (hFitB : AllQueriesFit n B.1.run) {R_shcr : TwoStageRAMTransducer}
    (hRed : RAMRed2ForAbstract D_ki S b w n (NIO n) b.q_ro (KK b)
      ShcrIn₁Honest ShcrIn₂Honest q_prim (SHW S) R_shcr (fun _ => True) (KeyIndAdvOK S b)) :
    KemShCr P (shcrAdvOf w R_shcr (keyIndGame S) B.1.run b.q_total q_prim) =
      KemShCr P
        { State := RAMTransducerMid (keyIndSpec S) Bool R_shcr.r
          choosePk := fun pk sk => R_shcr.eval1Kernel w RAMMacros.none (SHW S) (fun _ => B.1.run) (pk, sk) b.q_total
          findCollision := fun mid ss ct => R_shcr.eval2Kernel w RAMMacros.none (SHW S) mid (ss, ct) b.q_total
          q_prim := 0 } := by
  have hAdvBnd := keyIndBoundedAdv_advGameBounded B hFitB
  have hFitOf : ∀ {x : BS × BS}, (BitCodec.encode x).length ≤ ramWireMin →
      ((SHW S).cIn₁.encode x).length ≤ NIO n := fun h => le_trans h (by unfold keyIndNIO ramWireMin; omega)
  refine kemShCr_eq_of_primBaseImpl_coup P _ _ (fun _ m₁ m₂ => m₁ = m₂) ?_ ?_
  · intro pk sk hks; obtain ⟨_, hFitPS⟩ := shcrKeyPair_honest_and_fit hP hks
    have hQAll := hRed.res.queryCaps (pk, sk) (([], []) : BS × BS) (hFitOf hFitPS)
      (by have hE : (BitCodec.encode (([], []) : BS × BS)).length = 2 := by decide
          change (BitCodec.encode (([], []) : BS × BS)).length ≤ NIO n; rw [hE]; dsimp [keyIndNIO]; omega)
      B.1.run hAdvBnd B.2
    rw [pqPrimAnsBudget_eq_primAnsBudget, simulateQ_bind] at hQAll
    dsimp only [shcrAdvOf, TwoStageRAMTransducer.eval1]
    rw [show (SHW S).bridge₁ = MainSecurity.unifBridge primSpec from rfl,
      simulateQ_prim_capQ0_eq hP hSpqr _ (isQueryBoundP_of_bind_left _ _ _ hQAll)]
    let M := simulateQ (primBaseImpl P) (R_shcr.eval1Kernel w RAMMacros.none (SHW S) (fun _ => B.1.run) (pk, sk) b.q_total)
    exact ⟨(fun a => (a, a)) <$> M, by simp [Functor.map_map, M], by simp [Functor.map_map, M], fun p hp => by supp_norm⟩
  · intro pk sk pk' st₁ st₂ _ ss ct hks hMem₂ hStEq _ hEnc; subst hStEq
    obtain ⟨_, hFitPS⟩ := shcrKeyPair_honest_and_fit hP hks; obtain ⟨_, hFitSC⟩ := shcrEncaps_honest_and_fit hP hEnc
    have hQAll := hRed.res.queryCaps (pk, sk) (ss, ct) (hFitOf hFitPS) (hFitOf hFitSC) B.1.run hAdvBnd B.2
    rw [pqPrimAnsBudget_eq_primAnsBudget, simulateQ_bind] at hQAll
    have hMemAns : (pk', st₁) ∈ supportAnsAt (spec := primSpec) primAnsBudget
        (R_shcr.eval1Kernel w RAMMacros.none (SHW S) (fun _ => B.1.run) (pk, sk) b.q_total) := by
      have hBaseEq : primBaseImpl P = QueryImpl.ofLift unifSpec ProbComp + primImpl P := rfl
      rw [hBaseEq, ← simulateQ_evalHonestProb_restrictHonest (primImpl P) (primImpl_shortAnsAt hP hSpqr)] at hMem₂
      have hSub := Composition.KeyIndMPrimRouting.support_simulateQ_subset (evalHonestProb (primImpl P) (primImpl_shortAnsAt hP hSpqr)) _ hMem₂
      rwa [show Computational.Proofs.WordRAM.Link.TransducerLink1.restrictHonest (ShortAnsAt primSpec primAnsBudget) =
        restrictAnsAt (spec := primSpec) primAnsBudget from funext fun t => by cases t <;> rfl] at hSub
    have hQ2 := isQueryBoundP_of_bind_right_mem_support _ _ _ hMemAns hQAll
    dsimp only [shcrAdvOf, TwoStageRAMTransducer.eval2]
    rw [show (SHW S).bridge₂ = MainSecurity.unifBridge primSpec from rfl]
    exact simulateQ_prim_capQ0_eq hP hSpqr _ hQ2

end Helpers

/-! ## §2. `df ≤ 9` / `df ≤ 8` + `kiGameQueryGlue` Time-Slack Lemmas -/

section TimeSlack

private theorem wordsFor_ramWireMin_le {w : ℕ} (hw64 : 64 ≤ w) :
    wordsFor w ramWireMin ≤ 1025 := by
  unfold wordsFor ramWireMin
  simp only [show w ≠ 0 by omega, ↓reduceIte]
  exact Nat.div_le_of_le_mul (by omega)

section TimeSlackS
variable (S : Setup) (b : QueryBudget) (w n df T_ki subTimeBudget : ℕ)
local notation:max "KK" => keyIndKindCounts b
local notation:max "NIO" => keyIndNIO n

private theorem kiTimeReq_of_phase
    (T_u T_s qA qB tA tB tStep tK0 tK1 : ℕ) (qK : Fin 2 → ℕ) (c0 : ℕ)
    (hw : RAMWordWindow w) (hdf : df ≤ 9) (hc0 : c0 ≤ 100000)
    (hSubT : subTimeBudget ≤ 3 * T_ki + b.q_total * kiGameQueryGlue w 7 n + 300)
    (hTu : 2 * T_u + 16 * (qA + b.q_total * max (qK 0) (qK 1) + qB) + 64 ≤ pqxdhRAMTime S b NIO)
    (hTs : 2 * T_s + 16 * (qA + KK 0 * qK 0 + KK 1 * qK 1 + qB) + 64 ≤ pqxdhRAMTimeSplit S b b.q_ro NIO)
    (hUnif : tA + b.q_total * tStep + tB ≤ T_u)
    (hSplit : tA + (KK 0 * tK0 + KK 1 * tK1) + tB ≤ T_s) :
    subTimeBudget + 12 * tA + (85 + 2 * df) * qA + 12 * tB + (85 + 2 * df) * qB +
      min (b.q_total * ((n + 21 * w + 60) + 12 * tStep + (85 + 2 * df) * max (qK 0) (qK 1)))
        (KK 0 * ((n + 21 * w + 60) + 12 * tK0 + (85 + 2 * df) * qK 0) +
         KK 1 * ((n + 21 * w + 60) + 12 * tK1 + (85 + 2 * df) * qK 1)) +
      c0 ≤ 3 * pqxdhTimeH S b b.q_ro T_ki NIO := by
  have ⟨hw64, hw192⟩ := hw
  have hIO : n + 2 ^ 18 = NIO := rfl
  have hQ0Le : KK 0 ≤ b.q_total := Nat.min_le_right _ _
  have hQ1Le : KK 1 ≤ b.q_total := Nat.min_le_right _ _
  have hGlue1 : n + 21 * w + 60 ≤ NIO + 1 := by omega
  have hKiGlue : kiGameQueryGlue w 7 n ≤ 26 * (NIO + 1) := by unfold kiGameQueryGlue; omega
  have hSubGlue : b.q_total * kiGameQueryGlue w 7 n ≤ 26 * ((b.q_total + 1) * (NIO + 1)) :=
    calc b.q_total * kiGameQueryGlue w 7 n ≤ b.q_total * (26 * (NIO + 1)) := by bound_solve
      _ = 26 * (b.q_total * (NIO + 1)) := by nat_ring
      _ ≤ 26 * ((b.q_total + 1) * (NIO + 1)) := by bound_solve
  have hGlueK : (KK 0 + KK 1) * (n + 21 * w + 60) ≤ 2 * ((b.q_total + 1) * (NIO + 1)) := by
    have : KK 0 + KK 1 ≤ 2 * b.q_total := by omega
    calc (KK 0 + KK 1) * (n + 21 * w + 60) ≤ (2 * b.q_total) * (NIO + 1) := by bound_solve
      _ = 2 * (b.q_total * (NIO + 1)) := by nat_ring
      _ ≤ 2 * ((b.q_total + 1) * (NIO + 1)) := by bound_solve
  have hGlueQ : b.q_total * (n + 21 * w + 60) ≤ (b.q_total + 1) * (NIO + 1) := by bound_solve
  have hMulNIO : 2 ^ 18 + 1 ≤ (b.q_total + 1) * (NIO + 1) := by bound_solve
  have hBranch : ∀ (minTerm gTerm tTerm qTerm T_b RT : ℕ),
      minTerm ≤ gTerm + 12 * tTerm + (85 + 2 * df) * qTerm →
      gTerm ≤ 2 * ((b.q_total + 1) * (NIO + 1)) →
      tA + tTerm + tB ≤ T_b → 2 * T_b + 16 * (qA + qTerm + qB) + 64 ≤ RT →
      subTimeBudget + 12 * tA + (85 + 2 * df) * qA + 12 * tB + (85 + 2 * df) * qB + minTerm + c0 ≤
        3 * T_ki + 7 * RT + 28 * ((b.q_total + 1) * (NIO + 1)) + 100300 := by
    intro minTerm gTerm tTerm qTerm T_b RT hMin hG hT hRT
    have : (85 + 2 * df) * (qA + qTerm + qB) ≤ 103 * (qA + qTerm + qB) := by bound_solve
    have : (85 + 2 * df) * qA + (85 + 2 * df) * qTerm + (85 + 2 * df) * qB =
        (85 + 2 * df) * (qA + qTerm + qB) := by set d := 85 + 2 * df; nat_ring
    omega
  set c := min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b b.q_ro)
  have hMinRT : subTimeBudget + 12 * tA + (85 + 2 * df) * qA + 12 * tB + (85 + 2 * df) * qB +
      min (b.q_total * ((n + 21 * w + 60) + 12 * tStep + (85 + 2 * df) * max (qK 0) (qK 1)))
        (KK 0 * ((n + 21 * w + 60) + 12 * tK0 + (85 + 2 * df) * qK 0) +
         KK 1 * ((n + 21 * w + 60) + 12 * tK1 + (85 + 2 * df) * qK 1)) + c0 ≤
      3 * T_ki + 7 * ramTime c b.q_total NIO + 28 * ((b.q_total + 1) * (NIO + 1)) + 100300 := by
    by_cases hC : stepCostBudgetRAM S b ≤ stepCostBudgetSplitRAM S b b.q_ro
    · rw [show c = stepCostBudgetRAM S b from Nat.min_eq_left hC]
      exact hBranch _ (b.q_total * (n + 21 * w + 60)) (b.q_total * tStep) (b.q_total * max (qK 0) (qK 1)) T_u _
        (le_trans (Nat.min_le_left _ _) (le_of_eq (by set g := n + 21 * w + 60; set d := 85 + 2 * df; nat_ring)))
        (by omega) hUnif hTu
    · rw [show c = stepCostBudgetSplitRAM S b b.q_ro from Nat.min_eq_right (le_of_not_ge hC)]
      exact hBranch _ ((KK 0 + KK 1) * (n + 21 * w + 60))
        (KK 0 * tK0 + KK 1 * tK1) (KK 0 * qK 0 + KK 1 * qK 1) T_s _
        (le_trans (Nat.min_le_right _ _) (le_of_eq (by set g := n + 21 * w + 60; set d := 85 + 2 * df; nat_ring)))
        hGlueK hSplit (by unfold pqxdhRAMTimeSplit at hTs; simpa only [Nat.add_assoc] using hTs)
  unfold pqxdhTimeH linkOverhead
  rw [show min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b b.q_ro) = c from rfl]
  dsimp only at hMinRT ⊢; omega

private theorem ki1TimeReq_le_pqxdhTimeH (R : OracleRAMTransducer) (T_u T_s qInit qFin : ℕ)
    (qKind : Fin 2 → ℕ) (hw : RAMWordWindow w) (hdf : df ≤ 9)
    (hSubT : subTimeBudget ≤ 3 * T_ki + b.q_total * kiGameQueryGlue w 7 n + 300)
    (hTu : 2 * T_u + 16 * (qInit + b.q_total * max (qKind 0) (qKind 1) + qFin) + 64 ≤ pqxdhRAMTime S b NIO)
    (hTs : 2 * T_s + 16 * (qInit + KK 0 * qKind 0 + KK 1 * qKind 1 + qFin) + 64 ≤ pqxdhRAMTimeSplit S b b.q_ro NIO)
    (hTUnif : R.tInit + b.q_total * R.tStep + R.tFin ≤ T_u)
    (hKindB : MainSecurity.RAMKindBudget R w n 2 KK T_s) :
    ki1TimeReq w n df b.q_total KK R qInit qFin qKind subTimeBudget ≤ 3 * pqxdhTimeH S b b.q_ro T_ki NIO := by
  have hWMin := wordsFor_ramWireMin_le hw.1
  have hKindSum : R.tInit + (KK 0 * (R.tStepK.getD 0 0 + ramKindIO w n) +
      KK 1 * (R.tStepK.getD 1 0 + ramKindIO w n)) + R.tFin ≤ T_s := by
    have h := hKindB.2; simp only [Fin.sum_univ_two] at h; exact h
  have hPh := kiTimeReq_of_phase S b w n df T_ki subTimeBudget T_u T_s qInit qFin R.tInit R.tFin
    R.tStep (R.tStepK.getD 0 0 + ramKindIO w n) (R.tStepK.getD 1 0 + ramKindIO w n) qKind 12000
    hw hdf (by decide) hSubT hTu hTs hTUnif hKindSum
  refine le_trans ?_ hPh
  unfold ki1TimeReq ki1PerUnif ki1PerK; dsimp only [Fin.val_zero, Fin.val_one]; omega

private theorem ki2Stages_timeReq_le_pqxdhTimeH (R : TwoStageRAMTransducer)
    (T_u T_s qInit qCD qRes qFin : ℕ) (qPreK qPostK : Fin 2 → ℕ) (hw : RAMWordWindow w) (hdf : df ≤ 9)
    (hSubT : subTimeBudget ≤ 3 * T_ki + b.q_total * kiGameQueryGlue w 7 n + 300)
    (hTu : 2 * T_u + 16 * (qInit + b.q_total * max (qPreK 0) (qPreK 1) + qCD +
        qRes + b.q_total * max (qPostK 0) (qPostK 1) + qFin) + 64 ≤ pqxdhRAMTime S b NIO)
    (hTs : 2 * T_s + 16 * (qInit + KK 0 * max (qPreK 0) (qPostK 0) +
        KK 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) + 64 ≤ pqxdhRAMTimeSplit S b b.q_ro NIO)
    (hTUnif : RAMTwoStageTotalTime R b.q_total T_u)
    (hKindB : MainSecurity.RAMKindBudget2 R w n 2 KK T_s) :
    ki2Stage1TimeReq w n df b.q_total KK R qInit qCD qPreK subTimeBudget ≤ 3 * pqxdhTimeH S b b.q_ro T_ki NIO ∧
    ki2Stage2TimeReq w n df b.q_total KK R qRes qFin qPostK subTimeBudget ≤ 3 * pqxdhTimeH S b b.q_ro T_ki NIO := by
  have hWMin := wordsFor_ramWireMin_le hw.1
  have hKind2 := hKindB.2.2; simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one] at hKind2
  unfold RAMTwoStageTotalTime at hTUnif
  have hHalf : ∀ (qA qB tA tB tSt : ℕ) (tK : List ℕ) (qK : Fin 2 → ℕ) (c0 : ℕ),
      c0 ≤ 100000 → tA + tB ≤ R.tInit + R.tCD + R.tRes + R.tFin → tSt ≤ max R.tPre R.tPost →
      tK.getD 0 0 ≤ max (R.tPreK.getD 0 0) (R.tPostK.getD 0 0) →
      tK.getD 1 0 ≤ max (R.tPreK.getD 1 0) (R.tPostK.getD 1 0) →
      qA + qB ≤ qInit + qCD + qRes + qFin →
      qK 0 ≤ max (qPreK 0) (qPostK 0) → qK 1 ≤ max (qPreK 1) (qPostK 1) →
      b.q_total * max (qK 0) (qK 1) ≤ b.q_total * max (qPreK 0) (qPreK 1) + b.q_total * max (qPostK 0) (qPostK 1) →
      subTimeBudget + 12 * tA + (85 + 2 * df) * qA + 12 * tB + (85 + 2 * df) * qB +
        min (b.q_total * ((n + 21 * w + 60) + 12 * tSt + (85 + 2 * df) * max (qK 0) (qK 1)))
          (KK 0 * ((n + 21 * w + 60) + 12 * (tK.getD 0 0 + ramKindIO w n) + (85 + 2 * df) * qK 0) +
           KK 1 * ((n + 21 * w + 60) + 12 * (tK.getD 1 0 + ramKindIO w n) + (85 + 2 * df) * qK 1)) +
        c0 ≤ 3 * pqxdhTimeH S b b.q_ro T_ki NIO := by
    intro qA qB tA tB tSt tK qK c0 hc0 htAB htSt htK0 htK1 hqAB hq0 hq1 hqTot
    have : b.q_total * tSt ≤ b.q_total * max R.tPre R.tPost := by bound_solve
    have : KK 0 * (tK.getD 0 0 + ramKindIO w n) ≤ KK 0 * (max (R.tPreK.getD 0 0) (R.tPostK.getD 0 0) + ramKindIO w n) := by bound_solve
    have : KK 1 * (tK.getD 1 0 + ramKindIO w n) ≤ KK 1 * (max (R.tPreK.getD 1 0) (R.tPostK.getD 1 0) + ramKindIO w n) := by bound_solve
    have : KK 0 * qK 0 ≤ KK 0 * max (qPreK 0) (qPostK 0) := by bound_solve
    have : KK 1 * qK 1 ≤ KK 1 * max (qPreK 1) (qPostK 1) := by bound_solve
    exact kiTimeReq_of_phase S b w n df T_ki subTimeBudget T_u T_s qA qB tA tB tSt
      (tK.getD 0 0 + ramKindIO w n) (tK.getD 1 0 + ramKindIO w n) qK c0
      hw hdf hc0 hSubT (by omega) (by omega) (by omega) (by omega)
  exact ⟨le_trans (by unfold ki2Stage1TimeReq ki2PerPreUnif ki2PerPreK; dsimp only [Fin.val_zero, Fin.val_one]; omega)
      (hHalf qInit qCD R.tInit R.tCD R.tPre R.tPreK qPreK 25000 (by decide) (by omega)
        (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (by omega) (le_max_left _ _) (le_max_left _ _) (Nat.le_add_right _ _)),
    le_trans (by unfold ki2Stage2TimeReq ki2PerPostUnif ki2PerPostK; dsimp only [Fin.val_zero, Fin.val_one]; omega)
      (hHalf qRes qFin R.tRes R.tFin R.tPost R.tPostK qPostK 40000 (by decide) (by omega)
        (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (by omega) (le_max_right _ _) (le_max_right _ _) (Nat.le_add_left _ _))⟩

end TimeSlackS
end TimeSlack

/-! ## §3. Shared Depth-Parametric Clause-2 Flat-Link Closer (`flatLink_clause2_of_kiInner`) -/

section SharedCloser
local notation:max "KK" => keyIndKindCounts
local notation:max "NIO" => keyIndNIO

private theorem min_le_addr_of_bud_flat {Tu Ts Qu Qs RtU RtS Addr : ℕ}
    (hTu : 2 * Tu + 16 * Qu + 64 ≤ RtU) (hTs : 2 * Ts + 16 * Qs + 64 ≤ RtS)
    (hRt : min RtU RtS ≤ Addr) : min Tu Ts ≤ Addr := by
  have h2 : 2 * min Tu Ts ≤ Addr :=
    le_trans (le_min
      (le_trans (Nat.mul_le_mul_left 2 (Nat.min_le_left _ _))
        (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ 64) hTu)))
      (le_trans (Nat.mul_le_mul_left 2 (Nat.min_le_right _ _))
        (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ 64) hTs)))) hRt
  omega

private theorem fits_of_q_le_min_addr_flat {w Q RtU RtS Addr : ℕ}
    (hQ : 16 * Q + 64 ≤ min RtU RtS) (hRt : min RtU RtS ≤ Addr)
    (hAddr : Addr ≤ bankSz w) (hPow : 16 * bankSz w = 2 ^ w) : Fits w Q := by
  have := le_trans (le_trans hQ hRt) hAddr; unfold Fits; omega

private theorem fits_min_add_of_q_cExec_flat {w A Q cExec RtU RtS Addr : ℕ}
    (hQ : 16 * Q + 64 ≤ min RtU RtS) (hRt : min RtU RtS ≤ Addr)
    (hAddr : Addr ≤ bankSz w) (hCExec : cExec ≤ bankSz w) (hPow : 16 * bankSz w = 2 ^ w) :
    Fits w (min A Q + cExec) := by
  have := le_trans (le_trans hQ hRt) hAddr; have := Nat.min_le_right A Q; unfold Fits; omega

private theorem step_le_min_of_sum {a b Tu Ts : ℕ} {counts f : Fin 2 → ℕ}
    (ha : a ≤ Tu) (hSum : ∑ i : Fin 2, counts i * f i ≤ Ts)
    (k : Fin 2) (hk : 0 < counts k) (hb : b ≤ f k) : min a b ≤ min Tu Ts := by
  refine le_min (le_trans (Nat.min_le_left _ _) ha) (le_trans (Nat.min_le_right _ _) ?_)
  have h1 : b ≤ counts k * f k := le_trans hb (Nat.le_mul_of_pos_left _ hk)
  have h2 : counts k * f k ≤ ∑ i : Fin 2, counts i * f i :=
    Finset.single_le_sum (f := fun i => counts i * f i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  exact le_trans h1 (le_trans h2 hSum)

private theorem ki_endSmall_3 {r_A r₀ codeB callB cBase : ℕ} {j : Fin 8} {hr : r₀ ≤ 256}
    (p₁ p₂ p₃ : RAMProgram r₀) {subCode subCall : ℕ}
    (hL : p₁.length + p₂.length + p₃.length ≤ 800000) (hCode : subCode ≤ codeB)
    (hCall : subCall = callB) (hCall6 : callB ≤ 6) (hC : cBase ≤ 2000)
    (hCodeSmall : codeB + 25000000 < immCapC) :
    cBase + 2 * subCall + subCode + stageUnitLen2 r_A j hr p₁ +
      stageUnitLen2 r_A j hr p₂ + stageUnitLen2 r_A j hr p₃ < immCapC := by
  have := stageUnitLen2_le_len r_A j hr p₁; have := stageUnitLen2_le_len r_A j hr p₂
  have := stageUnitLen2_le_len r_A j hr p₃; omega

private theorem flatLink_clause2_shcr_part {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {ℓ : ℕ} {MP : ModelPrimBundle ℓ Pt}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {b_ki : QueryBudget} {w n T_ki_addr T_sub cAdvK cExec : ℕ}
    (hWin : RAMWordWindow w) (hnMin : ramWireMin ≤ n) (hn1 : 1 ≤ n)
    (hcExec : cExec ≤ cAdvK) (hCExecBank : cExec ≤ bankSz w)
    {r_A slotWords : ℕ} (j : Fin 8) (hj7 : j.val < 7) (G_geom : BankGeom w slotWords)
    (hSlotIn : 1 + wordsFor w ramWireMin ≤ slotWords) (hSlotN : wordsFor w n ≤ slotWords)
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (hInitP0 : ∀ m r, (∀ a < 4 * bankSz w, m a = 0) → (∀ k, r k = 0) → initP0 m r)
    (g_kind : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
    (B : BoundedAdv (KeyIndAdversary S) b_ki)
    (hBComp : B.1.run = simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_kind)
    (hFit : AllQueriesFit n B.1.run)
    (hMPrimQB : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => n))) g_kind)
      (fun q => q matches .inr (.inl _)) cExec)
    (codeB bitsB callB : ℕ) (hCallBLe6 : callB ≤ 6) (hCodeSmall : codeB + 25000000 < immCapC)
    (sub_shcr : KiInnerSub (kiPrimEnv_shcr ℓ Pt) (fun _ => n) n (fun _ => True)
      Unit r_A w slotWords initP0 j.val)
    (hCompSC : sub_shcr.comp () = g_kind) (hAInSC : sub_shcr.aInLen = 0)
    (hCallSC : sub_shcr.numCallers = callB) (hCodeSC : sub_shcr.codeLen ≤ codeB)
    (hBitsSC : natFieldBits r_A + sub_shcr.instrBitsBound ≤ bitsB)
    (hTimeSC : sub_shcr.timeBudget ≤ 3 * T_sub + b_ki.q_total * kiGameQueryGlue w 7 n + 300)
    (hSideC : UnboundedSide S (clampBudget b_ki) w n)
    (hAddrBank : pqxdhAddrBudget S b_ki T_ki_addr (NIO n) ≤ bankSz w)
    (hRtLeAddr : min (pqxdhRAMTime S b_ki (NIO n)) (pqxdhRAMTimeSplit S b_ki b_ki.q_ro (NIO n)) ≤
      pqxdhAddrBudget S b_ki T_ki_addr (NIO n))
    (hBankOf : ∀ {t M}, t ≤ M → M ≤ pqxdhAddrBudget S b_ki T_ki_addr (NIO n) → t ≤ bankSz w)
    (hWOf : ∀ {t M}, t ≤ M → M ≤ pqxdhAddrBudget S b_ki T_ki_addr (NIO n) → w * t + 1 < 2 ^ w)
    (hLeW : ∀ {a b}, a ≤ b → b < 2 ^ 64 → a < 2 ^ w)
    (hSpBank : ∀ T_u T_s,
      2 * T_u + 64 ≤ pqxdhRAMTime S b_ki (NIO n) →
      2 * T_s + 64 ≤ pqxdhRAMTimeSplit S b_ki b_ki.q_ro (NIO n) →
      min T_u T_s + NIO n + 2 ≤ bankSz w)
    (hInBank2 : 2 + wordsFor w ramWireMin ≤ bankSz w)
    (hFitN : Fits w n) (hFitQF : Fits w b_ki.q_total)
    (hFitC0 : Fits w (KK b_ki 0)) (hFitC1 : Fits w (KK b_ki 1))
    (hFitCap1 : Fits w cExec) (hSubCallFitSC : Fits w sub_shcr.numCallers) :
    let H := (keyIndCanonExecHypsT_closed S).toPhaseHyps
    let R_shcr := (keyIndPqMFRedsTOf S (clampBudget b_ki) hSideC.1.1 n
      (H.fuels (clampBudget b_ki) w n)).shcr
    let T_prim := 3 * pqxdhTimeH S b_ki b_ki.q_ro T_sub (NIO n)
    let D_shcr := 2 * bitsB + 541887868 + 2000 * callB + 900000
    ∃ shcrNat : KemShCrAdv,
      (shcrNat.Bounded ∧ shcrNat.q_prim ≤ primQueryBudget S b_ki + cAdvK) ∧
      KemShCrMPrimRAMWithin ℓ Pt MP.sP w (2 * T_prim) D_shcr cAdvK shcrNat ∧
      KemShCr MP.P (shcrAdvOf w R_shcr (keyIndGame S) B.1.run b_ki.q_total (primQueryBudget S b_ki)) ≤
        KemShCr MP.P shcrNat := by
  intro H R_shcr T_prim D_shcr
  have hPow := G_geom.pow_eq
  obtain ⟨hRBits, hL1, hL2, ⟨hS1, hS2, hS3, hS4, hS5, hS6⟩, hD1, hD2s, hD3, hD4, hD5, hD6⟩ :=
    keyInd_shcr_relocBitsTight_le hSideC (H.fuels (clampBudget b_ki) w n)
  have hRedShcr0 : RAMRed2ForAbstract (2 ^ 35) S b_ki w n (NIO n) b_ki.q_ro
      (KK b_ki) ShcrIn₁Honest ShcrIn₂Honest (primQueryBudget S b_ki)
      (shcrWire (keyIndGame S)) R_shcr (fun _ => True) (KeyIndAdvOK S b_ki) := by
    refine (res2ForAbstract_unclamp_ki_local (fun _ h => keyIndAdvOK_clampBudget h) ?_).ok
    have hArm := H.shcr_phase (clampBudget b_ki) w n hSideC (keyIndBudgetClamped_clampBudget b_ki)
    rw [clampBudget_idem b_ki] at hArm
    exact res2ForAbstract_of_canonArm2
      (keyIndPqMFRedsTOf_shcr_desc_le_35 hSideC (H.fuels (clampBudget b_ki) w n)).2
      (keyIndPqMFRedsTOf_r_le S (clampBudget b_ki) hSideC.1.1 n (H.fuels (clampBudget b_ki) w n)).2.1
      (two_pow_18_le_keyIndNIO n) le_rfl le_rfl hArm
  obtain ⟨Q_shcr, hQShcrLe, hRedShcr⟩ := ramRed2ForAbstract_clamp_cap hn1 hRedShcr0
  obtain ⟨TuC, TsC, _, _, _, _, _, _, hTuC, hTsC, hTPreC, hTPostC, hTTotC, hKindC, _⟩ :=
    hRedShcr.res.budgetAndChain
  have hMinTShcr := min_le_addr_of_bud_flat hTuC hTsC hRtLeAddr
  have hQShcrFits := fits_of_q_le_min_addr_flat hQShcrLe hRtLeAddr hAddrBank hPow
  have hD2 : queryDispatchLen .twoSum = 13 := rfl
  have hShcrEnd1 : 8 + queryDispatchLen .twoSum + (448 + 2 * sub_shcr.numCallers) + 82 +
      queryDispatchLen .twoSum + 113 + sub_shcr.codeLen +
      stageUnitLen2 r_A j hRedShcr.res.r_le R_shcr.initP + 55 +
      stageUnitLen2 r_A j hRedShcr.res.r_le R_shcr.handlePreP + 127 +
      stageUnitLen2 r_A j hRedShcr.res.r_le R_shcr.chDoneP + 20 < immCapC := by
    have h := ki_endSmall_3 (r_A := r_A) (j := j) (hr := hRedShcr.res.r_le) (cBase := 879)
      R_shcr.initP R_shcr.handlePreP R_shcr.chDoneP (le_trans hL1 (by decide))
      hCodeSC hCallSC hCallBLe6 (by decide) hCodeSmall
    clear * - h hD2; omega
  have hShcrEnd2 : 8 + queryDispatchLen .twoSum + (448 + 2 * sub_shcr.numCallers) + 82 +
      queryDispatchLen .twoSum + 130 +
      stageUnitLen2 r_A j hRedShcr.res.r_le R_shcr.resumeP + 3 + sub_shcr.codeLen + 54 +
      stageUnitLen2 r_A j hRedShcr.res.r_le R_shcr.handlePostP + 98 +
      stageUnitLen2 r_A j hRedShcr.res.r_le R_shcr.finishP + 20 < immCapC := by
    have h := ki_endSmall_3 (r_A := r_A) (j := j) (hr := hRedShcr.res.r_le) (cBase := 869)
      R_shcr.resumeP R_shcr.handlePostP R_shcr.finishP (le_trans hL2 (by decide))
      hCodeSC hCallSC hCallBLe6 (by decide) hCodeSmall
    clear * - h hD2; omega
  have hTTotC' : R_shcr.tInit + R_shcr.tCD + R_shcr.tRes + R_shcr.tFin ≤ min TuC TsC :=
    le_min (by clear * - hTTotC; unfold RAMTwoStageTotalTime at hTTotC; omega)
      (by have hK := hKindC.2.2; clear * - hK; omega)
  have hShcrSumLe : ∑ i : Fin 2, KK b_ki i *
      (max (R_shcr.tPreK.getD i.val 0) (R_shcr.tPostK.getD i.val 0) + ramKindIO w n) ≤ TsC :=
    le_trans (Nat.le_add_left _ _) hKindC.2.2
  have hShcrPreLe : ∀ k, 0 < KK b_ki k →
      min R_shcr.tPre (R_shcr.tPreK.getD k.val 0 + ramKindIO w n) ≤ min TuC TsC := fun k hk =>
    step_le_min_of_sum (f := fun i => max (R_shcr.tPreK.getD i.val 0) (R_shcr.tPostK.getD i.val 0) + ramKindIO w n)
      hTPreC hShcrSumLe k hk (Nat.add_le_add_right (Nat.le_max_left _ _) _)
  have hShcrPostLe : ∀ k, 0 < KK b_ki k →
      min R_shcr.tPost (R_shcr.tPostK.getD k.val 0 + ramKindIO w n) ≤ min TuC TsC := fun k hk =>
    step_le_min_of_sum (f := fun i => max (R_shcr.tPreK.getD i.val 0) (R_shcr.tPostK.getD i.val 0) + ramKindIO w n)
      hTPostC hShcrSumLe k hk (Nat.add_le_add_right (Nat.le_max_right _ _) _)
  obtain ⟨shcrNat, ⟨hShcrBnd, hShcrQ1⟩, hShcrRAM, hShcrAdvLe⟩ :=
    flatLink_kemShCr_mprim hPt hP hSpqr j hj7 G_geom hInitP0 hcExec R_shcr hRedShcr B hFit hBComp
      sub_shcr hAInSC (by rw [hCompSC]; rfl)
      (by rw [hCompSC]; exact isQueryBoundP_mono_pred _
            (fun q hq => by rcases q with _ | (_ | _) <;> simp at hq ⊢) hMPrimQB)
      hInBank2 hSlotIn hSlotN hnMin hFitN hFitQF hFitC0 hFitC1
      (lt_of_le_of_lt (Nat.min_le_right _ _) hQShcrFits)
      (fits_min_add_of_q_cExec_flat hQShcrLe hRtLeAddr hAddrBank hCExecBank hPow)
      hFitCap1 hSubCallFitSC (by clear * - hCallSC hCallBLe6; omega)
      (hBankOf (by omega) hMinTShcr) (fun k hk => hBankOf (hShcrPreLe k hk) hMinTShcr)
      (hBankOf (by omega) hMinTShcr) (hBankOf (by omega) hMinTShcr)
      (fun k hk => hBankOf (hShcrPostLe k hk) hMinTShcr) (hBankOf (by omega) hMinTShcr)
      (hWOf (by omega) hMinTShcr) (fun k hk => hWOf (hShcrPreLe k hk) hMinTShcr)
      (hWOf (by omega) hMinTShcr) (hWOf (by omega) hMinTShcr)
      (fun k hk => hWOf (hShcrPostLe k hk) hMinTShcr) (hWOf (by omega) hMinTShcr)
      (hLeW hS1 (by decide)) (hLeW hS2 (by decide)) (hLeW hS3 (by decide))
      (hLeW hS4 (by decide)) (hLeW hS5 (by decide)) (hLeW hS6 (by decide))
      hShcrEnd1 hShcrEnd2 hSpBank (T₁ := T_prim) (T₂ := T_prim) (df := 8)
      hD1 hD2s hD3 hD4 hD5 hD6
      (fun T_u T_s qInit qCD qRes qFin qPreK qPostK hTu hTs hTUnif hKindB =>
        ki2Stages_timeReq_le_pqxdhTimeH S b_ki w n 8 T_sub sub_shcr.timeBudget R_shcr
          T_u T_s qInit qCD qRes qFin qPreK qPostK hWin (by decide) hTimeSC hTu hTs hTUnif hKindB)
  have hShcrRAM' : KemShCrMPrimRAMWithin ℓ Pt MP.sP w (2 * T_prim) D_shcr cAdvK shcrNat := by
    rw [show T_prim + T_prim = 2 * T_prim from (Nat.two_mul T_prim).symm] at hShcrRAM
    exact kemShCrMPrimRAMWithin_mono_D
      (by clear * - hRBits hBitsSC hCallSC; dsimp only [D_shcr, R_shcr] at hRBits ⊢; omega) hShcrRAM
  have hShcrEq := (shcrAdvOf_kemShCr_eq_uncapped hP hSpqr B hFit hRedShcr0).trans
    (shcrAdvOf_kemShCr_eq_uncapped hP hSpqr B hFit hRedShcr).symm
  exact ⟨shcrNat, ⟨hShcrBnd, le_trans hShcrQ1 (Nat.add_le_add_right (Nat.min_le_left _ _) cAdvK)⟩,
    hShcrRAM', hShcrEq.le.trans hShcrAdvLe⟩

/-- Shared depth-parametric Clause-2 flat-link closer (used at `j = 1` for Model 2-stage and
`j = 2` for CLI 3-stage). -/
private theorem flatLink_clause2_of_kiInner {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {ℓ : ℕ} {MP : ModelPrimBundle ℓ Pt}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hS : SetupFits32 S)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (δ_kem : ℝ≥0∞) (hKem : KemDeltaCorrect MP.P δ_kem)
    {b_ki : QueryBudget} {w n T_ki_addr T_sub cAdvK cExec : ℕ}
    (hWin : RAMWordWindow w) (hnMin : ramWireMin ≤ n) (hnMax : n ≤ ramWireMax)
    (hWPq : RAMWidthOK w (16 * pqxdhAddrBudget S b_ki T_ki_addr (NIO n)) (NIO n))
    (hcExec : cExec ≤ cAdvK) (hCExecBank : cExec ≤ bankSz w)
    {r_A slotWords : ℕ} (j : Fin 8) (hj7 : j.val < 7) (G_geom : BankGeom w slotWords)
    (hSlotIn : 1 + wordsFor w ramWireMin ≤ slotWords) (hSlotN : wordsFor w n ≤ slotWords)
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (hInitP0 : ∀ m r, (∀ a < 4 * bankSz w, m a = 0) → (∀ k, r k = 0) → initP0 m r)
    (g_kind : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
    (codeB bitsB callB : ℕ) (hCallBLe6 : callB ≤ 6) (hCodeSmall : codeB + 25000000 < immCapC)
    (hQB : QueryBounded (⟨simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_kind⟩ : KeyIndAdversary S) b_ki)
    (hFit : AllQueriesFit n (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_kind))
    (hMPrimQB : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => n))) g_kind)
      (fun q => q matches .inr (.inl _)) cExec)
    (sub_sigDdh : KiInnerSub (kiPrimEnv_sigDdh ℓ Pt) (fun _ => n) n (fun _ => True)
      Unit r_A w slotWords initP0 j.val)
    (hCompSD : sub_sigDdh.comp () = g_kind) (hAInSD : sub_sigDdh.aInLen = 0)
    (hCallSD : sub_sigDdh.numCallers = callB) (hCodeSD : sub_sigDdh.codeLen ≤ codeB)
    (hBitsSD : natFieldBits r_A + sub_sigDdh.instrBitsBound ≤ bitsB)
    (hTimeSD : sub_sigDdh.timeBudget ≤ 3 * T_sub + b_ki.q_total * kiGameQueryGlue w 7 n + 300)
    (sub_shcr : KiInnerSub (kiPrimEnv_shcr ℓ Pt) (fun _ => n) n (fun _ => True)
      Unit r_A w slotWords initP0 j.val)
    (hCompSC : sub_shcr.comp () = g_kind) (hAInSC : sub_shcr.aInLen = 0)
    (hCallSC : sub_shcr.numCallers = callB) (hCodeSC : sub_shcr.codeLen ≤ codeB)
    (hBitsSC : natFieldBits r_A + sub_shcr.instrBitsBound ≤ bitsB)
    (hTimeSC : sub_shcr.timeBudget ≤ 3 * T_sub + b_ki.q_total * kiGameQueryGlue w 7 n + 300)
    (oa_target : OracleComp (unifSpec + keyIndSpec S) Bool)
    (hAdvEq : KeyInd1KeyRoAdvantage S MP.P
        ⟨simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_kind⟩ =
      KeyInd1KeyRoAdvantage S MP.P ⟨oa_target⟩) :
    let T_prim := 3 * pqxdhTimeH S b_ki b_ki.q_ro T_sub (NIO n)
    let D_sig := bitsB + 431046558 + 1000 * callB + 430000
    let D_gdh := bitsB + 446729094 + 1000 * callB + 430000
    let D_shcr := 2 * bitsB + 541887868 + 2000 * callB + 900000
    (∃ sigNat : GapSigEufCmaAdv,
      (sigNat.Bounded ∧ sigNat.q_sig ≤ 2 * min S.N_spk_tot S.N_recv ∧
        sigNat.q_ddh ≤ gdhQueryBudget S b_ki ∧ sigNat.q_prim ≤ gdhPrimQueryBudget S b_ki + cAdvK) ∧
      GapSigMPrimRAMWithin ℓ Pt MP.sP w T_prim D_sig cAdvK sigNat) ∧
    (∃ gdhNat : GapDhWithSignAdv,
      (gdhNat.Bounded ∧ gdhNat.q_ddh ≤ gdhQueryBudget S b_ki ∧
        gdhNat.q_sig ≤ 2 * min S.N_spk_tot S.N_recv ∧ gdhNat.q_prim ≤ gdhPrimQueryBudget S b_ki + cAdvK) ∧
      GapDhMPrimRAMWithin ℓ Pt MP.sP w T_prim D_gdh cAdvK gdhNat) ∧
    (∃ shcrNat : KemShCrAdv,
      (shcrNat.Bounded ∧ shcrNat.q_prim ≤ primQueryBudget S b_ki + cAdvK) ∧
      KemShCrMPrimRAMWithin ℓ Pt MP.sP w (2 * T_prim) D_shcr cAdvK shcrNat) ∧
    ∀ D_prim : ℕ, D_sig ≤ D_prim → D_gdh ≤ D_prim → D_shcr ≤ D_prim →
      KeyInd1KeyRoAdvantage S MP.P ⟨oa_target⟩ ≤
        pqxdhKeyIndMPrimInSecBoundδ ℓ Pt S MP b_ki δ_kem w T_prim D_prim cAdvK := by
  intro T_prim D_sig D_gdh D_shcr
  have ⟨hw64, _⟩ := hWin; have hPow := G_geom.pow_eq
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hBank60 : 2 ^ 60 ≤ bankSz w :=
    Nat.pow_le_pow_right (by decide) (by clear * - hw64; omega)
  have hSideC := unboundedSide_clampBudget (unboundedSide_of_pqxdhAddrBudget hS hWin hnMin hnMax hWPq)
  have hbC := keyIndBudgetClamped_clampBudget b_ki
  let H := (keyIndCanonExecHypsT_closed S).toPhaseHyps
  let reds := keyIndPqMFRedsTOf S (clampBudget b_ki) hSideC.1.1 n (H.fuels (clampBudget b_ki) w n)
  let R_sig := reds.sig; let R_gdh := reds.gdh
  obtain ⟨hSigR, hSigL, hSigS1, hSigS2, hSigS3, hSigD1, hSigD2, hSigD3⟩ :=
    keyInd_sig_relocBitsTight_le hSideC (H.fuels (clampBudget b_ki) w n)
  obtain ⟨hGdhR, hGdhL, hGdhS1, hGdhS2, hGdhS3, hGdhD1, hGdhD2, hGdhD3⟩ :=
    keyInd_gdh_relocBitsTight_le hSideC (H.fuels (clampBudget b_ki) w n)
  have hWVal := ramWidthOK_lt_two_pow hWPq
  set A_bud := pqxdhAddrBudget S b_ki T_ki_addr (NIO n)
  have hAddrBank : A_bud ≤ bankSz w := by
    have h1 : 16 * A_bud < (16 * A_bud + NIO n + 1) * (w + 1) :=
      lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (Nat.le_mul_of_pos_right _ (Nat.succ_pos w))
    clear * - h1 hWVal hPow; omega
  have hWAddr : w * A_bud + 1 < 2 ^ w := by
    have h1 : A_bud * w + 1 ≤ (16 * A_bud + NIO n + 1) * (w + 1) :=
      calc A_bud * w + 1 ≤ (A_bud + 1) * (w + 1) := by
            have hmul : (A_bud + 1) * (w + 1) = A_bud * w + A_bud + w + 1 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, ← Nat.add_assoc]
            clear * - hmul; omega
        _ ≤ (16 * A_bud + NIO n + 1) * (w + 1) := Nat.mul_le_mul_right _ (by clear * -; omega)
    rw [Nat.mul_comm] at h1; clear * - h1 hWVal; omega
  have hRtLeAddr := pqxdhRAMTimeMin_le_addrBudget S b_ki (Nat.le_add_right b_ki.q_ro b_ki.q_roRoot) T_ki_addr (NIO n)
  have hBankOf : ∀ {t M}, t ≤ M → M ≤ A_bud → t ≤ bankSz w := fun ht hM => le_trans ht (le_trans hM hAddrBank)
  have hWOf : ∀ {t M}, t ≤ M → M ≤ A_bud → w * t + 1 < 2 ^ w := fun {t _} ht hM =>
    lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left w (le_trans ht hM)) 1) hWAddr
  have hLtW : ∀ {a}, a < 2 ^ 64 → a < 2 ^ w := fun ha => lt_of_lt_of_le ha hPow64
  have hLeW : ∀ {a b}, a ≤ b → b < 2 ^ 64 → a < 2 ^ w := fun hab hb => lt_of_le_of_lt hab (hLtW hb)
  have hSpBank : ∀ T_u T_s, 2 * T_u + 64 ≤ pqxdhRAMTime S b_ki (NIO n) →
      2 * T_s + 64 ≤ pqxdhRAMTimeSplit S b_ki b_ki.q_ro (NIO n) →
      min T_u T_s + NIO n + 2 ≤ bankSz w := fun T_u T_s hTu hTs => by
    have hMin2 : 2 * min T_u T_s ≤ bankSz w :=
      le_trans (le_min
        (le_trans (Nat.mul_le_mul_left 2 (Nat.min_le_left _ _)) (le_trans (Nat.le_add_right _ 64) hTu))
        (le_trans (Nat.mul_le_mul_left 2 (Nat.min_le_right _ _)) (le_trans (Nat.le_add_right _ 64) hTs)))
        (le_trans hRtLeAddr hAddrBank)
    have h2n : 2 * (NIO n + 2) ≤ bankSz w := by
      have hn20 : n ≤ 2 ^ 20 := hnMax; have hnio : NIO n = n + 2 ^ 18 := rfl
      clear * - hn20 hnio hBank60; omega
    clear * - hMin2 h2n; omega
  have hInBank2 : 2 + wordsFor w ramWireMin ≤ bankSz w := by
    have hwle := wordsFor_le_self w ramWireMin; have hrwm : ramWireMin = 65536 := rfl
    clear * - hwle hrwm hBank60; omega
  have hFitN : Fits w n := hLtW (lt_of_le_of_lt hnMax (by decide))
  have hFitQF : Fits w b_ki.q_total := by
    have h1 : b_ki.q_total + 1 ≤ (b_ki.q_total + 1) * (NIO n + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h2 : (b_ki.q_total + 1) * (NIO n + 1) ≤ A_bud := by
      unfold A_bud pqxdhAddrBudget pqxdhTimeH linkOverhead; dsimp only
      generalize (b_ki.q_total + 1) * (NIO n + 1) = x; clear * -; omega
    unfold Fits; clear * - h1 h2 hAddrBank hPow; omega
  have hFitC0 : Fits w (KK b_ki 0) := lt_of_le_of_lt (Nat.min_le_right _ _) hFitQF
  have hFitC1 : Fits w (KK b_ki 1) := lt_of_le_of_lt (Nat.min_le_right _ _) hFitQF
  have hFitCap1 : Fits w cExec := by unfold Fits; clear * - hCExecBank hPow hBank60; omega
  have hSubCallFitSD : Fits w sub_sigDdh.numCallers := hLtW (by clear * - hCallSD hCallBLe6; omega)
  have hSubCallFitSC : Fits w sub_shcr.numCallers := hLtW (by clear * - hCallSC hCallBLe6; omega)
  have hn1 : 1 ≤ n := by have hrwm : ramWireMin = 65536 := rfl; clear * - hnMin hrwm; omega
  let B : BoundedAdv (KeyIndAdversary S) b_ki := ⟨⟨simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_kind⟩, hQB⟩
  have hMPrimQBSD : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => n))) (sub_sigDdh.comp ()))
      (fun q => q matches .inr (.inl _)) cExec := by
    rw [hCompSD]; exact isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | (_ | _) <;> simp at hq ⊢) hMPrimQB
  have mkKi1Ctx : ∀ {In Out : Type} {ιT : Type} {T : OracleSpec ιT} {q₀ q₁ q₂ Q_e : ℕ}
      {honestIn : In → Prop} {ps : Fin 3 → (primSpec + sigAndDdhSpec).Domain → Bool}
      {wire : TransducerWireSpec (keyIndSpec S) (primSpec + sigAndDdhSpec) T In Unit Bool Out}
      {R : OracleRAMTransducer}
      (hR : RAMRedForAbstract (2 ^ 35) S b_ki w n (NIO n) b_ki.q_ro (KK b_ki)
        pqChalAnsBudget honestIn SigDdhAnsHonest ps ![min q₀ Q_e, min q₁ Q_e, min q₂ Q_e] wire R (KeyIndAdvOK S b_ki))
      (hQe : 16 * Q_e + 64 ≤ min (pqxdhRAMTime S b_ki (NIO n)) (pqxdhRAMTimeSplit S b_ki b_ki.q_ro (NIO n)))
      (hLen : R.initP.length + R.handleP.length + R.finishP.length ≤ 800000)
      (hSI : (advQuerySitesAux 0 R.initP).length < 2 ^ w)
      (hSH : (advQuerySitesAux 0 R.handleP).length < 2 ^ w)
      (hSF : (advQuerySitesAux 0 R.finishP).length < 2 ^ w)
      (hDI : advDispFuel (advQuerySitesAux 0 R.initP).length ≤ 9)
      (hDH : advDispFuel (advQuerySitesAux 0 R.handleP).length ≤ 9)
      (hDF : advDispFuel (advQuerySitesAux 0 R.finishP).length ≤ 9)
      {qP qS qD : ℕ} (hQPL : qP ≤ Q_e) (hQSL : qS ≤ Q_e) (hQDL : qD ≤ Q_e) (hQPMin : qP = min q₂ Q_e),
      Ki1CloseCtx MP j G_geom initP0 b_ki n cAdvK cExec qP qS qD T_prim 9 R hR.res.r_le B g_kind sub_sigDdh := by
    intro _ _ _ _ _ _ _ Q_e _ _ _ R hR hQe hLen hSI hSH hSF hDI hDH hDF qP qS qD hQPL hQSL hQDL hQPMin
    obtain ⟨Tu, Ts, _, _, _, hTu, hTs, hTStep, hTTot, hKind, _⟩ := hR.res.budgetAndChain
    have hM := min_le_addr_of_bud_flat hTu hTs hRtLeAddr
    have hI : R.tInit ≤ min Tu Ts :=
      le_min (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hTTot))
        (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hKind.2))
    have hF : R.tFin ≤ min Tu Ts :=
      le_min (le_trans (Nat.le_add_left _ _) hTTot) (le_trans (Nat.le_add_left _ _) hKind.2)
    have hS' : ∀ k, 0 < KK b_ki k →
        min R.tStep (R.tStepK.getD k.val 0 + ramKindIO w n) ≤ min Tu Ts := fun k hk =>
      step_le_min_of_sum (f := fun i => R.tStepK.getD i.val 0 + ramKindIO w n)
        hTStep (le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_right _ _) hKind.2)) k hk le_rfl
    have hQFits := fits_of_q_le_min_addr_flat hQe hRtLeAddr hAddrBank hPow
    exact ⟨hPt, hP, hSpqr, hj7, hInitP0, hcExec, hFit, rfl, hAInSD, by rw [hCompSD]; rfl,
      by convert hMPrimQBSD; rename_i q; rcases q with _ | (_ | _) <;> rfl,
      by clear * - hInBank2; omega, hSlotN, hnMin, hFitN, hFitQF, hFitC0, hFitC1,
      lt_of_le_of_lt hQPL hQFits, lt_of_le_of_lt hQSL hQFits, lt_of_le_of_lt hQDL hQFits,
      by rw [hQPMin]; exact fits_min_add_of_q_cExec_flat hQe hRtLeAddr hAddrBank hCExecBank hPow,
      hFitCap1, hSubCallFitSD, by clear * - hCallSD hCallBLe6; omega,
      hBankOf hI hM, fun k hk => hBankOf (hS' k hk) hM, hBankOf hF hM,
      hWOf hI hM, fun k hk => hWOf (hS' k hk) hM, hWOf hF hM, hSI, hSH, hSF,
      by have h := ki_endSmall_3 (r_A := r_A) (j := j) (hr := hR.res.r_le) (cBase := 839)
           R.initP R.handleP R.finishP hLen hCodeSD hCallSD hCallBLe6 (by decide) hCodeSmall
         have hD4 : queryDispatchLen .fourSum2 = 27 := rfl; clear * - h hD4; omega,
      hSpBank, hDI, hDH, hDF,
      fun T_u T_s qInit qFin qKind hTu hTs hTUnif hKindB =>
        ki1TimeReq_le_pqxdhTimeH S b_ki w n 9 T_sub sub_sigDdh.timeBudget R
          T_u T_s qInit qFin qKind hWin le_rfl hTimeSD hTu hTs hTUnif hKindB⟩
  -- (1) GapSig
  have hRedSig0 : RAMRedForAbstract (2 ^ 35) S b_ki w n (NIO n) b_ki.q_ro
      (KK b_ki) pqChalAnsBudget SigInHonest SigDdhAnsHonest sigChalPreds
      ![2 * min S.N_spk_tot S.N_recv, gdhQueryBudget S b_ki, gdhPrimQueryBudget S b_ki]
      (sigWire (keyIndGame S)) R_sig (KeyIndAdvOK S b_ki) := by
    refine (res1ForAbstract_unclamp_ki_local (fun _ h => keyIndAdvOK_clampBudget h) ?_).ok_sig
    have hArm := H.sig_phase (clampBudget b_ki) w n hSideC hbC
    rw [gdhQueryBudget_clampBudget S b_ki, gdhPrimQueryBudget_clampBudget S b_ki, clampBudget_idem b_ki] at hArm
    exact res1ForAbstract_of_canonArm1
      (keyIndPqMFRedsTOf_sig_desc_le_35 hSideC (H.fuels (clampBudget b_ki) w n)).2
      (keyIndPqMFRedsTOf_r_le S (clampBudget b_ki) hSideC.1.1 n (H.fuels (clampBudget b_ki) w n)).1
      (two_pow_18_le_keyIndNIO n) le_rfl le_rfl hArm
  obtain ⟨Q_sig, hQSigLe, hRedSig⟩ := ramRedForAbstract_clamp_caps rfl rfl hn1 hRedSig0
  obtain ⟨sigNat, ⟨hSigBnd, hSigQ1, hSigQ2, hSigQ3⟩, hSigRAM, hSigAdvLe⟩ :=
    flatLink_gapSig_mprim j G_geom R_sig hRedSig B sub_sigDdh
      (mkKi1Ctx hRedSig hQSigLe (le_trans hSigL (by decide))
        (hLeW hSigS1 (by decide)) (hLeW hSigS2 (by decide)) (hLeW hSigS3 (by decide))
        hSigD1 hSigD2 hSigD3 (Nat.min_le_right _ _) (Nat.min_le_right _ _) (Nat.min_le_right _ _) rfl)
  have hSigQ := And.intro hSigBnd (And.intro (le_trans hSigQ1 (Nat.min_le_left _ _))
    (And.intro (le_trans hSigQ2 (Nat.min_le_left _ _))
      (le_trans hSigQ3 (Nat.add_le_add_right (Nat.min_le_left _ _) cAdvK))))
  have hSigRAM' : GapSigMPrimRAMWithin ℓ Pt MP.sP w T_prim D_sig cAdvK sigNat :=
    gapSigMPrimRAMWithin_mono_D
      (by
        dsimp only [D_sig]
        generalize RelocTight.relocTransducer1BitsTight R_sig = rt at hSigR ⊢
        generalize natFieldBits r_A = nf at hBitsSD ⊢
        generalize sub_sigDdh.instrBitsBound = ib at hBitsSD ⊢
        generalize sub_sigDdh.numCallers = nc at hCallSD ⊢
        clear * - hSigR hBitsSD hCallSD
        omega) hSigRAM
  -- (2) GapDh
  have hRedGdh0 : RAMRedForAbstract (2 ^ 35) S b_ki w n (NIO n) b_ki.q_ro
      (KK b_ki) pqChalAnsBudget GdhInHonest SigDdhAnsHonest gdhChalPreds
      ![gdhQueryBudget S b_ki, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b_ki]
      (gdhWire (keyIndGame S)) R_gdh (KeyIndAdvOK S b_ki) := by
    refine (res1ForAbstract_unclamp_ki_local (fun _ h => keyIndAdvOK_clampBudget h) ?_).ok_gdh
    have hArm := H.gdh_phase (clampBudget b_ki) w n hSideC hbC
    rw [gdhQueryBudget_clampBudget S b_ki, gdhPrimQueryBudget_clampBudget S b_ki, clampBudget_idem b_ki] at hArm
    exact res1ForAbstract_of_canonArm1
      (keyIndPqMFRedsTOf_gdh_desc_le_35 hSideC (H.fuels (clampBudget b_ki) w n)).2
      (keyIndPqMFRedsTOf_r_le S (clampBudget b_ki) hSideC.1.1 n (H.fuels (clampBudget b_ki) w n)).2.2
      (two_pow_18_le_keyIndNIO n) le_rfl le_rfl hArm
  obtain ⟨Q_gdh, hQGdhLe, hRedGdh⟩ := ramRedForAbstract_clamp_caps rfl rfl hn1 hRedGdh0
  obtain ⟨gdhNat, ⟨hGdhBnd, hGdhQ1, hGdhQ2, hGdhQ3⟩, hGdhRAM, hGdhAdvLe⟩ :=
    flatLink_gapDh_mprim j G_geom R_gdh hRedGdh B sub_sigDdh
      (mkKi1Ctx hRedGdh hQGdhLe (le_trans hGdhL (by decide))
        (hLeW hGdhS1 (by decide)) (hLeW hGdhS2 (by decide)) (hLeW hGdhS3 (by decide))
        hGdhD1 hGdhD2 hGdhD3 (Nat.min_le_right _ _) (Nat.min_le_right _ _) (Nat.min_le_right _ _) rfl)
  have hGdhQ := And.intro hGdhBnd (And.intro (le_trans hGdhQ1 (Nat.min_le_left _ _))
    (And.intro (le_trans hGdhQ2 (Nat.min_le_left _ _))
      (le_trans hGdhQ3 (Nat.add_le_add_right (Nat.min_le_left _ _) cAdvK))))
  have hGdhRAM' : GapDhMPrimRAMWithin ℓ Pt MP.sP w T_prim D_gdh cAdvK gdhNat :=
    gapDhMPrimRAMWithin_mono_D
      (by
        dsimp only [D_gdh]
        generalize RelocTight.relocTransducer1BitsTight R_gdh = rt at hGdhR ⊢
        generalize natFieldBits r_A = nf at hBitsSD ⊢
        generalize sub_sigDdh.instrBitsBound = ib at hBitsSD ⊢
        generalize sub_sigDdh.numCallers = nc at hCallSD ⊢
        clear * - hGdhR hBitsSD hCallSD
        omega) hGdhRAM
  -- (3) KemShCr (2-stage, extracted to stay well under default 200k heartbeats)
  obtain ⟨shcrNat, hShcrQ, hShcrRAM', hShcrAdvLe⟩ :=
    flatLink_clause2_shcr_part hPt hP hSpqr hWin hnMin hn1 hcExec hCExecBank j hj7 G_geom
      hSlotIn hSlotN hInitP0 g_kind B rfl hFit hMPrimQB codeB bitsB callB hCallBLe6 hCodeSmall
      sub_shcr hCompSC hAInSC hCallSC hCodeSC hBitsSC hTimeSC hSideC hAddrBank hRtLeAddr
      hBankOf hWOf hLeW hSpBank hInBank2 hFitN hFitQF hFitC0 hFitC1 hFitCap1 hSubCallFitSC
  -- (4) Combine via `keyIndAdvLinkSpqr_of_canonKernelSimHT` + `clampKeyIndFamilyT_securityδ`
  refine ⟨⟨sigNat, hSigQ, hSigRAM'⟩, ⟨gdhNat, hGdhQ, hGdhRAM'⟩, ⟨shcrNat, hShcrQ, hShcrRAM'⟩,
    fun D_prim hDSig hDGdh hDShcr => ?_⟩
  have hLink := keyIndAdvLinkSpqr_of_canonKernelSimHT hSideC.1
    (H.kernel_sim (clampBudget b_ki) w n hSideC hbC (clampBoundedAdvKeyIndT B) hFit) MP.P hP hSpqr
  dsimp only [KeyIndAdvLinkSpqr, KeyIndReds.sigAdv, KeyIndReds.gdhAdv, KeyIndReds.shcrAdv] at hLink
  rw [gdhQueryBudget_clampBudget S b_ki, gdhPrimQueryBudget_clampBudget S b_ki] at hLink
  obtain ⟨hL1, hL2, hL3⟩ := hLink
  rw [← hAdvEq]
  refine (clampKeyIndFamilyT_securityδ (pqxdhKeyInd1KeyKindCostedSims_securityδ S)
    MP.P hP δ_kem hKem b_ki B).trans ?_
  dsimp only [clampKeyIndFamilyT]
  rw [← hL1, ← hL2, ← hL3]; unfold pqxdhKeyIndMPrimInSecBoundδ
  have hSigEq := (sigAdvOf_gapSig_eq_uncapped hP hSpqr B hFit hRedSig0).trans
    (sigAdvOf_gapSig_eq_uncapped hP hSpqr B hFit hRedSig).symm
  have hGdhEq := (gdhAdvOf_gapDh_eq_uncapped hP hSpqr B hFit hRedGdh0).trans
    (gdhAdvOf_gapDh_eq_uncapped hP hSpqr B hFit hRedGdh).symm
  exact pqxdhKeyIndAdvantageBoundActiveδ_mono
    ((hSigEq.le.trans hSigAdvLe).trans (le_inSecGapSigMPrim hSigQ (gapSigMPrimRAMWithin_mono_D hDSig hSigRAM')))
    (hShcrAdvLe.trans (le_inSecKemShCrMPrim hShcrQ (kemShCrMPrimRAMWithin_mono_D hDShcr hShcrRAM')))
    ((hGdhEq.le.trans hGdhAdvLe).trans (le_inSecGapDhMPrim hGdhQ (gapDhMPrimRAMWithin_mono_D hDGdh hGdhRAM')))

end SharedCloser

/-! ## §4. Deliverable 2 — Concrete Flat 2-Stage Model Clause-2 -/

section Deliverable2Model

private theorem ramProgram_len_le_sum {r : ℕ} (xs : RAMProgram r) :
    xs.length ≤ (xs.map ramInstrBits).sum := by
  induction xs with
  | nil => simp
  | cons ins _ ih =>
      have : 1 ≤ ramInstrBits ins := by
        cases ins with
        | branch cnd _ => cases cnd <;> (dsimp [ramInstrBits]; omega)
        | _ => dsimp [ramInstrBits]; omega
      simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private theorem linkOverhead_of_mul_le {q x a b : ℕ} (ha : a ≤ 1024 * (x + 1)) (hb : b ≤ 1024 * (x + 1)) :
    q * a + b ≤ linkOverhead q x := by
  have h1 : q * a ≤ q * (1024 * (x + 1)) := by bound_solve
  have h2 : q * (1024 * (x + 1)) + 1024 * (x + 1) = linkOverhead q x := by
    unfold linkOverhead; set y := x + 1; set c := 1024; nat_ring
  omega

private theorem codeSmall_of_fitDA {w D_A c₁ c₂ c₃ : ℕ} (hw192 : w ≤ 192)
    (hc : c₁ + c₂ + c₃ ≤ 50000000) (hFitDA : Fits w (ramLinkFactor * D_A)) :
    (15 * D_A + c₁) + c₂ + c₃ < immCapC := by
  have : 2 ^ w ≤ 2 ^ 192 := by bound_solve
  unfold Fits ramLinkFactor at hFitDA; unfold immCapC; omega

private theorem model_ramWidthOK_kind_of_addrBudget
    {S : Setup} {w ℓ qep : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {T_A n : ℕ}
    (hW : RAMWidthOK w (16 * modelAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n)) :
    let nIO := sessionIOBound ℓ qep n
    RAMWidthOK w (16 * (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
        modelRAMTimeByKind S ℓ qep b qStart qs nIO) +
        nIO + 2 + (keyIndReductionBudget S qStart b).q_total)) nIO := by
  intro nIO
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := b.q_total + qStart + qDR
  let c₁ := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
  let c₂ := bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ
  let b_ki := keyIndReductionBudget S qStart b
  have hT₁ : modelRAMTime S ℓ qep b qStart qs nIO ≤ ramTime (c₁ + c₂) qTot nIO :=
    ramTime_mono (by dsimp only [c₁, c₂, qDR, qInst]; omega) le_rfl le_rfl
  have hT₂ : modelRAMTimeByKind S ℓ qep b qStart qs nIO ≤ ramTime (c₁ + c₂) qTot nIO :=
    ramTime_mono (by dsimp only [c₁, c₂, qDR, qInst]; omega) le_rfl le_rfl
  have hNIO_lo : nIO + 2 ≤ linkOverhead qTot nIO := by
    unfold linkOverhead
    have : nIO + 1 ≤ (qTot + 1) * (nIO + 1) := by bound_solve
    omega
  have hKiQ : b_ki.q_total ≤ pqxdhAddrBudget S b_ki 0 (n + 2 ^ 18) := by
    have : b_ki.q_total + 1 ≤ (b_ki.q_total + 1) * (n + 2 ^ 18 + 1) := by bound_solve
    unfold pqxdhAddrBudget pqxdhTimeH ramTime ramTimeK ramQueryIOK ramTime0; dsimp only; omega
  refine ramWidthOK_mono ?_ le_rfl hW
  dsimp only [c₁, c₂, qTot, qDR, qInst, nIO, b_ki] at hT₁ hT₂ hNIO_lo hKiQ ⊢
  unfold modelAddrBudget; dsimp only; omega

private theorem cExec_le_bankSz_of_modelW {S : Setup} {w ℓ qep : ℕ} {b : QueryBudget}
    {qStart : ℕ} {qs : ℕ → ℕ} {T_m n c_R_exec : ℕ}
    (hPow : 16 * bankSz w = 2 ^ w)
    (hW : RAMWidthOK w (16 * modelAddrBudget S ℓ qep b qStart qs T_m n) (sessionIOBound ℓ qep n))
    (hcExecMin : c_R_exec ≤ modelStepCostMin S ℓ qep b qStart qs) :
    c_R_exec ≤ bankSz w := by
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := b.q_total + qStart + qDR; let nIO := sessionIOBound ℓ qep n
  have h1 : c_R_exec ≤ modelRAMTime S ℓ qep b qStart qs nIO := by
    have hC : modelStepCostMin S ℓ qep b qStart qs ≤ ramTime (modelStepCostMin S ℓ qep b qStart qs) qTot nIO := by
      unfold ramTime ramTimeK ramQueryIOK ramTime0; omega
    exact le_trans hcExecMin (le_trans hC (ramTime_mono (Nat.min_le_left _ _) le_rfl le_rfl))
  have h2 : modelRAMTime S ℓ qep b qStart qs nIO ≤ modelAddrBudget S ℓ qep b qStart qs T_m n := by
    have hM : modelRAMTime S ℓ qep b qStart qs nIO ≤
        ramTime (bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ +
          bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ) qTot nIO :=
      ramTime_mono (Nat.le_add_right _ _) le_rfl le_rfl
    unfold modelAddrBudget; dsimp only [qTot, qDR, qInst, nIO] at hM ⊢; omega
  have hWVal := ramWidthOK_lt_two_pow hW
  have hLt : 16 * modelAddrBudget S ℓ qep b qStart qs T_m n <
      (16 * modelAddrBudget S ℓ qep b qStart qs T_m n + sessionIOBound ℓ qep n + 1) * (w + 1) := by bound_solve
  clear * - h1 h2 hWVal hLt hPow; omega

/-- **Deliverable 2 (Clean Headline Form) — Flat 2-Stage Model Clause-2 Handshake Bound.** -/
theorem flatLink_model_clause2_keyInd {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (hLaw : LawfulBitCodec Pt)
    (hPtWidth : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hS : SetupFits32 S) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_kem δ_dh : ℝ≥0∞)
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    (hKem : KemDeltaCorrect P δ_kem) (hSess : SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hqs : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (w n T_A D_A : ℕ) (hWin : RAMWordWindow w) (hnMin : modelWireMin ≤ n) (hnMax : n ≤ ramWireMax)
    (hW : RAMWidthOK w (16 * modelAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n))
    (hFitDA : Fits w (ramLinkFactor * D_A))
    (A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool)
    (hA_inst : ModelAdversaryPerInstanceBounded A b qStart qs)
    (hA_ram : GameAdvRAMWithinAt (BhGA S ℓ) (2 * 2 ^ (w - 4)) w n (modelGameAnsBudget S ℓ qep) T_A
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) D_A (modelAdvRun A)) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let b_ki := keyIndReductionBudget S qStart b
    let T_prim := 3 * pqxdhTimeH S b_ki b_ki.q_ro (modelTimeKi S ℓ qep b qStart qs T_A n) (n + 2 ^ 18)
    let cAdvK := modelAdvKMPrimCap S ℓ qep b qStart qs
    let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
    KeyInd1KeyRoAdvantage S MP.P ⟨Re.kindRed.eval (fun _ => modelAdvRun A) ()⟩ ≤
      pqxdhKeyIndMPrimInSecBoundδ ℓ Pt S MP b_ki δ_kem w T_prim
        (ramLinkFactor * D_A + D_model_prim_flat) cAdvK := by
  intro qDR qInst MP b_ki T_prim cAdvK Re
  let nAns := sessionGameAnsBound ℓ qep n; let nIO := sessionIOBound ℓ qep n
  let qTot := b.q_total + qStart + qDR
  have hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 :=
    let ⟨_, hk, hEq⟩ := hPtWidth; fun p => hEq p ▸ hk
  have ⟨hw64, hw192⟩ := hWin
  let slotWords := max (wordsFor w (2 * nIO + 1)) (1 + wordsFor w ramWireMin)
  obtain ⟨G_geom, hSlotIO, hSlotA, hSlotIn, hSlotN⟩ := bankGeom_of_nIO_ramWidthOK hWin hW
  obtain ⟨⟨Sp_A, r_A, p_A, dOut, hProgBits, hCompA⟩, hFitA⟩ := hA_ram
  obtain ⟨hHaltsA, hCanonA, hEqA⟩ := hCompA () (by simp)
  have hLenA : p_A.length ≤ (p_A.map ramInstrBits).sum := ramProgram_len_le_sum p_A
  have hSumA : natFieldBits r_A + (p_A.map ramInstrBits).sum ≤ D_A := by unfold ramProgramBits at hProgBits; omega
  have hSitesA : (advQuerySitesAux 0 p_A).length < 2 ^ w := by
    have := advQH_sum_le_length 0 p_A; unfold Fits ramLinkFactor at hFitDA; omega
  have hFitTotA : Fits w (n + nAns + 1) := by
    have hWVal := ramWidthOK_lt_two_pow hW
    have hnLeAns : n ≤ nAns := by dsimp [nAns, sessionGameAnsBound]; omega
    have hnAnsLeIO : nAns ≤ nIO := by dsimp [nIO, nAns, sessionIOBound]; omega
    have : 65 * (nIO + 1) ≤ (16 * modelAddrBudget S ℓ qep b qStart qs T_A n + nIO + 1) * (w + 1) := by
      rw [Nat.mul_comm 65]; bound_solve
    unfold Fits; dsimp only [nIO] at this ⊢; omega
  let initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop :=
    fun mem regs => (∀ a < 2 * bankSz w, mem a = 0) ∧ ∀ k : Fin r_A, regs k = 0
  have hInitP0 : ∀ m r, (∀ a < 4 * bankSz w, m a = 0) → (∀ k, r k = 0) → initP0 m r :=
    fun _ _ hm hr => ⟨fun a ha => hm a (by omega), hr⟩
  have hInitP0Pres : ∀ {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ}, initP0 m₁ r₁ →
      (∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a) → (∀ k, r₂ k = r₁ k) → initP0 m₂ r₂ :=
    fun ⟨hm, hr⟩ hMem hReg => ⟨fun a ha => (hMem a (Or.inl (by omega))).trans (hm a ha), fun k => (hReg k).trans (hr k)⟩
  let g_sub : OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) Bool :=
    simulateQ (liftGameToPrim (MPrimGA ℓ Pt) (BhGA S ℓ)) (evalOracleRAM w RAMMacros.none p_A dOut T_A ())
  have hUnitALen : (compileAdvUnit (fA (r_R := rChain) (r_A := r_A)) regAPtr regALen regAOut
      regRetIdx regTmp1 regSrcB 0 0 0 0 p_A).length ≤ 15 * D_A + 2 := by
    have h1 := compileAdvUnit_length_le (fA (r_R := rChain) (r_A := r_A)) regAPtr regALen
      regAOut regRetIdx regTmp1 regSrcB 0 0 0 0 p_A
    have hQH := advQH_sum_le_length 0 p_A; clear * - h1 hQH hLenA hSumA; omega
  have hSub0Of : ∀ {ιOut : Type} {spec_out : OracleSpec ιOut}
      [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
      {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
      (PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP),
      ∃ sub : KiInnerSub (G := BhGA S ℓ) PE (bhAnsBudgetTight S ℓ) nIO (fun _ => True)
          Unit r_A w slotWords initP0 0,
        sub.comp () = g_sub ∧ sub.aInLen = 0 ∧ sub.numCallers = 0 ∧
        sub.codeLen ≤ 15 * D_A + 200 ∧ sub.instrBitsBound ≤ 512 * D_A + 53456 - natFieldBits r_A ∧
        sub.timeBudget ≤ T_A + qTot * (63 * n + 21 * nAns + 2 * w + 40) + 10 := by
    intro _ _ _ _ _ _ _ PE
    let raw₀ := kiInner_of_advAt (G := BhGA S ℓ) PE (lawful_bhGADomain S ℓ)
      (modelGameAnsBudget S ℓ qep) (modelGameAnsBudget_le_sessionGameAnsBound S ℓ qep n)
      p_A dOut G_geom (addrBound := 2 * bankSz w) (by omega) hSlotA hFitTotA hSitesA hHaltsA hCanonA
    refine ⟨kiInner_weaken_ans_in (bhAnsBudgetTight_le_modelGameAnsBudget S ℓ qep)
        (n_le_sessionIOBound ℓ qep n) raw₀, rfl, rfl, rfl,
      by change (compileAdvUnit (fA (r_R := rChain) (r_A := r_A)) regAPtr regALen regAOut
           regRetIdx regTmp1 regSrcB 0 0 0 0 p_A).length + 106 ≤ 15 * D_A + 200
         clear * - hUnitALen; omega,
      by change 512 * (p_A.map ramInstrBits).sum + 53456 ≤ 512 * D_A + 53456 - natFieldBits r_A
         clear * - hSumA; omega, le_rfl⟩
  have hDeqBA : deqOnAnsPred (spec := BhG S ℓ) (bhGoodAns w S ℓ)
      (modelAdvRun A) (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) g_sub) := by
    rw [simulateQ_simMPrimAdv_liftGameToPrim]
    exact deqOnAnsPred_of_eqOnAnsAt_and (eqOnAnsAt_mono (bhAnsBudgetTight_le_modelGameAnsBudget S ℓ qep) hEqA.symm)
  obtain ⟨c_R_exec, g_kind, hcExecMin, hQB_k, hFit_k, hMP_k, hAdvEq_k, hSubKindOf⟩ :=
    kiInner_haltedKind S ℓ hLaw hPtWidth hS P C K qep decT encT Dh encPt δ_dh
      hP hSpqr hSess b qStart qs hqs w n hWin hnMin hnMax
      (model_ramWidthOK_kind_of_addrBudget hW) ⟨0, by decide⟩ G_geom hInitP0Pres
      g_sub (15 * D_A + 200) (512 * D_A + 53456 - natFieldBits r_A)
      (T_A + qTot * (63 * n + 21 * nAns + 2 * w + 40) + 10) 0 (by decide) hSub0Of
      (isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | (_ | _) <;> simp at hq ⊢)
        (isQueryBoundP_zero_liftGameToPrim (bhAnsBudgetTight S ℓ) _)) hSlotIO
      (modelAdvRun A) (bhTargetAdvPerInstanceBounded_modelAdvRun hA_inst)
      (allGameQueriesFit_mono (n_le_sessionIOBound ℓ qep n) _ hFitA)
      (allBhKiQueriesFit_of_allGameQueriesFit S ℓ n _ hFitA) hDeqBA
  obtain ⟨sub_sd, hCompSD, hAInSD, hCallSD, hCodeSD, hBitsSD, hTimeSD⟩ := hSubKindOf (kiPrimEnv_sigDdh ℓ Pt)
  obtain ⟨sub_sc, hCompSC, hAInSC, hCallSC, hCodeSC, hBitsSC, hTimeSC⟩ := hSubKindOf (kiPrimEnv_shcr ℓ Pt)
  have hSubTimeLe :
      T_A + qTot * (63 * n + 21 * nAns + 2 * w + 40) + 10 +
        3 * (4 * ramTime (modelStepCostMin S ℓ qep b qStart qs) qTot nIO +
          2 ^ 17 * modelStepCostMin S ℓ qep b qStart qs) +
        qTot * (nIO + 21 * w + 160) + b_ki.q_total * kiGameQueryGlue w 7 n + 300 ≤
      3 * modelTimeKi S ℓ qep b qStart qs T_A n + b_ki.q_total * kiGameQueryGlue w 7 n + 300 := by
    have hnLeAns : n ≤ nAns := by dsimp [nAns, sessionGameAnsBound]; omega
    have hnAnsLeIO : nAns ≤ nIO := by dsimp [nIO, nAns, sessionIOBound]; omega
    have hGlueSum : qTot * (63 * n + 21 * nAns + 2 * w + 40) + 10 + qTot * (nIO + 21 * w + 160) ≤
        linkOverhead qTot nIO := by
      have h1 : qTot * (63 * n + 21 * nAns + 2 * w + 40) + qTot * (nIO + 21 * w + 160) =
          qTot * (63 * n + 21 * nAns + 2 * w + 40 + (nIO + 21 * w + 160)) := by
        set a := 63 * n + 21 * nAns + 2 * w + 40; set c := nIO + 21 * w + 160; nat_ring
      have h2 := linkOverhead_of_mul_le (q := qTot) (x := nIO) (b := 10)
        (a := 63 * n + 21 * nAns + 2 * w + 40 + (nIO + 21 * w + 160))
        (by have hRW : modelWireMin = 65536 := rfl; clear * - hRW hnMin hw64 hw192 hnLeAns hnAnsLeIO; omega)
        (by clear * -; omega)
      clear * - h1 h2; omega
    unfold modelTimeKi; dsimp only [qTot, qDR, nIO] at hGlueSum ⊢; clear * - hGlueSum; omega
  set oa_t : OracleComp (unifSpec + keyIndSpec S) Bool := Re.kindRed.eval (fun _ => modelAdvRun A) ()
  exact (flatLink_clause2_of_kiInner (MP := MP) hPt hS hP hSpqr δ_kem hKem hWin
      (by unfold modelWireMin at hnMin; exact hnMin) hnMax (ramWidthOK_pqxdh_of_modelAddrBudget hW)
      (le_trans hcExecMin (Nat.min_le_left _ _)) (cExec_le_bankSz_of_modelW G_geom.pow_eq hW hcExecMin)
      ⟨1, by decide⟩ (by decide) G_geom hSlotIn hSlotN hInitP0 g_kind
      ((15 * D_A + 200) + 14500000) (512 * D_A + 331053456) 3 (by decide)
      (codeSmall_of_fitDA hw192 (by clear * -; omega) hFitDA)
      hQB_k hFit_k hMP_k
      sub_sd hCompSD hAInSD hCallSD hCodeSD (by omega) (le_trans hTimeSD hSubTimeLe)
      sub_sc hCompSC hAInSC hCallSC hCodeSC (by omega) (le_trans hTimeSC hSubTimeLe)
      oa_t hAdvEq_k).2.2.2
    (ramLinkFactor * D_A + D_model_prim_flat)
    (by unfold ramLinkFactor D_model_prim_flat; omega)
    (by unfold ramLinkFactor D_model_prim_flat; omega)
    (by unfold ramLinkFactor D_model_prim_flat; omega)

end Deliverable2Model

/-! ## §5. Deliverable 3 — Concrete Flat 3-Stage CLI Clause-2 -/

section Deliverable3Cli

private theorem cli_ramWidthOK_adapt_of_addrBudget
    {S : Setup} {w ℓ qep : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {T_A n : ℕ}
    (hW : RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n)) :
    RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n) := by
  refine ramWidthOK_mono ?_ le_rfl hW; unfold cliAddrBudget cliTimeAdapted modelAddrBudget; dsimp only; omega

/-- **Parametric Stage-1 Flat 3-Stage CLI Clause-2 Handshake Closer (`flatLink_cli_clause2_of_stage1`).** -/
theorem flatLink_cli_clause2_of_stage1
    (S : Setup) (ℓ : ℕ) (hS : SetupFits32 S)
    (X : UnreachedPqxdhPrimitives)
    (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (δ_kem : ℝ≥0∞) (hKem : KemDeltaCorrect (modelPrims X realPEParams) δ_kem)
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hqs : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (w n T_A D_A : ℕ) (hWin : RAMWordWindow w) (hnMin : cliWireMin ≤ n) (hnMax : n ≤ ramWireMax)
    (hW : RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n))
    (hFitDA : Fits w (ramLinkFactor * D_A))
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hBh : TargetAdvPerInstanceBounded B_A b qStart qs)
    (hFitIOBA : AllGameQueriesFit (sessionIOBound ℓ qep n) B_A)
    (hFitKiBA : AllBhKiQueriesFit S ℓ n B_A)
    (hStage1 :
      ∀ {slotWords : ℕ}, BankGeom w slotWords →
        wordsFor w (sessionIOBound ℓ qep n) ≤ slotWords →
        wordsFor w (n + sessionGameAnsBound ℓ qep n + 1) ≤ slotWords →
        ∃ (r_A : ℕ) (initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop)
          (g_ad : OracleComp (unifSpec + (MPrimGA ℓ X25519Pt + BhGA S ℓ)) Bool),
          natFieldBits r_A ≤ D_A ∧
          (∀ m r, (∀ a < 4 * bankSz w, m a = 0) → (∀ k, r k = 0) → initP0 m r) ∧
          (∀ {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ}, initP0 m₁ r₁ →
            (∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a) →
            (∀ k, r₂ k = r₁ k) → initP0 m₂ r₂) ∧
          IsQueryBoundP
            (simulateQ (restrictAnsAt (spec := MPrimGA ℓ X25519Pt + BhGA S ℓ)
                (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))) g_ad)
            (fun q => q matches .inr (.inl _)) 0 ∧
          (∀ (X' : UnreachedPqxdhPrimitives),
            CryptoWellFormedPrimitivesδ (modelPrims X' realPEParams) →
            let MP' := cliModelPrimsA ℓ (modelPrims X' realPEParams)
            deqOnAnsPred (spec := BhG S ℓ) (bhGoodAns w S ℓ) B_A
              (simulateQ (simMPrimAdv ℓ X25519Pt MP' (BhGA S ℓ)) g_ad)) ∧
          ∀ {ιOut : Type} {spec_out : OracleSpec ιOut}
            [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
            {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
            (PE : KiPrimEnv ℓ X25519Pt spec_out ansOut mode clsP),
            ∃ sub_ad : KiInnerSub (G := BhGA S ℓ) PE (bhAnsBudgetTight S ℓ) (sessionIOBound ℓ qep n)
                (fun _ => True) Unit r_A w slotWords initP0 1,
              sub_ad.comp () = g_ad ∧ sub_ad.aInLen = 0 ∧ sub_ad.numCallers = 3 ∧
              sub_ad.codeLen ≤ 15 * D_A + 4100000 ∧
              natFieldBits r_A + sub_ad.instrBitsBound ≤ 512 * D_A + 354500000 ∧
              sub_ad.timeBudget ≤ cliTimeAdapted S ℓ qep b qStart qs T_A n) :
    let P := modelPrims X realPEParams
    let MP := cliModelPrimsA ℓ P
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let b_ki := keyIndReductionBudget S qStart b
    let T_prim := 3 * pqxdhTimeH S b_ki b_ki.q_ro (cliTimeKi S ℓ qep b qStart qs T_A n) (n + 2 ^ 18)
    let cAdvK := cliAdvKMPrimCap S ℓ qep b qStart qs
    let Re := redsHalted (Pt := X25519Pt) S ℓ P realPEParams.C realPEParams.Q.K qep
      x25519DecT x25519EncT b qStart qDR qInst
    (∃ sigNat : GapSigEufCmaAdv,
      (sigNat.Bounded ∧ sigNat.q_sig ≤ 2 * min S.N_spk_tot S.N_recv ∧
        sigNat.q_ddh ≤ gdhQueryBudget S b_ki ∧ sigNat.q_prim ≤ gdhPrimQueryBudget S b_ki + cAdvK) ∧
      GapSigMPrimRAMWithin ℓ X25519Pt MP.sP w T_prim (512 * D_A + 1116982558) cAdvK sigNat ∧
      GapSigMPrimRAMWithin ℓ X25519Pt MP.sP w T_prim (ramLinkFactor * D_A + D_cli_prim_flat) cAdvK sigNat) ∧
    (∃ gdhNat : GapDhWithSignAdv,
      (gdhNat.Bounded ∧ gdhNat.q_ddh ≤ gdhQueryBudget S b_ki ∧
        gdhNat.q_sig ≤ 2 * min S.N_spk_tot S.N_recv ∧ gdhNat.q_prim ≤ gdhPrimQueryBudget S b_ki + cAdvK) ∧
      GapDhMPrimRAMWithin ℓ X25519Pt MP.sP w T_prim (512 * D_A + 1132665094) cAdvK gdhNat ∧
      GapDhMPrimRAMWithin ℓ X25519Pt MP.sP w T_prim (ramLinkFactor * D_A + D_cli_prim_flat) cAdvK gdhNat) ∧
    (∃ shcrNat : KemShCrAdv,
      (shcrNat.Bounded ∧ shcrNat.q_prim ≤ primQueryBudget S b_ki + cAdvK) ∧
      KemShCrMPrimRAMWithin ℓ X25519Pt MP.sP w (2 * T_prim) (1024 * D_A + 1913799868) cAdvK shcrNat ∧
      KemShCrMPrimRAMWithin ℓ X25519Pt MP.sP w (2 * T_prim) (ramLinkFactor * D_A + D_cli_prim_flat) cAdvK shcrNat) ∧
    KeyInd1KeyRoAdvantage S MP.P ⟨Re.kindRed.eval (fun _ => B_A) ()⟩ ≤
      pqxdhKeyIndMPrimInSecBoundδ ℓ X25519Pt S MP b_ki δ_kem w T_prim
        (ramLinkFactor * D_A + D_cli_prim_flat) cAdvK := by
  intro P MP qDR qInst b_ki T_prim cAdvK Re
  let nIO := sessionIOBound ℓ qep n; let qTot := b.q_total + qStart + qDR
  have hPt : ∀ p : X25519Pt, (BitCodec.encode p).length ≤ 512 :=
    let ⟨_, hk, hEq⟩ := x25519Pt_fixed_width; fun p => hEq p ▸ hk
  have ⟨hw64, hw192⟩ := hWin
  have hW_model := cliRAMWidthOK_model_of_addrBudget S ℓ qep b qStart qs w T_A n hW
  obtain ⟨G_geom, hSlotIO, hSlotA, hSlotIn, hSlotN⟩ := bankGeom_of_nIO_ramWidthOK hWin hW_model
  obtain ⟨r_A, initP0, g_ad, hRA_le, hInitP0, hInitP0Pres, hZeroAd, hDeqAd, hSubAdOf⟩ :=
    hStage1 G_geom hSlotIO hSlotA
  have hBh' : BhTargetAdvPerInstanceBounded S B_A b qStart qs :=
    ⟨hBh.1, hBh.2.1, hBh.2.2.1, hBh.2.2.2.1, hBh.2.2.2.2.1,
     hBh.2.2.2.2.2.1, hBh.2.2.2.2.2.2.1, hBh.2.2.2.2.2.2.2.1, hBh.2.2.2.2.2.2.2.2⟩
  obtain ⟨c_R_exec, g_kind, hcExecMin, hQB_k, hFit_k, hMP_k, hAdvEq_k, hSubKindOf⟩ :=
    kiInner_haltedKind S ℓ lawful_x25519Pt x25519Pt_fixed_width hS P realPEParams.C
      realPEParams.Q.K qep x25519DecT x25519EncT x25519Dh x25519EncPt x25519Delta
      hP (modelPrims_spqrOutBounded X realPEParams) (realSessionGroupAndKemOK hℓ)
      b qStart qs hqs w n hWin (by unfold cliWireMin at hnMin; exact hnMin) hnMax
      (model_ramWidthOK_kind_of_addrBudget hW_model) ⟨1, by decide⟩ G_geom hInitP0Pres
      g_ad (15 * D_A + 4100000) (512 * D_A + 354500000 - natFieldBits r_A)
      (cliTimeAdapted S ℓ qep b qStart qs T_A n) 3 le_rfl
      (fun PE => let ⟨s, h1, h2, h3, h4, h5, h6⟩ := hSubAdOf PE; ⟨s, h1, h2, h3, h4, by omega, h6⟩)
      (isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | (_ | _) <;> simp at hq ⊢) hZeroAd)
      hSlotIO B_A hBh' hFitIOBA hFitKiBA (hDeqAd X hP)
  obtain ⟨sub_sd, hCompSD, hAInSD, hCallSD, hCodeSD, hBitsSD, hTimeSD⟩ := hSubKindOf (kiPrimEnv_sigDdh ℓ X25519Pt)
  obtain ⟨sub_sc, hCompSC, hAInSC, hCallSC, hCodeSC, hBitsSC, hTimeSC⟩ := hSubKindOf (kiPrimEnv_shcr ℓ X25519Pt)
  have hSubTimeLe :
      cliTimeAdapted S ℓ qep b qStart qs T_A n +
        3 * (4 * ramTime (modelStepCostMin S ℓ qep b qStart qs) qTot nIO +
          2 ^ 17 * modelStepCostMin S ℓ qep b qStart qs) +
        qTot * (nIO + 21 * w + 160) + b_ki.q_total * kiGameQueryGlue w 7 n + 300 ≤
      3 * cliTimeKi S ℓ qep b qStart qs T_A n + b_ki.q_total * kiGameQueryGlue w 7 n + 300 := by
    have hGlueSum : qTot * (nIO + 21 * w + 160) ≤ linkOverhead qTot nIO := by
      simpa using linkOverhead_of_mul_le (q := qTot) (x := nIO) (a := nIO + 21 * w + 160) (b := 0)
        (by have hRW : cliWireMin = 65536 := rfl; have hN := n_le_sessionIOBound ℓ qep n
            clear * - hRW hN hnMin hw64 hw192; omega)
        (Nat.zero_le _)
    unfold cliTimeKi modelTimeKi; dsimp only [qTot, qDR, nIO] at hGlueSum ⊢; clear * - hGlueSum; omega
  have hcExecAdv : c_R_exec ≤ cAdvK := by
    have h1 : c_R_exec ≤ modelAdvKMPrimCap S ℓ qep b qStart qs := le_trans hcExecMin (Nat.min_le_left _ _)
    unfold cAdvK cliAdvKMPrimCap; dsimp only; omega
  set oa_t : OracleComp (unifSpec + keyIndSpec S) Bool := Re.kindRed.eval (fun _ => B_A) ()
  obtain ⟨⟨sigNat, hSigQ, hSigRAM⟩, ⟨gdhNat, hGdhQ, hGdhRAM⟩, ⟨shcrNat, hShcrQ, hShcrRAM⟩, hComb⟩ :=
    flatLink_clause2_of_kiInner (MP := MP) hPt hS hP (modelPrims_spqrOutBounded X realPEParams)
      δ_kem hKem hWin (by unfold cliWireMin at hnMin; exact hnMin) hnMax
      (ramWidthOK_pqxdh_of_modelAddrBudget hW_model) hcExecAdv
      (cExec_le_bankSz_of_modelW G_geom.pow_eq hW_model hcExecMin)
      ⟨2, by decide⟩ (by decide) G_geom hSlotIn hSlotN hInitP0 g_kind
      ((15 * D_A + 4100000) + 14500000) (512 * D_A + 685500000) 6 le_rfl
      (codeSmall_of_fitDA hw192 (by clear * -; omega) hFitDA)
      hQB_k hFit_k hMP_k
      sub_sd hCompSD hAInSD hCallSD hCodeSD (by omega) (le_trans hTimeSD hSubTimeLe)
      sub_sc hCompSC hAInSC hCallSC hCodeSC (by omega) (le_trans hTimeSC hSubTimeLe)
      oa_t hAdvEq_k
  refine ⟨⟨sigNat, hSigQ, gapSigMPrimRAMWithin_mono_D (by omega) hSigRAM,
      gapSigMPrimRAMWithin_mono_D (by unfold ramLinkFactor D_cli_prim_flat; omega) hSigRAM⟩,
    ⟨gdhNat, hGdhQ, gapDhMPrimRAMWithin_mono_D (by omega) hGdhRAM,
      gapDhMPrimRAMWithin_mono_D (by unfold ramLinkFactor D_cli_prim_flat; omega) hGdhRAM⟩,
    ⟨shcrNat, hShcrQ, kemShCrMPrimRAMWithin_mono_D (by omega) hShcrRAM,
      kemShCrMPrimRAMWithin_mono_D (by unfold ramLinkFactor D_cli_prim_flat; omega) hShcrRAM⟩,
    hComb (ramLinkFactor * D_A + D_cli_prim_flat)
      (by unfold ramLinkFactor D_cli_prim_flat; omega)
      (by unfold ramLinkFactor D_cli_prim_flat; omega)
      (by unfold ramLinkFactor D_cli_prim_flat; omega)⟩

/-- **Deliverable 3 (Clean Headline Form) — Flat 3-Stage CLI Clause-2 Handshake Bound.** -/
theorem flatLink_cli_clause2_keyInd
    (S : Setup) (ℓ : ℕ) (hS : SetupFits32 S)
    (X : UnreachedPqxdhPrimitives)
    (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (δ_kem : ℝ≥0∞) (hKem : KemDeltaCorrect (modelPrims X realPEParams) δ_kem)
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hqs : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (w n T_A D_A : ℕ) (hWin : RAMWordWindow w) (hnMin : cliWireMin ≤ n) (hnMax : n ≤ ramWireMax)
    (hW : RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n))
    (hFitDA : Fits w (ramLinkFactor * D_A))
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA_inst : CliGameAdversaryPerInstanceBounded A b qStart qs)
    (hA_ram : GameAdvRAMWithinBudget (BhCliGA S ℓ) w n (cliGameAnsBudget S ℓ qep) T_A
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) D_A
      (cliGameAdversaryReassoc A)) :
    let P := modelPrims X realPEParams
    let MP := cliModelPrimsA ℓ P
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let b_ki := keyIndReductionBudget S qStart b
    let T_prim := 3 * pqxdhTimeH S b_ki b_ki.q_ro (cliTimeKi S ℓ qep b qStart qs T_A n) (n + 2 ^ 18)
    let cAdvK := cliAdvKMPrimCap S ℓ qep b qStart qs
    let Re := redsHalted (Pt := X25519Pt) S ℓ P realPEParams.C realPEParams.Q.K qep
      x25519DecT x25519EncT b qStart qDR qInst
    KeyInd1KeyRoAdvantage S MP.P ⟨Re.kindRed.eval (fun _ => cliDslBA_hop1 S ℓ b qStart A) ()⟩ ≤
      pqxdhKeyIndMPrimInSecBoundδ ℓ X25519Pt S MP b_ki δ_kem w T_prim
        (ramLinkFactor * D_A + D_cli_prim_flat) cAdvK := by
  have hW_adapt := cli_ramWidthOK_adapt_of_addrBudget hW
  exact (flatLink_cli_clause2_of_stage1 S ℓ hS X hP δ_kem hKem qep hℓ b qStart qs hqs
    w n T_A D_A hWin hnMin hnMax hW hFitDA
    (cliDslBA_hop1 S ℓ b qStart A)
    (cliDslBA_hop1_perInstanceQueryBounds S ℓ A b qStart qs hA_inst).1
    (cliDslBA_hop1_allQueriesFit S ℓ qep n b qStart A hA_ram.2).1
    (allBhKiQueriesFit_cliDslBA_hop1 S ℓ qep n b qStart A hA_ram.2)
    (fun G_geom hSlotIO hSlotA => by
      obtain ⟨r_A, initP0, g_ad, hRA_le, hInitP0, hInitP0Pres, hZeroAd, hDeqAd, hSubAdOf⟩ :=
        kiInner_cliHop1_adapt S hS ℓ qep hℓ b qStart qs w n T_A D_A hWin hW_adapt
          (by unfold Fits ramLinkFactor at hFitDA; unfold Fits; omega)
          G_geom hSlotIO hSlotA A hA_inst hA_ram
      exact ⟨r_A, initP0, g_ad, hRA_le, hInitP0, hInitP0Pres, hZeroAd, hDeqAd, fun PE => by
        obtain ⟨sub_ad, h1, h2, h3, h4, h5, h6⟩ := hSubAdOf PE
        exact ⟨sub_ad, h1, h2, h3, by omega, h5, h6⟩⟩)).2.2.2

end Deliverable3Cli

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInst
