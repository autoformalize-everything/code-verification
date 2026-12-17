/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit -- proof-setup: allow-public-import (statement mentions compTwoOpsInst)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations -- proof-setup: allow-public-import (statement mentions KindFitsStep / KindStepFuel / KindPhasesHaltStep)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr -- proof-setup: allow-public-import (statement mentions compKindQueryCodecSpec17)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepSem -- proof-setup: allow-public-import (statement mentions SetupFits32)
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.Compose
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExprCompileOn
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Touched.Basic
import Computational.Proofs.WordRAM.Compile.Touched.CompGamePhase
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Post
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindV2Core
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrReceiveClosed
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindEarlyHalt
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindFsSem
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Base
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindPhaseBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseWords
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhasesHaltClose
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindReachKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.RamLib.Run
import Computational.Proofs.WordRAM.RamLib.Spec
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# Direct `KindPhasesHaltStep` Closer via `exactX → WCost(XQ) → wtWord` (`AutoCompHaltedKindQFit`)

Untrusted, proofs only (`Computational/Proofs/`). Closes `KindPhasesHaltStep` directly from
`KindFitsStep` and `KindStepFuel` via `exactX → WCost(XQ) → wtWord`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindQFit

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMCfg RAMMacros RAMPhaseCanonQueriesWhere
  RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt ansBudgetSum
  ramRunPhase ramRunWithin runnerIOK stepFuel wordsFor)
open _root_.ReductionDsl (Comp CostedReduction Env Iface Ops Sig Ty atomicPureOps atomicSig
  anyML consumeFirstML findML foldML iterM mapML)
open _root_.SignalPqxdh (KeyIndQuery QueryBudget Setup SetupFits32)
open CryptoVerification.E2E (bhQueryKind)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle mprimAnsBudget sessionIOBound)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs bhGame kindWire modelRAMTime
  modelRAMTimeByKind)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.WordRAM.Compile.CanonQueries (ramPhaseCanonQueriesWhere_mono
  ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso wireQDom_of_compQFit)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (foldML_append_single iterM_succ_right)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode compilePhase phaseFuel phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG run_simulateQ_ansGuard_inl
  run_simulateQ_ansGuard_inr)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen loopX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ansGuard gsupp numRegs wireCoins
  wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InvN LayoutOK)
open Computational.Proofs.WordRAM.Compile.PhaseSim (ramLoad_pc ramLoad_time ramRunWithin_halt)
open Computational.Proofs.WordRAM.Compile.ReSamp (cost_reSampC)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (ExtOKOnT)
open Computational.Proofs.WordRAM.Compile.Touched.CompGamePhase (compHandlePC_touched_where)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (ramPhaseHaltsAt_to_ramPhaseHaltsStepAt)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (CompOKGHT GenOKCFHT)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat
  RAMPhaseMPrimWordsAt bhAnsBudgetTight)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (bhQueryTD_mono)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred compKindQueryCode
  e2eOpRawExt e2eOpSer e2eOpSer_bits mprimAnsBudget_le_e2eOpRawExt)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon (compKindExactBuf
  compKindExactBuf_imp_keyInd compKindExactBuf_imp_qBufWD concreteCompileComp_canonAtL_on)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (compCostAtL)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (KindStepRelCanon
  RAMPhaseMPrimCountAt mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (AllWireQueriesIn activeAnsPred
  compTwoOpsInst exactX_eq_activeAnsPred gsuppFiniteAll_activeAnsPred wireEval_allWireQueriesIn)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPureKindRedSat haltedPureKindRedSat_opSize_le_cap haltedPureKindRedSat_queriesIn_active)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Post (kindAnsOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst (active_finite_of_le_compKindAnsPred
  cStepKK cStepKK_one cStepKK_zero kindF0 kindF1 kindNatRC kindXS phaseFuel_step_le_kindF0 wStepKK
  xb_step_exactX)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindEarlyHalt (GenOKCFClean
  concreteCompileComp_cleanAtL_on phase_clean_wCost ramPhaseHaltsAt_of_clean_wireIso
  wCost_ramRunWithin_of_runIn wCost_ramRunWithin_of_runIn_add)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations (KindFitsStep
  KindPhasesHaltStep KindReachStepOK KindStepFuel kindQBufOK kindSR)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindPhaseBase (Rk_handle_queriesAt_wtC_le
  wtC wtInl wtInl_head wtInl_toQ_le_wtC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt (WCost
  ramMPrimCountAt_of_wCost wCost_map_iff wCost_mono wCost_of_guarded wCost_pure
  wCost_simulateQ_wireIso wireEval_queriesWithinAt)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Base (kindNatRC_compReq_room)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseWords (qBufWD
  ramMPrimWordsAt_of_wCost_canonD)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhasesHaltClose
  (concreteCompileComp_okAtL_onHT kindNatRC_hmax_step_lt_sR kindNatWidthOK_step
   shortAnsNonemptyAt_compKind_any)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst (kindInvN kindQTot kindReach
  kindΔ kindΔ_step_le)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindPhaseBase (ramWordWindow_ge64)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (compKindExtCodeC17_extOKCHaltOn
  compKindQueryCode17_canonOn_exact compKindQueryCode17_cleanOn_wire compKindQueryCodecSpec17)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindPhaseBase (wCost_add
  wordsFor_antitone_w)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (extraTblOfTwoOps
  extraTblOfTwoOps_ok)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compNatFB compNatHB
  compNatTDS compNatTSS compNat_inOK compNat_layoutOK_kind compNat_sR_fits_w
  two_pow_28_le_sessionIOBound)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour ptWidth_eq_and_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose
  (compFullEMF_twoOps_extOKOnT_cap_aEnc compKindWireShortAns
   extraTblOfTwoOps_twoUncoveredInlineOps97_OKT hResp_pair_of_shortAnsAt
   ramPhaseHaltsStepAt_mono_post touched_wireIso)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (atomicE2EOps_one_le_cost compKindBij
  compKindIface compKindIso compKindSampCode e2eActiveTag e2eKeyIndTargetIfaceR e2eKeyIndWireBijR
  hwPos modelRawTbl_postLe60)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (liftC_cost_le122)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compFullEMF compFullEMF_extOKOn_cap
  compOpSizeCap compUnInl_cost)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (compQFit_true shortAnsAt_wireIso_iff)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere supportWhere_subset_support)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.RamLib.Run (ramRunWithin_zero runIn)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt blockAt_append)
open Computational.Proofs.WordRAM.Session.WireTransport (ramRunWithin_transport)

/-! ## §1. Generic `WCost` Algebra & `exactX → WCost(EC.queryX)` -/

section WCostExactX

private abbrev wireAnsOk {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (A : AnsPred I) : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop := fun q a => A q.1 q.2 a

private theorem wCost_mul_left {ι : Type} {spec : OracleSpec ι}
    {Ok : ∀ q : spec.Domain, spec.Range q → Prop} {wt : spec.Domain → ℕ} {α : Type}
    (c : ℕ) (oa : OracleComp (unifSpec + spec) α) :
    ∀ B, WCost Ok wt oa B → WCost Ok (fun q => c * wt q) oa (c * B) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _; simp [WCost]
  | query_bind t _ ih =>
    intro B h; simp only [WCost, construct_query_bind] at h ⊢
    rcases t with u | q
    · exact fun v => ih v B (h v)
    · exact ⟨Nat.mul_le_mul_left c h.1, fun a ha => by rw [← Nat.mul_sub_left_distrib]; exact ih a _ (h.2 a ha)⟩

private theorem wCost_of_mul_left {ι : Type} {spec : OracleSpec ι}
    {Ok : ∀ q : spec.Domain, spec.Range q → Prop} {wt : spec.Domain → ℕ} {α : Type}
    {c : ℕ} (hc : 0 < c) (oa : OracleComp (unifSpec + spec) α) :
    ∀ B, WCost Ok (fun q => c * wt q) oa (c * B) → WCost Ok wt oa B := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _; simp [WCost]
  | query_bind t _ ih =>
    intro B h; simp only [WCost, construct_query_bind] at h ⊢
    rcases t with u | q
    · exact fun v => ih v B (h v)
    · exact ⟨Nat.le_of_mul_le_mul_left h.1 hc, fun a ha =>
        ih a _ (by have h2 := h.2 a ha; rwa [← Nat.mul_sub_left_distrib] at h2)⟩

private theorem wCost_mono_wt_of_allWireQueriesIn {S₀ : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {U : I.Tag → Prop}
    {Ok : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {wt₁ wt₂ : (wireSpec I).Domain → ℕ} (hwt : ∀ g x, U g → wt₁ ⟨g, x⟩ ≤ wt₂ ⟨g, x⟩)
    {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α) :
    AllWireQueriesIn U oa → ∀ B, WCost Ok wt₂ oa B → WCost Ok wt₁ oa B := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _; simp [WCost]
  | query_bind t _ ih =>
    intro hU B h
    simp only [AllWireQueriesIn, WCost, construct_query_bind] at hU h ⊢
    rcases t with u | ⟨g, x⟩
    · exact fun v => ih v (hU v) B (h v)
    · exact ⟨(hwt g x hU.1).trans h.1, fun a ha =>
        wCost_mono (ih a (hU.2 a) _ (h.2 a ha)) (by have := hwt g x hU.1; omega)⟩

private theorem wCost_of_activeAnsPred {S₀ : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {U : I.Tag → Prop} (A : AnsPred I)
    {wt : (wireSpec I).Domain → ℕ} {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α) :
    AllWireQueriesIn U oa → ∀ B, WCost (wireAnsOk (activeAnsPred U A)) wt oa B →
      WCost (wireAnsOk A) wt oa B := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _; simp [WCost]
  | query_bind t _ ih =>
    intro hU B h
    simp only [AllWireQueriesIn, WCost, construct_query_bind] at hU h ⊢
    rcases t with u | ⟨g, x⟩
    · exact fun v => ih v (hU v) B (h v)
    · exact ⟨h.1, fun a ha => ih a (hU.2 a) _ (h.2 a ⟨hU.1, ha⟩)⟩

open Classical in
private theorem mem_gsupp_of_mem_supportWhere {S₀ : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α)
    {a : α} (ha : a ∈ supportWhere (wireAnsOk A) oa) : a ∈ gsupp I A oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp only [supportWhere, construct_pure, Set.mem_singleton_iff] at ha; subst ha; simp [gsupp]
  | query_bind t _ ih =>
    rcases t with u | ⟨g, x⟩
    · simp only [supportWhere, construct_query_bind, Set.mem_iUnion] at ha
      obtain ⟨v, hv⟩ := ha; have ihv := ih v hv
      simp only [gsupp, Set.mem_ofPred_eq] at ihv ⊢
      rw [run_simulateQ_ansGuard_inl, mem_support_bind_iff]; exact ⟨v, by simp, ihv⟩
    · simp only [supportWhere, construct_query_bind, Set.mem_iUnion, exists_prop] at ha
      obtain ⟨y, hy, hv⟩ := ha; have hy' : A g x y := hy; have ihy := ih y hv
      simp only [gsupp, Set.mem_ofPred_eq] at ihy ⊢
      rw [run_simulateQ_ansGuard_inr, mem_support_bind_iff]; exact ⟨y, by simp, by simpa [hy'] using ihy⟩

private theorem wCost_bind_add_where {ι : Type} {spec : OracleSpec ι}
    {Ok : ∀ q : spec.Domain, spec.Range q → Prop} {wt : spec.Domain → ℕ} {α β : Type}
    {oa : OracleComp (unifSpec + spec) α} {ob : α → OracleComp (unifSpec + spec) β} {B₁ B₂ : ℕ}
    (h1 : WCost Ok wt oa B₁) (h2 : ∀ a ∈ supportWhere Ok oa, WCost Ok wt (ob a) B₂) :
    WCost Ok wt (oa >>= ob) (B₁ + B₂) := by
  induction oa using OracleComp.inductionOn generalizing B₁ with
  | pure x => simpa only [pure_bind] using wCost_mono (h2 x (by simp [supportWhere])) (Nat.le_add_left B₂ B₁)
  | query_bind t _ ih =>
    rw [bind_assoc]; simp only [WCost, construct_query_bind] at h1 ⊢
    rcases t with u | q
    · exact fun v => ih v (h1 v) fun a ha => h2 a (by simp only [supportWhere, construct_query_bind, Set.mem_iUnion]; exact ⟨v, ha⟩)
    · refine ⟨by omega, fun y hy => ?_⟩
      rw [show B₁ + B₂ - wt q = (B₁ - wt q) + B₂ by have := h1.1; omega]
      exact ih y (h1.2 y hy) fun a ha => h2 a (by simp only [supportWhere, construct_query_bind, Set.mem_iUnion]; exact ⟨y, hy, ha⟩)

private theorem wCost_coins_zero {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {Ok : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {wt : (wireSpec I).Domain → ℕ} {α : Type} (oa : OracleComp unifSpec α) (B : ℕ) :
    WCost Ok wt (simulateQ (wireCoins I) oa) B := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [WCost]
  | query_bind u mx ih =>
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, wireCoins]
    change WCost Ok wt (liftM ((unifSpec + wireSpec I).query (.inl u)) >>= fun x => simulateQ (wireCoins I) (mx x)) B
    simp only [WCost, construct_query_bind]; exact fun v => ih v

private theorem wCost_iterM {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {A : AnsPred I} {wt : (wireSpec I).Domain → ℕ} {α : Type}
    (step : α → OracleComp (unifSpec + wireSpec I) α) (a₀ : α) (M : ℕ) :
    ∀ k, (∀ j < k, ∀ a ∈ gsupp I A (iterM step j a₀), WCost (wireAnsOk A) wt (step a) M) →
      WCost (wireAnsOk A) wt (iterM step k a₀) (k * M)
  | 0, _ => by simp [iterM, WCost]
  | k + 1, h => by
    rw [iterM_succ_right]
    simpa [Nat.succ_mul] using wCost_bind_add_where
      (wCost_iterM step a₀ M k fun j hj => h j (Nat.lt_succ_of_lt hj))
      fun a ha => h k (Nat.lt_succ_self k) a (mem_gsupp_of_mem_supportWhere A _ ha)

private theorem wCost_findML {ι : Type} {spec : OracleSpec ι}
    {Ok : ∀ q : spec.Domain, spec.Range q → Prop} {wt : spec.Domain → ℕ} {α : Type}
    (p : α → OracleComp (unifSpec + spec) Bool) (g : α → ℕ) :
    ∀ xs : List α, (∀ x ∈ xs, WCost Ok wt (p x) (g x)) → WCost Ok wt (findML p xs) (xs.map g).sum
  | [], _ => by simp [findML, WCost]
  | x :: xs, h => by
    simp only [findML, List.map_cons, List.sum_cons]
    refine wCost_bind_add_where (h x (by simp)) fun b _ => ?_
    cases b
    · exact wCost_findML p g xs fun y hy => h y (by simp [hy])
    · exact wCost_pure (some x) _

private theorem wCost_anyML {ι : Type} {spec : OracleSpec ι}
    {Ok : ∀ q : spec.Domain, spec.Range q → Prop} {wt : spec.Domain → ℕ} {α : Type}
    (p : α → OracleComp (unifSpec + spec) Bool) (g : α → ℕ) :
    ∀ xs : List α, (∀ x ∈ xs, WCost Ok wt (p x) (g x)) → WCost Ok wt (anyML p xs) (xs.map g).sum
  | [], _ => by simp [anyML, WCost]
  | x :: xs, h => by
    simp only [anyML, List.map_cons, List.sum_cons]
    refine wCost_bind_add_where (h x (by simp)) fun b _ => ?_
    cases b
    · exact wCost_anyML p g xs fun y hy => h y (by simp [hy])
    · exact wCost_pure true _

private theorem wCost_mapML {ι : Type} {spec : OracleSpec ι}
    {Ok : ∀ q : spec.Domain, spec.Range q → Prop} {wt : spec.Domain → ℕ} {α β : Type}
    (f : α → OracleComp (unifSpec + spec) β) (g : α → ℕ) :
    ∀ xs : List α, (∀ x ∈ xs, WCost Ok wt (f x) (g x)) → WCost Ok wt (mapML f xs) (xs.map g).sum
  | [], _ => by simp [mapML, WCost]
  | x :: xs, h => by
    simp only [mapML, List.map_cons, List.sum_cons]
    refine wCost_bind_add_where (h x (by simp)) fun _ _ => ?_
    simpa only [Nat.add_zero] using
      wCost_bind_add_where (wCost_mapML f g xs fun z hz => h z (by simp [hz])) fun _ _ => wCost_pure _ 0

private theorem wCost_consumeFirstML {ι : Type} {spec : OracleSpec ι}
    {Ok : ∀ q : spec.Domain, spec.Range q → Prop} {wt : spec.Domain → ℕ} {α : Type}
    (p : α → OracleComp (unifSpec + spec) Bool) (mk : α → α) (g : α → ℕ) :
    ∀ xs : List α, (∀ x ∈ xs, WCost Ok wt (p x) (g x)) →
      WCost Ok wt (consumeFirstML p mk xs) (xs.map g).sum
  | [], _ => by simp [consumeFirstML, WCost]
  | x :: xs, h => by
    simp only [consumeFirstML, List.map_cons, List.sum_cons]
    refine wCost_bind_add_where (h x (by simp)) fun b _ => ?_
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      simpa only [Nat.add_zero] using wCost_bind_add_where
        (wCost_consumeFirstML p mk g xs fun y hy => h y (by simp [hy])) fun _ _ => wCost_pure _ 0
    · simp only [↓reduceIte]; exact wCost_pure _ _

private theorem wCost_foldML_take {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {A : AnsPred I} {wt : (wireSpec I).Domain → ℕ} {α β : Type}
    (f : α → β → OracleComp (unifSpec + wireSpec I) β) (z : β) (xs : List α) (K M : ℕ) :
    ∀ j ≤ min K xs.length,
      (∀ k < K, ∀ x ∈ xs.take K, ∀ acc ∈ gsupp I A (foldML f z (xs.take k)),
        WCost (wireAnsOk A) wt (f x acc) M) →
      WCost (wireAnsOk A) wt (foldML f z (xs.take j)) (j * M)
  | 0, _, _ => by simp [foldML, WCost]
  | j + 1, hj, h => by
    rw [List.take_succ_eq_append_getElem (by omega), foldML_append_single]
    have hmem : xs[j] ∈ xs.take K := by
      have : xs[j] = (xs.take K)[j]'(by simp; omega) := by simp [List.getElem_take]
      rw [this]; exact List.getElem_mem _
    simpa [Nat.succ_mul] using wCost_bind_add_where (wCost_foldML_take f z xs K M j (by omega) h)
      fun acc hacc => h j (by omega) xs[j] hmem acc (mem_gsupp_of_mem_supportWhere A _ hacc)

/-- `exactX` dominates the per-path `WCost` of `EC.queryX` under finite guarded supports. -/
private theorem exactX_wCost_XQ {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (hfin : GsuppFiniteAll I A) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ),
      WCost (wireAnsOk A) (fun q => EC.queryX q.1 q.2) (wireEval cm ρ) (exactX A E EC cm ρ)
  | _, _, .ret _, _ => by simp [wireEval, WCost]
  | _, _, .bind c k, ρ => by
    simp only [wireEval, exactX]
    refine wCost_bind_add_where (exactX_wCost_XQ A E EC hfin c ρ) fun x hx =>
      wCost_mono (exactX_wCost_XQ A E EC hfin k (.cons x ρ))
        (le_csSup ((hfin (wireEval c ρ)).image (fun x => exactX A E EC k (.cons x ρ))).bddAbove
          ⟨x, mem_gsupp_of_mem_supportWhere A _ hx, rfl⟩)
  | _, _, .ite _ c d, ρ => by
    simp only [wireEval, exactX]; split
    · exact wCost_mono (exactX_wCost_XQ A E EC hfin c ρ) (Nat.le_add_left _ _)
    · exact wCost_mono (exactX_wCost_XQ A E EC hfin d ρ) (Nat.le_add_left _ _)
  | _, _, .caseOpt e n s, ρ => by
    simp only [wireEval, exactX]; cases e.eval ρ with
    | none => exact wCost_mono (exactX_wCost_XQ A E EC hfin n ρ) (Nat.le_add_left _ _)
    | some v => exact wCost_mono (exactX_wCost_XQ A E EC hfin s (.cons v ρ)) (Nat.le_add_left _ _)
  | _, _, .caseSum e l r, ρ => by
    simp only [wireEval, exactX]; cases e.eval ρ with
    | inl a => exact wCost_mono (exactX_wCost_XQ A E EC hfin l (.cons a ρ)) (Nat.le_add_left _ _)
    | inr b => exact wCost_mono (exactX_wCost_XQ A E EC hfin r (.cons b ρ)) (Nat.le_add_left _ _)
  | _, _, .sample _ _, _ => by simp only [wireEval]; exact wCost_coins_zero _ _
  | _, _, .query g e, ρ => by
    simp only [wireEval, exactX]
    change WCost (wireAnsOk A) (fun q => EC.queryX q.1 q.2)
      (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, e.eval ρ⟩)) >>= pure) _
    simp only [WCost, construct_query_bind]; exact ⟨Nat.le_add_left _ _, fun _ _ => trivial⟩
  | _, _, .iter n e body, ρ => by
    simp only [wireEval, exactX]
    let M := sSup {v | ∃ k < n, ∃ a ∈ gsupp I A
      (iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)), v = exactX A E EC body (.cons a ρ)}
    have hbdd : BddAbove {v | ∃ k < n, ∃ a ∈ gsupp I A
        (iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)), v = exactX A E EC body (.cons a ρ)} :=
      ((Set.finite_Iio n).biUnion fun k _ => (hfin _).image _).bddAbove.mono
        (by rintro v ⟨k, hk, a, ha, rfl⟩; exact Set.mem_biUnion (x := k) hk ⟨a, ha, rfl⟩)
    exact wCost_mono (wCost_iterM (A := A) (wt := fun q => EC.queryX q.1 q.2)
      (fun a => wireEval body (.cons a ρ)) (e.eval ρ) M n fun j hj a ha =>
        wCost_mono (exactX_wCost_XQ A E EC hfin body (.cons a ρ)) (le_csSup hbdd ⟨j, hj, a, ha, rfl⟩))
      (Nat.le_add_left _ _)
  | _, _, .findM _ _ p, ρ => by
    simp only [wireEval, exactX, loopX]
    exact wCost_mono (wCost_findML _ _ _ fun x _ => exactX_wCost_XQ A E EC hfin p (.cons x ρ)) (Nat.le_add_left _ _)
  | _, _, .anyM _ _ p, ρ => by
    simp only [wireEval, exactX, loopX]
    exact wCost_mono (wCost_anyML _ _ _ fun x _ => exactX_wCost_XQ A E EC hfin p (.cons x ρ)) (Nat.le_add_left _ _)
  | _, _, .mapM _ _ f, ρ => by
    simp only [wireEval, exactX, loopX]
    exact wCost_mono (wCost_mapML _ _ _ fun x _ => exactX_wCost_XQ A E EC hfin f (.cons x ρ)) (Nat.le_add_left _ _)
  | _, _, .consumeFirstM _ _ p _, ρ => by
    simp only [wireEval, exactX, loopX]
    exact wCost_mono (wCost_consumeFirstML _ _ _ _ fun x _ =>
      wCost_mono (exactX_wCost_XQ A E EC hfin p (.cons x ρ)) (Nat.le_add_right _ _)) (Nat.le_add_left _ _)
  | _, _, .foldM K l z f, ρ => by
    simp only [wireEval, exactX]
    let M := sSup {v | ∃ k < K, ∃ x ∈ (l.eval ρ).take K,
      ∃ acc ∈ gsupp I A (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
        (z.eval ρ) ((l.eval ρ).take k)), v = exactX A E EC f (.cons x (.cons acc ρ))}
    have hbdd : BddAbove {v | ∃ k < K, ∃ x ∈ (l.eval ρ).take K,
        ∃ acc ∈ gsupp I A (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
          (z.eval ρ) ((l.eval ρ).take k)), v = exactX A E EC f (.cons x (.cons acc ρ))} :=
      ((Set.finite_Iio K).biUnion fun k _ => (List.finite_toSet _).biUnion fun x _ =>
        (hfin _).image _).bddAbove.mono
        (by rintro v ⟨k, hk, x, hx, acc, ha, rfl⟩
            exact Set.mem_biUnion (x := k) hk (Set.mem_biUnion (x := x) hx ⟨acc, ha, rfl⟩))
    have hfold := wCost_foldML_take (A := A) (wt := fun q => EC.queryX q.1 q.2)
      (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) (l.eval ρ) K M
      (min K (l.eval ρ).length) le_rfl fun k hk x hx acc ha =>
        wCost_mono (exactX_wCost_XQ A E EC hfin f (.cons x (.cons acc ρ)))
          (le_csSup hbdd ⟨k, hk, x, hx, acc, ha, rfl⟩)
    rw [show (l.eval ρ).take (min K (l.eval ρ).length) = (l.eval ρ).take K by
      by_cases hle : K ≤ (l.eval ρ).length
      · simp [Nat.min_eq_left hle]
      · rw [Nat.min_eq_right (by omega), List.take_length, List.take_of_length_le (by omega)]] at hfold
    exact wCost_mono hfold ((Nat.mul_le_mul_right M (Nat.min_le_left _ _)).trans (Nat.le_add_left _ _))

private theorem exactX_wCost_XQ_on {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {U : I.Tag → Prop} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (hA : ∀ g, U g → ∀ x, { y | A g x y }.Finite)
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ) (hU : QueriesIn U cm) :
    WCost (wireAnsOk A) (fun q => EC.queryX q.1 q.2) (wireEval cm ρ) (exactX A E EC cm ρ) := by
  rw [exactX_eq_activeAnsPred A E EC cm ρ hU]
  exact wCost_of_activeAnsPred A _ (wireEval_allWireQueriesIn cm ρ hU) _
    (exactX_wCost_XQ (activeAnsPred U A) E EC (gsuppFiniteAll_activeAnsPred hA) cm ρ)

end WCostExactX

/-! ## §2. Domain-Aware `phase_clean_wCost_dom` -/

section PhaseCleanWCostDom

open Classical in
private theorem wCost_run_ansGuard {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (Ans : AnsPred I) (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (wt : (wireSpec I).Domain → ℕ) {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α) :
    ∀ B, WCost (wireAnsOk Ans) wt oa B → WCost P wt (simulateQ (ansGuard I Ans) oa).run B := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _; simp [WCost]
  | query_bind t _ ih =>
    intro B h; simp only [WCost, construct_query_bind] at h
    rcases t with u | ⟨g, x⟩
    · rw [run_simulateQ_ansGuard_inl]; simp only [WCost, construct_query_bind]; exact fun v => ih v B (h v)
    · rw [run_simulateQ_ansGuard_inr]; simp only [WCost, construct_query_bind]
      refine ⟨h.1, fun y _ => ?_⟩
      by_cases ha : Ans g x y
      · simp only [ha, ↓reduceIte]; exact ih y _ (h.2 y ha)
      · simp only [ha, ↓reduceIte]; exact wCost_pure none _

private theorem phase_clean_wCost_dom {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool} {Ans : AnsPred I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {g : Gen}
    {lB req tB : ℕ} {F_time : Env Γ → ℕ}
    (hg : GenOKCFClean P w M enc Ans g lB req F_time cm)
    (pc : PhaseCode) (hreq : req ≤ pc.room) (fuel : ℕ)
    (snap : RAMSnapshot numRegs) (bs : List Bool) (ρ : Env Γ)
    (htB : F_time ρ ≤ tB) (hfuel : pc.tPre + tB + pc.tSuf + 1 ≤ fuel)
    {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hds : DesSerOKG I w M enc Ans pc (phaseProg pc (g pc.offs pc.dst pc.pre.length)) lB tB
      snap bs cm ρ m Rel)
    (hfits : compFitsW w enc Ans cm ρ) {wt : (wireSpec I).Domain → ℕ} {B : ℕ}
    (hWE : WCost (wireAnsOk Ans) wt (wireEval cm ρ) B) :
    WCost P wt (ramRunPhase (spec := wireSpec I) w M
      (phaseProg pc (g pc.offs pc.dst pc.pre.length)) fuel snap bs) B := by
  obtain ⟨hl, time, htb, ok⟩ := hg
  let Pprog := phaseProg pc (g pc.offs pc.dst pc.pre.length)
  have hok := ok Pprog pc.offs pc.dst pc.room pc.pre.length hreq (blockAt_append _ _ _)
  have hlen : (g pc.offs pc.dst pc.pre.length).length = lB := hl _ _ _
  have htm : time ρ ≤ tB := (htb ρ).trans htB
  obtain ⟨c0, tP, tS, _, gP, gS, hb, PreS, hload, htP, htS, hP, hpre, hS, hsuf⟩ := hds
  obtain ⟨F, hAG, hEqA, hJ⟩ := hok.1 ρ hb
  have hhalt : Pprog[pc.pre.length + lB + pc.suf.length]? = some (.halt pc.ptr pc.len) := by
    simp only [Pprog, phaseProg, List.append_assoc]
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega)]
    simp [hlen, show pc.pre.length + lB + pc.suf.length - pc.pre.length - lB - pc.suf.length = 0 by omega]
  have hc0_pc : c0.pc = 0 := ramLoad_pc hload
  have hc0_t : c0.time = 0 := ramLoad_time hload
  have hpP := hP.post c0 ⟨hc0_pc, rfl⟩ (gP c0) (by simp)
  have hgP_pc : (gP c0).pc = pc.pre.length := by have := hpP.1.1; omega
  have hpre_tm : FramePre w enc ρ pc.offs hb pc.dst pc.room (time ρ) (gP c0) :=
    Computational.Proofs.WordRAM.Compile.Compose.FramePre.mono_head hpre htm
  have hW_F : WCost P wt (F (gP c0)) B := by
    rw [← hAG (gP c0), ← wCost_map_iff (Option.map Prod.fst), hEqA (gP c0)]
    exact wCost_run_ansGuard Ans P wt (wireEval cm ρ) B hWE
  have hRunBody : runIn (spec := wireSpec I) w M Pprog pc.pre.length (pc.pre.length + lB) fuel (gP c0) =
      Option.map Prod.snd <$> F (gP c0) := hJ.run (gP c0) hgP_pc ⟨hpre_tm, hfits⟩ fuel (by omega)
  have hP0_run : runIn (spec := wireSpec I) w M Pprog 0 pc.pre.length fuel c0 = pure (some (gP c0)) := by
    simpa [Nat.zero_add] using hP.run c0 ⟨hc0_pc, rfl⟩ fuel (by omega)
  unfold ramRunPhase; rw [hload]
  simpa only [Nat.zero_add] using wCost_ramRunWithin_of_runIn_add P wt w M Pprog 0 pc.pre.length
    fuel fuel c0 0 B (by rw [hP0_run]; exact wCost_pure _ 0) fun c₁ hc₁ F' => by
      have hc₁_raw := supportWhere_subset_support P _ hc₁
      rw [hP0_run, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc₁_raw; subst hc₁_raw
      refine wCost_ramRunWithin_of_runIn P wt w M Pprog pc.pre.length (pc.pre.length + lB) fuel F'
        (gP c0) B (by rw [hRunBody, wCost_map_iff]; exact hW_F) fun c₂ hc₂ F'' => ?_
      have hc₂_raw := supportWhere_subset_support P _ hc₂
      rw [hRunBody, support_map] at hc₂_raw
      obtain ⟨_ | ⟨v, c₂'⟩, ho', he⟩ := hc₂_raw
      · cases he
      · obtain rfl := (Option.some.inj he).symm
        obtain ⟨hpc₂, _, hd, hv⟩ := hJ.post (gP c0) hgP_pc ⟨hpre_tm, hfits⟩ v c₂ ho'
        obtain ⟨hPreS, hFitH, _, -⟩ := hsuf (time ρ) htm v c₂ hpc₂ hd hv
        refine wCost_ramRunWithin_of_runIn P wt w M Pprog (pc.pre.length + lB)
          (pc.pre.length + lB + pc.suf.length) fuel F'' c₂ 0
          (by rw [hS.run c₂ ⟨hpc₂, hPreS⟩ fuel (by omega)]; exact wCost_pure _ 0) fun c₃ hc₃ F''' => ?_
        have hc₃_raw := supportWhere_subset_support P _ hc₃
        rw [hS.run c₂ ⟨hpc₂, hPreS⟩ fuel (by omega), support_pure, Set.mem_singleton_iff,
          Option.some.injEq] at hc₃_raw; subst hc₃_raw
        have hpS := hS.post c₂ ⟨hpc₂, hPreS⟩ (gS c₂) (by simp)
        cases F''' with
        | zero => rw [ramRunWithin_zero]; exact wCost_pure none 0
        | succ F'''' =>
          rw [ramRunWithin_halt w M Pprog fuel (gS c₂) pc.ptr pc.len
            (by rw [hpS.1.1]; exact hhalt) hFitH (by omega) F'''']
          exact wCost_pure _ 0

end PhaseCleanWCostDom

/-! ## §3. `XQ → wtWord` Pointwise Bound & Fuel-to-Word Budget Arithmetic -/

section XQToWords

/-- Exact I/O word weight on `MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S` (`0` on `KeyInd` queries). -/
private def wtWord (S : Setup) (ℓ w : ℕ) {Pt : Type} [BitCodec Pt] :
    (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S).Domain → ℕ
  | .inl mq =>
      wordsFor w (BitCodec.encode (.inl mq : (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S).Domain)).length +
      wordsFor w ((BitCodec.encode (.inl mq : (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S).Domain)).length +
        ansBudgetSum (W₁ := MPrimGA ℓ Pt) (W₂ := SignalPqxdh.keyIndSpec S) (mprimAnsBudget ℓ)
          (fun _ : KeyIndQuery S => 2 ^ 20) (.inl mq))
  | .inr _ => 0

private theorem sixtyfour_mul_wordsFor_le {w m : ℕ} (hw64 : 64 ≤ w) :
    64 * wordsFor w m ≤ m + 63 := by
  have h1 : wordsFor w m ≤ wordsFor 64 m := wordsFor_antitone_w (by omega) hw64 m
  have h2 : wordsFor 64 m = (m + 63) / 64 := by simp [wordsFor]
  omega

/-- For every active tag `g` (`64 ≤ w`), `64 * wtWord (toQ g x) ≤ XQ g x + 128 * wtC g`. -/
private theorem sixtyfour_mul_wtWord_le_XQ_add_wtC {S : Setup} {ℓ w cap : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    (g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote) (hg : e2eActiveTag g) :
    64 * wtWord S ℓ (Pt := Pt) w ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ g x) ≤
      (compKindQueryCode S ℓ Pt MP w (hwPos hWin) (hwFour hWin) cap).XQ g x + 128 * wtC g := by
  have hw64 : 64 ≤ w := (ramWordWindow_ge64 hWin).1
  rcases g with (⟨o, ho⟩ | (s | gK)) | _
  · have hnh : Inst2.isNonHmacE2EOp o = true := hg
    let J := e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)
    let BJ := e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)
    set S0 := e2eOpSer MP J w o ho hnh
    set q := (compKindBij S ℓ Pt MP w (hwPos hWin)).toQ (.inl (.inl ⟨o, ho⟩)) x
    have htime : (BitCodec.encode q).length ≤ S0.2.time x :=
      (congrArg List.length (e2eOpSer_bits MP J BJ w o ho hnh x)).symm.trans_le (S0.2.bits_le_time x)
    have hExt : ansBudgetSum (W₁ := MPrimGA ℓ Pt) (W₂ := SignalPqxdh.keyIndSpec S) (mprimAnsBudget ℓ)
        (fun _ : KeyIndQuery S => 2 ^ 20) q ≤ e2eOpRawExt ℓ o (BitCodec.encode q).length :=
      mprimAnsBudget_le_e2eOpRawExt MP J BJ o ho x (bW := fun _ : KeyIndQuery S => 2 ^ 20)
    have hXQ_ge : 2 * (5 + S0.2.time x + 5) + ((BitCodec.encode q).length +
        e2eOpRawExt ℓ o (BitCodec.encode q).length) + e2eOpRawExt ℓ o (BitCodec.encode q).length ≤
        (compKindQueryCode S ℓ Pt MP w (hwPos hWin) (hwFour hWin) cap).XQ (.inl (.inl ⟨o, ho⟩)) x := by
      dsimp only [compKindQueryCode]; simp only [hnh, ↓reduceDIte]
      split_ifs <;>
        (change _ ≤ S0.1 + 2 * (5 + S0.2.time x + 5) + ((BitCodec.encode q).length +
          e2eOpRawExt ℓ o (BitCodec.encode q).length) + e2eOpRawExt ℓ o (BitCodec.encode q).length +
          5 + _ + 14; omega)
    change _ ≤ _ + 128 * 1
    cases hqeq : q with
    | inr _ => simp [wtWord]
    | inl mq =>
      dsimp only [wtWord]; rw [hqeq] at htime hExt hXQ_ge
      have hw1 := sixtyfour_mul_wordsFor_le (m := (BitCodec.encode
        (.inl mq : (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S).Domain)).length) hw64
      have hw2 := sixtyfour_mul_wordsFor_le (m := (BitCodec.encode
        (.inl mq : (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S).Domain)).length +
        ansBudgetSum (W₁ := MPrimGA ℓ Pt) (W₂ := SignalPqxdh.keyIndSpec S) (mprimAnsBudget ℓ)
          (fun _ : KeyIndQuery S => 2 ^ 20) (.inl mq)) hw64
      omega
  · nomatch s
  · cases gK; change 64 * wtWord S ℓ w (.inr _) ≤ _; simp [wtWord]
  · exact hg.elim

private theorem inlR_cost_local {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (Rt : Computational.Proofs.ReductionDsl.OpQuery.RestQ S₀ T)
    {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) :
    (Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR I Rt c).cost = c.cost := by
  induction c <;> simp_all [Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR, Comp.cost,
    Computational.Proofs.ReductionDsl.OpQuery.Iface.addRest]

private theorem stepFuel_arith_k1 (tH C1 nIO qLen w : ℕ) (hw64 : 64 ≤ w)
    (hn28 : 276824064 ≤ nIO) (hq : qLen ≤ nIO)
    (ht : tH ≤ 35 * (122 * C1) + 60500 * C1 + 450 * (nIO + 1) + 1024 * (qLen / w + 1)) :
    tH + 128 * C1 ≤ 64 * (21800 * C1 + 16 * (nIO + 1)) := by
  have := (Nat.div_le_div_right hq).trans (Nat.div_le_div_left hw64 (by decide))
  omega

/-- Fuel-to-word budget bound: `tH + 128 * cStepKK ki ≤ 64 * wStepKK ki` for both kinds `0, 1`. -/
private theorem stepFuel_add_wtC_le_64_wStepKK {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (twoOps : HaltedNativeHolesInst.TwoUncoveredInlineOps ℓ Pt w)
    (qcs : HaltedNativeHolesInst.CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin)
      (sessionIOBound ℓ qep n))
    (gq : (BhGA S ℓ).Domain) (hgq : (BitCodec.encode gq).length ≤ sessionIOBound ℓ qep n) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    stepFuel w (phaseFuel 35 rc.step Rk.handle)
        [kindF0 S ℓ MP qep w n hWin b qStart qs, kindF1 ℓ qep n b] (bhGame S ℓ) gq +
        128 * cStepKK S ℓ MP qep b qStart qs (bhQueryKind gq) ≤
      64 * wStepKK S ℓ MP qep n b qStart qs (bhQueryKind gq) := by
  intro qDR qInst Rk rc
  have hw64 : 64 ≤ w := (ramWordWindow_ge64 hWin).1
  let hSrc := (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
    b qStart qDR qInst).kindRed.handle
  set H := hSrc.cost
  have h122 : Rk.handle.cost ≤ 122 * H := by
    have hEq : Rk.handle.cost = (Computational.Proofs.ReductionDsl.OpQuery.liftC
        (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
        (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt (SignalPqxdh.keyIndSpec S))
        (Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt
          (SignalPqxdh.keyIndSpec S) (mpArgsOfBundle MP))
        (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl
          (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)))
        (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC _ hSrc)).cost :=
      (compUnInl_cost _ _).trans ((compUnInl_cost _ _).trans (inlR_cost_local _ _))
    rw [hEq]
    exact (liftC_cost_le122
      (atomicE2EOps_one_le_cost ℓ (mpArgsOfBundle MP).P (mpArgsOfBundle MP).sp.C
        (mpArgsOfBundle MP).sp.K (mpArgsOfBundle MP).sp.decT (mpArgsOfBundle MP).sp.encT)
      (modelRawTbl_postLe60 ℓ Pt (SignalPqxdh.keyIndSpec S) (mpArgsOfBundle MP)) _).trans
      (Nat.mul_le_mul_left 122 (cost_reSampC (ReSampModelLink.atomicSampFn ℓ Pt w (hwPos hWin)) hSrc).le)
  have htH_le_f0 : stepFuel w (phaseFuel 35 rc.step Rk.handle)
      [kindF0 S ℓ MP qep w n hWin b qStart qs, kindF1 ℓ qep n b] (bhGame S ℓ) gq ≤
      35 * Rk.handle.cost + 60500 * H + 533 * (sessionIOBound ℓ qep n + 1) :=
    (Nat.min_le_left _ _).trans (phaseFuel_step_le_kindF0 S ℓ MP qep w n hWin b qStart qs twoOps qcs)
  have hn28 := two_pow_28_le_sessionIOBound ℓ qep n
  rcases hki : bhQueryKind gq with ⟨k, hk⟩
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · unfold wStepKK
    have hc0 : cStepKK S ℓ MP qep b qStart qs ⟨0, hk⟩ = H := cStepKK_zero S ℓ MP qep b qStart qs
    rw [hc0]; omega
  · unfold wStepKK
    have hc1 : cStepKK S ℓ MP qep b qStart qs ⟨1, hk⟩ =
        min H (2 * ReductionDsl.bits (onlineClampedBudget b).q_total + 1610) :=
      cStepKK_one S ℓ MP qep b qStart qs
    rw [hc1]
    set C1 := 2 * ReductionDsl.bits (onlineClampedBudget b).q_total + 1610
    by_cases hHC : H ≤ C1
    · rw [Nat.min_eq_left hHC]; omega
    · rw [Nat.min_eq_right (by omega)]
      have hkind : (bhGame S ℓ).kind gq = 1 := by show (bhQueryKind gq).val = 1; rw [hki]
      have htH_le_f1 : stepFuel w (phaseFuel 35 rc.step Rk.handle)
          [kindF0 S ℓ MP qep w n hWin b qStart qs, kindF1 ℓ qep n b] (bhGame S ℓ) gq ≤
          35 * (122 * C1) + 60500 * C1 + 450 * (sessionIOBound ℓ qep n + 1) +
            runnerIOK * (((bhGame S ℓ).encQ gq).length / w + 1) := by
        simpa only [stepFuel, hkind, List.getD_cons_succ, List.getD_cons_zero, kindF1, C1] using
          Nat.min_le_right (phaseFuel 35 rc.step Rk.handle)
            ([kindF0 S ℓ MP qep w n hWin b qStart qs, kindF1 ℓ qep n b].getD ((bhGame S ℓ).kind gq)
              (phaseFuel 35 rc.step Rk.handle) + runnerIOK * (((bhGame S ℓ).encQ gq).length / w + 1))
      have h28 : 276824064 ≤ sessionIOBound ℓ qep n := by
        have : (2 : ℕ) ^ 28 + 2 ^ 23 = 276824064 := by norm_num
        omega
      exact stepFuel_arith_k1 _ C1 (sessionIOBound ℓ qep n) (BitCodec.encode gq).length w hw64 h28 hgq htH_le_f1

end XQToWords

/-! ## §4. Shared `kindReachStepOK_of_hA17` & Direct `KindPhasesHaltStep` Closer -/

section CloseStep17

private local instance compKindPairCodec {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w} :
    BitCodec (Σ q : (Σ g : (compKindIface S ℓ Pt MP w hw).Tag,
      ((compKindIface S ℓ Pt MP w hw).dom g).denote),
      (wireSpec (compKindIface S ℓ Pt MP w hw)).Range q) :=
  (compKindBij S ℓ Pt MP w hw).pairCodec

private theorem compilePhase_compOKGHT_of_genOKCFHT
    {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I} (pc : PhaseCode)
    {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {F : Env Γ → ℕ}
    (hg : GenOKCFHT P w M enc A (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) F cm)
    (hroom : compReq E EC cm ≤ pc.room) :
    (compileComp w E EC cm pc.offs pc.dst pc.pre.length).length = compLen E EC cm ∧
    ∃ time : Env Γ → ℕ, (∀ ρ, time ρ ≤ F ρ) ∧
      CompOKGHT P w M enc A (compilePhase w E EC pc cm) pc.pre.length (compLen E EC cm) cm
        pc.offs pc.dst pc.room time := by
  obtain ⟨hlen, time, htime, hok⟩ := hg
  exact ⟨hlen pc.offs pc.dst pc.pre.length, time, htime,
    hok (compilePhase w E EC pc cm) pc.offs pc.dst pc.room pc.pre.length hroom
      (blockAt_append pc.pre _ (pc.suf ++ [.halt pc.ptr pc.len]))⟩

section
attribute [local irreducible] wireEval gsupp

/-- Shared handle-step reachability closer at `qcs.A = compKindAnsPred (2 ^ 17)`. -/
theorem kindReachStepOK_of_hA17 {Pt : Type} [Zero Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (qcs : HaltedNativeHolesInst.CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin)
      (sessionIOBound ℓ qep n))
    (hS : SetupFits32 S) (hq144 : kindQTot b qStart qs ≤ 2 ^ 144)
    (hA17 : qcs.A = compKindAnsPred S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (2 ^ 17))
    (hAR : HaltedKindP6Obligations.KindStepAnsReachSem S ℓ MP qep w n hWin b qStart qs) :
    KindReachStepOK S ℓ MP qep w n hWin b qStart qs qcs := by
  let nIO := sessionIOBound ℓ qep n
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := kindQTot b qStart qs
  have hStepSem := HaltedKindP6Obligations.kindStepSem_of_ansReach S ℓ MP qep w n hWin b qStart qs hAR
  have hStepAns := HaltedKindP6Obligations.kindStepAnsSem_of_ansReach S ℓ MP qep w n hWin b qStart qs hAR
  have hStepShp := AutoCompHaltedKindP6Base.kindStepShp_of_parts S ℓ MP qep w n hWin b qStart qs hq144 hStepSem
  have hShp : HaltedKindP6Obligations.KindReachStepShp S ℓ MP qep w n hWin b qStart qs qcs := by
    dsimp only [HaltedKindP6Obligations.KindReachStepShp]; rw [hA17]; intro m
    exact AutoCompHaltedKindP6Post.kindHandleShpNF (cap := 2 ^ 17)
      (HaltedKindP6Obligations.p6SmStep S ℓ MP) nIO b (onlineClampedBudget b)
      (onlineClampedBudget b) qStart qInst qep qTot m (HaltedKindP6Obligations.kindQh S ℓ qep w n)
      le_rfl (AutoCompHaltedKindP6Base.hQki_e2eTargetGameCodecSat (S := S) (ℓ := ℓ) (Pt := Pt) (w := w) nIO)
      (fun ρ hm hR hq hr => CompRegimeKindReachKCOK.kindReach_mirror_holds hS (mpArgsOfBundle MP) b qStart qTot m ρ hm hR hq hr)
      (fun Γ' => CompRegimeKindFsSem.finishStart_shp_le_closed (cap := 2 ^ 17)
        (MP := mpArgsOfBundle MP) hWin hS nIO b (onlineClampedBudget b) qStart qTot m Γ')
      (hStepShp m)
  have hSem : HaltedKindP6Obligations.KindReachStepSem S ℓ MP qep w n hWin b qStart qs qcs := by
    dsimp only [HaltedKindP6Obligations.KindReachStepSem]; rw [hA17]; intro m
    exact CompRegimeKindV2Core.kindHandleSemNF (cap := 2 ^ 17)
      (HaltedKindP6Obligations.p6SmStep S ℓ MP) b (onlineClampedBudget b)
      (onlineClampedBudget b) qStart qInst qep qTot m (HaltedKindP6Obligations.kindQh S ℓ qep w n)
      le_rfl (CompRegimeKindFsSem.finishStart_sem (cap := 2 ^ 17) (MP := mpArgsOfBundle MP) hWin hq144)
      (hStepSem m) (hStepAns m)
  have hGs : CompRegimeKindSupp.KSuppNF S ℓ (mpArgsOfBundle MP) w (hwPos hWin) qcs.A
      (fun ρ => True ∧ CompRegimeKindCore.KindGsInv S ℓ (ρ.get _root_.ReductionDsl.Var.zero) ∧ True)
      (redsHalted (Pt := Pt) S ℓ (mpArgsOfBundle MP).P (mpArgsOfBundle MP).sp.C
        (mpArgsOfBundle MP).sp.K qep (mpArgsOfBundle MP).sp.decT (mpArgsOfBundle MP).sp.encT
        b qStart qDR qInst).kindRed.handle
      (fun _ y => CompRegimeKindCore.KindGsInv S ℓ y.2) := by
    rw [hA17]; exact AutoCompHaltedKindP6Post.p6Handle_gsInvNF S ℓ MP hWin (2 ^ 17) qep b qStart qDR qInst
  intro m s hm hR t ht v hv
  have hR' := HaltedKindReachInst.kindReach_base S ℓ MP qep w n hWin b qStart qs hR
  have h1 := AutoCompHaltedKindP6Base.haltedPureKindRedSat_handle_gsupp_of_KSuppNF
    S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst (hShp m)
    (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) ⟨hm, hR', t, ht, rfl⟩ v hv
  have h2 := AutoCompHaltedKindP6Base.haltedPureKindRedSat_handle_gsupp_of_KSuppNF
    S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst (hSem m)
    (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))
    ⟨hm, ((CompRegimeKindDrSem.kindReach_iff S ℓ nIO b qStart qTot (m + 1) s).1 hR').2, t, ht, rfl⟩ v hv
  have h3 := AutoCompHaltedKindP6Base.haltedPureKindRedSat_handle_gsupp_of_KSuppNF
    S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst hGs
    (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))
    ⟨trivial, HaltedKindReachInst.kindReach_gsInv S ℓ MP qep w n hWin b qStart qs hR, trivial⟩ v hv
  exact (HaltedKindReachInst.kindReach_iff S ℓ MP qep w n hWin b qStart qs m v.2).2
    ⟨(CompRegimeKindDrSem.kindReach_iff S ℓ nIO b qStart qTot m v.2).2 ⟨h1, h2.2⟩, h3⟩

end

private theorem ramRunWithin_wCost_transport {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    (ansChal : (MPrimGA ℓ Pt + SignalPqxdh.keyIndSpec S).Domain → ℕ)
    {wt₁ : (wireSpec (compKindIface S ℓ Pt MP w (hwPos hWin))).Domain → ℕ}
    {wt₂ : (MPrimGA ℓ Pt + SignalPqxdh.keyIndSpec S).Domain → ℕ}
    (hwt : ∀ q, wt₂ ((compKindIso S ℓ Pt MP w (hwPos hWin)).toQ q) ≤ wt₁ q)
    (P : RAMProgram numRegs) (tH B : ℕ) (snap : RAMSnapshot numRegs) (inBits : List Bool)
    (hWC : WCost (ShortAnsAt (wireSpec (compKindIface S ℓ Pt MP w (hwPos hWin)))
        (ansChal ∘ (compKindIso S ℓ Pt MP w (hwPos hWin)).toQ)) wt₁
      (ramRunPhase (spec := wireSpec (compKindIface S ℓ Pt MP w (hwPos hWin))) w RAMMacros.none P tH
        snap inBits) B)
    (c₀ : RAMCfg numRegs) (hload : MainSecurity.ramLoad w snap inBits = some c₀) :
    WCost (ShortAnsAt (MPrimGA ℓ Pt + SignalPqxdh.keyIndSpec S) ansChal) wt₂
      (ramRunWithin (spec := MPrimGA ℓ Pt + SignalPqxdh.keyIndSpec S) w RAMMacros.none P tH tH c₀) B := by
  let eW := compKindIso S ℓ Pt MP w (hwPos hWin)
  have h1 : WCost (ShortAnsAt (wireSpec (compKindIface S ℓ Pt MP w (hwPos hWin))) (ansChal ∘ eW.toQ)) wt₁
      (ramRunWithin (spec := wireSpec (compKindIface S ℓ Pt MP w (hwPos hWin))) w RAMMacros.none P tH tH c₀) B := by
    simpa only [ramRunPhase, hload] using hWC
  have h2 := wCost_simulateQ_wireIso eW (fun q a ha => (shortAnsAt_wireIso_iff eW ansChal q a).1 ha) hwt _ B h1
  rwa [← ramRunWithin_transport eW] at h2

private theorem kindPhasesHaltStep_abs {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (Rk : CostedReduction (atomicPureOps ℓ Pt)
      (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool .bool)
    (rc : Computational.Proofs.WordRAM.Compile.CompileRed.RedCode)
    (xS f0 f1 Δ : ℕ)
    (InvSim : ℕ → RAMSnapshot numRegs → Rk.σ.denote → Prop)
    (Reach : ℕ → Rk.σ.denote → Prop)
    (hInvEq : InvSim = InvN w (@sEnc (atomicSig ℓ Pt) _) (compNatHB (sessionIOBound ℓ qep n)) Δ
      (kindQTot b qStart qs) Rk.σ)
    (hxS : rc.step.xMax = xS)
    (hStepPC : rc.step = CompGameDesSer.compHandlePC S ℓ w Pt (hwFour hWin)
      (compNatFB (sessionIOBound ℓ qep n))
      (compReq (compFullEMF ℓ Pt w (extraTblOfTwoOps (compTwoOpsInst ℓ Pt w hWin)))
        (concreteExtCodeC (O := atomicPureOps ℓ Pt)
          (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
          (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW).qc) Rk.handle)
      xS
      (compLen (compFullEMF ℓ Pt w (extraTblOfTwoOps (compTwoOpsInst ℓ Pt w hWin)))
        (concreteExtCodeC (O := atomicPureOps ℓ Pt)
          (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
          (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW).qc) Rk.handle)
      (compNatTDS w (sessionIOBound ℓ qep n)) (compNatTSS ℓ) 3)
    (hRoom : compReq (compFullEMF ℓ Pt w (extraTblOfTwoOps (compTwoOpsInst ℓ Pt w hWin)))
      (concreteExtCodeC (O := atomicPureOps ℓ Pt)
        (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
        (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW).qc)
      Rk.handle ≤ rc.step.room)
    (hXS : CompXB (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW).A
      (compFullEMF ℓ Pt w (extraTblOfTwoOps (compTwoOpsInst ℓ Pt w hWin)))
      (concreteExtCodeC (O := atomicPureOps ℓ Pt)
        (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
        (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW).qc)
      Rk.handle
      (exactX (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW).A
        (compFullEMF ℓ Pt w (extraTblOfTwoOps (compTwoOpsInst ℓ Pt w hWin)))
        (concreteExtCodeC (O := atomicPureOps ℓ Pt)
          (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
          (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW).qc) Rk.handle))
    (hOpsS : Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps
      (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) Rk.handle)
    (hUS : QueriesIn e2eActiveTag Rk.handle)
    (hLayS : LayoutOK (compNatFB (sessionIOBound ℓ qep n)) (compNatHB (sessionIOBound ℓ qep n)) 3
      (compReq (compFullEMF ℓ Pt w (extraTblOfTwoOps (compTwoOpsInst ℓ Pt w hWin)))
        (concreteExtCodeC (O := atomicPureOps ℓ Pt)
          (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
          (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW).qc) Rk.handle))
    (hNatWS : Computational.Proofs.WordRAM.Native.PqPhaseCodec.NatWidthOK w
      (compNatHB (sessionIOBound ℓ qep n)) Δ (kindQTot b qStart qs) (compNatTSS ℓ))
    (hB_step : Hmax (compNatHB (sessionIOBound ℓ qep n)) Δ (kindQTot b qStart qs) + compNatTSS ℓ ≤
      kindSR S ℓ qep n b qStart qs)
    (hΔS : compNatTDS w (sessionIOBound ℓ qep n) + (35 * Rk.handle.cost + rc.step.xMax) ≤ Δ)
    (hCntS : ∀ s gq, Rk.handle.queriesAt wtC (fun _ => 0)
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc gq) .nil)) ≤
        cStepKK S ℓ MP qep b qStart qs (bhQueryKind gq))
    (hFuelBud : ∀ gq : (BhGA S ℓ).Domain, (BitCodec.encode gq).length ≤ sessionIOBound ℓ qep n →
      stepFuel w (phaseFuel 35 rc.step Rk.handle) [f0, f1] (bhGame S ℓ) gq +
          128 * cStepKK S ℓ MP qep b qStart qs (bhQueryKind gq) ≤
        64 * wStepKK S ℓ MP qep n b qStart qs (bhQueryKind gq)) :
    let twoOps17 := compTwoOpsInst ℓ Pt w hWin
    let qcs17 := compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW
    let nIO := sessionIOBound ℓ qep n
    let qTot := kindQTot b qStart qs
    let J := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps17)
    let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt)
      (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs17.qc
    let ws := kindWire S ℓ Pt
    let R_base := withKindFuels (Computational.Proofs.WordRAM.Compile.CompileSim.compileRedB 35 w E EC Rk rc) [f0, f1]
    let S_R := kindSR S ℓ qep n b qStart qs
    let W_chal := MPrimGA ℓ Pt + SignalPqxdh.keyIndSpec S
    let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20)
    let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < S_R
    let XS := exactX qcs17.A E EC Rk.handle
    let fS : (BhG S ℓ).Domain → ℕ := stepFuel w (phaseFuel 35 rc.step Rk.handle) [f0, f1] ws.game
    (∀ m s, m < qTot → Reach (m + 1) s → ∀ t : (BhG S ℓ).Domain, (BitCodec.encode t).length ≤ nIO →
      ∀ v ∈ gsupp J qcs17.A (wireEval Rk.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach m v.2) →
    (∀ m (t : (BhG S ℓ).Domain) snap s, (BitCodec.encode t).length ≤ nIO → m < qTot →
      InvSim (m + 1) snap s → Reach (m + 1) s →
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs17.A Rk.handle (.cons s (.cons (Cd.qenc t) .nil))) →
    (∀ m (t : (BhG S ℓ).Domain) snap s, (BitCodec.encode t).length ≤ nIO → m < qTot →
      InvSim (m + 1) snap s → Reach (m + 1) s →
      rc.step.tPre + (35 * compCostAtL Rk.handle (.cons s (.cons (Cd.qenc t) .nil)) +
        XS (.cons s (.cons (Cd.qenc t) .nil))) + rc.step.tSuf + 1 ≤ fS t) →
    (∀ m (t : (BhG S ℓ).Domain) snap s, (BitCodec.encode t).length ≤ nIO → m < qTot →
      InvSim (m + 1) snap s → Reach (m + 1) s →
      DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) qcs17.A rc.step
        (compilePhase w E EC rc.step Rk.handle) (compLen E EC Rk.handle)
        (35 * compCostAtL Rk.handle (.cons s (.cons (Cd.qenc t) .nil)) +
          XS (.cons s (.cons (Cd.qenc t) .nil)))
        snap (ws.game.encQ t) Rk.handle (.cons s (.cons (Cd.qenc t) .nil)) id
        (KindStepRelCanon S ℓ (mpArgsOfBundle MP) w (hwPos hWin) Rk t (InvSim m))) →
    (∀ m s (t : (BhG S ℓ).Domain), m < qTot → Reach (m + 1) s → (BitCodec.encode t).length ≤ nIO →
      ∀ v ∈ gsupp J qcs17.A (wireEval Rk.handle (.cons s (.cons (Cd.qenc t) .nil))),
        ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t (Cd.rdec t v.1) ∧
          BhAnsWordWFSat w S ℓ t (Cd.rdec t v.1)) →
    ∀ m snap s (gq : (BhGA S ℓ).Domain),
      m < qTot → InvSim (m + 1) snap s → Reach (m + 1) s →
      (BitCodec.encode gq).length ≤ nIO → memOK snap.touched →
      let tH := stepFuel w R_base.tStep R_base.tStepK (bhGame S ℓ) gq
      let ki := bhQueryKind gq
      RAMPhaseHaltsStepAt W_chal w R_base.handleP tH tH S_R ansChal memOK
        (fun outBits snap' => outBits ≠ [] →
          (∃ ans : (BhGA S ℓ).Range gq,
            BitCodec.encode (⟨gq, ans⟩ : Σ q : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q) =
              BitCodec.encode gq ++ outBits) ∧
          outBits.length ≤ bhAnsBudgetTight S ℓ gq ∧
          BhAnsWordWFSat w S ℓ gq ((bhGame S ℓ).decR gq outBits) ∧
          ∃ s', InvSim m snap' s' ∧ Reach m s') snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere W_chal w (kindQBufOK S) R_base.handleP tH ansChal snap (BitCodec.encode gq) ∧
      RAMPhaseMPrimCountAt W_chal w R_base.handleP tH (cStepKK S ℓ MP qep b qStart qs ki) ansChal snap (BitCodec.encode gq) ∧
      RAMPhaseMPrimWordsAt W_chal w R_base.handleP tH (wStepKK S ℓ MP qep n b qStart qs ki) ansChal snap (BitCodec.encode gq) := by
  dsimp only
  intro hReachS hFitsS hFuelS hDSS hAnsS m snap s gq hm hInv hReach hgq hMem
  let twoOps17 := compTwoOpsInst ℓ Pt w hWin
  let qcs17 := compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW
  let nIO := sessionIOBound ℓ qep n
  let qTot := kindQTot b qStart qs
  let J := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps17)
  let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt)
    (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs17.qc
  let ws := kindWire S ℓ Pt
  let R_base := withKindFuels (Computational.Proofs.WordRAM.Compile.CompileSim.compileRedB 35 w E EC Rk rc) [f0, f1]
  let S_R := kindSR S ℓ qep n b qStart qs
  let W_chal := MPrimGA ℓ Pt + SignalPqxdh.keyIndSpec S
  let ansChal : W_chal.Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20)
  let XS := exactX qcs17.A E EC Rk.handle
  let eW := compKindIso S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
  let ρS : Env [Rk.σ, Cd.Q] := .cons s (.cons (Cd.qenc gq) .nil)
  let tB_dyn := 35 * compCostAtL Rk.handle ρS + XS ρS
  let tH := stepFuel w R_base.tStep R_base.tStepK (bhGame S ℓ) gq
  have hw35 : 23 * w + 30 ≤ 128 * 35 := by have := hWin.2; omega
  have hAFin := active_finite_of_le_compKindAnsPred S ℓ MP w hWin hLaw (2 ^ 17) _ (fun _ _ _ h => h)
  have hfits_here := hFitsS m gq snap s hgq hm hInv hReach
  have hfuel_here : rc.step.tPre + tB_dyn + rc.step.tSuf + 1 ≤ tH := hFuelS m gq snap s hgq hm hInv hReach
  have hds_here := hDSS m gq snap s hgq hm hInv hReach
  have hE_ok : Computational.Proofs.WordRAM.Compile.ExprCompileOn.ExtOKOn
      (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) 35 E :=
    compFullEMF_extOKOn_cap ℓ Pt w 35 hWin.1 (by decide) RAMMacros.none (extraTblOfTwoOps twoOps17)
      (extraTblOfTwoOps_ok twoOps17).1 (extraTblOfTwoOps_ok twoOps17).2
  have hsc_ok := atomicSampCodeR_ok35' (O := atomicPureOps ℓ Pt) (I := J)
    (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) qcs17.A hWin.1 rfl
  have hgS_clean := concreteCompileComp_cleanAtL_on
    (P := compKindWireShortAns S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
    E (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs17.qc
    hE_ok hsc_ok (by rw [sEnc_eq_aEnc ℓ Pt]; exact compKindQueryCode17_cleanOn_wire hLaw (ptWidth_eq_and_le hPtW).1 (hwFour hWin))
    (by decide) hw35 hXS hOpsS hUS
  have hET : ExtOKOnT (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) w RAMMacros.none (aEnc ℓ Pt) 35 E :=
    compFullEMF_twoOps_extOKOnT_cap_aEnc ℓ Pt hWin.1 (by decide) RAMMacros.none twoOps17
      (extraTblOfTwoOps_twoUncoveredInlineOps97_OKT ℓ Pt hWin 35)
  have hgS_ht := concreteCompileComp_okAtL_onHT
    (compKindWireShortAns S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
    E (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs17.qc hET
    (compKindExtCodeC17_extOKCHaltOn (mpArgsOfBundle MP) hWin RAMMacros.none _ hLaw hPtW)
    (by decide) hw35 hXS hOpsS hUS
  obtain ⟨hlBS, timeS, htimeS, hokS⟩ := compilePhase_compOKGHT_of_genOKCFHT rc.step hgS_ht hRoom
  have htB_dyn_le_static : tB_dyn ≤ 35 * Rk.handle.cost + rc.step.xMax := by
    have hStepEq : R_base.tStep = rc.step.tPre + (35 * Rk.handle.cost + rc.step.xMax) + rc.step.tSuf + 1 := rfl
    have := hfuel_here.trans (Nat.min_le_left _ _); rw [hStepEq] at this; omega
  obtain ⟨hFitsIO, -, -⟩ := compNat_sR_fits_w S ℓ qep w n hWin b qStart qs hW
  have hInvA : InvN w (aEnc ℓ Pt) (compNatHB nIO) Δ qTot Rk.σ (m + 1) snap s := by
    rw [← sEnc_eq_aEnc ℓ Pt, ← hInvEq]; exact hInv
  have hFitsSA : compFitsW w (aEnc ℓ Pt) qcs17.A Rk.handle ρS := sEnc_eq_aEnc ℓ Pt ▸ hfits_here
  have hTchChal : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt W_chal ansChal)
        (ramRunPhase (spec := W_chal) w RAMMacros.none R_base.handleP tH snap (ws.game.encQ gq)) →
      ∀ a ∈ c_end.touched, a < S_R := fun hmem =>
    touched_wireIso eW ansChal (fun {out} {c_end} hmemW => by
      change some (out, c_end) ∈ supportWhere _
        (ramRunPhase (spec := wireSpec J) w RAMMacros.none
          (compilePhase w E EC rc.step Rk.handle) tH snap ((bhGame S ℓ).encQ gq)) at hmemW
      unfold compilePhase at hmemW hokS
      have hΔS' : compNatTDS w nIO + (35 * Rk.handle.cost + xS) ≤ Δ := by rw [← hxS]; exact hΔS
      have htimeS' : timeS ρS ≤ 35 * Rk.handle.cost + xS := by rw [← hxS]; exact (htimeS ρS).trans htB_dyn_le_static
      rw [hStepPC] at hmemW hokS hlBS
      exact compHandlePC_touched_where
        (compKindWireShortAns S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
        (hwFour hWin) RAMMacros.none qcs17.A (compNatFB nIO) (compNatHB nIO) 3
        (compReq E EC Rk.handle) Δ qTot xS (compLen E EC Rk.handle)
        (35 * Rk.handle.cost + xS) (compNatTDS w nIO) (compNatTSS ℓ) hB_step
        _ hlBS Rk.handle gq
        (fun v hv => hResp_pair_of_shortAnsAt gq v.1 (hAnsS m s gq hm hReach hgq v hv).1 le_rfl)
        hNatWS hLayS hΔS' (Nat.lt_succ_self m) (Nat.succ_le_of_lt hm) snap hMem hInvA
        (compNat_inOK (hwPos hWin) hFitsIO hgq) (bhQueryTD_mono hgq)
        htimeS' hFitsSA hokS tH hmemW) hmem
  have hGenCanS := concreteCompileComp_canonAtL_on
    (P := ShortAnsAt (wireSpec J) (ansChal ∘ eW.toQ)) (Q := fun _ _ => True)
    (qBufOK := compKindExactBuf S (mpArgsOfBundle MP) (hwPos hWin) (fun _ _ => True))
    E (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs17.qc hE_ok hsc_ok
    (by rw [sEnc_eq_aEnc ℓ Pt]; exact compKindQueryCode17_canonOn_exact _ (fun _ _ => True) hLaw (ptWidth_eq_and_le hPtW).1 (hwFour hWin))
    (by decide) hw35 hXS hOpsS hUS
  have hExactCan : RAMPhaseCanonQueriesWhere W_chal w
      (compKindExactBuf S (mpArgsOfBundle MP) (hwPos hWin) (fun _ _ => True))
      R_base.handleP tH ansChal snap (ws.game.encQ gq) :=
    ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso eW ansChal w (@sEnc (atomicSig ℓ Pt) _)
      qcs17.A (fun _ _ => True) (compKindExactBuf S (mpArgsOfBundle MP) (hwPos hWin) (fun _ _ => True))
      rc.step Rk.handle hGenCanS hRoom tB_dyn tH snap (ws.game.encQ gq) ρS le_rfl id _
      hfits_here (wireQDom_of_compQFit J Rk.handle ρS (compQFit_true qcs17.A Rk.handle ρS)) hds_here
  have hHaltsAt := ramPhaseHaltsAt_of_clean_wireIso eW ansChal (fun _ _ h => h) hgS_clean
    rc.step hRoom tH S_R snap (ws.game.encQ gq) ρS le_rfl hfuel_here hds_here hfits_here hTchChal
    (post := fun outBits snap' =>
      (∃ ans : (BhGA S ℓ).Range gq,
        BitCodec.encode (⟨gq, ans⟩ : Σ q : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q) =
          BitCodec.encode gq ++ outBits) ∧
      outBits.length ≤ bhAnsBudgetTight S ℓ gq ∧
      BhAnsWordWFSat w S ℓ gq ((bhGame S ℓ).decR gq outBits) ∧
      ∃ s', InvSim m snap' s' ∧ Reach m s')
    (fun _ _ v hv ⟨_, hEnc, hDec, hTight, hWF, hInv'⟩ =>
      ⟨⟨Cd.rdec gq v.1, hEnc⟩, hTight, hDec ▸ hWF, v.2, hInv', hReachS m s hm hReach gq hgq v hv⟩)
  have hNE := shortAnsNonemptyAt_compKind_any S ℓ MP hPtW
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ramPhaseHaltsStepAt_mono_post W_chal (fun _ _ h hne => h.1 hne)
      (ramPhaseHaltsAt_to_ramPhaseHaltsStepAt W_chal (hwPos hWin) hNE le_rfl hHaltsAt hTchChal)
  · refine ramPhaseCanonQueriesWhere_mono W_chal (fun _ qbs hq => ?_) hExactCan
    cases qbs with
    | nil => obtain ⟨kq, _, hk⟩ := compKindExactBuf_imp_keyInd hq; exact ⟨kq, hk⟩
    | cons b0 _ => cases b0 with
      | false => trivial
      | true => obtain ⟨kq, _, hk⟩ := compKindExactBuf_imp_keyInd hq; exact ⟨kq, hk⟩
  · intro c₀ hload
    have hWC_cnt := wCost_mono
      (phase_clean_wCost (compKindWireShortAns S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
        hgS_clean rc.step hRoom tH snap (ws.game.encQ gq) ρS le_rfl hfuel_here hds_here hfits_here
        (wireEval_queriesWithinAt qcs17.A (fun _ _ => True) wtC (fun _ => 0) Rk.handle ρS
          (compQFit_true qcs17.A Rk.handle ρS))) (hCntS s gq)
    exact ramMPrimCountAt_of_wCost ansChal wtInl wtInl_head w R_base.handleP tH tH
      (cStepKK S ℓ MP qep b qStart qs (bhQueryKind gq)) c₀
      (ramRunWithin_wCost_transport (hWin := hWin) ansChal (fun q => wtInl_toQ_le_wtC q.1 q.2)
        R_base.handleP tH _ snap (BitCodec.encode gq) hWC_cnt c₀ hload)
  · let wtW := wtWord S ℓ w (Pt := Pt)
    have hBufWD : RAMPhaseCanonQueriesWhere W_chal w (qBufWD W_chal w ansChal wtW)
        R_base.handleP tH ansChal snap (BitCodec.encode gq) :=
      ramPhaseCanonQueriesWhere_mono W_chal
        (fun _ _ hq => compKindExactBuf_imp_qBufWD hLaw (fun _ _ _ _ _ _ => le_rfl) hq) hExactCan
    have hWCnt_wire := wCost_mono (wCost_of_guarded (wireAnsOk qcs17.A) (fun _ _ _ _ h => h) _ _
      (wireEval_queriesWithinAt qcs17.A (fun _ _ => True) wtC (fun _ => 0) Rk.handle ρS
        (compQFit_true qcs17.A Rk.handle ρS))) (hCntS s gq)
    have hWSum := wCost_add _ _ _ (exactX_wCost_XQ_on qcs17.A E EC hAFin Rk.handle ρS hUS)
      (wCost_mul_left 128 _ _ hWCnt_wire)
    have hBud : XS ρS + 128 * cStepKK S ℓ MP qep b qStart qs (bhQueryKind gq) ≤
        64 * wStepKK S ℓ MP qep n b qStart qs (bhQueryKind gq) :=
      (Nat.add_le_add_right (show XS ρS ≤ tH by dsimp only [tB_dyn] at hfuel_here; omega) _).trans
        (hFuelBud gq hgq)
    have hW1 : WCost (wireAnsOk qcs17.A) (fun q => wtW (eW.toQ q))
        (wireEval Rk.handle ρS) (wStepKK S ℓ MP qep n b qStart qs (bhQueryKind gq)) :=
      wCost_of_mul_left (by decide : 0 < 64) _ _ (wCost_mono (wCost_mono_wt_of_allWireQueriesIn
        (fun g x hg => (sixtyfour_mul_wtWord_le_XQ_add_wtC (cap := 2 ^ 17) hWin g x hg).trans
          (Nat.add_le_add_right ((Nat.le_add_right _ _).trans (show qcs17.qc.XQ g x ≤ EC.queryX g x from Nat.le_add_right _ _)) _))
        _ (wireEval_allWireQueriesIn Rk.handle ρS hUS) _ hWSum) hBud)
    have hWPhase := phase_clean_wCost_dom (compKindWireShortAns S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
      hgS_clean rc.step hRoom tH snap (ws.game.encQ gq) ρS le_rfl hfuel_here hds_here hfits_here hW1
    intro c₀ hload
    exact ramMPrimWordsAt_of_wCost_canonD ansChal wtW w R_base.handleP tH tH
      (wStepKK S ℓ MP qep n b qStart qs (bhQueryKind gq)) c₀ (hBufWD c₀ hload)
      (ramRunWithin_wCost_transport (hWin := hWin) ansChal (fun _ => le_rfl)
        R_base.handleP tH _ snap (BitCodec.encode gq) hWPhase c₀ hload)

section
attribute [local irreducible] wireEval gsupp

/-- **Direct P6 `haltStep` closer at Spec17 / `compTwoOpsInst`**: discharges `KindPhasesHaltStep`
directly from `SetupFits32 S`, `RAMWidthOK`, `KindFitsStep`, and `KindStepFuel` via `exactX → WCost(XQ)`. -/
theorem kindPhasesHaltStep_of_p6Fields_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt)
    (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt)
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hS : SetupFits32 S)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hFits : KindFitsStep S ℓ MP qep w n hWin b qStart qs
      (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW))
    (hFuel : KindStepFuel S ℓ MP qep w n hWin b qStart qs
      (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)) :
    KindPhasesHaltStep S ℓ MP qep w n hWin b qStart qs
      (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) := by
  let twoOps17 := compTwoOpsInst ℓ Pt w hWin
  let qcs17 := compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW
  have hRecv := HaltedKindDrReceiveClosed.drReceiveSemNF_full (S := S) (ℓ := ℓ) (Pt := Pt)
    (MP := mpArgsOfBundle MP) (w := w) (hw := hwPos hWin)
    (A := compKindAnsPred S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (2 ^ 17))
  have hq144 := (HaltedKindStepSem.kindQTot_lt144 S ℓ qep w n b qStart qs hWin hW).le
  have hAR := HaltedKindStepSem.kindStepAnsReachSem S ℓ MP qep w n hWin b qStart qs hW hRecv
  have hReachS := kindReachStepOK_of_hA17 S ℓ MP qep w n hWin b qStart qs qcs17 hS hq144 rfl hAR
  have hDSS := AutoCompHaltedKindP6Post.kindStepDS_closed S ℓ MP qep w n hWin b qStart qs
    twoOps17 hLaw hPtW hW hRecv hFuel
  have hAnsS := kindAnsOK S ℓ MP qep w n hWin b qStart qs qcs17 hW
    (AutoCompHaltedKindP6Post.kindHandlePostOK_of_ansShp S ℓ MP qep w n hWin b qStart qs qcs17
      hW hRecv rfl
      (AutoCompHaltedKindP6Post.kindHandleAnsShp_redsHalted S ℓ MP qep w n hWin b qStart qs qcs17 rfl))
  exact kindPhasesHaltStep_abs S ℓ MP qep w n hWin b qStart qs hLaw hPtW hW
    (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs))
    (kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps17 qcs17)
    (kindXS (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
      b qStart (∑ i ∈ Finset.range qStart, qs i)
      (Finset.sup (Finset.range qStart) qs)).kindRed.handle.cost (sessionIOBound ℓ qep n))
    (kindF0 S ℓ MP qep w n hWin b qStart qs) (kindF1 ℓ qep n b)
    (kindΔ S ℓ MP qep w n hWin b qStart qs twoOps17 qcs17)
    (kindInvN S ℓ MP qep w n hWin b qStart qs twoOps17 qcs17)
    (kindReach S ℓ MP qep w n hWin b qStart qs) rfl rfl rfl
    (kindNatRC_compReq_room S ℓ MP qep w n hWin b qStart qs twoOps17 qcs17).2.1
    (xb_step_exactX S ℓ MP qep w hWin b qStart qs qcs17.A
      (active_finite_of_le_compKindAnsPred S ℓ MP w hWin hLaw (2 ^ 17) _ (fun _ _ _ h => h)) _ _)
    (haltedPureKindRedSat_opSize_le_cap S ℓ (mpArgsOfBundle MP) qep w (sessionIOBound ℓ qep n) hWin b qStart qs hW).2.1
    (haltedPureKindRedSat_queriesIn_active S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).handle
    (compNat_layoutOK_kind S ℓ (mpArgsOfBundle MP) qep w n hWin b qStart qs hW twoOps17 qcs17).2.1
    (kindNatWidthOK_step S ℓ MP qep w n hWin b qStart qs twoOps17 qcs17 hW)
    (kindNatRC_hmax_step_lt_sR S ℓ MP qep w n hWin b qStart qs twoOps17 qcs17).le
    (kindΔ_step_le S ℓ MP qep w n hWin b qStart qs twoOps17 qcs17 le_rfl le_rfl)
    (Rk_handle_queriesAt_wtC_le S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs))
    (fun gq hgq => stepFuel_add_wtC_le_64_wStepKK S ℓ MP qep w n hWin b qStart qs twoOps17 qcs17 gq hgq)
    hReachS hFits hFuel hDSS hAnsS

end

end CloseStep17

end Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindQFit
