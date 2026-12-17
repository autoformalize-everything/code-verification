/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.KindedQueries  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseWords  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Inst1  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.LiftModelCaps  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.FreshnessSim
import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.E2E.Dsl.KindRedHalted
import Computational.Proofs.E2E.Dsl.KindRedHaltedInst
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Session.WireTransport
import Computational.Specifications.Composition.AbstractInSec

/-!
# Unified Kind Phase Words, Count & `SOKD` Base (`CompRegimeKindPhaseBase`)

Untrusted, proofs only. Consolidates `HaltedKindWordsPerTag`, `HaltedKindPhaseCount`, and
`HaltedKindSOKD`: split `WCost`/`wordsFor` bridges, `MPrim` query-count bounds (`wtC`, `cStepKC`),
and `isIOOp`/`isSpqrStateOp`/`wtIO`/`rkArgCap`/`rkQueryArgOK` zero-IO-query certificates.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindPhaseBase

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMCfg RAMMacros RAMPhaseCanonQueriesWhere RAMProgram
  RAMSnapshot RAMWordWindow ShortAnsAt ramRunPhase ramRunWithin wordsFor)
open _root_.SignalPqxdh (Primitives QueryBudget Setup keyIndSpec)
open _root_.ReductionDsl (Comp CostedReduction Env Expr Iface Ops Sig Ty Var atomicE2EOps
  atomicSig bits e2eKeyIndTargetIface liftRen)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (bhQueryKind bhTargetGameSpec e2eTargetGameCodec)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open CryptoVerification.E2E.RAM (MPrimG ModelPrimArgs)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.E2EStateRepr (drvB drvInsts miGs)
open Computational.Proofs.E2E.Dsl.FreshnessSim (boolEqE drvWonE gsB gsWin)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (emptyDrvStateAtomicE finishKindClampedE
  initKindC liftE2EExpr liftLet1E)
open Computational.Proofs.E2E.Dsl.KindRedHalted (kindRedHalted)
open Computational.Proofs.E2E.Dsl.KindRedHaltedInst (mkKindSubprogramsHaltedClamped)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (eAny eCaseOpt eLet orE v)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Comp.inlR_queries Iface.addRest OpQTbl
  RestQ SampQTbl TEmbed guardQ liftC liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred numRegs wireSpec)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (exprOps_renameM)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn compOps_reSampC cost_reSampC reSampC
  reSampI)
open Computational.Proofs.WordRAM.Form1.LiftModelCaps (wOp liftC_queries_wOp_le_cost)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (shortAnsAt_wireIso_iff)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso ramRunWithin_transport)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (RAMPhaseMPrimWordsAt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (CompBoundL
  comp_renameM_pureEval? liftE_noExecOpLoop redsHalted_kindRed_roQuery_compBoundL)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPureKindRedSat withCodecSat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt (WCost
  decode_sum_head_false_isLeft wCost_simulateQ_wireIso)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseWords (qBufWD
  ramMPrimWordsAt_of_wCost_canonD wordsFor_mono_w)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (atomicE2EOps_one_le_cost compKindBij
  compKindIface compKindIso e2eKeyIndTargetIfaceR hwPos pureKindRedOf)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp compUnInl
  compUnInl_queries exprUnInl_eval)

/-! ## §1. Additive `WCost`, `wordsFor`, & Split Wire-Weight Bridge -/

theorem wCost_add {ι : Type} {spec : OracleSpec ι} {Ok : ∀ q : spec.Domain, spec.Range q → Prop}
    {wt₁ wt₂ : spec.Domain → ℕ} {α : Type} (oa : OracleComp (unifSpec + spec) α) :
    ∀ (r₁ r₂ : ℕ), WCost Ok wt₁ oa r₁ → WCost Ok wt₂ oa r₂ →
      WCost Ok (fun q => wt₁ q + wt₂ q) oa (r₁ + r₂) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _; simp [WCost]
  | query_bind t _ ih =>
    intro r₁ r₂ h₁ h₂
    rcases t with _ | q
    · exact fun v => ih v r₁ r₂ (h₁ v) (h₂ v)
    · have h1 := h₁.1; have h2 := h₂.1
      refine ⟨by change wt₁ q + wt₂ q ≤ r₁ + r₂; omega, fun a ha => ?_⟩
      change WCost Ok (fun q => wt₁ q + wt₂ q) _ ((r₁ + r₂) - (wt₁ q + wt₂ q))
      rw [show (r₁ + r₂) - (wt₁ q + wt₂ q) = (r₁ - wt₁ q) + (r₂ - wt₂ q) by omega]
      exact ih a (r₁ - wt₁ q) (r₂ - wt₂ q) (h₁.2 a ha) (h₂.2 a ha)

theorem wordsFor_antitone_w {w₁ w₂ : ℕ} (hw₁ : 0 < w₁) (hle : w₁ ≤ w₂) (n : ℕ) :
    wordsFor w₂ n ≤ wordsFor w₁ n := by
  unfold wordsFor
  simp only [show w₁ ≠ 0 by omega, show w₂ ≠ 0 by omega, ↓reduceIte]
  rcases n with _ | n
  · simp [Nat.div_eq_of_lt (show w₂ - 1 < w₂ by omega)]
  · have hmul := Nat.div_add_mod' (n + w₁) w₁
    have hmod := Nat.mod_lt (n + w₁) hw₁
    have hmul2 := Nat.mul_le_mul_left ((n + w₁) / w₁) hle
    have hsum : n + w₂ < ((n + w₁) / w₁ + 1) * w₂ := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 (by
      simpa [show n + 1 + w₂ - 1 = n + w₂ by omega,
        show n + 1 + w₁ - 1 = n + w₁ by omega] using hsum))

theorem bucket_words_le {w qLen aLen qCap aCap B : ℕ} (hw : 35 ≤ w)
    (hq : qLen ≤ qCap) (ha : aLen ≤ aCap)
    (hB : wordsFor 35 qCap + wordsFor 35 (qCap + aCap) ≤ B) :
    wordsFor w qLen + wordsFor w (qLen + aLen) ≤ B := by
  have h1 := (wordsFor_mono_w w hq).trans (wordsFor_antitone_w (by omega) hw qCap)
  have h2 := (wordsFor_mono_w w (by omega : qLen + aLen ≤ qCap + aCap)).trans
    (wordsFor_antitone_w (by omega) hw (qCap + aCap))
  omega

theorem ramPhaseMPrimWordsAt_of_split_wCost_wireIso {S : Sig} {ι ιW : Type}
    {T : OracleSpec ι} {I : Iface S T} {W : OracleSpec ιW}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso (wireSpec I) W) (ansW wtW : W.Domain → ℕ) (w : ℕ)
    (p : RAMProgram numRegs) (fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    (wtC wtIO : I.Tag → ℕ) (hwt : ∀ g x, wtW (e.toQ ⟨g, x⟩) ≤ wtC g + wtIO g)
    (hC_buf : RAMPhaseCanonQueriesWhere W w (qBufWD W w ansW wtW) p fuel ansW snap bs)
    (rC rIO : ℕ)
    (hWC : WCost (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) (fun q => wtC q.1)
      (ramRunPhase (spec := wireSpec I) w RAMMacros.none p fuel snap bs) rC)
    (hWIO : WCost (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) (fun q => wtIO q.1)
      (ramRunPhase (spec := wireSpec I) w RAMMacros.none p fuel snap bs) rIO) :
    RAMPhaseMPrimWordsAt W w p fuel (rC + rIO) ansW snap bs := by
  have hWSum := wCost_add _ rC rIO hWC hWIO
  intro c₀ hload
  have h1 : WCost (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) (fun q => wtC q.1 + wtIO q.1)
      (ramRunWithin (spec := wireSpec I) w RAMMacros.none p fuel fuel c₀) (rC + rIO) := by
    simpa [ramRunPhase, hload] using hWSum
  have h2 := wCost_simulateQ_wireIso e
    (fun q a ha => (shortAnsAt_wireIso_iff e ansW q a).1 ha) (fun q => hwt q.1 q.2) _ _ h1
  rw [← ramRunWithin_transport e] at h2
  exact ramMPrimWordsAt_of_wCost_canonD ansW wtW w p fuel fuel _ c₀ (hC_buf c₀ hload) h2

@[expose] def compKindWireWt {Pt : Type} [BitCodec Pt] (S : Setup) {ℓ w : ℕ}
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w)
    (wtC wtIO : (compKindIface S ℓ Pt MP w hw).Tag → ℕ)
    (q : (MPrimG ℓ Pt + keyIndSpec S).Domain) : ℕ :=
  let g := ((compKindBij S ℓ Pt MP w hw).ofQ q).1
  wtC g + wtIO g

theorem compKindWireWt_toQ {Pt : Type} [BitCodec Pt] (S : Setup) {ℓ w : ℕ}
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w)
    (wtC wtIO : (compKindIface S ℓ Pt MP w hw).Tag → ℕ)
    (g : (compKindIface S ℓ Pt MP w hw).Tag)
    (x : ((compKindIface S ℓ Pt MP w hw).dom g).denote) :
    compKindWireWt S MP hw wtC wtIO ((compKindBij S ℓ Pt MP w hw).toQ g x) = wtC g + wtIO g := by
  simp only [compKindWireWt, (compKindBij S ℓ Pt MP w hw).ofQ_toQ]

/-! ## §2. `MPrim` Tag Weight `wtC` & `queriesAt` Transfer -/

instance instCompKindDomCodecC (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) :
    BitCodec (Σ g : (compKindIface S ℓ Pt MP w hw).Tag,
      ((compKindIface S ℓ Pt MP w hw).dom g).denote) :=
  (compKindBij S ℓ Pt MP w hw).domCodec

instance instCompKindPairCodecC (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) :
    BitCodec (Σ q : (Σ g : (compKindIface S ℓ Pt MP w hw).Tag,
      ((compKindIface S ℓ Pt MP w hw).dom g).denote),
      (wireSpec (compKindIface S ℓ Pt MP w hw)).Range q) :=
  (compKindBij S ℓ Pt MP w hw).pairCodec

section Weights
variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  {w : ℕ} {hw : 0 < w}

local notation "KI" => compKindIface S ℓ Pt MP w hw
local notation "KIR" => e2eKeyIndTargetIfaceR S ℓ Pt w hw
local notation "ME" => modelE ℓ Pt (keyIndSpec S)
local notation "MT" => modelRawTbl ℓ Pt (keyIndSpec S) MP

@[expose] def wtC : (KI).Tag → ℕ
  | .inl (.inr (.inr _)) => 0
  | .inl (.inl _) | .inl (.inr (.inl _)) | .inr _ => 1

private theorem wtC_eq_toQ (g : (KI).Tag) (x : ((KI).dom g).denote) :
    wtC g = Sum.elim (fun _ => 1) (fun _ => 0) ((compKindIso S ℓ Pt MP w hw).toQ ⟨g, x⟩) := by
  rcases g with ((_ | _ | _) | _) <;> rfl

private theorem wtC_inl_eq_wOp :
    (fun g => wtC (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hw) (.inl g)) =
      wOp KIR ME MT (noStbl KIR) := by
  funext g; rcases g with _ | s | _
  · rfl
  · exact absurd s.2 (by simp [noStbl])
  · rfl

private theorem inlR_liftC_reSampC_queries_wtC_le {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t) :
    (Comp.inlR (withOpQ KIR ME MT (noStbl KIR)) (e2eRest ℓ Pt (keyIndSpec S))
      (liftC KIR ME MT (noStbl KIR) (reSampC (I := e2eKeyIndTargetIface S ℓ Pt)
        (atomicSampFn ℓ Pt w hw) c))).queries
      (wtC (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hw)) (fun _ => 0) ≤ c.cost := by
  refine (Comp.inlR_queries _ _ _).trans_le ?_
  rw [wtC_inl_eq_wOp]
  refine (liftC_queries_wOp_le_cost
    (fun o _ _ => atomicE2EOps_one_le_cost ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT o) _).trans ?_
  rw [cost_reSampC]
end Weights

section QueriesAtTransfer
variable {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}

private theorem get_liftRen_qa {Γ₁ Γ₂ : List (Ty S₀)} {a : Ty S₀}
    {ξ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hξ : ∀ ⦃u⦄ (v : Var Γ₁ u), ρ₂.get (ξ v) = ρ₁.get v) (x : a.denote) :
    ∀ ⦃u⦄ (v : Var (a :: Γ₁) u), (Env.cons x ρ₂).get (liftRen ξ v) = (Env.cons x ρ₁).get v
  | _, .zero => rfl
  | _, .succ v => hξ v

private theorem queriesAt_renameM (wt : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀} {ξ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u}
    (c : Comp O I Γ₁ t) {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hξ : ∀ ⦃u⦄ (v : Var Γ₁ u), ρ₂.get (ξ v) = ρ₁.get v) :
    (c.renameM ξ).queriesAt wt ws ρ₂ = c.queriesAt wt ws ρ₁ := by
  induction c generalizing Γ₂ with
  | ret _ => rfl
  | bind c _ ihc ihk =>
    simp only [Comp.renameM, Comp.queriesAt, ihc hξ, comp_renameM_pureEval? c hξ, Comp.renameM_queries]
    cases c.pureEval? ρ₁ with
    | none => rfl | some x => simp [ihk (get_liftRen_qa hξ x)]
  | ite b _ _ ihc ihd => simp [Comp.renameM, Comp.queriesAt, Expr.renameM_eval b hξ, ihc hξ, ihd hξ]
  | caseOpt e _ _ ihn ihs =>
    simp only [Comp.renameM, Comp.queriesAt, Expr.renameM_eval e hξ]
    cases e.eval ρ₁ with | none => exact ihn hξ | some v => exact ihs (get_liftRen_qa hξ v)
  | caseSum e _ _ ihl ihr =>
    simp only [Comp.renameM, Comp.queriesAt, Expr.renameM_eval e hξ]
    cases e.eval ρ₁ with | inl x => exact ihl (get_liftRen_qa hξ x) | inr y => exact ihr (get_liftRen_qa hξ y)
  | sample _ _ | query _ _ | iter _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _
  | consumeFirstM _ _ _ _ | foldM _ _ _ _ => simp [Comp.renameM, Comp.queriesAt, Comp.renameM_queries]

private theorem inlR_pureEval?_queriesAt (Rt : RestQ S₀ T) (wt : (Iface.addRest I Rt).Tag → ℕ)
    (ws : I.smp.Samp → ℕ) {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) (ρ : Env Γ) :
    (Comp.inlR I Rt c).pureEval? ρ = c.pureEval? ρ ∧
      (Comp.inlR I Rt c).queriesAt wt ws ρ = c.queriesAt (fun g => wt (.inl g)) ws ρ := by
  induction c with
  | ret _ => exact ⟨rfl, rfl⟩
  | bind c _ ihc ihk =>
    simp only [Comp.inlR, Comp.pureEval?, Comp.queriesAt, (ihc ρ).1, (ihc ρ).2, Comp.inlR_queries]
    cases c.pureEval? ρ with
    | none => exact ⟨rfl, rfl⟩
    | some x => exact ⟨(ihk (.cons x ρ)).1, by simp [(ihk (.cons x ρ)).2]⟩
  | ite _ _ _ ihc ihd => simp only [Comp.inlR, Comp.pureEval?, Comp.queriesAt]; split <;> [exact ihc ρ; exact ihd ρ]
  | caseOpt e _ _ ihn ihs =>
    simp only [Comp.inlR, Comp.pureEval?, Comp.queriesAt]
    cases e.eval ρ with | none => exact ihn ρ | some x => exact ihs (.cons x ρ)
  | caseSum e _ _ ihl ihr =>
    simp only [Comp.inlR, Comp.pureEval?, Comp.queriesAt]
    cases e.eval ρ with | inl x => exact ihl (.cons x ρ) | inr y => exact ihr (.cons y ρ)
  | sample _ _ | query _ _ | iter _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _
  | consumeFirstM _ _ _ _ | foldM _ _ _ _ => exact ⟨rfl, by simp [Comp.inlR, Comp.queriesAt, Comp.inlR_queries]⟩

private theorem compUnInl_pureEval?_queriesAt {O₁ O₂ : Ops S₀} (wt : I.Tag → ℕ)
    (ws : I.smp.Samp → ℕ) {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp (Ops.sum O₁ O₂) I Γ t)
    (h : CompOps IsInlOp c) (ρ : Env Γ) :
    (compUnInl c h).pureEval? ρ = c.pureEval? ρ ∧ (compUnInl c h).queriesAt wt ws ρ = c.queriesAt wt ws ρ := by
  induction c with
  | ret e => exact ⟨congrArg some (exprUnInl_eval e h ρ), rfl⟩
  | bind c _ ihc ihk =>
    simp only [compUnInl, Comp.pureEval?, Comp.queriesAt, (ihc h.1 ρ).1, (ihc h.1 ρ).2, compUnInl_queries]
    cases c.pureEval? ρ with
    | none => exact ⟨rfl, rfl⟩
    | some x => exact ⟨(ihk h.2 (.cons x ρ)).1, by simp [(ihk h.2 (.cons x ρ)).2]⟩
  | ite _ _ _ ihc ihd =>
    simp only [compUnInl, Comp.pureEval?, Comp.queriesAt, exprUnInl_eval]
    split <;> [exact ihc h.2.1 ρ; exact ihd h.2.2 ρ]
  | caseOpt e _ _ ihn ihs =>
    simp only [compUnInl, Comp.pureEval?, Comp.queriesAt, exprUnInl_eval]
    cases e.eval ρ with | none => exact ihn h.2.1 ρ | some v => exact ihs h.2.2 (.cons v ρ)
  | caseSum e _ _ ihl ihr =>
    simp only [compUnInl, Comp.pureEval?, Comp.queriesAt, exprUnInl_eval]
    cases e.eval ρ with | inl x => exact ihl h.2.1 (.cons x ρ) | inr y => exact ihr h.2.2 (.cons y ρ)
  | sample _ _ | query _ _ | iter _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _
  | consumeFirstM _ _ _ _ | foldM _ _ _ _ => exact ⟨rfl, by simp [compUnInl, Comp.queriesAt, compUnInl_queries]⟩

private theorem queriesAt_bind_pure (wt : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    {Γ : List (Ty S₀)} {t u : Ty S₀} (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u)
    (ρ : Env Γ) {x : t.denote} (h : c.pureEval? ρ = some x) :
    (Comp.bind c k).queriesAt wt ws ρ = k.queriesAt wt ws (.cons x ρ) := by
  simp [Comp.queriesAt, h, Comp.queriesAt_eq_zero_of_pureEval? wt ws c ρ h]

private theorem queriesAt_liftC_reSampC_le_of_compBoundL {ι' : Type} {T' : OracleSpec ι'}
    (fn : SampFn I) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl (reSampI I fn) T')
    (hcost : ∀ o io, tbl o = some io → 1 ≤ O.cost o)
    {Γ : List (Ty S₀)} {u : Ty S₀} {c : Comp O I Γ u} {ρ : Env Γ} {D : Nat}
    (h : CompBoundL c ρ D) :
    122 * (liftC (reSampI I fn) Emb tbl stbl (reSampC fn c)).queriesAt
      (wOp (reSampI I fn) Emb tbl stbl) (fun _ => 0) ρ ≤ D := by
  set wt := wOp (reSampI I fn) Emb tbl stbl
  have hQ : ∀ {Δ : List (Ty S₀)} {v : Ty S₀} (d : Comp O I Δ v),
      (liftC (reSampI I fn) Emb tbl stbl (reSampC fn d)).queries wt (fun _ => 0) ≤ d.cost := fun d => by
    have := liftC_queries_wOp_le_cost (I := reSampI I fn) (Emb := Emb) (stbl := stbl) hcost (reSampC fn d)
    rwa [cost_reSampC] at this
  have hQA : ∀ {Δ : List (Ty S₀)} {v : Ty S₀} (d : Comp O I Δ v) (σ : Env Δ),
      (liftC (reSampI I fn) Emb tbl stbl (reSampC fn d)).queriesAt wt (fun _ => 0) σ ≤ d.cost :=
    fun d σ => (Comp.queriesAt_le_queries _ _ _ σ).trans (hQ d)
  induction h with
  | static c ρ hD => have := hQA c ρ; omega
  | bind_ret hno _ hD ihk =>
    obtain ⟨pe, _⟩ := liftE_noExecOpLoop (reSampI I fn) Emb tbl stbl _ _ hno
    dsimp only [reSampC, liftC]; rw [queriesAt_bind_pure _ _ _ _ _ pe]; omega
  | bind_cost _ hD ihc =>
    rename_i c0 k0 ρ0 _ _ _; have hk := hQ k0
    simp only [reSampC, liftC, Comp.queriesAt]
    rcases (liftC (reSampI I fn) Emb tbl stbl (reSampC fn c0)).pureEval? ρ0 with _ | x
    · dsimp only; omega
    · have := hQA k0 (.cons x ρ0); dsimp only; omega
  | ite hno h₁ h₂ hD ih₁ ih₂ =>
    rename_i b0 c₁ c₂ ρ0 _ _ _
    obtain ⟨pb, _⟩ := liftE_noExecOpLoop (reSampI I fn) Emb tbl stbl b0 ρ0 hno
    simp only [reSampC, liftC]; split_ifs
    · simp only [Comp.queriesAt]
      cases hbv : b0.eval ρ0 <;> [have := ih₂ hbv; have := ih₁ hbv] <;>
        simp only [hbv, Bool.false_eq_true, ↓reduceIte] at hD ⊢ <;> omega
    · rw [queriesAt_bind_pure _ _ _ _ _ pb]
      cases hbv : b0.eval ρ0 <;>
        [ (have := ih₂ hbv; have hwk := queriesAt_renameM wt (fun _ => 0) (ξ := fun ⦃_⦄ v => .succ v)
            (ρ₂ := Env.cons (t := .bool) false ρ0) (liftC _ Emb tbl stbl (reSampC fn c₂)) fun _ _ => rfl);
          (have := ih₁ hbv; have hwk := queriesAt_renameM wt (fun _ => 0) (ξ := fun ⦃_⦄ v => .succ v)
            (ρ₂ := Env.cons (t := .bool) true ρ0) (liftC _ Emb tbl stbl (reSampC fn c₁)) fun _ _ => rfl) ] <;>
        (simp only [Comp.queriesAt, hbv, Bool.false_eq_true, ↓reduceIte, Expr.eval, Env.get, hwk] at hD ⊢; omega)
  | caseSum_inl hno he _ hD ihl =>
    rename_i _ t₁ t₂ _ e0 l0 _ ρ0 x0 _ _ _
    obtain ⟨pe, _⟩ := liftE_noExecOpLoop (reSampI I fn) Emb tbl stbl e0 ρ0 hno
    simp only [reSampC, liftC]; split_ifs
    · simp only [Comp.queriesAt, he]; omega
    · have hwk := queriesAt_renameM wt (fun _ => 0) (ξ := liftRen fun _ v => v.succ)
        (ρ₁ := Env.cons (t := t₁) x0 ρ0) (ρ₂ := Env.cons x0 (Env.cons (t := .sum t₁ t₂) (.inl x0) ρ0))
        (liftC _ Emb tbl stbl (reSampC fn l0)) fun _ v => by cases v <;> rfl
      rw [queriesAt_bind_pure _ _ _ _ _ pe]; simp only [Comp.queriesAt, he, Expr.eval, Env.get, hwk]; omega
  | caseSum_inr hno he _ hD ihr =>
    rename_i _ t₁ t₂ _ e0 _ r0 ρ0 y0 _ _ _
    obtain ⟨pe, _⟩ := liftE_noExecOpLoop (reSampI I fn) Emb tbl stbl e0 ρ0 hno
    simp only [reSampC, liftC]; split_ifs
    · simp only [Comp.queriesAt, he]; omega
    · have hwk := queriesAt_renameM wt (fun _ => 0) (ξ := liftRen fun _ v => v.succ)
        (ρ₁ := Env.cons (t := t₂) y0 ρ0) (ρ₂ := Env.cons y0 (Env.cons (t := .sum t₁ t₂) (.inr y0) ρ0))
        (liftC _ Emb tbl stbl (reSampC fn r0)) fun _ v => by cases v <;> rfl
      rw [queriesAt_bind_pure _ _ _ _ _ pe]; simp only [Comp.queriesAt, he, Expr.eval, Env.get, hwk]; omega
end QueriesAtTransfer

/-! ## §3. Count Bounds on `haltedPureKindRedSat` & `RAMPhaseMPrimCountAt` Packaging -/

section RkCount
variable {Pt : Type} [BitCodec Pt] (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
  (qep w : ℕ) (hw : RAMWordWindow w) (b : QueryBudget) (qStart qDR qInst : ℕ)

abbrev rOrig :=
  (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
    b qStart qDR qInst).kindRed

@[expose] def cStepKC : Fin 2 → ℕ := fun k =>
  if k = 1 then min (rOrig S ℓ MP qep b qStart qDR qInst).handle.cost
      (2 * bits (onlineClampedBudget b).q_total + 1610)
  else (rOrig S ℓ MP qep b qStart qDR qInst).handle.cost

theorem Rk_init_queries_wtC_le :
    (haltedPureKindRedSat S ℓ MP qep w hw b qStart qDR qInst).init.queries
      (wtC (hw := hwPos hw)) (fun _ => 0) ≤ (rOrig S ℓ MP qep b qStart qDR qInst).init.cost :=
  ((compUnInl_queries _ _ _ _).trans (compUnInl_queries _ _ _ _)).trans_le
    (inlR_liftC_reSampC_queries_wtC_le _)

attribute [local irreducible] Computational.Proofs.E2E.Dsl.CompositionHaltedReds.redsHalted in
theorem Rk_finish_queries_wtC_le :
    (haltedPureKindRedSat S ℓ MP qep w hw b qStart qDR qInst).finish.queries
      (wtC (hw := hwPos hw)) (fun _ => 0) ≤ (rOrig S ℓ MP qep b qStart qDR qInst).finish.cost :=
  ((compUnInl_queries _ _ _ _).trans (compUnInl_queries _ _ _ _)).trans_le
    (inlR_liftC_reSampC_queries_wtC_le _)

theorem Rk_handle_queriesAt_wtC_le
    (s : (haltedPureKindRedSat S ℓ MP qep w hw b qStart qDR qInst).σ.denote)
    (t : (bhTargetGameSpec S ℓ (BitVec 512)).Domain) :
    (haltedPureKindRedSat S ℓ MP qep w hw b qStart qDR qInst).handle.queriesAt
      (wtC (hw := hwPos hw)) (fun _ => 0)
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) ≤
      cStepKC S ℓ MP qep b qStart qDR qInst (bhQueryKind t) := by
  have hst : (haltedPureKindRedSat S ℓ MP qep w hw b qStart qDR qInst).handle.queriesAt
      (wtC (hw := hwPos hw)) (fun _ => 0)
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) ≤
      (rOrig S ℓ MP qep b qStart qDR qInst).handle.cost :=
    (Comp.queriesAt_le_queries _ _ _ _).trans
      (((compUnInl_queries _ _ _ _).trans (compUnInl_queries _ _ _ _)).trans_le
        (inlR_liftC_reSampC_queries_wtC_le _))
  by_cases hk : bhQueryKind t = 1
  · obtain ⟨sec, rfl⟩ : ∃ sec, t = .inl (.inl (.roQuery sec)) := by
      rcases t with (q | _) | _ <;> try (simp [bhQueryKind] at hk)
      cases q <;> first | exact ⟨_, rfl⟩ | (simp at hk)
    simp only [cStepKC, hk, ↓reduceIte]
    refine le_min hst ?_
    have hS := queriesAt_liftC_reSampC_le_of_compBoundL (atomicSampFn ℓ Pt w (hwPos hw))
      (modelE ℓ Pt (keyIndSpec S)) (modelRawTbl ℓ Pt (keyIndSpec S) MP)
      (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hw)))
      (fun o _ _ => atomicE2EOps_one_le_cost ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT o)
      (redsHalted_kindRed_roQuery_compBoundL S ℓ Pt MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
        qep b qStart qDR qInst s sec)
    refine ((compUnInl_pureEval?_queriesAt _ _ _ _ _).2.trans
      ((compUnInl_pureEval?_queriesAt _ _ _ _ _).2.trans
        (inlR_pureEval?_queriesAt _ _ _ _ _).2)).trans_le ?_
    rw [wtC_inl_eq_wOp]; exact Nat.le_of_mul_le_mul_left hS (by norm_num)
  · simp only [cStepKC, hk, ↓reduceIte]; exact hst
end RkCount

section Package
@[expose] def wtInl {α β : Type} : α ⊕ β → ℕ
  | .inl _ => 1
  | .inr _ => 0

theorem wtInl_head {α β : Type} [BitCodec α] [BitCodec β] (bs : List Bool) (q : α ⊕ β)
    (rest : List Bool) (h : BitCodec.decode (α := α ⊕ β) bs = some (q, rest))
    (hh : bs.head? = some false) : 1 ≤ wtInl q := by
  have := decode_sum_head_false_isLeft bs q rest h hh
  rcases q with _ | _ <;> [exact le_rfl; simp at this]

theorem wtInl_toQ_le_wtC {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw : 0 < w}
    (g : (compKindIface S ℓ Pt MP w hw).Tag) (x : ((compKindIface S ℓ Pt MP w hw).dom g).denote) :
    wtInl ((compKindIso S ℓ Pt MP w hw).toQ ⟨g, x⟩) ≤ wtC g := by
  rw [wtC_eq_toQ g x]
  rcases (compKindIso S ℓ Pt MP w hw).toQ ⟨g, x⟩ with _ | _ <;> exact le_rfl
end Package

/-! ## §4. `SOKD` Op Classifications, `wtIO`, `rkArgCap`, & Zero-IO Certificates -/

@[expose] def rkBOrig : ℕ := 40000

theorem ramWordWindow_ge64 {w : ℕ} (hWin : RAMWordWindow w) : 64 ≤ w ∧ w ≤ 192 :=
  ⟨hWin.1, hWin.2⟩

@[expose] def isIOOp {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (atomicE2EOps ℓ P C K decT encT).Op → Bool
  | .inl (.inr .checkRatchetKeyOnCurve) | .inr (.inr (.inl .signalMsgVerifyMac))
  | .inr (.inr (.inl .aes256CbcDec)) | .inr (.inr (.inl .aes256CbcEnc))
  | .inr (.inr (.inl .signalMsgEncode)) | .inr (.inr (.inr (.inl .spqrBraidRecv))) => true
  | _ => false

@[expose] def isSpqrStateOp {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (atomicE2EOps ℓ P C K decT encT).Op → Bool
  | .inr (.inr (.inr (.inl .spqrChainAddEpoch))) | .inr (.inr (.inr (.inl .spqrBraidSend))) => true
  | _ => false

@[expose] def wtIO {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw : 0 < w} :
    (compKindIface S ℓ Pt MP w hw).Tag → ℕ
  | .inl (.inl ⟨o, _⟩) => if isIOOp o then 1 else 0
  | _ => 0

@[expose] def rkArgCap {S : Setup} (ℓ nIO : ℕ) {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw : 0 < w} :
    (compKindIface S ℓ Pt MP w hw).Tag → ℕ
  | .inl (.inl ⟨o, _⟩) =>
      if isIOOp o then nIO + 2 ^ 22 else if isSpqrStateOp o then 2 ^ 22 else 65536
  | .inl (.inr (.inr _)) => nIO + 2 ^ 22
  | _ => 65536

@[expose] def rkQueryArgOK {S : Setup} (ℓ nIO : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) {w : ℕ} (hw : 0 < w)
    (g : (compKindIface S ℓ Pt MP w hw).Tag)
    (x : ((compKindIface S ℓ Pt MP w hw).dom g).denote) : Prop :=
  (BitCodec.encode ((compKindBij S ℓ Pt MP w hw).toQ g x)).length ≤ rkArgCap ℓ nIO g

section WtIOQueries
private theorem liftE_queries_zero {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S₀ T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (wt : (withOpQ I Emb tbl stbl).Tag → ℕ) {P : O.Op → Prop}
    (hwt : ∀ o (h : (tbl o).isSome = true), P o → wt (.inl ⟨o, h⟩) = 0)
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (he : ExprOps P e) :
    (liftE I Emb tbl stbl e).queries wt (fun _ => 0) = 0 := by
  induction e with
  | op o _ ih =>
    simp only [liftE, guardQ]; split_ifs with h
    · simp only [Comp.queries, hwt o h he.1, ih he.2]
    · simp only [Comp.queries]
    · simp only [Comp.queries, ih he.2]
  | _ =>
    simp only [liftE, guardQ]; try split_ifs
    all_goals simp only [Comp.queries, Comp.wk1, Comp.wk2, Comp.renameM_queries, Nat.add_zero,
      Nat.zero_add, Nat.mul_zero] at *
    all_goals first | omega | (simp only [ExprOps] at he; grind)

private theorem liftC_queries_zero {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S₀ T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (wt : (withOpQ I Emb tbl stbl).Tag → ℕ) {P : O.Op → Prop}
    (hwt : ∀ o (h : (tbl o).isSome = true), P o → wt (.inl ⟨o, h⟩) = 0)
    (hinr : ∀ g, wt (.inr g) = 0)
    {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) (hc : CompOps P c) :
    (liftC I Emb tbl stbl c).queries wt (fun _ => 0) = 0 := by
  induction c with
  | ret e => exact liftE_queries_zero I Emb tbl stbl wt hwt e hc
  | sample s e =>
    have he := liftE_queries_zero I Emb tbl stbl wt hwt e hc
    simp only [liftC]
    by_cases hs : (stbl s).isSome = true
    · rw [dite_eq_left_of_eq_true (eq_true hs)]
      by_cases hq : qFree tbl e = true <;>
        simp only [hq, ↓reduceIte, Bool.false_eq_true, Comp.queries, hinr, he, Nat.add_zero]
    · rw [dite_eq_right_of_eq_false (eq_false hs)]
      by_cases hq : qFree tbl e = true <;>
        simp only [hq, ↓reduceIte, Bool.false_eq_true, Comp.queries, he, Nat.add_zero]
  | query _ e =>
    have he := liftE_queries_zero I Emb tbl stbl wt hwt e hc
    simp only [liftC]
    by_cases hq : qFree tbl e = true <;>
      simp only [hq, ↓reduceIte, Bool.false_eq_true, Comp.queries, hinr, he, Nat.add_zero]
  | bind _ _ ih1 ih2 => simp only [liftC, Comp.queries, ih1 hc.1, ih2 hc.2]
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
    have hb := liftE_queries_zero I Emb tbl stbl wt hwt b hc.1
    simp only [liftC]; split_ifs <;>
      simp only [Comp.queries, Comp.wk1, Comp.renameM_queries, hb, ih1 hc.2.1, ih2 hc.2.2,
        max_self, Nat.add_zero]
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    have he := liftE_queries_zero I Emb tbl stbl wt hwt e hc.1
    simp only [liftC]; split_ifs <;>
      simp only [Comp.queries, Comp.renameM_queries, he, ih hc.2, Nat.mul_zero, Nat.add_zero]
  | consumeFirstM _ l _ mk ih =>
    have hl := liftE_queries_zero I Emb tbl stbl wt hwt l hc.1
    have hmk := liftE_queries_zero I Emb tbl stbl wt hwt mk hc.2.2
    simp only [liftC]; split_ifs <;>
      simp only [Comp.queries, Comp.renameM_queries, hl, hmk, ih hc.2.1, Nat.mul_zero, Nat.add_zero]
  | foldM _ l z _ ih =>
    have hl := liftE_queries_zero I Emb tbl stbl wt hwt l hc.1
    have hz := liftE_queries_zero I Emb tbl stbl wt hwt z hc.2.1
    simp only [liftC]; split_ifs <;>
      simp only [Comp.queries, Comp.wk1, Comp.renameM_queries, hl, hz, ih hc.2.2,
        Nat.mul_zero, Nat.add_zero]

private theorem exprOps_liftE2EExpr_noOps {ℓ : ℕ} {Pt : Type} {P : Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Q : (atomicE2EOps ℓ P C K decT encT).Op → Prop}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (e : Expr (e2eOps ℓ P C K decT encT) Γ t)
    (he : ExprOps (fun _ => False) e) :
    ExprOps Q (liftE2EExpr (Pt := Pt) e) := by
  induction e with
  | op _ _ => exact nomatch he.1
  | _ => simp only [liftE2EExpr, ExprOps] at he ⊢; try grind

private theorem inlR_queries_wtIO_zero {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hWin : RAMWordWindow w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t)
    (hc : CompOps (fun o => isIOOp o = false) c) :
    (Comp.inlR _ _ (liftC _ _ _ _ (reSampC (I := e2eKeyIndTargetIface S ℓ Pt)
      (atomicSampFn ℓ Pt w (hwPos hWin)) c))).queries
      (wtIO (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hwPos hWin))
      (fun _ => 0) = 0 :=
  (Comp.inlR_queries _ _ _).trans
    (liftC_queries_zero _ _ _ _ _ (fun o _ ho => by simp [wtIO, ho])
      (fun _ => by simp [wtIO]) _ ((compOps_reSampC _ (fun o => isIOOp o = false) c).2 hc))

private theorem pureKindRedOf_init_queries_wtIO_zero {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hWin : RAMWordWindow w)
    (R : CostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (bhTargetGameSpec S ℓ (BitVec 512))
      (e2eTargetGameCodec S ℓ Pt) .unit .unit .bool .bool)
    (hc : CompOps (fun o => isIOOp o = false) R.init) :
    (withCodecSat w (pureKindRedOf S ℓ Pt MP w (hwPos hWin) R)).init.queries
      (wtIO (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hwPos hWin))
      (fun _ => 0) = 0 :=
  ((compUnInl_queries _ _ _ _).trans (compUnInl_queries _ _ _ _)).trans
    (inlR_queries_wtIO_zero S ℓ MP w hWin R.init hc)

private theorem pureKindRedOf_finish_queries_wtIO_zero {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hWin : RAMWordWindow w)
    (R : CostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (bhTargetGameSpec S ℓ (BitVec 512))
      (e2eTargetGameCodec S ℓ Pt) .unit .unit .bool .bool)
    (hc : CompOps (fun o => isIOOp o = false) R.finish) :
    (withCodecSat w (pureKindRedOf S ℓ Pt MP w (hwPos hWin) R)).finish.queries
      (wtIO (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hwPos hWin))
      (fun _ => 0) = 0 :=
  ((compUnInl_queries _ _ _ _).trans (compUnInl_queries _ _ _ _)).trans
    (inlR_queries_wtIO_zero S ℓ MP w hWin R.finish hc)

theorem rk_init_queries_wtIO_zero {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ)
    (hWin : RAMWordWindow w) (b : QueryBudget) (qStart qDR qInst : ℕ) :
    (haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst).init.queries
      (wtIO (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hwPos hWin))
      (fun _ => 0) = 0 := by
  refine pureKindRedOf_init_queries_wtIO_zero S ℓ MP w hWin (rOrig S ℓ MP qep b qStart qDR qInst) ?_
  simp [rOrig, redsHalted, kindRedHalted, mkKindSubprogramsHaltedClamped, initKindC,
    emptyDrvStateAtomicE, Expr.v0, CompOps, ExprOps]

theorem rk_finish_queries_wtIO_zero {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ)
    (hWin : RAMWordWindow w) (b : QueryBudget) (qStart qDR qInst : ℕ) :
    (haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst).finish.queries
      (wtIO (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hwPos hWin))
      (fun _ => 0) = 0 := by
  refine pureKindRedOf_finish_queries_wtIO_zero S ℓ MP w hWin (rOrig S ℓ MP qep b qStart qDR qInst) ?_
  dsimp only [rOrig, redsHalted, kindRedHalted, mkKindSubprogramsHaltedClamped, finishKindClampedE,
    Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.finishKindE, liftLet1E, CompOps, ExprOps,
    Expr.v0, Expr.v1]
  refine ⟨⟨trivial, trivial⟩, (exprOps_renameM _ _).2 (exprOps_liftE2EExpr_noOps _ ?_)⟩
  simp [Computational.Proofs.E2E.Dsl.FreshnessSim.finishKindE, drvWonE, boolEqE, gsB, gsWin,
    drvB, drvInsts, miGs, eLet, orE, eAny, eCaseOpt, v, ExprOps]
end WtIOQueries

end Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindPhaseBase
