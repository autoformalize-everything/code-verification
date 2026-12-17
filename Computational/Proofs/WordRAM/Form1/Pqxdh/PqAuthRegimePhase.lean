/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`PqAuthRegimePrim`, `gsupp_mono_ans`, `pqAuthPrimAnsBridge` in signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim
-- proof-setup: allow-public-import (`KernelSim2` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.Link
-- proof-setup: allow-public-import (`WireSec` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso
-- proof-setup: allow-public-import (`RAMPhaseHaltsAt`, `supportHonest` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
-- proof-setup: allow-public-import (`PhaseOKG`, `GuardedQueriesWithin` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.CompileSim
-- proof-setup: allow-public-import (`wireEval1`, `wireEval2` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.TwoStage
-- proof-setup: allow-public-import (`supportWhere` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.RestrictSupport
-- proof-setup: allow-public-import (`wireAnsPred` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt
-- proof-setup: allow-public-import (`WireIso` in exported signatures)
public import Computational.Proofs.WordRAM.Session.WireTransport
-- proof-setup: allow-public-import (`isGameKind0B`, `isGameKindNonzeroB` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Form1.PhaseFromSpec
import Computational.Proofs.WordRAM.Form1.PhaseOKHalts
import Computational.Proofs.WordRAM.Form1.QueryCapTransfer2
import Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonQueryCaps
import Computational.Proofs.WordRAM.RamLib.Run
import Computational.Proofs.WordRAM.RamLib.Spec
import Computational.Proofs.WordRAM.Session.LiftCompile
import ProofLib.Solvers

/-!
# Shared `PhaseOKG` → `RAMPhaseHaltsAt` / `supportHonest` / `ImplAnsOK` Bridges (`PqAuthRegimePhase`)

Untrusted, proof-side only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Interface-generic bridge layer shared across ALL `Auth` 1-stage and 2-stage arms:
1. Guard / `GuardedQueriesWithin` monotonicity and `supportWhere ⊆ gsupp`;
2. Conjoined-guard `phaseOKG_where_halts_and_sub_guarded`,
   `ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out`, and
   `evalRAMPhase_honest_of_phaseOKG_short_wireIso`;
3. `ImplAnsOK` transport, `res2_prim_queryCaps_along`, and `wireRedR_queriesWithin_reach2`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePhase

open Classical
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits GameWireCodec RAMCfg RAMMacros RAMProgram RAMSnapshot
  ShortAnsAt TwoStageRAMTransducer TwoStageWireSpec evalRAMPhase ramLoad ramRunPhase restrictAnsAt
  wordsFor)
open _root_.ReductionDsl (Comp CostedReduction Env GameCodec Iface Ops Sig TwoStageCostedReduction
  Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (PrimBaseSpec primSpec)
open _root_.SignalPqxdh.Costed (pqAuthPrimIface)
open _root_.SignalPqxdh.Security (authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries AnswersInQ
  GuardedQueriesWithin PhaseOKG WireQueriesWithin compQFit gsupp_bind_elim
  run_simulateQ_ansGuard_inl run_simulateQ_ansGuard_inr wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred FrameDiscipline ansGuard gsupp
  guardRun numRegs wireEval wireEvalA wireSpec)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut ramLoad_pc)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampR2)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl map_some_inj
  simulateQ_liftImpl wireHandlerImpl wireRed wireRedR)
open Computational.Proofs.WordRAM.Compile.StatefulChal (implA unguard unguard_compose)
open Computational.Proofs.WordRAM.Compile.Transducer (blockSpec_supp obind_map_det)
open Computational.Proofs.WordRAM.Compile.TwoStage (wireEval1 wireEval2)
open Computational.Proofs.WordRAM.Form1.PhaseFromSpec (haltCfg ramRunPhase_sim_eq)
open Computational.Proofs.WordRAM.Form1.PhaseOKHalts (mem_support_sim_map_some
  none_mem_support_sim_map phase3_sim_halts)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer2 (mem_support_simOpt' simOpt_lift'
  simOpt_map')
open Computational.Proofs.WordRAM.Form1.RestrictSupport (implWhere specWhere supportWhere
  supportWhere_eq_support_simulateQ supportWhere_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (queries_zero)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf (isGameKind0B isGameKindNonzeroB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (RightQueriesWithin
  answersInQ_implWhere compQFit_true evalRAMPhase_honest_wireIso guardedQueriesWithin_of_compOK_eq
  ramPhaseHaltsAt_wireIso ramRunPhase_where_queries_le rightQueriesWithin_map_iff
  rightQueriesWithin_query_inl rightQueriesWithin_query_inr rightQueriesWithin_simulateQ_of_guarded
  shortAnsAt_wireIso_iff simulateQ_of_compOK_eq_q touched_card_le_of_lt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (evalRAMPhase_honest_of_where
  ramPhaseHaltsAt_of_where)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonQueryCaps (isQueryBoundP_simulateQ_restrictPrim
  liftStateless simulateQ_run'_liftStateless wireEval_bind_isRight_queryBound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt
  (supportWhere_sub_ans_of_guardedQueriesWithin wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (RAMPhaseHaltsAt pqPrimAnsBudget
  supportHonest)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (WireSec)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.RamLib.Run (obind_pure_some)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso eval1Kernel_transport
  eval2Kernel_transport)

/-! ## §1. Guard / `GuardedQueriesWithin` Monotonicity & `supportWhere ⊆ gsupp` -/

/-- Exact `ShortAnsAt primSpec pqPrimAnsBudget` pullback on `pqAuthPrimIface`. -/
@[expose] def AuPrimShortY : AnsPred pqAuthPrimIface := fun t x y =>
  ShortAnsAt primSpec pqPrimAnsBudget
    (pqAuthPrimAnsBridge.toQ t x) (pqAuthPrimAnsBridge.ansFwd t x y)

private theorem wireQueriesWithin_mono {S₁ : Sig} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop) (wt : I₁.Tag → ℕ)
    {α : Type} (oa : OracleComp (unifSpec + wireSpec I₁) α) :
    ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → WireQueriesWithin I₁ Q wt oa r₁ → WireQueriesWithin I₁ Q wt oa r₂ := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _; trivial
  | query_bind q _ ih =>
      intro _ _ hle hq; rcases q with _ | ⟨_, _⟩
      · exact fun v => ih v hle (hq v)
      · exact ⟨hq.1.trans hle, hq.2.1, fun y => ih y (Nat.sub_le_sub_right hle _) (hq.2.2 y)⟩

theorem guardedQueriesWithin_of_compQFit_le {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type}
    {T₁ : OracleSpec ι₁} {I₁ : Iface S₁ T₁} (A : AnsPred I₁)
    (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop)
    {Q_cap : ℕ} {Γ : List (Ty S₁)} {t : Ty S₁} (cm : Comp O₁ I₁ Γ t) (ρ : Env Γ)
    (hle : cm.queries (fun _ => 1) (fun _ => 0) ≤ Q_cap) (hQ : compQFit A Q cm ρ) :
    GuardedQueriesWithin I₁ A Q (fun _ => 1) Q_cap (wireEval cm ρ) :=
  wireQueriesWithin_mono Q (fun _ => 1) _ hle
    (wireEval_queriesWithin A Q (fun _ => 1) (fun _ => 0) cm ρ hQ)

theorem guardedQueriesWithin_of_queries_zero {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type}
    {T₁ : OracleSpec ι₁} {I₁ : Iface S₁ T₁} (A : AnsPred I₁)
    (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop) (Q_cap : ℕ)
    {Γ : List (Ty S₁)} {t : Ty S₁} (cm : Comp O₁ I₁ Γ t) (ρ : Env Γ)
    (h0 : cm.queries (fun _ => 1) (fun _ => 0) = 0) :
    GuardedQueriesWithin I₁ A Q (fun _ => 1) Q_cap (wireEval cm ρ) := by
  have hW : ∀ {β : Type} (oa : OracleComp (unifSpec + wireSpec I₁) β),
      WireQueriesWithin I₁ (fun _ _ => True) (fun _ => 1) oa 0 →
      WireQueriesWithin I₁ Q (fun _ => 1) oa Q_cap := by
    intro β oa; induction oa using OracleComp.inductionOn with
    | pure _ => intro _; trivial
    | query_bind q _ ih =>
        intro hq; rcases q with _ | ⟨_, _⟩
        · exact fun v => ih v (hq v)
        · exact absurd hq.1 (Nat.not_succ_le_zero 0)
  exact hW _ (h0 ▸ wireEval_queriesWithin A (fun _ _ => True) (fun _ => 1) (fun _ => 0) cm ρ
    (compQFit_true A cm ρ))

theorem guardedQueriesWithin_of_shortAnd {S₁ : Sig} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} (ShortY A : AnsPred I₁) (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop)
    (hQA : ∀ g x y, Q g x → ShortY g x y → A g x y)
    {α : Type} (Z : OracleComp (unifSpec + wireSpec I₁) α)
    (h : GuardedQueriesWithin I₁ (fun g x y => ShortY g x y ∧ A g x y) Q (fun _ => 0) 0 Z) :
    GuardedQueriesWithin I₁ ShortY Q (fun _ => 0) 0 Z := by
  induction Z using OracleComp.inductionOn with
  | pure _ => exact GuardedQueriesWithin.pure 0 _
  | query_bind t _ ih =>
      unfold GuardedQueriesWithin at h ⊢
      rcases t with _ | ⟨g, x⟩
      · rw [run_simulateQ_ansGuard_inl] at h ⊢
        simp only [WireQueriesWithin, construct_query_bind] at h ⊢
        exact fun v => ih v (h v)
      · rw [run_simulateQ_ansGuard_inr] at h ⊢
        simp only [WireQueriesWithin, construct_query_bind] at h ⊢
        refine ⟨Nat.zero_le 0, h.2.1, fun y => ?_⟩
        by_cases hSy : ShortY g x y
        · have hAy := hQA g x y h.2.1 hSy
          have hcy := h.2.2 y; simp only [hSy, hAy, and_self, ↓reduceIte] at hcy ⊢; exact ih y hcy
        · simp only [hSy, ↓reduceIte]; trivial

theorem supportWhere_sub_gsupp {S₁ : Sig} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} (A : AnsPred I₁) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I₁) α) :
    supportWhere (wireAnsPred (I := I₁) A) oa ⊆ gsupp I₁ A oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ =>
      intro _ hy; simp only [supportWhere] at hy; subst hy
      simp only [gsupp, Set.mem_ofPred_eq, simulateQ_pure, OptionT.run_pure,
        support_pure, Set.mem_singleton_iff]
  | query_bind t mx ih =>
      intro y hy; rcases t with _ | ⟨g, x⟩
      · obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (show y ∈ ⋃ v, supportWhere (wireAnsPred (I := I₁) A) (mx v) from hy)
        have hy' := ih z hz
        simp only [gsupp, Set.mem_ofPred_eq, run_simulateQ_ansGuard_inl, mem_support_bind_iff] at hy' ⊢
        exact ⟨z, by simp, hy'⟩
      · have hy0 : y ∈ ⋃ (a : (wireSpec I₁).Range ⟨g, x⟩) (_ : A g x a),
            supportWhere (wireAnsPred (I := I₁) A) (mx a) := hy
        simp only [Set.mem_iUnion, exists_prop] at hy0; obtain ⟨a, ha, hv⟩ := hy0
        have hy' := ih a hv
        simp only [gsupp, Set.mem_ofPred_eq, run_simulateQ_ansGuard_inr, mem_support_bind_iff] at hy' ⊢
        exact ⟨a, by simp, by simpa [ha] using hy'⟩

theorem support_simulateQ_subset_gsupp_and {S₁ : Sig} {ι₁ ι' : Type} {T₁ : OracleSpec ι₁}
    {spec' : OracleSpec ι'} (I₁ : Iface S₁ T₁)
    (impl : QueryImpl (unifSpec + wireSpec I₁) (OracleComp spec'))
    (ShortY A : AnsPred I₁) (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop)
    (hShort : ∀ g x y, y ∈ support (impl (.inr ⟨g, x⟩)) → ShortY g x y)
    (hQA : ∀ g x y, Q g x → ShortY g x y → A g x y)
    {α : Type} (Z : OracleComp (unifSpec + wireSpec I₁) α)
    (hQ : GuardedQueriesWithin I₁ (fun g x y => ShortY g x y ∧ A g x y) Q (fun _ => 0) 0 Z) :
    support (simulateQ impl Z) ⊆ gsupp I₁ (fun g x y => ShortY g x y ∧ A g x y) Z := by
  induction Z using OracleComp.inductionOn with
  | pure _ =>
      intro _ hx; simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx
      subst hx; simp [gsupp]
  | query_bind t mx ih =>
      intro z hz; unfold GuardedQueriesWithin at hQ
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        mem_support_bind_iff] at hz
      rcases t with _ | ⟨g, x⟩
      · rw [run_simulateQ_ansGuard_inl] at hQ
        simp only [WireQueriesWithin, construct_query_bind] at hQ
        obtain ⟨v, _, hz'⟩ := hz
        simp only [gsupp, Set.mem_ofPred_eq]
        rw [run_simulateQ_ansGuard_inl, mem_support_bind_iff]
        exact ⟨v, by simp only [support_liftM]; exact ⟨v, rfl⟩, ih v (hQ v) hz'⟩
      · rw [run_simulateQ_ansGuard_inr] at hQ
        simp only [WireQueriesWithin, construct_query_bind] at hQ
        obtain ⟨y, hy, hz'⟩ := hz
        have hSy := hShort g x y hy; have hAy := hQA g x y hQ.2.1 hSy
        have hcy := hQ.2.2 y; simp only [hSy, hAy, and_self, ↓reduceIte] at hcy
        simp only [gsupp, Set.mem_ofPred_eq]
        change some z ∈ support (simulateQ (ansGuard I₁ (fun g x y => ShortY g x y ∧ A g x y))
          (liftM ((unifSpec + wireSpec I₁).query (.inr ⟨g, x⟩)) >>= mx)).run
        rw [run_simulateQ_ansGuard_inr, mem_support_bind_iff]
        refine ⟨y, by simp only [support_liftM]; exact ⟨y, rfl⟩, ?_⟩
        have hih := ih y hcy hz'; simp only [gsupp, Set.mem_ofPred_eq] at hih
        simpa only [hSy, hAy, and_self, ↓reduceIte] using hih

/-! ## §2. Conjoined-Guard `PhaseOKG` → `RAMPhaseHaltsAt` & `supportHonest` -/

section GuardPhaseBridge

variable {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}

private theorem guardRun_pure_none {I : Iface S₀ T} (P : AnsPred I) {α : Type} :
    guardRun I P (pure none : OracleComp (unifSpec + wireSpec I) (Option α)) = pure none := by
  unfold guardRun; simp

private theorem guardRun_inl {I : Iface S₀ T} (B : AnsPred I) {α : Type} (u : unifSpec.Domain)
    (mx : (unifSpec + wireSpec I).Range (.inl u) → OracleComp (unifSpec + wireSpec I) (Option α)) :
    guardRun I B (liftM ((unifSpec + wireSpec I).query (.inl u)) >>= mx) =
      liftM ((unifSpec + wireSpec I).query (.inl u)) >>= fun z => guardRun I B (mx z) := by
  unfold guardRun; rw [run_simulateQ_ansGuard_inl, bind_assoc]

private theorem guardRun_inr {I : Iface S₀ T} (B : AnsPred I) {α : Type} (g : I.Tag)
    (x : (I.dom g).denote)
    (mx : (unifSpec + wireSpec I).Range (.inr ⟨g, x⟩) →
      OracleComp (unifSpec + wireSpec I) (Option α)) :
    guardRun I B (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩)) >>= mx) =
      liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩)) >>= fun y =>
        if B g x y then guardRun I B (mx y) else pure none := by
  unfold guardRun; rw [run_simulateQ_ansGuard_inr, bind_assoc]
  exact congrArg (_ >>= ·) (funext fun y => by by_cases hy : B g x y <;> simp [hy])

private theorem guardRun_and (I : Iface S₀ T) (P A : AnsPred I) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) (Option α)) :
    guardRun I (fun g x y => P g x y ∧ A g x y) oa = guardRun I P (guardRun I A oa) := by
  induction oa using OracleComp.inductionOn with
  | pure o => cases o <;> simp [guardRun]
  | query_bind t _ ih =>
      rcases t with _ | ⟨g, x⟩
      · rw [guardRun_inl, guardRun_inl, guardRun_inl]; exact congrArg (_ >>= ·) (funext ih)
      · rw [guardRun_inr, guardRun_inr, guardRun_inr]; refine congrArg (_ >>= ·) (funext fun y => ?_)
        by_cases hP : P g x y <;> by_cases hA : A g x y <;> simp [hP, hA, ih y]

private theorem map_option_guardRun (I : Iface S₀ T) (P : AnsPred I) {α β : Type} (f : α → β)
    (oa : OracleComp (unifSpec + wireSpec I) (Option α)) :
    Option.map f <$> guardRun I P oa = guardRun I P (Option.map f <$> oa) := by
  induction oa using OracleComp.inductionOn with
  | pure o => cases o <;> simp [guardRun]
  | query_bind t _ ih =>
      rcases t with _ | ⟨g, x⟩
      · rw [map_bind, guardRun_inl, guardRun_inl, map_bind]; exact congrArg (_ >>= ·) (funext ih)
      · rw [map_bind, guardRun_inr, guardRun_inr, map_bind]; refine congrArg (_ >>= ·) (funext fun y => ?_)
        by_cases hP : P g x y <;> simp [hP, ih y]

private theorem run_ansGuard_eq_guardRun_some (I : Iface S₀ T) (A : AnsPred I) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α) :
    (simulateQ (ansGuard I A) oa).run = guardRun I A (some <$> oa) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [guardRun]
  | query_bind t _ ih =>
      rcases t with _ | ⟨g, x⟩
      · rw [map_bind, guardRun_inl, run_simulateQ_ansGuard_inl]; exact congrArg (_ >>= ·) (funext ih)
      · rw [map_bind, guardRun_inr, run_simulateQ_ansGuard_inr]
        exact congrArg (_ >>= ·) (funext fun y => by by_cases hA : A g x y <;> simp [hA, ih y])

private theorem compOK_guardRun_and {I : Iface S₀ T} {P A : AnsPred I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {ρ : Env Γ} {β : Type}
    {Fz : OracleComp (unifSpec + wireSpec I) (Option (t.denote × β))}
    (hEqA : Option.map Prod.fst <$> guardRun I A Fz = wireEvalA I A cm ρ) :
    Option.map Prod.fst <$> guardRun I (fun g x y => P g x y ∧ A g x y) Fz =
      wireEvalA I (fun g x y => P g x y ∧ A g x y) cm ρ := by
  rw [guardRun_and, map_option_guardRun, hEqA]
  unfold wireEvalA; rw [run_ansGuard_eq_guardRun_some, run_ansGuard_eq_guardRun_some, guardRun_and]

private theorem phase3_sim_eq_guarded {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {r : ℕ} {ι' : Type} {spec' : OracleSpec ι'}
    (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec')) (w : ℕ) (M : RAMMacros)
    (p : RAMProgram r) (fuel : ℕ) (snap : RAMSnapshot r) (bs : List Bool) {c0 : RAMCfg r}
    (hload : ramLoad w snap bs = some c0) {lP lB lS tP tB tS hw : ℕ}
    {PostP PostB PostS : RAMCfg r → RAMCfg r → Prop} {gP gS : RAMCfg r → RAMCfg r}
    (hP : BlockSpec (spec := wireSpec I) w M p 0 lP (fun c => c = c0) PostP tP
      (fun c => pure (some (gP c))))
    {V : Type} (Fz : OracleComp (unifSpec + wireSpec I) (Option (V × RAMCfg r)))
    (hB : BlockSpec (spec := wireSpec I) w M p lP lB (fun c => c = gP c0) PostB tB
      (fun _ => Option.map Prod.snd <$> Fz))
    (PreS : RAMCfg r → Prop) (hPreS : ∀ z, some z ∈ support Fz → z.2.pc = lP + lB → PreS z.2)
    (hS : BlockSpec (spec := wireSpec I) w M p (lP + lB) lS PreS PostS tS
      (fun c => pure (some (gS c))))
    (ptr len : Fin r) (hhalt : p[lP + lB + lS]? = some (.halt ptr len))
    (hF : tP + tB + tS + 1 + hw ≤ fuel)
    (hnn : none ∉ support (simulateQ impl Fz))
    (hfit : ∀ z, some z ∈ support Fz →
      Fits w ((gS z.2).data.regs ptr + wordsFor w ((gS z.2).data.regs len)))
    (hwords : ∀ z, some z ∈ support Fz → wordsFor w ((gS z.2).data.regs len) ≤ hw) :
    simulateQ impl (ramRunPhase (spec := wireSpec I) w M p fuel snap bs) =
      Option.map (fun z : V × RAMCfg r => (haltOut w ptr len (gS z.2), haltCfg w ptr len (gS z.2))) <$>
        simulateQ impl Fz := by
  have hB0 : BlockSpec (spec := wireSpec I) w M p (0 + lP) lB (fun c => c = gP c0)
      (fun c c' => PostB c c' ∧ some c' ∈ support (Option.map Prod.snd <$> Fz)) tB
      (fun _ => Option.map Prod.snd <$> Fz) := by rw [Nat.zero_add]; exact blockSpec_supp hB
  have hPB := BlockSpec.seq (blockSpec_supp hP) hB0
    (by rintro c c' - rfl - ⟨-, hs⟩; simpa [eq_comm] using hs)
  have hS0 : BlockSpec (spec := wireSpec I) w M p (0 + (lP + lB)) lS PreS PostS tS
      (fun c => pure (some (gS c))) := by rw [Nat.zero_add]; exact hS
  have hPBS := BlockSpec.seq (blockSpec_supp hPB) hS0 (by
    rintro c c' - rfl hc' ⟨-, hsupp⟩
    simp only [obind_pure_some, support_map, Set.mem_image] at hsupp
    rcases hsupp with ⟨_ | z, ho, he⟩ <;> cases he
    exact hPreS z ho (by simpa using hc'))
  have hBlk := hPBS.congr_f (f' := fun _ => Option.map (gS ∘ Prod.snd) <$> Fz) (by
    rintro c ⟨-, rfl⟩; simp only [obind_pure_some]; exact obind_map_det Fz Prod.snd gS)
  have hsim := fun c' hc' => (mem_support_sim_map_some impl (gS ∘ Prod.snd) Fz c').mp hc'
  rw [ramRunPhase_sim_eq impl w M p fuel snap bs hload hBlk (c0 := c0) rfl ptr len hhalt
    ((none_mem_support_sim_map impl _ Fz).not.mpr hnn)
    (fun c' hc' => by obtain ⟨z, hz, rfl⟩ := hsim c' hc'; exact hfit z (Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset impl _ hz))
    (fun c' hc' => by obtain ⟨z, hz, rfl⟩ := hsim c' hc'; exact hwords z (Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset impl _ hz))
    (hw := hw) (by bound_solve), simulateQ_map, simulateQ_map, Functor.map_map]
  congr 1; funext o; cases o <;> rfl

theorem phaseOKG_where_halts_and_sub_guarded {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : ℕ) (M : RAMMacros)
    (enc : (b : S₀.Base) → S₀.den b → List Bool) (Ans : AnsPred I)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (p : RAMProgram numRegs) (fuel Q : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel)
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hPA : ∀ g x y, Q_dom g x → P ⟨g, x⟩ y → Ans g x y)
    (hGQ : GuardedQueriesWithin I (fun g x y => P ⟨g, x⟩ y ∧ Ans g x y) Q_dom (fun _ => 1) Q
      (wireEval cm ρ)) :
    ∀ o ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M p fuel snap bs),
      o ∈ supportWhere (wireAnsPred (I := I) Ans)
        (ramRunPhase (spec := wireSpec I) w M p fuel snap bs) ∧
      ∃ out c, o = some (out, c) ∧ c.time ≤ fuel ∧ c.queries ≤ Q ∧
        ∃ vr ∈ supportWhere P (wireEval cm ρ), vr ∈ gsupp I Ans (wireEval cm ρ) ∧
          Rel (out, ⟨c.data, c.touched⟩) (m vr) := by
  set PA : AnsPred I := fun g x y => P ⟨g, x⟩ y ∧ Ans g x y
  obtain ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len, hload, hP,
    hpre, hfits, hok, hS, hhalt, hF, hsuf⟩ := h
  obtain ⟨F, hEqA, hJ⟩ := hok ρ hb
  have hEqPA := compOK_guardRun_and (P := fun g x y => P ⟨g, x⟩ y) (hEqA (gP c0))
  have hP1 : (gP c0).pc = lP := by
    obtain ⟨⟨hpc, -⟩, -⟩ := hP.post c0 ⟨ramLoad_pc hload, rfl⟩ (gP c0) (by simp); simpa using hpc
  have hB1 : BlockSpec (spec := wireSpec I) w M p lP lB (fun c => c = gP c0) (fun _ _ => True)
      (time ρ) (fun _ => Option.map Prod.snd <$> F (gP c0)) :=
    (hJ.toBlockSpec.mono (fun c hc => ⟨hc.1, by rw [hc.2]; exact ⟨hpre, hfits⟩⟩)
      (fun _ _ _ h' => ⟨h'.1, trivial⟩) le_rfl).congr_f (fun c hc => by rw [hc.2])
  have hexit : ∀ z, some z ∈ support (F (gP c0)) → z.2.pc = lP + lB ∧
      FrameDiscipline w enc t hb dst room (time ρ) (gP c0) z.1 z.2 ∧
      z.1 ∈ gsupp I Ans (wireEval cm ρ) := fun z hz =>
    let hp := hJ.post (gP c0) hP1 ⟨hpre, hfits⟩ z.1 z.2 hz; ⟨hp.1, hp.2.2⟩
  have hsufz := fun z (hz : some z ∈ support (F (gP c0))) =>
    hsuf z.1 z.2 (hexit z hz).1 (hexit z hz).2.1 (hexit z hz).2.2
  have hNoNone : ∀ (P' : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop),
      Option.map Prod.fst <$> simulateQ (implWhere P') (F (gP c0)) =
        some <$> simulateQ (implWhere P') (wireEval cm ρ) →
      none ∉ support (simulateQ (implWhere P') (F (gP c0))) := fun P' hE hn => by
    have h1 : none ∈ support (Option.map Prod.fst <$> simulateQ (implWhere P') (F (gP c0))) := by
      rw [support_map]; exact ⟨none, hn, rfl⟩
    rw [hE, support_map] at h1; obtain ⟨_, -, he⟩ := h1; cases he
  have hPhaseOf : ∀ (P' : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop),
      none ∉ support (simulateQ (implWhere P') (F (gP c0))) →
      simulateQ (implWhere P') (ramRunPhase (spec := wireSpec I) w M p fuel snap bs) =
        Option.map (fun z : t.denote × RAMCfg numRegs =>
          (haltOut w ptr len (gS z.2), haltCfg w ptr len (gS z.2))) <$>
          simulateQ (implWhere P') (F (gP c0)) := fun P' hnn' =>
    phase3_sim_eq_guarded (implWhere P') w M p fuel snap bs hload hP (F (gP c0)) hB1 PreS
      (fun z hz _ => (hsufz z hz).1) hS ptr len hhalt (by bound_solve) hnn'
      (fun z hz => (hsufz z hz).2.1) (fun z hz => (hsufz z hz).2.2.1)
  have hAQ : AnswersInQ (implWhere (spec := wireSpec I) P) Q_dom PA :=
    answersInQ_implWhere PA Q_dom P (fun g x y hq hp => ⟨hp, hPA g x y hq hp⟩)
  have hEq := simulateQ_of_compOK_eq_q (implWhere P) Q_dom (fun _ => 1) PA hAQ cm ρ (F (gP c0)) hEqPA hGQ
  have hnn := hNoNone P hEq
  have hPhaseEq := hPhaseOf P hnn
  have hEq_ans := simulateQ_of_compOK_eq_q (implWhere (wireAnsPred (I := I) Ans)) (fun _ _ => True)
    (fun _ => 1) Ans
    (answersInQ_implWhere Ans (fun _ _ => True) (wireAnsPred (I := I) Ans) (fun _ _ _ _ hy => hy))
    cm ρ (F (gP c0)) (hEqA (gP c0))
    (wireEval_queriesWithin Ans (fun _ _ => True) (fun _ => 1) (fun _ => 0) cm ρ (compQFit_true Ans cm ρ))
  have hPhaseEq_ans := hPhaseOf (wireAnsPred (I := I) Ans) (hNoNone _ hEq_ans)
  have hSubPA := supportWhere_sub_ans_of_guardedQueriesWithin PA Q_dom (fun _ => 1)
    (guardedQueriesWithin_of_compOK_eq hEqPA hGQ) P (fun g x y hq hp => ⟨hp, hPA g x y hq hp⟩)
  have hSubAns := supportWhere_mono (spec := wireSpec I) (P := wireAnsPred PA)
    (P' := wireAnsPred Ans) (fun _ _ hpa => hpa.2) (F (gP c0))
  have hRQ_phase : RightQueriesWithin
      (simulateQ (implWhere P) (ramRunPhase (spec := wireSpec I) w M p fuel snap bs)) Q := by
    rw [hPhaseEq, rightQueriesWithin_map_iff, ← rightQueriesWithin_map_iff (Option.map Prod.fst),
      hEq, rightQueriesWithin_map_iff]
    refine rightQueriesWithin_simulateQ_of_guarded (implWhere P)
      (fun u => rightQueriesWithin_query_inl u 0) (fun g x => ?_) Q_dom PA hAQ _ hGQ
    simp only [implWhere]; rw [rightQueriesWithin_map_iff]
    exact rightQueriesWithin_query_inr (spec := specWhere (wireSpec I) P) ⟨g, x⟩ 0
  intro o ho
  have ho_sim : o ∈ support (simulateQ (implWhere P)
      (ramRunPhase (spec := wireSpec I) w M p fuel snap bs)) := by
    rwa [← supportWhere_eq_support_simulateQ]
  have ho_ans : o ∈ supportWhere (wireAnsPred (I := I) Ans)
      (ramRunPhase (spec := wireSpec I) w M p fuel snap bs) := by
    rw [supportWhere_eq_support_simulateQ, hPhaseEq_ans, support_map]
    have ho_sim' := ho_sim; rw [hPhaseEq, support_map] at ho_sim'; obtain ⟨oz, hoz, rfl⟩ := ho_sim'
    rw [← supportWhere_eq_support_simulateQ] at hoz ⊢; exact ⟨oz, hSubAns (hSubPA hoz), rfl⟩
  obtain ⟨z, hz, rfl, htime⟩ := phase3_sim_halts (implWhere P) w M p fuel snap bs hload hP (F (gP c0))
    hB1 PreS (fun z hz _ => (hsufz z hz).1) hS ptr len hhalt (by bound_solve) hnn
    (fun z hz => (hsufz z hz).2.1) (fun z hz => (hsufz z hz).2.2.1) o ho_sim
  have hzr := Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset (implWhere P) _ hz
  refine ⟨ho_ans, _, _, rfl, by bound_solve, ramRunPhase_where_queries_le P w M p fuel snap bs Q hRQ_phase ho,
    z.1, ?_, (hexit z hzr).2.2, (hsufz z hzr).2.2.2⟩
  rw [supportWhere_eq_support_simulateQ]
  have h1 : some z.1 ∈ support (Option.map Prod.fst <$> simulateQ (implWhere P) (F (gP c0))) := by
    rw [support_map]; exact ⟨some z, hz, rfl⟩
  rw [hEq, support_map] at h1; obtain ⟨vr, hvr, he⟩ := h1; cases he; exact hvr

theorem ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso (wireSpec I) W)
    (w : ℕ) (M : RAMMacros) (enc : (b : S₀.Base) → S₀.den b → List Bool) (Ans : AnsPred I)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (p : RAMProgram numRegs) (fuel Q Sp : ℕ) (ansW : W.Domain → ℕ)
    (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (X : List Bool → Prop) (post : List Bool → RAMSnapshot numRegs → Prop)
    (hOK : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel)
    (hPA : ∀ g x y, Q_dom g x → ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y → Ans g x y)
    (hGQ : GuardedQueriesWithin I
      (fun g x y => ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y ∧ Ans g x y)
      Q_dom (fun _ => 1) Q (wireEval cm ρ))
    (hRun : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (I := I) Ans)
        (ramRunPhase (spec := wireSpec I) w M p fuel snap bs) →
      (∀ a ∈ c_end.touched, a < Sp) ∧ X out)
    (hPost : ∀ out (s : RAMSnapshot numRegs) v,
      (∀ a ∈ s.touched, a < Sp) → X out →
      v ∈ supportWhere (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) (wireEval cm ρ) →
      v ∈ gsupp I Ans (wireEval cm ρ) → Rel (out, s) (m v) → post out s) :
    RAMPhaseHaltsAt W w M p fuel Q Sp ansW post snap bs := by
  refine ramPhaseHaltsAt_wireIso e (ramPhaseHaltsAt_of_where w M p fuel Q Sp (ansW ∘ e.toQ) post snap bs
    (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) (fun _ _ h => h) fun o ho => ?_)
  obtain ⟨ho_ans, out, c, rfl, htime, hq, v, hvW, hvg, hrel⟩ :=
    phaseOKG_where_halts_and_sub_guarded w M enc Ans Q_dom p fuel Q snap bs cm ρ m Rel hOK
      (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) hPA hGQ o ho
  obtain ⟨ht, hx⟩ := hRun ho_ans
  exact ⟨out, c, rfl, htime, hq, touched_card_le_of_lt ht le_rfl,
    hPost out ⟨c.data, c.touched⟩ v ht hx hvW hvg hrel⟩

private theorem wireQueriesWithin_guardRun_anti {I₁ : Iface S₀ T} {A₁ A₂ : AnsPred I₁}
    (hImp : ∀ g x y, A₁ g x y → A₂ g x y) (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop)
    (wt : I₁.Tag → ℕ) {α : Type} (oa : OracleComp (unifSpec + wireSpec I₁) (Option α)) {rem : ℕ}
    (h : WireQueriesWithin I₁ Q wt (guardRun I₁ A₂ oa) rem) :
    WireQueriesWithin I₁ Q wt (guardRun I₁ A₁ oa) rem := by
  induction oa using OracleComp.inductionOn generalizing rem with
  | pure o => cases o <;> simp [guardRun, WireQueriesWithin]
  | query_bind t _ ih =>
      rcases t with _ | ⟨g, x⟩
      · rw [guardRun_inl] at h ⊢; simp only [WireQueriesWithin, construct_query_bind] at h ⊢
        exact fun z => ih z (h z)
      · rw [guardRun_inr] at h ⊢; simp only [WireQueriesWithin, construct_query_bind] at h ⊢
        refine ⟨h.1, h.2.1, fun (y : (I₁.cod g).denote) => ?_⟩
        have hy := h.2.2 y
        by_cases h1 : A₁ g x y
        · have h2 := hImp g x y h1; simp only [h1, h2, ↓reduceIte] at hy ⊢; exact ih y hy
        · simp only [h1, ↓reduceIte]; trivial

theorem guardedQueriesWithin_anti_ans {I₁ : Iface S₀ T} {A₁ A₂ : AnsPred I₁}
    (hImp : ∀ g x y, A₁ g x y → A₂ g x y) (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop)
    (wt : I₁.Tag → ℕ) {α : Type} (oa : OracleComp (unifSpec + wireSpec I₁) α) {rem : ℕ}
    (h : GuardedQueriesWithin I₁ A₂ Q wt rem oa) : GuardedQueriesWithin I₁ A₁ Q wt rem oa := by
  unfold GuardedQueriesWithin at h ⊢; rw [run_ansGuard_eq_guardRun_some] at h ⊢
  exact wireQueriesWithin_guardRun_anti hImp Q wt (some <$> oa) h

theorem evalRAMPhase_honest_of_phaseOKG_short_wireIso {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] (e : WireIso (wireSpec I) W)
    (w : ℕ) (M : RAMMacros) (enc : (b : S₀.Base) → S₀.den b → List Bool) (Ans : AnsPred I)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop) (p : RAMProgram numRegs) (fuel Q : ℕ)
    (ansW : W.Domain → ℕ) (honestW : (q : W.Domain) → W.Range q → Prop)
    (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (post : List Bool → RAMSnapshot numRegs → Prop)
    (hOK : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel)
    (hHShort : ∀ q a, honestW q a → ShortAnsAt W ansW q a)
    (hPA : ∀ g x y, Q_dom g x → ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y → Ans g x y)
    (hGQ : GuardedQueriesWithin I
      (fun g x y => ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y ∧ Ans g x y)
      Q_dom (fun _ => 1) Q (wireEval cm ρ))
    (hPost : ∀ out (c : RAMCfg numRegs) vr,
      some (out, c) ∈ supportWhere (wireAnsPred (I := I) Ans)
        (ramRunPhase (spec := wireSpec I) w M p fuel snap bs) →
      vr ∈ supportWhere (fun q y => ∃ a, honestW (e.toQ q) a ∧ e.ansBack q a = y) (wireEval cm ρ) →
      vr ∈ gsupp I Ans (wireEval cm ρ) →
      Rel (out, ⟨c.data, c.touched⟩) (m vr) → post out ⟨c.data, c.touched⟩) :
    ∀ pr ∈ supportHonest honestW (evalRAMPhase (spec := W) w M p fuel snap bs), post pr.1 pr.2 := by
  let P_hon : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop :=
    fun q y => ∃ a, honestW (e.toQ q) a ∧ e.ansBack q a = y
  have hHonToShort : ∀ g x y, P_hon ⟨g, x⟩ y → ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y := by
    rintro g x _ ⟨a, ha, rfl⟩; exact (shortAnsAt_wireIso_iff e ansW ⟨g, x⟩ a).mp (hHShort _ a ha)
  have hGQ_hon := guardedQueriesWithin_anti_ans
    (fun g x y (h : P_hon ⟨g, x⟩ y ∧ Ans g x y) => ⟨hHonToShort g x y h.1, h.2⟩)
    Q_dom (fun _ => 1) (wireEval cm ρ) hGQ
  refine evalRAMPhase_honest_wireIso e P_hon honestW (fun _ a h => ⟨a, h, rfl⟩)
    (evalRAMPhase_honest_of_where w M p fuel snap bs P_hon P_hon (fun _ _ h => h) post fun o ho => ?_)
  obtain ⟨ho_ans, out, c, rfl, -, -, vr, hvW, hvg, hrel⟩ :=
    phaseOKG_where_halts_and_sub_guarded w M enc Ans Q_dom p fuel Q snap bs cm ρ m Rel hOK
      P_hon (fun g x y hq hp => hPA g x y hq (hHonToShort g x y hp)) hGQ_hon o ho
  exact ⟨out, c, rfl, hPost out c vr ho_ans hvW hvg hrel⟩

end GuardPhaseBridge

/-! ## §3. `ImplAnsOK` Transport & 2-Stage `queryCaps` Closer -/

/-- Along `impl`, `ansGuard I A` never faults (`none ∉ support`). -/
@[expose] def ImplAnsOK {S_sig : Sig} {ι ι' : Type} {T : OracleSpec ι} {spec' : OracleSpec ι'}
    (I : Iface S_sig T) (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec'))
    (A : AnsPred I) {α : Type} (Z : OracleComp (unifSpec + wireSpec I) α) : Prop :=
  ∀ o ∈ support (simulateQ impl (simulateQ (ansGuard I A) Z).run), o.isSome = true

private theorem sim_ansGuard_inl {S_sig : Sig} {ι ι' : Type} {T : OracleSpec ι}
    {spec' : OracleSpec ι'} (I : Iface S_sig T)
    (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec')) (A : AnsPred I) {α : Type}
    (u : unifSpec.Domain) (mx : (unifSpec + wireSpec I).Range (.inl u) → OracleComp (unifSpec + wireSpec I) α) :
    simulateQ impl (simulateQ (ansGuard I A) (liftM ((unifSpec + wireSpec I).query (.inl u)) >>= mx)).run =
      impl (.inl u) >>= fun v => simulateQ impl (simulateQ (ansGuard I A) (mx v)).run := by
  simp [ansGuard]

private theorem sim_ansGuard_inr {S_sig : Sig} {ι ι' : Type} {T : OracleSpec ι}
    {spec' : OracleSpec ι'} (I : Iface S_sig T)
    (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec')) (A : AnsPred I) {α : Type}
    (g : I.Tag) (x : (I.dom g).denote)
    (mx : (unifSpec + wireSpec I).Range (.inr ⟨g, x⟩) → OracleComp (unifSpec + wireSpec I) α) :
    simulateQ impl (simulateQ (ansGuard I A) (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩)) >>= mx)).run =
      impl (.inr ⟨g, x⟩) >>= fun y =>
        if A g x y then simulateQ impl (simulateQ (ansGuard I A) (mx y)).run else pure none := by
  rw [run_simulateQ_ansGuard_inr, simulateQ_bind, simulateQ_spec_query]
  exact bind_congr fun y => by by_cases hAy : A g x y <;> simp [hAy]

theorem implAnsOK_of_shortQ {S_sig : Sig} {ι ι' : Type} {T : OracleSpec ι}
    {spec' : OracleSpec ι'} (I : Iface S_sig T)
    (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec'))
    (ShortY A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (hShort : ∀ g x y, y ∈ support (impl (.inr ⟨g, x⟩)) → ShortY g x y)
    (hQA : ∀ g x y, Q g x → ShortY g x y → A g x y)
    {α : Type} (Z : OracleComp (unifSpec + wireSpec I) α) {rem : ℕ}
    (hQ : GuardedQueriesWithin I ShortY Q (fun _ => 0) rem Z) :
    ImplAnsOK I impl A Z := by
  induction Z using OracleComp.inductionOn generalizing rem with
  | pure _ =>
      intro _ ho; simp only [simulateQ_pure, OptionT.run_pure, support_pure,
        Set.mem_singleton_iff] at ho; subst ho; rfl
  | query_bind t _ ih =>
      unfold GuardedQueriesWithin at hQ; intro o ho
      rcases t with u | ⟨g, x⟩
      · rw [run_simulateQ_ansGuard_inl] at hQ
        simp only [WireQueriesWithin, construct_query_bind] at hQ
        rw [sim_ansGuard_inl, mem_support_bind_iff] at ho
        obtain ⟨v, _, ho'⟩ := ho; exact ih v (hQ v) o ho'
      · rw [run_simulateQ_ansGuard_inr] at hQ
        simp only [WireQueriesWithin, construct_query_bind] at hQ
        obtain ⟨_, hqx, hcont⟩ := hQ
        rw [sim_ansGuard_inr, mem_support_bind_iff] at ho
        obtain ⟨y, hy, ho'⟩ := ho
        have hyS := hShort g x y hy; have hAy := hQA g x y hqx hyS
        simp only [hAy, ↓reduceIte] at ho'
        have hcy := hcont y; simp only [hyS, ↓reduceIte] at hcy
        exact ih y hcy o ho'

private theorem simulateQ_ansGuard_of_implAnsOK {S_sig : Sig} {ι ι' : Type} {T : OracleSpec ι}
    {spec' : OracleSpec ι'} (I : Iface S_sig T)
    (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec'))
    (A : AnsPred I) {α : Type} (Z : OracleComp (unifSpec + wireSpec I) α)
    (hOK : ImplAnsOK I impl A Z) :
    simulateQ impl (simulateQ (ansGuard I A) Z).run = Option.some <$> simulateQ impl Z := by
  induction Z using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t _ ih =>
      unfold ImplAnsOK at hOK; rcases t with u | ⟨g, x⟩
      · rw [sim_ansGuard_inl] at hOK ⊢
        simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, map_bind]
        refine bind_congr_of_forall_mem_support _ fun v hv => ih v fun o ho =>
          hOK o (by rw [mem_support_bind_iff]; exact ⟨v, hv, ho⟩)
      · rw [sim_ansGuard_inr] at hOK ⊢
        simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, map_bind]
        refine bind_congr_of_forall_mem_support _ fun y hy => ?_
        by_cases hAy : A g x y
        · simp only [hAy, ↓reduceIte]
          exact ih y fun o ho => hOK o (by
            rw [mem_support_bind_iff]; exact ⟨y, hy, by simpa only [hAy, ↓reduceIte] using ho⟩)
        · exfalso; have := hOK none (by rw [mem_support_bind_iff]; exact ⟨y, hy, by simp [hAy]⟩); simp at this

theorem eq_of_implA_along {S_sig : Sig} {ι ι' : Type} {T : OracleSpec ι} {spec' : OracleSpec ι'}
    {I : Iface S_sig T} (A : AnsPred I)
    (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec'))
    {α : Type} (d : α) {X Y : OracleComp (unifSpec + wireSpec I) α}
    (h : simulateQ (implA I A) X = simulateQ (implA I A) Y)
    (hOK : ImplAnsOK I impl A Y) :
    simulateQ impl X = simulateQ impl Y := by
  have h1 : (simulateQ (ansGuard I A) X).run = (simulateQ (ansGuard I A) Y).run :=
    congrArg OptionT.run (by rw [← unguard_compose A, QueryImpl.simulateQ_compose,
      QueryImpl.simulateQ_compose, h])
  have hOKX : ImplAnsOK I impl A X := by unfold ImplAnsOK at hOK ⊢; rwa [h1]
  have h2 := congrArg (simulateQ impl) h1
  rw [simulateQ_ansGuard_of_implAnsOK I impl A X hOKX,
    simulateQ_ansGuard_of_implAnsOK I impl A Y hOK] at h2
  exact map_some_inj d h2

theorem bind_eq_of_coup_implA_along {S_sig : Sig} {ι ι' : Type} {T : OracleSpec ι}
    {spec' : OracleSpec ι'} {I : Iface S_sig T} (A : AnsPred I)
    (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec'))
    {α β γ : Type} {Rel : α → β → Prop}
    {X : OracleComp (unifSpec + wireSpec I) α} {Y : OracleComp (unifSpec + wireSpec I) β}
    (hC : Coup Rel (simulateQ (liftImpl (implA I A)) X) (simulateQ (liftImpl (implA I A)) Y))
    (hOK : ImplAnsOK I impl A Y)
    (f : α → OracleComp spec' γ) (g : β → OracleComp spec' γ)
    (hfg : ∀ a b, b ∈ support (simulateQ impl Y) → Rel a b → f a = g b) :
    (simulateQ impl X >>= f) = (simulateQ impl Y >>= g) := by
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hC
  obtain ⟨J, hJ1, hJ2, hJR⟩ := hC
  let K : OracleComp (unifSpec + wireSpec I) (Option (α × β)) :=
    (Computational.Proofs.WordRAM.Compile.CompileSim2.simOpt (unguard I A) J).run
  have hproj : ∀ {δ : Type} (pr : α × β → δ) (Z0 : OracleComp (unifSpec + wireSpec I) δ),
      pr <$> J = OptionT.lift (simulateQ (implA I A) Z0) →
      Option.map pr <$> K = (simulateQ (ansGuard I A) Z0).run := fun pr Z0 hpr => by
    have h1 : pr <$> Computational.Proofs.WordRAM.Compile.CompileSim2.simOpt (unguard I A) J =
        simulateQ (ansGuard I A) Z0 := by
      rw [simOpt_map', hpr, simOpt_lift', ← QueryImpl.simulateQ_compose, unguard_compose]
    have h2 := congrArg OptionT.run h1; rwa [OptionT.run_map] at h2
  have hYMap : Option.map Prod.snd <$> simulateQ impl K =
      simulateQ impl (simulateQ (ansGuard I A) Y).run := by
    rw [← simulateQ_map, hproj Prod.snd Y hJ2]
  have hXMap : Option.map Prod.fst <$> simulateQ impl K =
      simulateQ impl (simulateQ (ansGuard I A) X).run := by
    rw [← simulateQ_map, hproj Prod.fst X hJ1]
  have hNoNoneK : ∀ z ∈ support (simulateQ impl K), z.isSome = true := by
    intro z hz; rcases z with _ | ⟨_, _⟩
    · exfalso; have hm : (none : Option β) ∈ support (Option.map Prod.snd <$> simulateQ impl K) := by
        rw [support_map]; exact ⟨none, hz, rfl⟩
      rw [hYMap] at hm; have := hOK none hm; simp at this
    · rfl
  have hOKX : ImplAnsOK I impl A X := fun o ho => by
    rw [← hXMap, support_map] at ho; obtain ⟨z, hz, rfl⟩ := ho
    rcases z with _ | ⟨_, _⟩
    · have := hNoNoneK none hz; simp at this
    · rfl
  have hZX : Option.map Prod.fst <$> simulateQ impl K = Option.some <$> simulateQ impl X := by
    rw [hXMap, simulateQ_ansGuard_of_implAnsOK I impl A X hOKX]
  have hZY : Option.map Prod.snd <$> simulateQ impl K = Option.some <$> simulateQ impl Y := by
    rw [hYMap, simulateQ_ansGuard_of_implAnsOK I impl A Y hOK]
  let D : OracleComp spec' γ := simulateQ impl X >>= f
  have hrw : ∀ {δ : Type} (Z0 : OracleComp (unifSpec + wireSpec I) δ) (h : δ → OracleComp spec' γ),
      simulateQ impl Z0 >>= h = (Option.some <$> simulateQ impl Z0) >>= fun o : Option δ => o.elim D h :=
    fun _ _ => by rw [bind_map_left]; rfl
  rw [hrw X f, hrw Y g, ← hZX, ← hZY, bind_map_left, bind_map_left]
  refine bind_congr_of_forall_mem_support _ fun z hz => ?_
  rcases z with _ | ⟨a, b⟩
  · have := hNoNoneK none hz; simp at this
  · have hbSome : some b ∈ support (Option.map Prod.snd <$> simulateQ impl K) := by
      rw [support_map]; exact ⟨some (a, b), hz, rfl⟩
    rw [hZY, support_map] at hbSome; obtain ⟨_, hbY, hbEq⟩ := hbSome; cases hbEq
    have hzK : some (a, b) ∈ support K := by
      rw [← simulateQ_run'_liftStateless impl K] at hz
      exact support_simulateQ_run'_subset (n := OracleComp spec') (liftStateless impl) K () hz
    exact hfg a b hbY (hJR (a, b) (mem_support_simOpt' (unguard I A) J hzK))

theorem res2_prim_queryCaps_along {ιG : Type} {G : OracleSpec.{0, 0} ιG}
    (B_ws : WireSec primSpec PrimBaseSpec pqAuthPrimIface) (f : SampFn pqAuthPrimIface)
    (Ans : AnsPred pqAuthPrimIface)
    {Cd : GameCodec pqAtomicSig G} {rIn ch rIn2 out : Ty pqAtomicSig}
    (Rd : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn .unit .bool ch rIn2 out)
    {YOK : rIn2.denote → Prop}
    (wire : TwoStageWireSpec G primSpec primSpec PrimBaseSpec rIn.denote ch.denote rIn2.denote
      Unit Bool out.denote)
    (R : TwoStageRAMTransducer) (w qFuel q_prim : ℕ)
    (hTot : (reSampR2 f Rd).totalQueries (I := reSampI pqAuthPrimIface f)
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight qFuel ≤ q_prim)
    (oa : OracleComp (unifSpec + G) Bool) (hqOa : oa.IsQueryBoundP (fun q => q.isRight = true) qFuel)
    (x₁ : rIn.denote) (x₂ : rIn2.denote) (hx₂ : YOK x₂)
    (hSim : KernelSim2 B_ws f Ans Rd YOK wire R w qFuel oa x₁)
    (hOK₁ : letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
      ImplAnsOK (reSampI pqAuthPrimIface f)
        (restrictAnsAt (spec := primSpec) pqPrimAnsBudget ∘ₛ (B_ws.reSamp f).wireIso.impl)
        (Ans : AnsPred (reSampI pqAuthPrimIface f))
        (wireEval1 (reSampR2 f Rd) (fun _ => oa) x₁ qFuel wire.cAOut.defaultVal))
    (hOK₂ : letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
      ∀ cm ∈ support (simulateQ
        (restrictAnsAt (spec := primSpec) pqPrimAnsBudget ∘ₛ (B_ws.reSamp f).wireIso.impl)
        (wireEval1 (reSampR2 f Rd) (fun _ => oa) x₁ qFuel wire.cAOut.defaultVal)),
        ImplAnsOK (reSampI pqAuthPrimIface f)
          (restrictAnsAt (spec := primSpec) pqPrimAnsBudget ∘ₛ (B_ws.reSamp f).wireIso.impl)
          (Ans : AnsPred (reSampI pqAuthPrimIface f))
          (wireEval2 (reSampR2 f Rd) cm.2 x₂ qFuel wire.cAOut.defaultVal)) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
        let (_, mid) ← R.eval1Kernel w RAMMacros.none wire (fun _ => oa) x₁ qFuel
        R.eval2Kernel w RAMMacros.none wire mid x₂ qFuel)
      (fun q => q.isRight = true) q_prim :=
  letI := (B_ws.reSamp f).domCodec
  letI := (B_ws.reSamp f).pairCodec
  by
    let J := reSampI pqAuthPrimIface f
    let e := (B_ws.reSamp f).wireIso
    let impl₀ := restrictAnsAt (spec := primSpec) pqPrimAnsBudget
    obtain ⟨_, hC, hStage2⟩ := hSim
    have hLHS : simulateQ impl₀
        (do let (_, mid) ← R.eval1Kernel w RAMMacros.none wire (fun _ => oa) x₁ qFuel
            R.eval2Kernel w RAMMacros.none wire mid x₂ qFuel) =
        (simulateQ (impl₀ ∘ₛ e.impl)
          (R.eval1Kernel w RAMMacros.none (wire.withBridges (wireBridgeT J) (wireBridgeT J))
            (fun _ => oa) x₁ qFuel) >>= fun p =>
          simulateQ (impl₀ ∘ₛ e.impl)
            (R.eval2Kernel w RAMMacros.none (wire.withBridges (wireBridgeT J) (wireBridgeT J))
              p.2 x₂ qFuel)) := by
      rw [simulateQ_bind, eval1Kernel_transport e R w RAMMacros.none wire (wireBridgeT J)
        (wireBridgeT J), ← QueryImpl.simulateQ_compose]
      refine bind_congr fun ⟨_, mid⟩ => ?_
      dsimp only
      rw [eval2Kernel_transport e R w RAMMacros.none wire (wireBridgeT J) (wireBridgeT J),
        ← QueryImpl.simulateQ_compose]
    rw [hLHS, bind_eq_of_coup_implA_along (I := J) Ans (impl₀ ∘ₛ e.impl) hC hOK₁ _ _
      (fun p q hqSup hRel => eq_of_implA_along (I := J) Ans (impl₀ ∘ₛ e.impl) wire.cOut.defaultVal
        (hStage2 p.2 q.2 hRel.2 x₂ hx₂) (hOK₂ q hqSup)), ← simulateQ_bind]
    exact (isQueryBoundP_simulateQ_restrictPrim e _
      (wireEval_bind_isRight_queryBound (reSampR2 f Rd) authPrimIfacePrimQueryWeight
        samplerZeroQueryWeight (fun _ => le_rfl) (fun _ => oa) (fun _ => hqOa) x₁ x₂
        wire.cAOut.defaultVal)).mono hTot

/-! ## §4. 2-Kind `wireRedR` `GuardedQueriesWithin` (`wt = 0`) Walker -/

theorem wireHandlerImpl_reach2_and_queries_zero {S_sig : Sig} {O : Ops S_sig} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S_sig T} {G : OracleSpec κ} {Cd : GameCodec S_sig G}
    {rIn aIn aOut out : Ty S_sig}
    (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (game : GameWireCodec G)
    (Q_in : G.Domain → Prop) (Reach2 : ℕ → ℕ → R.σ.denote → Prop)
    (qFuel m0 m1 : ℕ)
    (hRstep : ∀ c0 c1 s t,
      c0 + c1 < qFuel → c0 ≤ m0 → c1 ≤ m1 →
      (game.kind t = 0 → c0 < m0) → (game.kind t ≠ 0 → c1 < m1) →
      Q_in t → Reach2 c0 c1 s →
      ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))),
        Reach2 (c0 + if game.kind t = 0 then 1 else 0)
          (c1 + if game.kind t = 0 then 0 else 1) v.2)
    (hQstep : ∀ c0 c1 t s,
      c0 + c1 < qFuel → c0 ≤ m0 → c1 ≤ m1 →
      (game.kind t = 0 → c0 < m0) → (game.kind t ≠ 0 → c1 < m1) →
      Q_in t → Reach2 c0 c1 s →
      compQFit A Q R.handle (.cons s (.cons (Cd.qenc t) .nil)))
    {α : Type} (oa : OracleComp (unifSpec + G) α) :
    ∀ (n c0 c1 r0 r1 : ℕ) (s : R.σ.denote),
      c0 + c1 + n = qFuel → c0 + r0 = m0 → c1 + r1 = m1 →
      IsQueryBoundP oa (fun q => q.isRight = true) n →
      IsQueryBoundP oa (fun q => isGameKind0B game q = true) r0 →
      IsQueryBoundP oa (fun q => isGameKindNonzeroB game q = true) r1 →
      AllGameQueries Q_in oa → Reach2 c0 c1 s →
      GuardedQueriesWithin I A Q (fun _ => 0) 0
        ((simulateQ (wireHandlerImpl R.handle) oa).run s) ∧
      (∀ r ∈ gsupp I A ((simulateQ (wireHandlerImpl R.handle) oa).run s),
        ∃ c0' c1', c0' ≤ m0 ∧ c1' ≤ m1 ∧ c0' + c1' ≤ qFuel ∧ Reach2 c0' c1' r.2) := by
  induction oa using OracleComp.inductionOn with
  | pure _ =>
      intro n c0 c1 r0 r1 s hsum hc0 hc1 _ _ _ _ hR
      simp only [simulateQ_pure, StateT.run_pure]
      refine ⟨GuardedQueriesWithin.pure _ _, fun r hr => ?_⟩
      simp only [gsupp, Set.mem_ofPred_eq, simulateQ_pure, OptionT.run_pure, support_pure,
        Set.mem_singleton_iff, Option.some.injEq] at hr
      subst hr; exact ⟨c0, c1, by bound_solve, by bound_solve, by bound_solve, hR⟩
  | query_bind q mx ih =>
      intro n c0 c1 r0 r1 s hsum hc0 hc1 hb hb0 hb1 hG hR
      rw [isQueryBoundP_query_bind_iff] at hb hb0 hb1
      simp only [AllGameQueries, construct_query_bind] at hG
      rcases q with u | t
      · have hrun : ((simulateQ (wireHandlerImpl R.handle)
            (liftM ((unifSpec + G).query (.inl u)) >>= mx)).run s) =
            liftM ((unifSpec + wireSpec I).query (.inl u)) >>=
              fun v => (simulateQ (wireHandlerImpl R.handle) (mx v)).run s := by
          simp [wireHandlerImpl, StateT.run_bind, StateT.run_lift]
        rw [hrun]
        have hih := fun v => ih v n c0 c1 r0 r1 s hsum hc0 hc1
          (by simpa using hb.2 v) (by simpa [isGameKind0B] using hb0.2 v)
          (by simpa [isGameKindNonzeroB] using hb1.2 v) (hG v) hR
        refine ⟨?_, fun r hr => ?_⟩
        · unfold GuardedQueriesWithin; rw [run_simulateQ_ansGuard_inl]
          simp only [WireQueriesWithin, construct_query_bind]; exact fun v => (hih v).1
        · simp only [gsupp, Set.mem_ofPred_eq, run_simulateQ_ansGuard_inl, mem_support_bind_iff] at hr
          obtain ⟨v, -, hrv⟩ := hr; exact (hih v).2 r hrv
      · obtain ⟨n', rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hb; bound_solve⟩
        have hrun : ((simulateQ (wireHandlerImpl R.handle)
            (liftM ((unifSpec + G).query (.inr t)) >>= mx)).run s) =
            wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil)) >>= fun v =>
              (simulateQ (wireHandlerImpl R.handle) (mx (Cd.rdec t v.1))).run v.2 := by
          simp [wireHandlerImpl, StateT.run_bind, StateT.run_mk, bind_map_left]
        rw [hrun]
        have hStep : ∀ (c0' c1' r0' r1' : ℕ),
            c0' + c1' + n' = qFuel → c0' + r0' = m0 → c1' + r1' = m1 →
            (game.kind t = 0 → c0 < m0) → (game.kind t ≠ 0 → c1 < m1) →
            (∀ a, IsQueryBoundP (mx a) (fun q => isGameKind0B game q = true) r0') →
            (∀ a, IsQueryBoundP (mx a) (fun q => isGameKindNonzeroB game q = true) r1') →
            c0' = c0 + (if game.kind t = 0 then 1 else 0) →
            c1' = c1 + (if game.kind t = 0 then 0 else 1) →
            GuardedQueriesWithin I A Q (fun _ => 0) 0
              (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil)) >>= fun v =>
                (simulateQ (wireHandlerImpl R.handle) (mx (Cd.rdec t v.1))).run v.2) ∧
            (∀ r ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil)) >>= fun v =>
                (simulateQ (wireHandlerImpl R.handle) (mx (Cd.rdec t v.1))).run v.2),
              ∃ c0'' c1'', c0'' ≤ m0 ∧ c1'' ≤ m1 ∧ c0'' + c1'' ≤ qFuel ∧ Reach2 c0'' c1'' r.2) := by
          intro c0' c1' r0' r1' hs' hc0' hc1' hk0 hk1 h0' h1' he0 he1
          have hStepQ := wireEval_queriesWithin A Q (fun _ => 0) (fun _ => 0) R.handle _
            (hQstep c0 c1 t s (by bound_solve) (by bound_solve) (by bound_solve) hk0 hk1 hG.1 hR)
          rw [queries_zero R.handle] at hStepQ
          have hCont := fun v (hv : v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil)))) =>
            ih (Cd.rdec t v.1) n' c0' c1' r0' r1' v.2 hs' hc0' hc1' (by simpa using hb.2 _)
              (h0' _) (h1' _) (hG.2 _)
              (he0 ▸ he1 ▸ hRstep c0 c1 s t (by bound_solve) (by bound_solve) (by bound_solve) hk0 hk1 hG.1 hR v hv)
          exact ⟨(GuardedQueriesWithin.bind hStepQ (n₂ := 0) fun v hv => (hCont v hv).1).mono (by bound_solve),
            fun r hr => let ⟨v, hv, hrv⟩ := gsupp_bind_elim hr; (hCont v hv).2 r hrv⟩
        by_cases hki : game.kind t = 0
        · have hk0t : isGameKind0B game (.inr t) = true := by simp [isGameKind0B, hki]
          have hk1t : isGameKindNonzeroB game (.inr t) = false := by simp [isGameKindNonzeroB, hki]
          rw [hk0t] at hb0; rw [hk1t] at hb1
          simp only [↓reduceIte, not_true_eq_false, false_or, Bool.false_eq_true, not_false_eq_true,
            true_or, true_and] at hb0 hb1
          have hr0 : 0 < r0 := hb0.1
          exact hStep (c0 + 1) c1 (r0 - 1) r1 (by bound_solve) (by bound_solve) hc1
            (fun _ => by bound_solve) (fun h => absurd hki h) hb0.2 hb1
            (by simp [hki]) (by simp [hki])
        · have hk0t : isGameKind0B game (.inr t) = false := by simp [isGameKind0B, hki]
          have hk1t : isGameKindNonzeroB game (.inr t) = true := by simp [isGameKindNonzeroB, hki]
          rw [hk0t] at hb0; rw [hk1t] at hb1
          simp only [↓reduceIte, not_true_eq_false, false_or, Bool.false_eq_true, not_false_eq_true,
            true_or, true_and] at hb0 hb1
          have hr1 : 0 < r1 := hb1.1
          exact hStep c0 (c1 + 1) r0 (r1 - 1) (by bound_solve) hc0 (by bound_solve)
            (fun h => absurd h hki) (fun _ => by bound_solve) hb0 hb1.2
            (by simp [hki]) (by simp [hki])

theorem wireRedR_queriesWithin_reach2 {S_sig : Sig} {O : Ops S_sig} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S_sig T} {G : OracleSpec κ} {Cd : GameCodec S_sig G}
    {rIn aIn aOut out : Ty S_sig}
    (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (game : GameWireCodec G)
    (Q_in : G.Domain → Prop) (Reach2 : ℕ → ℕ → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel m0 m1 : ℕ)
    (hRinit : ∀ v ∈ gsupp I A (wireEval R.init (.cons x .nil)), Reach2 0 0 v.2)
    (hRstep : ∀ c0 c1 s t,
      c0 + c1 < qFuel → c0 ≤ m0 → c1 ≤ m1 →
      (game.kind t = 0 → c0 < m0) → (game.kind t ≠ 0 → c1 < m1) →
      Q_in t → Reach2 c0 c1 s →
      ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))),
        Reach2 (c0 + if game.kind t = 0 then 1 else 0)
          (c1 + if game.kind t = 0 then 0 else 1) v.2)
    (hQinit : compQFit A Q R.init (.cons x .nil))
    (hQstep : ∀ c0 c1 t s,
      c0 + c1 < qFuel → c0 ≤ m0 → c1 ≤ m1 →
      (game.kind t = 0 → c0 < m0) → (game.kind t ≠ 0 → c1 < m1) →
      Q_in t → Reach2 c0 c1 s →
      compQFit A Q R.handle (.cons s (.cons (Cd.qenc t) .nil)))
    (hQfin : ∀ c0 c1 s b,
      c0 ≤ m0 → c1 ≤ m1 → c0 + c1 ≤ qFuel → Reach2 c0 c1 s →
      compQFit A Q R.finish (.cons s (.cons b .nil)))
    (oa : OracleComp (unifSpec + G) aOut.denote)
    (hQ : IsQueryBoundP oa (fun q => q.isRight = true) qFuel)
    (hQ0 : IsQueryBoundP oa (fun q => isGameKind0B game q = true) m0)
    (hQ1 : IsQueryBoundP oa (fun q => isGameKindNonzeroB game q = true) m1)
    (hG : AllGameQueries Q_in oa) :
    GuardedQueriesWithin I A Q (fun _ => 0) 0 (wireRedR R (fun _ => oa) x) := by
  unfold wireRedR wireRed
  have hInitQ := wireEval_queriesWithin A Q (fun _ => 0) (fun _ => 0) R.init _ hQinit
  rw [queries_zero R.init] at hInitQ
  refine (GuardedQueriesWithin.bind hInitQ (n₂ := 0) fun p hp => ?_).mono (by bound_solve)
  have hloop := wireHandlerImpl_reach2_and_queries_zero A Q R game Q_in Reach2 qFuel m0 m1
    hRstep hQstep oa qFuel 0 0 m0 m1 p.2 (by bound_solve) (by bound_solve) (by bound_solve)
    hQ hQ0 hQ1 hG (hRinit p hp)
  refine (GuardedQueriesWithin.bind hloop.1 (n₂ := 0) fun r hr => ?_).mono (by bound_solve)
  obtain ⟨c0', c1', hc0', hc1', hsum', hR'⟩ := hloop.2 r hr
  have hFinQ := wireEval_queriesWithin A Q (fun _ => 0) (fun _ => 0) R.finish _
    (hQfin c0' c1' r.2 r.1 hc0' hc1' hsum' hR')
  rwa [queries_zero R.finish] at hFinQ

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePhase
