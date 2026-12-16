/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.OracleWordRAM
public import Computational.Specifications.MainSecurity.RAMCore
public import Computational.Proofs.IntermediateSpecs.Session.NativeCodecs
public import Computational.Proofs.WordRAM.Compile.CanonQueries -- proof-setup: allow-public-import GenCanonC and QueryCodeCanonOn appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth -- proof-setup: allow-public-import CompOps and ExprOps appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.CompCompile -- proof-setup: allow-public-import CompXB, ExtCodeC, compLen, compReq, compileComp appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.CompCompileOn -- proof-setup: allow-public-import QueriesIn and QueryCodeOKOn appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.CompileRed -- proof-setup: allow-public-import PhaseCode and phaseProg appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.CompileSim -- proof-setup: allow-public-import DesSerOKG, PhaseOKG, compQFit appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.DynSites -- proof-setup: allow-public-import SiteD, dynX, exprWork appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.ExprCompile -- proof-setup: allow-public-import ExtCode, GenOK, compileExpr, exprExtra, exprLen, exprReq appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC -- proof-setup: allow-public-import concreteExtCodeC appears in exported signatures
public import Computational.Proofs.WordRAM.Compile.GsuppFiniteA -- proof-setup: allow-public-import GsuppFiniteAll appears in exported signatures
public import Computational.Proofs.WordRAM.Compile.Interface -- proof-setup: allow-public-import AnsPred, gsupp, numRegs, wireEval, wireSpec appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.Transducer -- proof-setup: allow-public-import mkTransducer appears in exported signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt -- proof-setup: allow-public-import WCost appears in exported signatures
public import Computational.Proofs.WordRAM.Link.BankedChainStages -- proof-setup: allow-public-import PhaseQSpec, StagePhaseQBound, stageQBufOK appear in exported signatures
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import ShortAnsNonemptyAt appears in exported signatures
public import Computational.Proofs.WordRAM.Native.DesCost -- proof-setup: allow-public-import ndesTD appears in exported signatures
public import Computational.Proofs.WordRAM.Native.Layout -- proof-setup: allow-public-import Lay, layEnc, layEncList appear in exported signatures
public import Computational.Proofs.WordRAM.Native.PqLay -- proof-setup: allow-public-import aEnc appears in exported sLay/sLayPt signatures
public import Computational.Proofs.WordRAM.Native.SessLay -- proof-setup: allow-public-import sLay appears in exported signatures
public import Computational.Proofs.WordRAM.Native.SessLayPt -- proof-setup: allow-public-import sLayPt appears in exported signatures
public import Computational.Proofs.WordRAM.Native.SessQuerySer -- proof-setup: allow-public-import flatSer, regQ_ge13, sessDomSer, sessDomTy, sessOpFlat, tyFlat appear in exported signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ -- proof-setup: allow-public-import GenClampOKC, NoChalInLoops, QueryCodeClampOKOn, wtStageExtra, wtStageGame, wtStagePrim appear in exported signatures
public import Computational.Proofs.WordRAM.Session.DynIdBase -- proof-setup: allow-public-import PureOpLift, liftStaticC appear in exported signatures
public import Computational.Proofs.WordRAM.Session.DynIdsCompile -- proof-setup: allow-public-import dynPatchInitOnlyRed, patchIdsInComp appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap -- proof-setup: allow-public-import sessOpAnsCap appears in exported signatures
public import Computational.Proofs.WordRAM.Session.SessionTouchedSlicesKSer -- proof-setup: allow-public-import RAMPhaseRawHaltsAt appears in exported signatures
public import Computational.Proofs.WordRAM.Session.WireTransport -- proof-setup: allow-public-import WireIso appears in exported signatures
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CanonLoops
import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles
import Computational.Proofs.WordRAM.Compile.Compose
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.SpecG
import Computational.Proofs.WordRAM.Form1.PhaseFromSpec
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Session.Fig8ExtCode

/-!
# Shared Core Word-RAM / `WCost` / `CompXB` / Clamped-Phase Combinators (`AutoSessBankedCore`)

**Not trusted.** Shard-internal reusable library consolidating duplicated proof infrastructure
across `BankedSessionSpecs{S1,S2,S4,Fig8}*`:

1. **Arithmetic & width helpers**: `div_add_div_le`, `mul_div_le_div_mul`, `list_map_div_sum_le`,
   `ramWidthOK_of_mul_lt_pow`.
2. **Universal `WCost`, `gsupp`, `Comp.queries`, & `CompXB / D` division**:
   `wCost_mono_rem`, `wCost_bind_add`, `wCost_wireCoins_zero`, `wCost_zero_of_queries_zero`,
   `mem_gsupp_pure_self`, `mem_gsupp_bind_of_mem`, `wCost_bind_gsupp`, `iterM_add`,
   `foldML_append_singleton`, `wCost_wireEval_le_comp_queries`, `comp_queries_le_add`,
   `comp_renameM_queries_eq`, `comp_queries_zero_scale`, `rightQueriesWithin_of_wCost_one`,
   `queriesIn_true`, `compQFit_true`, `wCost_of_compXB_div`, `ecEq_wCost_of_compXB_div`.
3. **Clamped `DesSerOKG`, `GenCanonC`, `GenClampOKC`, & `StagePhaseQBound` bridges**:
   `desSerOKG_clamped_rawHalts_wireIso`, `concreteCompileComp_canonOn_exprOn`,
   `concreteCompileComp_clampOKOn_exprOn`, `ecEq_canonOn_exprOn`, `ecEq_clampOKOn_exprOn`,
   `stagePhaseQBound_of_phaseOKG_wireIso`, `stagePhaseQBound_of_desSerOKG_clamped_wireIso`,
   `ramRunHaltsAt_mono_post`, `ramPhaseHaltsStepAt_mono_post`, `ramPhaseRawHaltsAt_eq_prog`,
   `ramPhaseHaltsStepAt_eq_prog`, `mkTransducer_progs_eq`, `shortAnsNonemptyAt_sum`,
   `shortAnsNonemptyAt_optRange`, `stageQBufOKWhereLocal`.
4. **`flatSer` / `sLay` / `sLayPt` / `wtStageExtra` 1024-divisor & `liftStaticC` query helpers**.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.AutoSessBankedCore

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits OracleRangeCodec RAMCfg RAMMacros RAMPhaseHaltsStepAt
  RAMProgram RAMSnapshot RAMWidthOK ShortAnsAt ansBudgetSum ramRunHaltsAt ramRunPhase)
open _root_.ReductionDsl (Comp CostedReduction Env Expr Iface Ops Sig SigCodec Ty Var atomicSig liftRen)
open SessionPrim (SessOp sessPrimSpec)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX_le_length_mul loopX
  loopX_le_mul)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Compile.CanonLoops (concreteLoopCanonOK)
open Computational.Proofs.WordRAM.Compile.CanonQueries (GenCanonC LoopCanonOK QueryCodeCanonOn
  compQFit_of_queriesIn exprGenOKF_of_genOK genCanon_bind genCanon_caseOpt genCanon_caseSum
  genCanon_ite genCanon_queryAt genCanon_ret genCanon_sample wireQDom_of_compQFit)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG GuardedQueriesWithin PhaseOKG
  compQFit run_simulateQ_ansGuard_inl run_simulateQ_ansGuard_inr simulateQ_ansGuard_run_q)
open Computational.Proofs.WordRAM.Compile.Compose (FramePre.mono_head)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen GenOK compileExpr exprExtra
  exprLen exprReq)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (CompMapCfmOK QueryCode SampCode SampCodeOK
  asmExtCodeC concreteCompMapCfmCode concreteCompMapCfmCode_ok concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred FrameDiscipline ansGuard gsupp
  guardRun numRegs wireCoins wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut ramLoad_pc ramLoad_time)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Transducer (mkTransducer)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt (WCost wCost_where_iff)
open Computational.Proofs.WordRAM.Form1.PhaseFromSpec (haltCfg)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (RightQueriesWithin
  answersInQ_implWhere ramRunPhase_where_queries_le wireQueriesWithin_map_iff)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (implWhere
  supportWhere_eq_support_simulateQ)
open Computational.Proofs.WordRAM.Link.BankedChainStages (PhaseQSpec StagePhaseQBound
  primCallWords stageQBufOK)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc layEncList)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (nserBase nserBool nserNat nserOpt nserPrefixed
  nserProd nserSum nserUnit)
open Computational.Proofs.WordRAM.Native.SessLay (sLay)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer prefixedFlatSer regQ_ge13
  sessDomSer sessDomTy sessDom_tyFlat sessOpFlat tyFlat)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ (GenClampOKC NoChalInLoops
  QueryCodeClampOKOn clampImplWhere clampWire compClampOKG_of_compOKG_noChal
  desSerOKG_clamped_wCost_ramRunPhase_q genClamp_bind genClamp_caseOpt genClamp_caseSum
  genClamp_ite genClamp_queryAt guardedQueriesWithin_clampWire_of_wireQDom phase3_sim_eq
  phaseOKG_wCost_ramRunPhase_q primCallWords_le_div
  simulateQ_implWhere_clampWire_eq splitQWithin_restrictAnsAt_iff_wCost3 wCost_evalRAMPhase_wireIso
  wtStageExtra wtStageGame wtStagePrim)
open Computational.Proofs.WordRAM.Session.DynIdBase (PureOpLift elimDynComp_queries liftStaticC)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynPatchInitOnlyRed elimDynInitOnlyRed
  mkInitOnlyDynRed patchIdsInComp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (asmCompileComp_ok_exprOn)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (sessOpAnsCap)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlicesKSer (RAMPhaseRawHaltsAt
  ramPhaseRawHaltsAt_wireIso)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)

/-! ## §1. Arithmetic & Width Helpers -/

theorem div_add_div_le {D : ℕ} (hD : 0 < D) (a b : ℕ) :
    a / D + b / D ≤ (a + b) / D := by
  have h := Nat.add_le_add (Nat.div_mul_le_self a D) (Nat.div_mul_le_self b D)
  rw [← Nat.add_mul] at h
  exact (Nat.le_div_iff_mul_le hD).2 h

theorem mul_div_le_div_mul {D : ℕ} (hD : 0 < D) (k a : ℕ) :
    k * (a / D) ≤ (k * a) / D := by
  have h := Nat.mul_le_mul_left k (Nat.div_mul_le_self a D)
  rw [← Nat.mul_assoc] at h
  exact (Nat.le_div_iff_mul_le hD).2 h

theorem list_map_div_sum_le {α : Type} {D : ℕ} (hD : 0 < D) (g : α → ℕ) :
    ∀ xs : List α, (xs.map (fun x => g x / D)).sum ≤ (xs.map g).sum / D
  | [] => by simp
  | x :: xs => by
      have ih := list_map_div_sum_le hD g xs
      simp only [List.map_cons, List.sum_cons]
      exact (Nat.add_le_add_left ih (g x / D)).trans (div_add_div_le hD _ _)

theorem ramWidthOK_of_mul_lt_pow {w T n : ℕ} (h : (T + n + 1) * (w + 1) < 2 ^ w) :
    RAMWidthOK w T n := by
  unfold RAMWidthOK
  exact Nat.succ_le_of_lt
    (Nat.log_lt_of_lt_pow (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)) h)

/-! ## §2. Universal `WCost`, `gsupp`, `Comp.queries`, & `CompXB / D` Division -/

theorem wCost_mono_rem {ι : Type} {spec : OracleSpec ι}
    {Ok : ∀ q : spec.Domain, spec.Range q → Prop} {wt : spec.Domain → ℕ} {α : Type}
    {oa : OracleComp (unifSpec + spec) α} {b₁ b₂ : ℕ}
    (h : WCost Ok wt oa b₁) (hle : b₁ ≤ b₂) : WCost Ok wt oa b₂ := by
  induction oa using OracleComp.inductionOn generalizing b₁ b₂ with
  | pure _ => simp [WCost]
  | query_bind t _ ih =>
      simp only [WCost, construct_query_bind] at h ⊢
      rcases t with _ | _
      · exact fun v => ih v (h v) hle
      · exact ⟨h.1.trans hle, fun y hy => ih y (h.2 y hy) (by omega)⟩

theorem wCost_bind_add {ι : Type} {spec : OracleSpec ι}
    {Ok : ∀ q : spec.Domain, spec.Range q → Prop} {wt : spec.Domain → ℕ} {α β : Type}
    {oa : OracleComp (unifSpec + spec) α} {ob : α → OracleComp (unifSpec + spec) β}
    {b₁ b₂ : ℕ} (ha : WCost Ok wt oa b₁)
    (hb : ∀ a, WCost Ok wt (ob a) b₂) :
    WCost Ok wt (oa >>= ob) (b₁ + b₂) := by
  induction oa using OracleComp.inductionOn generalizing b₁ with
  | pure a =>
      simp only [pure_bind]
      exact wCost_mono_rem (hb a) (by omega)
  | query_bind t _ ih =>
      simp only [WCost, construct_query_bind] at ha
      rw [bind_assoc]
      simp only [WCost, construct_query_bind]
      rcases t with _ | q
      · exact fun v => ih v (ha v)
      · refine ⟨by omega, fun y hy => ?_⟩
        have heq : b₁ + b₂ - wt q = (b₁ - wt q) + b₂ := by have := ha.1; omega
        rw [heq]
        exact ih y (ha.2 y hy)

theorem wCost_wireCoins_zero {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Ok : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {wt : (wireSpec I).Domain → ℕ} {α : Type} (oa : OracleComp unifSpec α) :
    WCost Ok wt (simulateQ (wireCoins I) oa) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [WCost]
  | query_bind u _ ih =>
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, wireCoins]
      change WCost Ok wt
        (liftM ((unifSpec + wireSpec I).query (.inl u)) >>=
          fun v => simulateQ (wireCoins I) _) 0
      simp only [WCost, construct_query_bind]
      exact ih

theorem mem_gsupp_pure_self {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {α : Type} (a : α) :
    a ∈ gsupp I A (pure a) := by
  simp [gsupp]

theorem mem_gsupp_bind_of_mem {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {α β : Type} {oa : OracleComp (unifSpec + wireSpec I) α}
    {ob : α → OracleComp (unifSpec + wireSpec I) β} {a : α} {b : β}
    (ha : a ∈ gsupp I A oa) (hb : b ∈ gsupp I A (ob a)) :
    b ∈ gsupp I A (oa >>= ob) := by
  unfold gsupp at ha hb ⊢
  simp only [Set.mem_ofPred_eq, simulateQ_bind, OptionT.run_bind, Option.elimM,
    mem_support_bind_iff] at ha hb ⊢
  exact ⟨some a, ha, hb⟩

theorem wCost_bind_gsupp {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {wt : (wireSpec I).Domain → ℕ} {α β : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α)
    (ob : α → OracleComp (unifSpec + wireSpec I) β)
    (b₁ : ℕ) (f₂ : α → ℕ) (Btot : ℕ)
    (h1 : WCost (fun q y => A q.1 q.2 y) wt oa b₁)
    (h2 : ∀ a ∈ gsupp I A oa, WCost (fun q y => A q.1 q.2 y) wt (ob a) (f₂ a))
    (hle : ∀ a ∈ gsupp I A oa, b₁ + f₂ a ≤ Btot)
    (hb1 : b₁ ≤ Btot) :
    WCost (fun q y => A q.1 q.2 y) wt (oa >>= ob) Btot := by
  induction oa using OracleComp.inductionOn generalizing b₁ Btot with
  | pure a =>
      simp only [pure_bind]
      have haG := mem_gsupp_pure_self (I := I) (A := A) a
      exact wCost_mono_rem (h2 a haG) (by have := hle a haG; omega)
  | query_bind t _ ih =>
      simp only [WCost, construct_query_bind] at h1
      rw [bind_assoc]
      simp only [WCost, construct_query_bind]
      rcases t with _ | ⟨g', x'⟩
      · intro v
        exact ih v b₁ Btot (h1 v)
          (fun a ha => h2 a (by
            show some a ∈ support (simulateQ (ansGuard I A) _).run
            rw [run_simulateQ_ansGuard_inl, mem_support_bind_iff]
            exact ⟨v, by simp, ha⟩))
          (fun a ha => hle a (by
            show some a ∈ support (simulateQ (ansGuard I A) _).run
            rw [run_simulateQ_ansGuard_inl, mem_support_bind_iff]
            exact ⟨v, by simp, ha⟩))
          hb1
      · refine ⟨h1.1.trans hb1, fun y hy => ?_⟩
        exact ih y (b₁ - wt ⟨g', x'⟩) (Btot - wt ⟨g', x'⟩) (h1.2 y hy)
          (fun a ha => h2 a (by
            show some a ∈ support (simulateQ (ansGuard I A) _).run
            rw [run_simulateQ_ansGuard_inr, mem_support_bind_iff]
            exact ⟨y, by simp, by simp only [hy, ↓reduceIte]; exact ha⟩))
          (fun a ha => by
            have := hle a (by
              show some a ∈ support (simulateQ (ansGuard I A) _).run
              rw [run_simulateQ_ansGuard_inr, mem_support_bind_iff]
              exact ⟨y, by simp, by simp only [hy, ↓reduceIte]; exact ha⟩)
            have := h1.1; omega)
          (by have := h1.1; omega)

theorem iterM_add {ι : Type} {spec : OracleSpec ι} {α : Type}
    (f : α → OracleComp spec α) :
    ∀ (m k : ℕ) (a : α),
      ReductionDsl.iterM f (m + k) a = ReductionDsl.iterM f m a >>= ReductionDsl.iterM f k
  | 0, _, a => by simp [ReductionDsl.iterM]
  | m + 1, k, a => by
      rw [Nat.succ_add]
      dsimp only [ReductionDsl.iterM]
      rw [bind_assoc]
      exact bind_congr fun a' => iterM_add f m k a'

theorem foldML_append_singleton {ι : Type} {spec : OracleSpec ι} {α β : Type}
    (f : α → β → OracleComp spec β) :
    ∀ (xs : List α) (x : α) (acc : β),
      ReductionDsl.foldML f acc (xs ++ [x]) = ReductionDsl.foldML f acc xs >>= fun b => f x b
  | [], _, _ => by dsimp only [List.nil_append, ReductionDsl.foldML]; simp
  | _ :: xs, x, acc => by
      dsimp only [List.cons_append, ReductionDsl.foldML]
      rw [bind_assoc]
      exact bind_congr fun acc' => foldML_append_singleton f xs x acc'

theorem wCost_wireEval_le_comp_queries {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (Ans : AnsPred I) (wt : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      WCost (fun q y => Ans q.1 q.2 y) (fun q => wt q.1) (wireEval cm ρ)
        (cm.queries wt (fun _ => 0))
  | _, _, .ret _, _ => by simp [wireEval, Comp.queries, WCost]
  | _, _, .sample s e, ρ => by
      simpa [wireEval, Comp.queries] using
        wCost_wireCoins_zero (I := I) (Ok := fun q y => Ans q.1 q.2 y) (wt := fun q => wt q.1)
          (I.smp.samp s (e.eval ρ))
  | _, _, .query g e, ρ => by
      dsimp only [wireEval, Comp.queries]
      have hq : (query (spec := unifSpec + wireSpec I) (.inr ⟨g, e.eval ρ⟩) :
          OracleComp (unifSpec + wireSpec I) _) =
          (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, e.eval ρ⟩)) >>= pure) := by simp
      rw [hq]; simp only [WCost]; exact ⟨le_rfl, fun _ _ => trivial⟩
  | _, _, .bind c k, ρ => by
      dsimp only [wireEval, Comp.queries]
      exact wCost_bind_add (wCost_wireEval_le_comp_queries Ans wt c ρ)
        (fun x => wCost_wireEval_le_comp_queries Ans wt k (.cons x ρ))
  | _, _, .ite b c d, ρ => by
      dsimp only [wireEval, Comp.queries]
      split_ifs
      · exact wCost_mono_rem (wCost_wireEval_le_comp_queries Ans wt c ρ) (Nat.le_max_left _ _)
      · exact wCost_mono_rem (wCost_wireEval_le_comp_queries Ans wt d ρ) (Nat.le_max_right _ _)
  | _, _, .caseOpt e n s, ρ => by
      dsimp only [wireEval, Comp.queries]
      rcases e.eval ρ with _ | x
      · exact wCost_mono_rem (wCost_wireEval_le_comp_queries Ans wt n ρ) (Nat.le_max_left _ _)
      · exact wCost_mono_rem (wCost_wireEval_le_comp_queries Ans wt s (.cons x ρ))
          (Nat.le_max_right _ _)
  | _, _, .caseSum e l r, ρ => by
      dsimp only [wireEval, Comp.queries]
      rcases e.eval ρ with x | y
      · exact wCost_mono_rem (wCost_wireEval_le_comp_queries Ans wt l (.cons x ρ))
          (Nat.le_max_left _ _)
      · exact wCost_mono_rem (wCost_wireEval_le_comp_queries Ans wt r (.cons y ρ))
          (Nat.le_max_right _ _)
  | _, _, .iter n e body, ρ => by
      dsimp only [wireEval, Comp.queries]
      have haux : ∀ k s₀,
          WCost (fun q y => Ans q.1 q.2 y) (fun q => wt q.1)
            (ReductionDsl.iterM (fun s => wireEval body (.cons s ρ)) k s₀)
            (k * body.queries wt (fun _ => 0)) := by
        intro k; induction k with
        | zero => intro _; simp [ReductionDsl.iterM, WCost]
        | succ k' ih =>
            intro s₀; dsimp only [ReductionDsl.iterM]
            simpa [Nat.succ_mul, Nat.add_comm] using
              wCost_bind_add (wCost_wireEval_le_comp_queries Ans wt body (.cons s₀ ρ)) ih
      exact haux n (e.eval ρ)
  | _, _, .findM K l p, ρ => by
      dsimp only [wireEval, Comp.queries]
      have haux : ∀ xs : List _,
          WCost (fun q y => Ans q.1 q.2 y) (fun q => wt q.1)
            (ReductionDsl.findML (fun x => wireEval p (.cons x ρ)) xs)
            (xs.length * p.queries wt (fun _ => 0)) := by
        intro xs; induction xs with
        | nil => simp [ReductionDsl.findML, WCost]
        | cons x xs' ih =>
            dsimp only [ReductionDsl.findML, List.length_cons]
            rw [Nat.succ_mul, Nat.add_comm]
            exact wCost_bind_add (wCost_wireEval_le_comp_queries Ans wt p (.cons x ρ))
              (fun b => by rcases b with _ | _ <;> [simpa only [Bool.false_eq_true, ↓reduceIte] using ih; simp [WCost]])
      exact wCost_mono_rem (haux ((l.eval ρ).take K))
        (Nat.mul_le_mul_right _ (List.length_take_le K _))
  | _, _, .anyM K l p, ρ => by
      dsimp only [wireEval, Comp.queries]
      have haux : ∀ xs : List _,
          WCost (fun q y => Ans q.1 q.2 y) (fun q => wt q.1)
            (ReductionDsl.anyML (fun x => wireEval p (.cons x ρ)) xs)
            (xs.length * p.queries wt (fun _ => 0)) := by
        intro xs; induction xs with
        | nil => simp [ReductionDsl.anyML, WCost]
        | cons x xs' ih =>
            dsimp only [ReductionDsl.anyML, List.length_cons]
            rw [Nat.succ_mul, Nat.add_comm]
            exact wCost_bind_add (wCost_wireEval_le_comp_queries Ans wt p (.cons x ρ))
              (fun b => by rcases b with _ | _ <;> [simpa only [Bool.false_eq_true, ↓reduceIte] using ih; simp [WCost]])
      exact wCost_mono_rem (haux ((l.eval ρ).take K))
        (Nat.mul_le_mul_right _ (List.length_take_le K _))
  | _, _, .mapM K l f, ρ => by
      dsimp only [wireEval, Comp.queries]
      have haux : ∀ xs : List _,
          WCost (fun q y => Ans q.1 q.2 y) (fun q => wt q.1)
            (ReductionDsl.mapML (fun x => wireEval f (.cons x ρ)) xs)
            (xs.length * f.queries wt (fun _ => 0)) := by
        intro xs; induction xs with
        | nil => simp [ReductionDsl.mapML, WCost]
        | cons x xs' ih =>
            dsimp only [ReductionDsl.mapML, List.length_cons]
            rw [Nat.succ_mul, Nat.add_comm]
            exact wCost_bind_add (wCost_wireEval_le_comp_queries Ans wt f (.cons x ρ))
              (fun _ => by simpa only [Nat.add_zero] using
                wCost_bind_add (b₂ := 0) ih (fun _ => by simp [WCost]))
      exact wCost_mono_rem (haux ((l.eval ρ).take K))
        (Nat.mul_le_mul_right _ (List.length_take_le K _))
  | _, _, .consumeFirstM K l p mk, ρ => by
      dsimp only [wireEval, Comp.queries]
      have haux : ∀ xs : List _,
          WCost (fun q y => Ans q.1 q.2 y) (fun q => wt q.1)
            (ReductionDsl.consumeFirstML (fun x => wireEval p (.cons x ρ))
              (fun x => mk.eval (.cons x ρ)) xs)
            (xs.length * p.queries wt (fun _ => 0)) := by
        intro xs; induction xs with
        | nil => simp [ReductionDsl.consumeFirstML, WCost]
        | cons x xs' ih =>
            dsimp only [ReductionDsl.consumeFirstML, List.length_cons]
            rw [Nat.succ_mul, Nat.add_comm]
            exact wCost_bind_add (wCost_wireEval_le_comp_queries Ans wt p (.cons x ρ))
              (fun b => by
                rcases b with _ | _
                · simpa only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using
                    wCost_bind_add (b₂ := 0) ih (fun _ => by simp [WCost])
                · simp [WCost])
      exact wCost_mono_rem (haux ((l.eval ρ).take K))
        (Nat.mul_le_mul_right _ (List.length_take_le K _))
  | _, _, .foldM K l z f, ρ => by
      dsimp only [wireEval, Comp.queries]
      have haux : ∀ (xs : List _) (acc : _),
          WCost (fun q y => Ans q.1 q.2 y) (fun q => wt q.1)
            (ReductionDsl.foldML (fun x a => wireEval f (.cons x (.cons a ρ))) acc xs)
            (xs.length * f.queries wt (fun _ => 0)) := by
        intro xs; induction xs with
        | nil => intro _; simp [ReductionDsl.foldML, WCost]
        | cons x xs' ih =>
            intro acc; dsimp only [ReductionDsl.foldML, List.length_cons]
            rw [Nat.succ_mul, Nat.add_comm]
            exact wCost_bind_add (wCost_wireEval_le_comp_queries Ans wt f (.cons x (.cons acc ρ))) ih
      exact wCost_mono_rem (haux ((l.eval ρ).take K) (z.eval ρ))
        (Nat.mul_le_mul_right _ (List.length_take_le K _))

theorem wCost_zero_of_unit {ι : Type} {spec : OracleSpec ι}
    {Ok : ∀ q : spec.Domain, spec.Range q → Prop} {α : Type}
    {oa : OracleComp (unifSpec + spec) α} (wt : spec.Domain → ℕ)
    (h : WCost Ok (fun _ => 1) oa 0) : WCost Ok wt oa 0 := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [WCost]
  | query_bind t _ ih =>
      simp only [WCost, construct_query_bind] at h ⊢
      rcases t with _ | _
      · exact fun v => ih v (h v)
      · exact False.elim (Nat.not_succ_le_zero 0 h.1)

theorem wCost_zero_of_queries_zero {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Ans : AnsPred I} {Γ : List (Ty S)} {t : Ty S}
    (cm : Comp O I Γ t) (h0 : cm.queries (fun _ => 1) (fun _ => 0) = 0)
    (ρ : Env Γ) (wt : (wireSpec I).Domain → ℕ) :
    WCost (fun q' y => Ans q'.1 q'.2 y) wt (wireEval cm ρ) 0 := by
  have h1 := wCost_wireEval_le_comp_queries Ans (fun _ => 1) cm ρ
  rw [h0] at h1
  exact wCost_zero_of_unit wt h1

theorem comp_queries_le_add {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w₀ w₁ w₂ : I.Tag → ℕ} (h : ∀ g, w₀ g ≤ w₁ g + w₂ g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      cm.queries w₀ (fun _ => 0) ≤ cm.queries w₁ (fun _ => 0) + cm.queries w₂ (fun _ => 0)
  | _, _, .ret _ | _, _, .sample _ _ => by simp [Comp.queries]
  | _, _, .query g _ => h g
  | _, _, .bind c k => by
      have := comp_queries_le_add h c; have := comp_queries_le_add h k
      dsimp only [Comp.queries]; omega
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
      have := comp_queries_le_add h c; have := comp_queries_le_add h d
      dsimp only [Comp.queries]; omega
  | _, _, .iter K _ b | _, _, .findM K _ b | _, _, .anyM K _ b | _, _, .mapM K _ b
  | _, _, .consumeFirstM K _ b _ | _, _, .foldM K _ _ b => by
      have hb := comp_queries_le_add h b
      dsimp only [Comp.queries]; rw [← Nat.mul_add]; exact Nat.mul_le_mul_left K hb

theorem comp_renameM_queries_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (wq : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      (c.renameM ξ).queries wq ws = c.queries wq ws
  | _, _, _, .ret _, _ | _, _, _, .sample _ _, _ | _, _, _, .query _ _, _ => rfl
  | _, _, _, .bind c k, ξ => by
      dsimp only [Comp.renameM, Comp.queries]
      rw [comp_renameM_queries_eq wq ws c ξ, comp_renameM_queries_eq wq ws k (liftRen ξ)]
  | _, _, _, .ite _ c k, ξ => by
      dsimp only [Comp.renameM, Comp.queries]
      rw [comp_renameM_queries_eq wq ws c ξ, comp_renameM_queries_eq wq ws k ξ]
  | _, _, _, .caseOpt _ c k, ξ => by
      dsimp only [Comp.renameM, Comp.queries]
      rw [comp_renameM_queries_eq wq ws c ξ, comp_renameM_queries_eq wq ws k (liftRen ξ)]
  | _, _, _, .caseSum _ c k, ξ => by
      dsimp only [Comp.renameM, Comp.queries]
      rw [comp_renameM_queries_eq wq ws c (liftRen ξ), comp_renameM_queries_eq wq ws k (liftRen ξ)]
  | _, _, _, .iter _ _ b, ξ | _, _, _, .findM _ _ b, ξ | _, _, _, .anyM _ _ b, ξ
  | _, _, _, .mapM _ _ b, ξ | _, _, _, .consumeFirstM _ _ b _, ξ => by
      dsimp only [Comp.renameM, Comp.queries]
      rw [comp_renameM_queries_eq wq ws b (liftRen ξ)]
  | _, _, _, .foldM _ _ _ b, ξ => by
      dsimp only [Comp.renameM, Comp.queries]
      rw [comp_renameM_queries_eq wq ws b (liftRen (liftRen ξ))]

theorem comp_queries_zero_scale {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (wq₁ wq₂ : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      (∀ g, wq₁ g = 0 → wq₂ g = 0) →
      cm.queries wq₁ (fun _ => 0) = 0 → cm.queries wq₂ (fun _ => 0) = 0
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => rfl
  | _, _, .query g _, hImp, h0 => hImp g h0
  | _, _, .bind c k, hImp, h0 => by
      dsimp only [Comp.queries] at h0 ⊢
      have hc := comp_queries_zero_scale wq₁ wq₂ c hImp (by omega)
      have hk := comp_queries_zero_scale wq₁ wq₂ k hImp (by omega)
      omega
  | _, _, .ite _ c d, hImp, h0 | _, _, .caseOpt _ c d, hImp, h0
  | _, _, .caseSum _ c d, hImp, h0 => by
      dsimp only [Comp.queries] at h0 ⊢
      have hc := comp_queries_zero_scale wq₁ wq₂ c hImp (by omega)
      have hd := comp_queries_zero_scale wq₁ wq₂ d hImp (by omega)
      omega
  | _, _, .iter K _ b, hImp, h0 | _, _, .findM K _ b, hImp, h0 | _, _, .anyM K _ b, hImp, h0
  | _, _, .mapM K _ b, hImp, h0 | _, _, .consumeFirstM K _ b _, hImp, h0
  | _, _, .foldM K _ _ b, hImp, h0 => by
      dsimp only [Comp.queries] at h0 ⊢
      rcases Nat.mul_eq_zero.1 h0 with rfl | hb0
      · simp
      · rw [comp_queries_zero_scale wq₁ wq₂ b hImp hb0, Nat.mul_zero]

theorem rightQueriesWithin_of_wCost_one {ι : Type} {spec : OracleSpec ι} {α : Type}
    {oa : OracleComp (unifSpec + spec) α} {Q : ℕ}
    (h : WCost (fun _ _ => True) (fun _ => 1) oa Q) :
    RightQueriesWithin oa Q := by
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure _ => simp [RightQueriesWithin]
  | query_bind t _ ih =>
      simp only [WCost, RightQueriesWithin, construct_query_bind] at h ⊢
      rcases t with _ | _
      · exact fun v => ih v (h v)
      · exact ⟨h.1, fun a => ih a (h.2 a trivial)⟩

theorem queriesIn_true {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t), QueriesIn (fun _ => True) cm
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => trivial
  | _, _, .bind _ _ | _, _, .ite _ _ _ | _, _, .caseOpt _ _ _ | _, _, .caseSum _ _ _ =>
      ⟨queriesIn_true _, queriesIn_true _⟩
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => queriesIn_true b

theorem compQFit_true {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (Ans : AnsPred I) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) :
    compQFit Ans (fun _ _ => True) cm ρ :=
  compQFit_of_queriesIn I cm ρ (queriesIn_true cm)

/-- Universal `D`-divisor `CompXB → WCost` theorem for arbitrary `EC : ExtCodeC O I`. -/
theorem wCost_of_compXB_div {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    {Uq : I.Tag → Prop} {wt : (wireSpec I).Domain → ℕ} {D : ℕ} (hD : 0 < D)
    (hXQ : ∀ g, Uq g → ∀ x, D * wt ⟨g, x⟩ ≤ EC.queryX g x)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A E EC cm X) (hU : QueriesIn Uq cm) :
    ∀ ρ : Env Γ, WCost (fun q y => A q.1 q.2 y) wt (wireEval cm ρ) (X ρ / D) := by
  revert hU
  induction hX with
  | ret _ _ _ => intro _ _; simp [wireEval, WCost]
  | sample s e _ _ =>
      intro _ ρ
      exact wCost_mono_rem (wCost_wireCoins_zero (oa := I.smp.samp s (e.eval ρ))) (Nat.zero_le _)
  | query g e X hXq =>
      intro hU ρ
      have h1 := hXQ g hU (e.eval ρ)
      have h2 := hXq ρ
      have hdiv : wt ⟨g, e.eval ρ⟩ ≤ X ρ / D :=
        (Nat.le_div_iff_mul_le hD).2 (by rw [Nat.mul_comm]; omega)
      dsimp only [wireEval]
      have hq : (query (spec := unifSpec + wireSpec I) (.inr ⟨g, e.eval ρ⟩) :
          OracleComp (unifSpec + wireSpec I) _) =
          (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, e.eval ρ⟩)) >>= pure) := by simp
      rw [hq]; simp only [WCost]; exact ⟨hdiv, fun _ _ => trivial⟩
  | bind c k Xc Xk X _ _ hXY ihc ihk =>
      intro hU ρ
      dsimp only [wireEval]
      have hXYρ := hXY ρ
      refine wCost_bind_gsupp (wireEval c ρ) (fun x => wireEval k (.cons x ρ))
        (Xc ρ / D) (fun x => Xk (.cons x ρ) / D) (X ρ / D) (ihc hU.1 ρ)
        (fun x _ => ihk hU.2 (.cons x ρ))
        (fun x hx => (div_add_div_le hD _ _).trans (Nat.div_le_div_right (hXYρ.2 x hx)))
        (Nat.div_le_div_right hXYρ.1)
  | ite b c d Xc Xd X _ _ hXite ihc ihd =>
      intro hU ρ; have h1 := hXite ρ; dsimp only [wireEval]
      split_ifs with hb
      · simp only [hb, ↓reduceIte] at h1
        exact wCost_mono_rem (ihc hU.1 ρ) (Nat.div_le_div_right (by omega))
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h1
        exact wCost_mono_rem (ihd hU.2 ρ) (Nat.div_le_div_right (by omega))
  | caseOpt e n s Xn Xs X _ _ hXopt ihn ihs =>
      intro hU ρ; have h1 := hXopt ρ; dsimp only [wireEval]
      rcases he : e.eval ρ with _ | x
      · simp only [he, Option.elim] at h1
        exact wCost_mono_rem (ihn hU.1 ρ) (Nat.div_le_div_right (by omega))
      · simp only [he, Option.elim] at h1
        exact wCost_mono_rem (ihs hU.2 (.cons x ρ)) (Nat.div_le_div_right (by omega))
  | caseSum e l r Xl Xr X _ _ hXsum ihl ihr =>
      intro hU ρ; have h1 := hXsum ρ; dsimp only [wireEval]
      rcases he : e.eval ρ with x | y
      · simp only [he, Sum.elim_inl] at h1
        exact wCost_mono_rem (ihl hU.1 (.cons x ρ)) (Nat.div_le_div_right (by omega))
      · simp only [he, Sum.elim_inr] at h1
        exact wCost_mono_rem (ihr hU.2 (.cons y ρ)) (Nat.div_le_div_right (by omega))
  | iter n e body Xb Y X _ hY hXit ihb =>
      intro hU ρ; have ih := ihb hU; dsimp only [wireEval]
      let fsem := fun s => wireEval body (.cons s ρ)
      have hStep : ∀ (k m : ℕ) (s₀ : _), m + k = n →
          s₀ ∈ gsupp I A (ReductionDsl.iterM fsem m (e.eval ρ)) →
          WCost (fun q y => A q.1 q.2 y) wt
            (ReductionDsl.iterM fsem k s₀) (k * (Y ρ / D)) := by
        intro k; induction k with
        | zero => intro _ _ _ _; simp [ReductionDsl.iterM, WCost]
        | succ k' ihk =>
            intro m s₀ hmk hs₀; dsimp only [ReductionDsl.iterM]
            have hXb_le : Xb (.cons s₀ ρ) / D ≤ Y ρ / D :=
              Nat.div_le_div_right (hY ρ m (by omega) s₀ hs₀)
            rw [Nat.succ_mul, Nat.add_comm]
            refine wCost_bind_gsupp (fsem s₀) (ReductionDsl.iterM fsem k')
              (Y ρ / D) (fun _ => k' * (Y ρ / D)) (Y ρ / D + k' * (Y ρ / D))
              (wCost_mono_rem (ih (.cons s₀ ρ)) hXb_le)
              (fun s' hs' => ihk (m + 1) s' (by omega) ?_)
              (fun _ _ => le_rfl) (Nat.le_add_right _ _)
            have hEqM : ReductionDsl.iterM fsem (m + 1) (e.eval ρ) =
                (ReductionDsl.iterM fsem m (e.eval ρ) >>= fsem) := by
              simpa [ReductionDsl.iterM] using iterM_add fsem m 1 (e.eval ρ)
            rw [hEqM]; exact mem_gsupp_bind_of_mem hs₀ hs'
      have h0 := hStep n 0 (e.eval ρ) (Nat.zero_add n) (mem_gsupp_pure_self (e.eval ρ))
      exact wCost_mono_rem h0
        ((mul_div_le_div_mul hD n (Y ρ)).trans (Nat.div_le_div_right (by have := hXit ρ; omega)))
  | findM K l p Xp X _ hXfm ihp =>
      intro hU ρ; have ih := ihp hU; dsimp only [wireEval]
      have haux : ∀ xs : List _,
          WCost (fun q y => A q.1 q.2 y) wt
            (ReductionDsl.findML (fun x => wireEval p (.cons x ρ)) xs)
            ((xs.map (fun x => Xp (.cons x ρ) / D)).sum) := by
        intro xs; induction xs with
        | nil => simp [ReductionDsl.findML, WCost]
        | cons x xs' ihxs =>
            dsimp only [ReductionDsl.findML]; rw [List.map_cons, List.sum_cons]
            exact wCost_bind_add (ih (.cons x ρ))
              (fun b => by rcases b with _ | _ <;> [simpa only [Bool.false_eq_true, ↓reduceIte] using ihxs; simp [WCost]])
      have h1 := hXfm ρ; dsimp only [Computational.Proofs.WordRAM.Compile.ExprCompile.loopX] at h1
      exact wCost_mono_rem (haux ((l.eval ρ).take K))
        ((list_map_div_sum_le hD (fun x => Xp (.cons x ρ)) _).trans
          (Nat.div_le_div_right (by omega)))
  | anyM K l p Xp X _ hXam ihp =>
      intro hU ρ; have ih := ihp hU; dsimp only [wireEval]
      have haux : ∀ xs : List _,
          WCost (fun q y => A q.1 q.2 y) wt
            (ReductionDsl.anyML (fun x => wireEval p (.cons x ρ)) xs)
            ((xs.map (fun x => Xp (.cons x ρ) / D)).sum) := by
        intro xs; induction xs with
        | nil => simp [ReductionDsl.anyML, WCost]
        | cons x xs' ihxs =>
            dsimp only [ReductionDsl.anyML]; rw [List.map_cons, List.sum_cons]
            exact wCost_bind_add (ih (.cons x ρ))
              (fun b => by rcases b with _ | _ <;> [simpa only [Bool.false_eq_true, ↓reduceIte] using ihxs; simp [WCost]])
      have h1 := hXam ρ; dsimp only [Computational.Proofs.WordRAM.Compile.ExprCompile.loopX] at h1
      exact wCost_mono_rem (haux ((l.eval ρ).take K))
        ((list_map_div_sum_le hD (fun x => Xp (.cons x ρ)) _).trans
          (Nat.div_le_div_right (by omega)))
  | mapM K l f Xf X _ hXmm ihf =>
      intro hU ρ; have ih := ihf hU; dsimp only [wireEval]
      have haux : ∀ xs : List _,
          WCost (fun q y => A q.1 q.2 y) wt
            (ReductionDsl.mapML (fun x => wireEval f (.cons x ρ)) xs)
            ((xs.map (fun x => Xf (.cons x ρ) / D)).sum) := by
        intro xs; induction xs with
        | nil => simp [ReductionDsl.mapML, WCost]
        | cons x xs' ihxs =>
            dsimp only [ReductionDsl.mapML]; rw [List.map_cons, List.sum_cons]
            exact wCost_bind_add (ih (.cons x ρ))
              (fun _ => by simpa only [Nat.add_zero] using
                wCost_bind_add (b₂ := 0) ihxs (fun _ => by simp [WCost]))
      have h1 := hXmm ρ; dsimp only [Computational.Proofs.WordRAM.Compile.ExprCompile.loopX] at h1
      exact wCost_mono_rem (haux ((l.eval ρ).take K))
        ((list_map_div_sum_le hD (fun x => Xf (.cons x ρ)) _).trans
          (Nat.div_le_div_right (by omega)))
  | consumeFirstM K l p mk Xp X _ hXcf ihp =>
      intro hU ρ; have ih := ihp hU; dsimp only [wireEval]
      have haux : ∀ xs : List _,
          WCost (fun q y => A q.1 q.2 y) wt
            (ReductionDsl.consumeFirstML (fun x => wireEval p (.cons x ρ))
              (fun x => mk.eval (.cons x ρ)) xs)
            ((xs.map (fun x => (Xp (.cons x ρ) + exprExtra E mk (.cons x ρ)) / D)).sum) := by
        intro xs; induction xs with
        | nil => simp [ReductionDsl.consumeFirstML, WCost]
        | cons x xs' ihxs =>
            dsimp only [ReductionDsl.consumeFirstML]; rw [List.map_cons, List.sum_cons]
            have hxLe : Xp (.cons x ρ) / D ≤ (Xp (.cons x ρ) + exprExtra E mk (.cons x ρ)) / D :=
              Nat.div_le_div_right (Nat.le_add_right _ _)
            exact wCost_bind_add (wCost_mono_rem (ih (.cons x ρ)) hxLe)
              (fun b => by
                rcases b with _ | _
                · simpa only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using
                    wCost_bind_add (b₂ := 0) ihxs (fun _ => by simp [WCost])
                · simp [WCost])
      have h1 := hXcf ρ; dsimp only [Computational.Proofs.WordRAM.Compile.ExprCompile.loopX] at h1
      exact wCost_mono_rem (haux ((l.eval ρ).take K))
        ((list_map_div_sum_le hD (fun x => Xp (.cons x ρ) + exprExtra E mk (.cons x ρ)) _).trans
          (Nat.div_le_div_right (by omega)))
  | foldM K l z f Xf Y X _ hY hXfd ihf =>
      intro hU ρ; have ih := ihf hU; dsimp only [wireEval]
      let L := (l.eval ρ).take K
      have hL_le : L.length ≤ K := List.length_take_le K _
      let fsem := fun x acc => wireEval f (.cons x (.cons acc ρ))
      have hStep : ∀ (rem pref : List _) (acc : _),
          pref ++ rem = L →
          acc ∈ gsupp I A (ReductionDsl.foldML fsem (z.eval ρ) pref) →
          WCost (fun q y => A q.1 q.2 y) wt
            (ReductionDsl.foldML fsem acc rem) (rem.length * (Y ρ / D)) := by
        intro rem; induction rem with
        | nil => intro _ _ _ _; simp [ReductionDsl.foldML, WCost]
        | cons x rem' ihrem =>
            intro pref acc hpr hacc
            dsimp only [ReductionDsl.foldML, List.length_cons]
            have hlenEq : pref.length + (rem'.length + 1) = L.length := by
              rw [← hpr, List.length_append, List.length_cons]
            have hx_mem : x ∈ (l.eval ρ).take K := by change x ∈ L; rw [← hpr]; simp
            have htake_eq : (l.eval ρ).take pref.length = pref := by
              have h1 : L.take pref.length = pref := by
                rw [← hpr, List.take_append_of_le_length le_rfl, List.take_length]
              have h2 : L.take pref.length = (l.eval ρ).take pref.length := by
                dsimp only [L]; rw [List.take_take, Nat.min_eq_left (by omega)]
              exact h2.symm.trans h1
            have hXf_le : Xf (.cons x (.cons acc ρ)) / D ≤ Y ρ / D :=
              Nat.div_le_div_right (hY ρ pref.length (by omega) x hx_mem acc (by rwa [htake_eq]))
            rw [Nat.succ_mul, Nat.add_comm]
            refine wCost_bind_gsupp (fsem x acc) (fun acc' => ReductionDsl.foldML fsem acc' rem')
              (Y ρ / D) (fun _ => rem'.length * (Y ρ / D))
              (Y ρ / D + rem'.length * (Y ρ / D))
              (wCost_mono_rem (ih (.cons x (.cons acc ρ))) hXf_le)
              (fun acc' hacc' => ihrem (pref ++ [x]) acc'
                (by rw [List.append_assoc, List.singleton_append]; exact hpr)
                (by rw [foldML_append_singleton]; exact mem_gsupp_bind_of_mem hacc hacc'))
              (fun _ _ => le_rfl) (Nat.le_add_right _ _)
      have h0 := hStep L [] (z.eval ρ) (List.nil_append L) (mem_gsupp_pure_self (z.eval ρ))
      exact wCost_mono_rem h0
        ((Nat.mul_le_mul_right _ hL_le).trans
          ((mul_div_le_div_mul hD K (Y ρ)).trans
            (Nat.div_le_div_right (by have := hXfd ρ; omega))))

theorem ecEq_wCost_of_compXB_div {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {A : AnsPred I} (E : ExtCode O) (EC : ExtCodeC O I)
    (sc : SampCode I) (qc : QueryCode I) (hEC : EC = concreteExtCodeC sc qc)
    {Uq : I.Tag → Prop} {wt : (wireSpec I).Domain → ℕ} {D : ℕ} (hD : 0 < D)
    (hXQ : ∀ g, Uq g → ∀ x, D * wt ⟨g, x⟩ ≤ qc.XQ g x)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A E EC cm X) (hU : QueriesIn Uq cm) :
    ∀ ρ : Env Γ, WCost (fun q y => A q.1 q.2 y) wt (wireEval cm ρ) (X ρ / D) := by
  subst hEC
  exact wCost_of_compXB_div hD (fun g hu x => by
    dsimp only [concreteExtCodeC, asmExtCodeC,
      Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles.mkExtCodeC]
    exact (hXQ g hu x).trans (Nat.le_add_right _ _)) hX hU

/-! ## §3. Clamped `DesSerOKG`, `GenCanonC`, `GenClampOKC`, & `StagePhaseQBound` Bridges -/

theorem desSerOKG_clamped_rawHalts_wireIso {S : Sig} {O : Ops S} {ι ιW : Type}
    {T : OracleSpec ι} {I : Iface S T} {W_chal : OracleSpec ιW}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (e : WireIso (wireSpec I) W_chal)
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A A₀ : AnsPred I)
    (clampTag : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → (I.cod g).denote)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (pc : PhaseCode) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t)
    {g : Gen} {lB req B : ℕ} {X : Env Γ → ℕ}
    (hClampGen : GenClampOKC A₀ clampTag w enc A B g lB req X cm)
    (hroom : req ≤ pc.room) (tB fuel Q : ℕ) (hFuel : pc.tPre + tB + pc.tSuf + 1 ≤ fuel)
    (ansW : W_chal.Domain → ℕ)
    (snap : RAMSnapshot numRegs) (bs : List Bool)
    (ρ : Env Γ) (hFB : B * cm.cost + X ρ ≤ tB) {β : Type} (m : t.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (post : List Bool → RAMSnapshot numRegs → Prop)
    (hfits : compFitsW w enc A cm ρ)
    (hDS : DesSerOKG I w RAMMacros.none enc A pc
      (phaseProg pc (g pc.offs pc.dst pc.pre.length)) lB tB snap bs cm ρ m Rel)
    (hPA₀ : ∀ g' x a, Q_dom g' x →
      ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g', x⟩ a → A₀ g' x a)
    (hA_clamp : ∀ g' x a, Q_dom g' x → A₀ g' x a → A g' x (clampTag g' x a))
    (hQfit : compQFit A Q_dom cm ρ)
    (hQ : cm.queries (fun _ => 1) (fun _ => 0) ≤ Q)
    (hPost : ∀ out (s : RAMSnapshot numRegs) v,
      v ∈ gsupp I A (wireEval cm ρ) →
      Rel (out, s) (m v) → post out s) :
    RAMPhaseRawHaltsAt W_chal w RAMMacros.none
      (phaseProg pc (g pc.offs pc.dst pc.pre.length)) fuel Q ansW post snap bs := by
  let P := ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)
  have hW1 : WCost P (fun _ => 1)
      (ramRunPhase (spec := wireSpec I) w RAMMacros.none
        (phaseProg pc (g pc.offs pc.dst pc.pre.length)) fuel snap bs) Q :=
    desSerOKG_clamped_wCost_ramRunPhase_q w enc A A₀ clampTag Q_dom pc cm hClampGen hroom
      tB fuel hFuel snap bs ρ hFB m Rel hfits hDS P hPA₀ hA_clamp hQfit (fun _ => 1) Q
      (wCost_mono_rem (wCost_wireEval_le_comp_queries A (fun _ => 1) cm ρ) hQ)
  rw [← wCost_where_iff] at hW1
  have hRQ : RightQueriesWithin
      (simulateQ (implWhere P)
        (ramRunPhase (spec := wireSpec I) w RAMMacros.none
          (phaseProg pc (g pc.offs pc.dst pc.pre.length)) fuel snap bs)) Q :=
    rightQueriesWithin_of_wCost_one hW1
  obtain ⟨hl, time, htb, hok⟩ := hClampGen
  let body := g pc.offs pc.dst pc.pre.length
  let p := phaseProg pc body
  have hbl : body.length = lB := hl pc.offs pc.dst pc.pre.length
  have hblk : BlockAt p pc.pre.length body := by
    intro i hi
    simp only [p, phaseProg, List.append_assoc]
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  have hhalt : p[pc.pre.length + lB + pc.suf.length]? = some (.halt pc.ptr pc.len) := by
    simp only [p, phaseProg, List.append_assoc]
    rw [List.getElem?_append_right (by omega)]
    rw [show pc.pre.length + lB + pc.suf.length - pc.pre.length = lB + pc.suf.length by omega]
    rw [List.getElem?_append_right (by rw [hbl]; omega)]
    rw [show lB + pc.suf.length - body.length = pc.suf.length by rw [hbl]; omega]
    rw [List.getElem?_append_right le_rfl]; simp
  have htime : time ρ ≤ tB := (htb ρ).trans hFB
  obtain ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, htP, htS, hP, hpre, hS, hsuf⟩ := hDS
  have hc0 : c0.pc = 0 := ramLoad_pc hload
  have hP1 : (gP c0).pc = pc.pre.length := by
    obtain ⟨⟨hpc, -⟩, -⟩ := hP.post c0 ⟨hc0, rfl⟩ (gP c0) (by simp); simpa using hpc
  have hpreT := FramePre.mono_head hpre htime
  obtain ⟨F, ⟨_, hJ⟩, hEqA₀⟩ := hok p pc.offs pc.dst pc.room pc.pre.length hroom hblk ρ hb
  have hB1 : BlockSpec (spec := wireSpec I) w RAMMacros.none p pc.pre.length lB
      (fun c => c = gP c0) (fun _ _ => True) (time ρ) (fun _ => Option.map Prod.snd <$> F (gP c0)) :=
    (hJ.toBlockSpec.mono (fun c hc => ⟨hc.1, by rw [hc.2]; exact ⟨hpreT, hfits⟩⟩)
      (fun _ _ _ h => ⟨h.1, trivial⟩) le_rfl).congr_f (fun c hc => by rw [hc.2])
  have hexit : ∀ z, some z ∈ support (F (gP c0)) → z.2.pc = pc.pre.length + lB ∧
      FrameDiscipline w enc t hb pc.dst pc.room (time ρ) (gP c0) z.1 z.2 ∧
      z.1 ∈ gsupp I A (wireEval cm ρ) := fun z hz =>
    let hp := hJ.post (gP c0) hP1 ⟨hpreT, hfits⟩ z.1 z.2 hz; ⟨hp.1, hp.2.2⟩
  have hQdom := wireQDom_of_compQFit I cm ρ hQfit
  have hGQ0 := guardedQueriesWithin_clampWire_of_wireQDom hA_clamp (wireEval cm ρ) hQdom
  have hGuardMap : ∀ {α : Type} (oa : OracleComp (unifSpec + wireSpec I) (Option α)),
      guardRun I A₀ oa = Option.join <$> (simulateQ (ansGuard I A₀) oa).run := fun oa => by
    unfold guardRun; rw [map_eq_bind_pure_comp]; rfl
  have hGQF0 : GuardedQueriesWithin I A₀ Q_dom (fun _ => 0) 0 (F (gP c0)) := by
    unfold GuardedQueriesWithin at hGQ0 ⊢
    have h1 := hGQ0
    rw [← hEqA₀ (gP c0), hGuardMap, Functor.map_map, wireQueriesWithin_map_iff] at h1
    exact h1
  have hAQ0 := answersInQ_implWhere A₀ Q_dom P hPA₀
  have hEq : Option.map Prod.fst <$> simulateQ (implWhere P) (F (gP c0)) =
      some <$> simulateQ (clampImplWhere P clampTag) (wireEval cm ρ) := by
    have h := congrArg (simulateQ (implWhere P)) (hEqA₀ (gP c0))
    rw [hGuardMap, simulateQ_map, simulateQ_map,
      simulateQ_ansGuard_run_q (implWhere P) Q_dom (fun _ => 0) A₀ hAQ0 (F (gP c0)) hGQF0,
      Functor.map_map, Functor.map_map,
      simulateQ_ansGuard_run_q (implWhere P) Q_dom (fun _ => 0) A₀ hAQ0
        (simulateQ (clampWire clampTag) (wireEval cm ρ)) hGQ0,
      simulateQ_implWhere_clampWire_eq] at h
    exact h
  have hnn : none ∉ support (simulateQ (implWhere P) (F (gP c0))) := by
    intro hn
    have h1 : none ∈ support (Option.map Prod.fst <$> simulateQ (implWhere P) (F (gP c0))) := by
      rw [support_map]; exact ⟨none, hn, rfl⟩
    rw [hEq, support_map] at h1; obtain ⟨_, -, he⟩ := h1; cases he
  have hsufz := fun z (hz : some z ∈ support (F (gP c0))) =>
    hsuf (time ρ) htime z.1 z.2 (hexit z hz).1 (hexit z hz).2.1 (hexit z hz).2.2
  have hPhaseEq := phase3_sim_eq (implWhere P) w RAMMacros.none p fuel snap bs hload hP (F (gP c0))
    hB1 PreS (fun z hz _ => (hsufz z hz).1) hS pc.ptr pc.len hhalt (by omega) hnn
    (fun z hz => (hsufz z hz).2.1) (fun z hz => (hsufz z hz).2.2.1)
  refine ramPhaseRawHaltsAt_wireIso e fun o ho => ?_
  have hoSim := ho
  rw [supportWhere_eq_support_simulateQ, hPhaseEq, support_map] at hoSim
  obtain ⟨oz, hoz, rfl⟩ := hoSim
  rcases oz with _ | z
  · exact False.elim (hnn hoz)
  · dsimp only [Option.map_some] at ho ⊢
    have hzF : some z ∈ support (F (gP c0)) := Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset (implWhere P) _ hoz
    have hq_le := ramRunPhase_where_queries_le P w RAMMacros.none p fuel snap bs Q hRQ ho
    have hsz := hsufz z hzF
    have hc0t : c0.time = 0 := ramLoad_time hload
    have ht1 : (gP c0).time ≤ tP := by
      have := (hP.post c0 ⟨hc0, rfl⟩ (gP c0) (by simp)).2; omega
    have ht2 : z.2.time ≤ tP + time ρ := by
      have := (hJ.post (gP c0) hP1 ⟨hpreT, hfits⟩ z.1 z.2 hzF).2.1; omega
    have ht3 : (gS z.2).time ≤ tP + time ρ + tS := by
      have := (hS.post z.2 ⟨(hexit z hzF).1, hsz.1⟩ (gS z.2) (by simp)).2; omega
    have htHalt : (haltCfg w pc.ptr pc.len (gS z.2)).time ≤ fuel := by
      have hwLe := hsz.2.2.1; dsimp only [haltCfg]; omega
    exact ⟨haltOut w pc.ptr pc.len (gS z.2), haltCfg w pc.ptr pc.len (gS z.2), rfl,
      htHalt, hq_le, hPost _ _ z.1 (hexit z hzF).2.2 hsz.2.2.2⟩

theorem concreteCompileComp_canonOn_exprOn {S : Sig} {O : Ops S} {ι : Type}
    {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {qBufOK : ℕ → List Bool → Prop}
    {B w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Uo : O.Op → Prop} {Uq : I.Tag → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (hExpr : ∀ {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t'), ExprOps Uo e →
      GenOK w RAMMacros.none enc B (compileExpr w E e) (exprLen E e) (exprReq E e)
        (exprExtra E e) e)
    (hsc : SampCodeOK (O := O) w RAMMacros.none enc A B sc)
    (hqc : QueryCodeCanonOn (O := O) P Q qBufOK w enc A B Uq qc)
    (hB : 35 ≤ B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A E (concreteExtCodeC sc qc) cm X) (hO : CompOps Uo cm) (hU : QueriesIn Uq cm) :
    GenCanonC P Q qBufOK w enc A B (compileComp w E (concreteExtCodeC sc qc) cm)
      (compLen E (concreteExtCodeC sc qc) cm) (compReq E (concreteExtCodeC sc qc) cm) X cm := by
  have hLoop : LoopCanonOK (O := O) P Q qBufOK w enc A B (concreteExtCodeC sc qc) :=
    concreteLoopCanonOK sc qc hB
  revert hO hU
  induction hX with
  | ret e _ h =>
      intro hO _
      refine (genCanon_ret e (exprGenOKF_of_genOK (hExpr e hO))).mono fun ρ => ?_
      have := h ρ; simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; omega
  | bind c k Xc Xk X _ _ h ihc ihk =>
      intro hO hU
      refine (genCanon_bind c k (fun ρ => B * k.cost + (X ρ - Xc ρ))
        (ihc hO.1 hU.1) (ihk hO.2 hU.2) fun ρ x hx => ?_).mono fun ρ => ?_
      · have := (h ρ).2 x hx; omega
      · have := (h ρ).1; simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; omega
  | ite b c d _ _ _ _ _ h ihc ihd =>
      intro hO hU
      refine (genCanon_ite b c d (exprGenOKF_of_genOK (hExpr b hO.1))
        (ihc hO.2.1 hU.1) (ihd hO.2.2 hU.2) (B := B) (by omega)).mono fun ρ => ?_
      have h1 := Nat.mul_le_mul_left B (le_max_left c.cost d.cost)
      have h2 := Nat.mul_le_mul_left B (le_max_right c.cost d.cost)
      have h3 := h ρ; simp only [Comp.cost, Nat.mul_add, Nat.mul_one]
      cases hbv : b.eval ρ <;> simp only [hbv, Bool.false_eq_true, ↓reduceIte] at h3 ⊢ <;> omega
  | caseOpt e n s _ _ _ _ _ h ihn ihs =>
      intro hO hU
      refine (genCanon_caseOpt e n s (exprGenOKF_of_genOK (hExpr e hO.1))
        (ihn hO.2.1 hU.1) (ihs hO.2.2 hU.2) (B := B) (by omega)).mono fun ρ => ?_
      have h1 := Nat.mul_le_mul_left B (le_max_left n.cost s.cost)
      have h2 := Nat.mul_le_mul_left B (le_max_right n.cost s.cost)
      have h3 := h ρ; simp only [Comp.cost, Nat.mul_add, Nat.mul_one]
      cases he : e.eval ρ <;> simp only [he, Option.elim] at h3 ⊢ <;> omega
  | caseSum e l r _ _ _ _ _ h ihl ihr =>
      intro hO hU
      refine (genCanon_caseSum e l r (exprGenOKF_of_genOK (hExpr e hO.1))
        (ihl hO.2.1 hU.1) (ihr hO.2.2 hU.2) (B := B) (by omega)).mono fun ρ => ?_
      have h1 := Nat.mul_le_mul_left B (le_max_left l.cost r.cost)
      have h2 := Nat.mul_le_mul_left B (le_max_right l.cost r.cost)
      have h3 := h ρ; simp only [Comp.cost, Nat.mul_add, Nat.mul_one]
      cases he : e.eval ρ <;> simp only [he, Sum.elim_inl, Sum.elim_inr] at h3 ⊢ <;> omega
  | sample s e _ h => intro hO _; exact (genCanon_sample s e hsc (hExpr e hO)).mono_X h
  | query g e _ h => intro hO hU; exact (genCanon_queryAt g e (hqc g hU) (hExpr e hO)).mono_X h
  | iter n e body _ Y _ _ hY h ihb =>
      intro hO hU
      exact (hLoop.iter_ok n e body _ _ _ _ _ _ _ _ Y (hExpr e hO.1) (ihb hO.2 hU) hY).mono_X h
  | findM K l p _ _ _ h ihp =>
      intro hO hU
      exact (hLoop.findM_ok K l p _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihp hO.2 hU)).mono_X h
  | anyM K l p _ _ _ h ihp =>
      intro hO hU
      exact (hLoop.anyM_ok K l p _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihp hO.2 hU)).mono_X h
  | mapM K l f _ _ _ h ihf =>
      intro hO hU
      exact (hLoop.mapM_ok K l f _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihf hO.2 hU)).mono_X h
  | consumeFirstM K l p mk _ _ _ h ihp =>
      intro hO hU
      exact (hLoop.consumeFirstM_ok K l p mk _ _ _ _ _ _ _ _ _ _ _ _ (hExpr l hO.1)
        (ihp hO.2.1 hU) (hExpr mk hO.2.2)).mono_X h
  | foldM K l z f _ Y _ _ hY h ihf =>
      intro hO hU
      exact (hLoop.foldM_ok K l z f _ _ _ _ _ _ _ _ _ _ _ _ Y (hExpr l hO.1) (hExpr z hO.2.1)
        (ihf hO.2.2 hU) hY).mono_X h

theorem concreteCompileComp_clampOKOn_exprOn {S : Sig} {O : Ops S} {ι : Type}
    {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {Uo : O.Op → Prop} {Uq U_eq : I.Tag → Prop}
    {A A₀ : AnsPred I}
    {clampTag : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → (I.cod g).denote}
    (hEqAns : ∀ g x y, U_eq g → (A₀ g x y ↔ A g x y))
    (hId : ∀ g x a, U_eq g → clampTag g x a = a)
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    {w B : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    (hExpr : ∀ {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t'), ExprOps Uo e →
      GenOK w RAMMacros.none enc B (compileExpr w E e) (exprLen E e) (exprReq E e)
        (exprExtra E e) e)
    (hsc : SampCodeOK (O := O) w RAMMacros.none enc A B sc)
    (hqcOK : QueryCodeOKOn (O := O) w RAMMacros.none enc A B Uq qc)
    (hqcClamp : QueryCodeClampOKOn (O := O) A₀ clampTag w enc A B Uq qc)
    (hB : 35 ≤ B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A E (concreteExtCodeC sc qc) cm X)
    (hO : CompOps Uo cm) (hU : QueriesIn Uq cm) (hL : NoChalInLoops U_eq cm) :
    GenClampOKC A₀ clampTag w enc A B (compileComp w E (concreteExtCodeC sc qc) cm)
      (compLen E (concreteExtCodeC sc qc) cm) (compReq E (concreteExtCodeC sc qc) cm) X cm := by
  have hmcOK : CompMapCfmOK (O := O) w RAMMacros.none enc A B concreteCompMapCfmCode :=
    concreteCompMapCfmCode_ok hB
  have hBase := fun {Γ' : List (Ty S)} {t' : Ty S} {cm' : Comp O I Γ' t'} {X' : Env Γ' → ℕ}
      (hx : CompXB A E (concreteExtCodeC sc qc) cm' X')
      (ho : CompOps Uo cm') (hu : QueriesIn Uq cm') =>
    asmCompileComp_ok_exprOn E sc qc concreteCompMapCfmCode Uq hExpr hsc hqcOK hmcOK
      (by omega) hx ho hu
  revert hO hU hL
  induction hX with
  | ret e X hXe =>
      intro hO hU _
      have hGen := hBase (CompXB.ret e X hXe) hO hU
      exact ⟨hGen.1, let ⟨tm, htm, hok⟩ := hGen.2; ⟨tm, htm, fun p offs dst room o hr hblk =>
        compClampOKG_of_compOKG_noChal hEqAns hId (hok p offs dst room o hr hblk) trivial⟩⟩
  | sample s e X hXs =>
      intro hO hU _
      have hGen := hBase (CompXB.sample s e X hXs) hO hU
      exact ⟨hGen.1, let ⟨tm, htm, hok⟩ := hGen.2; ⟨tm, htm, fun p offs dst room o hr hblk =>
        compClampOKG_of_compOKG_noChal hEqAns hId (hok p offs dst room o hr hblk) trivial⟩⟩
  | query g e _ hXq =>
      intro hO hU _
      exact (genClamp_queryAt g e (hqcClamp g hU) (hExpr e hO)).mono_X hXq
  | bind c k Xc _ X _ _ hXY ihc ihk =>
      intro hO hU hL
      refine (genClamp_bind c k (fun ρ => X ρ - Xc ρ)
        (ihc hO.1 hU.1 hL.1) (ihk hO.2 hU.2 hL.2) ?_ (by omega)).mono_X (fun ρ => by
          have := (hXY ρ).1; omega)
      intro ρ x hx; have := (hXY ρ).2 x hx; omega
  | ite b c d _ _ _ _ _ hXite ihc ihd =>
      intro hO hU hL
      exact (genClamp_ite b c d (hExpr b hO.1)
        (ihc hO.2.1 hU.1 hL.1) (ihd hO.2.2 hU.2 hL.2) (by omega)).mono_X hXite
  | caseOpt e n s _ _ _ _ _ hXopt ihn ihs =>
      intro hO hU hL
      exact (genClamp_caseOpt e n s (hExpr e hO.1)
        (ihn hO.2.1 hU.1 hL.1) (ihs hO.2.2 hU.2 hL.2) (by omega)).mono_X hXopt
  | caseSum e l r _ _ _ _ _ hXsum ihl ihr =>
      intro hO hU hL
      exact (genClamp_caseSum e l r (hExpr e hO.1)
        (ihl hO.2.1 hU.1 hL.1) (ihr hO.2.2 hU.2 hL.2) (by omega)).mono_X hXsum
  | iter n e body Xb Y X hb hY hXit _ =>
      intro hO hU hL
      have hGen := hBase (CompXB.iter n e body Xb Y X hb hY hXit) hO hU
      exact ⟨hGen.1, let ⟨tm, htm, hok⟩ := hGen.2; ⟨tm, htm, fun p offs dst room o hr hblk =>
        compClampOKG_of_compOKG_noChal hEqAns hId (hok p offs dst room o hr hblk) hL⟩⟩
  | findM K l pred Xp X hp hXfm _ =>
      intro hO hU hL
      have hGen := hBase (CompXB.findM K l pred Xp X hp hXfm) hO hU
      exact ⟨hGen.1, let ⟨tm, htm, hok⟩ := hGen.2; ⟨tm, htm, fun p offs dst room o hr hblk =>
        compClampOKG_of_compOKG_noChal hEqAns hId (hok p offs dst room o hr hblk) hL⟩⟩
  | anyM K l pred Xp X hp hXam _ =>
      intro hO hU hL
      have hGen := hBase (CompXB.anyM K l pred Xp X hp hXam) hO hU
      exact ⟨hGen.1, let ⟨tm, htm, hok⟩ := hGen.2; ⟨tm, htm, fun p offs dst room o hr hblk =>
        compClampOKG_of_compOKG_noChal hEqAns hId (hok p offs dst room o hr hblk) hL⟩⟩
  | mapM K l fn Xf X hf hXmm _ =>
      intro hO hU hL
      have hGen := hBase (CompXB.mapM K l fn Xf X hf hXmm) hO hU
      exact ⟨hGen.1, let ⟨tm, htm, hok⟩ := hGen.2; ⟨tm, htm, fun p offs dst room o hr hblk =>
        compClampOKG_of_compOKG_noChal hEqAns hId (hok p offs dst room o hr hblk) hL⟩⟩
  | consumeFirstM K l pred mk Xp X hp hXcf _ =>
      intro hO hU hL
      have hGen := hBase (CompXB.consumeFirstM K l pred mk Xp X hp hXcf) hO hU
      exact ⟨hGen.1, let ⟨tm, htm, hok⟩ := hGen.2; ⟨tm, htm, fun p offs dst room o hr hblk =>
        compClampOKG_of_compOKG_noChal hEqAns hId (hok p offs dst room o hr hblk) hL⟩⟩
  | foldM K l z fn Xf Y X hf hY hXfd _ =>
      intro hO hU hL
      have hGen := hBase (CompXB.foldM K l z fn Xf Y X hf hY hXfd) hO hU
      exact ⟨hGen.1, let ⟨tm, htm, hok⟩ := hGen.2; ⟨tm, htm, fun p offs dst room o hr hblk =>
        compClampOKG_of_compOKG_noChal hEqAns hId (hok p offs dst room o hr hblk) hL⟩⟩

theorem ecEq_canonOn_exprOn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {qBufOK : ℕ → List Bool → Prop}
    {B w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Uo : O.Op → Prop} {Uq : I.Tag → Prop}
    (E : ExtCode O) (EC : ExtCodeC O I) (sc : SampCode I) (qc : QueryCode I)
    (hEC : EC = concreteExtCodeC sc qc)
    (hExpr : ∀ {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t'), ExprOps Uo e →
      GenOK w RAMMacros.none enc B (compileExpr w E e) (exprLen E e) (exprReq E e)
        (exprExtra E e) e)
    (hsc : SampCodeOK (O := O) w RAMMacros.none enc A B sc)
    (hqc : QueryCodeCanonOn (O := O) P Q qBufOK w enc A B Uq qc) (hB : 35 ≤ B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A E EC cm X) (hO : CompOps Uo cm) (hU : QueriesIn Uq cm) :
    GenCanonC P Q qBufOK w enc A B (compileComp w E EC cm)
      (compLen E EC cm) (compReq E EC cm) X cm := by
  subst hEC; exact concreteCompileComp_canonOn_exprOn E sc qc hExpr hsc hqc hB hX hO hU

theorem ecEq_clampOKOn_exprOn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {Uo : O.Op → Prop} {Uq U_eq : I.Tag → Prop} {A A₀ : AnsPred I}
    {clampTag : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → (I.cod g).denote}
    (hEqAns : ∀ g x y, U_eq g → (A₀ g x y ↔ A g x y))
    (hId : ∀ g x a, U_eq g → clampTag g x a = a)
    (E : ExtCode O) (EC : ExtCodeC O I) (sc : SampCode I) (qc : QueryCode I)
    (hEC : EC = concreteExtCodeC sc qc)
    {w B : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    (hExpr : ∀ {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t'), ExprOps Uo e →
      GenOK w RAMMacros.none enc B (compileExpr w E e) (exprLen E e) (exprReq E e)
        (exprExtra E e) e)
    (hsc : SampCodeOK (O := O) w RAMMacros.none enc A B sc)
    (hqcOK : QueryCodeOKOn (O := O) w RAMMacros.none enc A B Uq qc)
    (hqcClamp : QueryCodeClampOKOn (O := O) A₀ clampTag w enc A B Uq qc) (hB : 35 ≤ B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A E EC cm X)
    (hO : CompOps Uo cm) (hU : QueriesIn Uq cm) (hL : NoChalInLoops U_eq cm) :
    GenClampOKC A₀ clampTag w enc A B (compileComp w E EC cm)
      (compLen E EC cm) (compReq E EC cm) X cm := by
  subst hEC
  exact concreteCompileComp_clampOKOn_exprOn hEqAns hId E sc qc hExpr hsc hqcOK hqcClamp hB
    hX hO hU hL

theorem stagePhaseQBound_of_phaseOKG_wireIso {S : Sig} {O : Ops S} {ι ιP ιG : Type}
    {T₀ : OracleSpec ι} {I : Iface S T₀} {Prim : OracleSpec ιP} {G_out : OracleSpec ιG}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    (e : WireIso (wireSpec I) (Prim + G_out))
    (bPrim : Prim.Domain → ℕ) (ansG_out : G_out.Domain → ℕ)
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (Ans : AnsPred I)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (p : RAMProgram numRegs) (fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (hPOK : PhaseOKG w RAMMacros.none enc Ans p fuel snap bs cm ρ m Rel)
    (hPA : ∀ g x y, Q_dom g x →
      ShortAnsAt (wireSpec I) (ansBudgetSum bPrim ansG_out ∘ e.toQ) ⟨g, x⟩ y → Ans g x y)
    (hQfit : compQFit Ans Q_dom cm ρ)
    (wP wG : I.Tag → ℕ)
    (hWtP : ∀ g x, wtStagePrim (e.toQ ⟨g, x⟩) ≤ wP g)
    (hWtG : ∀ g x, wtStageGame (e.toQ ⟨g, x⟩) ≤ wG g)
    (wEx : ℕ)
    (hWEx : WCost (fun q y => Ans q.1 q.2 y) (wtStageExtra w bPrim 512 ∘ e.toQ)
      (wireEval cm ρ) wEx) :
    StagePhaseQBound Prim G_out w bPrim ansG_out p fuel
      { qPrim := cm.queries wP (fun _ => 0)
        qGame := cm.queries wG (fun _ => 0)
        bPrimWords := 512
        wPrimExtra := wEx }
      snap bs :=
  (splitQWithin_restrictAnsAt_iff_wCost3 w bPrim ansG_out 512 _ _ _ _).2
    ⟨wCost_evalRAMPhase_wireIso e (ansBudgetSum bPrim ansG_out) wtStagePrim w p fuel snap bs
        (fun q => wP q.1) hWtP _
        (phaseOKG_wCost_ramRunPhase_q w enc Ans Q_dom p fuel snap bs cm ρ m Rel hPOK
          (ShortAnsAt (wireSpec I) (ansBudgetSum bPrim ansG_out ∘ e.toQ)) hPA hQfit _ _
          (wCost_wireEval_le_comp_queries Ans wP cm ρ)),
      wCost_evalRAMPhase_wireIso e (ansBudgetSum bPrim ansG_out) (wtStageExtra w bPrim 512)
        w p fuel snap bs (wtStageExtra w bPrim 512 ∘ e.toQ) (fun _ _ => le_rfl) wEx
        (phaseOKG_wCost_ramRunPhase_q w enc Ans Q_dom p fuel snap bs cm ρ m Rel hPOK
          (ShortAnsAt (wireSpec I) (ansBudgetSum bPrim ansG_out ∘ e.toQ)) hPA hQfit _ wEx hWEx),
      wCost_evalRAMPhase_wireIso e (ansBudgetSum bPrim ansG_out) wtStageGame w p fuel snap bs
        (fun q => wG q.1) hWtG _
        (phaseOKG_wCost_ramRunPhase_q w enc Ans Q_dom p fuel snap bs cm ρ m Rel hPOK
          (ShortAnsAt (wireSpec I) (ansBudgetSum bPrim ansG_out ∘ e.toQ)) hPA hQfit _ _
          (wCost_wireEval_le_comp_queries Ans wG cm ρ))⟩

theorem stagePhaseQBound_of_desSerOKG_clamped_wireIso {S : Sig} {O : Ops S}
    {ι ιP ιG : Type} {T₀ : OracleSpec ι} {I : Iface S T₀}
    {Prim : OracleSpec ιP} {G_out : OracleSpec ιG}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    (e : WireIso (wireSpec I) (Prim + G_out))
    (bPrim : Prim.Domain → ℕ) (ansG_out : G_out.Domain → ℕ)
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A A₀ : AnsPred I)
    (clampTag : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → (I.cod g).denote)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (pc : PhaseCode) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t)
    {g : Gen} {lB req B : ℕ} {X : Env Γ → ℕ}
    (hClampGen : GenClampOKC A₀ clampTag w enc A B g lB req X cm)
    (hroom : req ≤ pc.room) (tB fuel : ℕ) (hFuel : pc.tPre + tB + pc.tSuf + 1 ≤ fuel)
    (snap : RAMSnapshot numRegs) (bs : List Bool)
    (ρ : Env Γ) (hFB : B * cm.cost + X ρ ≤ tB) {β : Type} (m : t.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (hfits : compFitsW w enc A cm ρ)
    (hDS : DesSerOKG I w RAMMacros.none enc A pc
      (phaseProg pc (g pc.offs pc.dst pc.pre.length)) lB tB snap bs cm ρ m Rel)
    (hPA₀ : ∀ g' x a, Q_dom g' x →
      ShortAnsAt (wireSpec I) (ansBudgetSum bPrim ansG_out ∘ e.toQ) ⟨g', x⟩ a → A₀ g' x a)
    (hA_clamp : ∀ g' x a, Q_dom g' x → A₀ g' x a → A g' x (clampTag g' x a))
    (hQfit : compQFit A Q_dom cm ρ)
    (wP wG : I.Tag → ℕ)
    (hWtP : ∀ g' x, wtStagePrim (e.toQ ⟨g', x⟩) ≤ wP g')
    (hWtG : ∀ g' x, wtStageGame (e.toQ ⟨g', x⟩) ≤ wG g')
    (wEx : ℕ)
    (hWEx : WCost (fun q y => A q.1 q.2 y) (wtStageExtra w bPrim 512 ∘ e.toQ)
      (wireEval cm ρ) wEx) :
    StagePhaseQBound Prim G_out w bPrim ansG_out
      (phaseProg pc (g pc.offs pc.dst pc.pre.length)) fuel
      { qPrim := cm.queries wP (fun _ => 0)
        qGame := cm.queries wG (fun _ => 0)
        bPrimWords := 512
        wPrimExtra := wEx }
      snap bs :=
  (splitQWithin_restrictAnsAt_iff_wCost3 w bPrim ansG_out 512 _ _ _ _).2
    ⟨wCost_evalRAMPhase_wireIso e (ansBudgetSum bPrim ansG_out) wtStagePrim w _ fuel snap bs
        (fun q => wP q.1) hWtP _
        (desSerOKG_clamped_wCost_ramRunPhase_q w enc A A₀ clampTag Q_dom pc cm hClampGen hroom
          tB fuel hFuel snap bs ρ hFB m Rel hfits hDS
          (ShortAnsAt (wireSpec I) (ansBudgetSum bPrim ansG_out ∘ e.toQ)) hPA₀ hA_clamp hQfit _ _
          (wCost_wireEval_le_comp_queries A wP cm ρ)),
      wCost_evalRAMPhase_wireIso e (ansBudgetSum bPrim ansG_out) (wtStageExtra w bPrim 512)
        w _ fuel snap bs (wtStageExtra w bPrim 512 ∘ e.toQ) (fun _ _ => le_rfl) wEx
        (desSerOKG_clamped_wCost_ramRunPhase_q w enc A A₀ clampTag Q_dom pc cm hClampGen hroom
          tB fuel hFuel snap bs ρ hFB m Rel hfits hDS
          (ShortAnsAt (wireSpec I) (ansBudgetSum bPrim ansG_out ∘ e.toQ)) hPA₀ hA_clamp hQfit
          _ wEx hWEx),
      wCost_evalRAMPhase_wireIso e (ansBudgetSum bPrim ansG_out) wtStageGame w _ fuel snap bs
        (fun q => wG q.1) hWtG _
        (desSerOKG_clamped_wCost_ramRunPhase_q w enc A A₀ clampTag Q_dom pc cm hClampGen hroom
          tB fuel hFuel snap bs ρ hFB m Rel hfits hDS
          (ShortAnsAt (wireSpec I) (ansBudgetSum bPrim ansG_out ∘ e.toQ)) hPA₀ hA_clamp hQfit _ _
          (wCost_wireEval_le_comp_queries A wG cm ρ))⟩

theorem ramRunHaltsAt_mono_post {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : ℕ} {p : RAMProgram r} {maxTime Q S : ℕ}
    {ansBudget : spec.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post₁ post₂ : List Bool → RAMSnapshot r → Prop}
    (hImp : ∀ out snap, post₁ out snap → post₂ out snap) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramRunHaltsAt spec w p maxTime Q S ansBudget memOK post₁ fuel c →
      ramRunHaltsAt spec w p maxTime Q S ansBudget memOK post₂ fuel c
  | 0, _, h => h
  | _ + 1, _, ⟨h1, h2, h3, h4, h5, h6⟩ =>
      ⟨h1, h2, h3, h4, h5, fun st hst => by
        have h := h6 st hst
        cases st with
        | fault => exact h
        | next _ => exact ramRunHaltsAt_mono_post hImp h
        | halt out _ => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hImp out _ h.2.2.2.2⟩⟩

theorem ramPhaseHaltsStepAt_mono_post {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : ℕ} {p : RAMProgram r} {T Q S : ℕ}
    {ansBudget : spec.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post₁ post₂ : List Bool → RAMSnapshot r → Prop}
    (hImp : ∀ out snap, post₁ out snap → post₂ out snap)
    {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseHaltsStepAt spec w p T Q S ansBudget memOK post₁ snap bs) :
    RAMPhaseHaltsStepAt spec w p T Q S ansBudget memOK post₂ snap bs :=
  let ⟨c₀, hL, hR⟩ := h
  ⟨c₀, hL, ramRunHaltsAt_mono_post hImp hR⟩

theorem ramPhaseRawHaltsAt_eq_prog {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q', spec.Range q')] {w r : ℕ} {M : RAMMacros} {p₁ p₂ : RAMProgram r}
    {tB qB : ℕ} {ansBudget : spec.Domain → ℕ} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hp : p₁ = p₂) (h : RAMPhaseRawHaltsAt spec w M p₁ tB qB ansBudget post snap bs) :
    RAMPhaseRawHaltsAt spec w M p₂ tB qB ansBudget post snap bs := by
  subst hp; exact h

theorem ramPhaseHaltsStepAt_eq_prog {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q', spec.Range q')] {w r : ℕ} {p₁ p₂ : RAMProgram r}
    {tB qB bankSize : ℕ} {ansBudget : spec.Domain → ℕ}
    {touchedOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hp : p₁ = p₂)
    (h : RAMPhaseHaltsStepAt spec w p₁ tB qB bankSize ansBudget touchedOK post snap bs) :
    RAMPhaseHaltsStepAt spec w p₂ tB qB bankSize ansBudget touchedOK post snap bs := by
  subst hp; exact h

theorem mkTransducer_progs_eq {i₁ h₁ f₁ i₂ h₂ f₂ : RAMProgram numRegs}
    {ti₁ ts₁ tf₁ ti₂ ts₂ tf₂ : ℕ}
    (h : mkTransducer i₁ h₁ f₁ ti₁ ts₁ tf₁ = mkTransducer i₂ h₂ f₂ ti₂ ts₂ tf₂) :
    i₁ = i₂ ∧ h₁ = h₂ ∧ f₁ = f₂ := by
  injection h with _ hi hh hf; exact ⟨hi, hh, hf⟩

theorem shortAnsNonemptyAt_sum {ιP ιW : Type} {Prim : OracleSpec ιP} {W : OracleSpec ιW}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {bPrim : Prim.Domain → ℕ} {ansW : W.Domain → ℕ}
    (hP : ShortAnsNonemptyAt Prim bPrim) (hW : ShortAnsNonemptyAt W ansW) :
    ShortAnsNonemptyAt (Prim + W) (ansBudgetSum bPrim ansW) := by
  rintro (pq | gq)
  · obtain ⟨a, ha⟩ := hP pq
    exact ⟨a, (shortAnsAt_sum_inl_iff Prim W bPrim ansW pq a).2 ha⟩
  · obtain ⟨a, ha⟩ := hW gq
    exact ⟨a, (shortAnsAt_sum_inr_iff Prim W bPrim ansW gq a).2 ha⟩

theorem shortAnsNonemptyAt_optRange {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hSplit : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q' : W.Domain, W.Range q') =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    (hDflt : ∀ q : W.Domain, ∃ a : W.Range q, ((OracleRangeCodec.codec (G := W) q).encode a).length ≤ 1)
    {ansW : W.Domain → ℕ} (h1 : ∀ q, 1 ≤ ansW q) :
    ShortAnsNonemptyAt W ansW := by
  intro q; obtain ⟨a, ha⟩ := hDflt q; refine ⟨a, ?_⟩
  dsimp only [Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsAt, ShortAnsAt]
  rw [hSplit q a, List.length_append]; have := h1 q; omega

@[expose] def stageQBufOKWhereLocal {ιP ιG : Type} (Prim : OracleSpec ιP) (G_out : OracleSpec ιG)
    [BitCodec Prim.Domain] [BitCodec G_out.Domain] (n_out : ℕ)
    (qPredOut : G_out.Domain → Prop) (rawLen : ℕ) (bs : List Bool) : Prop :=
  match bs with
  | false :: _ => ∃ pq' : Prim.Domain, bs = false :: BitCodec.encode pq'
  | _ => rawLen ≤ n_out + 1 ∧ ∃ gq' : G_out.Domain, qPredOut gq' ∧ bs = true :: BitCodec.encode gq'

theorem stageQBufOKWhereLocal_imp_stageQBufOK {ιP ιG : Type} {Prim : OracleSpec ιP}
    {G_out : OracleSpec ιG} [BitCodec Prim.Domain] [BitCodec G_out.Domain]
    {n_out : ℕ} {qPredOut : G_out.Domain → Prop} {rawLen : ℕ} {bs : List Bool}
    (h : stageQBufOKWhereLocal Prim G_out n_out qPredOut rawLen bs) :
    stageQBufOK Prim G_out n_out rawLen bs := by
  rcases bs with _ | ⟨_ | _, tl⟩
  · exact ⟨h.1, let ⟨gq', _, he⟩ := h.2; ⟨gq', he⟩⟩
  · exact h
  · exact ⟨h.1, let ⟨gq', _, he⟩ := h.2; ⟨gq', he⟩⟩

/-! ## §4. `flatSer` / `sLay` / `sLayPt` / `wtStageExtra` & `liftStaticC` Query Helpers -/

@[expose] def boolLeafSlack {S : Sig} : Ty S → ℕ
  | .unit | .nat | .base _ | .list _ | .tbl _ => 0
  | .bool => 8
  | .opt t => 8 + boolLeafSlack t
  | .prod t u => boolLeafSlack t + boolLeafSlack u
  | .sum t u => max (boolLeafSlack t) (boolLeafSlack u)

theorem flatSer_bits_32_le {S : Sig} [SigCodec S] {w : ℕ} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : tyFlat t = true) (π : List Bool) (v : t.denote),
      32 * ((flatSer (w := w) h13 t h π).bits v).length ≤
        2 * (flatSer (w := w) h13 t h π).time v +
          ((flatSer (w := w) h13 t h π).bits v).length + boolLeafSlack t
  | .unit, _, _, _ => by simp [flatSer, nserUnit, boolLeafSlack]
  | .bool, _, _, _ => by simp [flatSer, nserBool, boolLeafSlack]; omega
  | .nat, _, _, _ => by simp [flatSer, nserNat, boolLeafSlack]; omega
  | .base _, _, _, _ => by simp [flatSer, nserBase, boolLeafSlack]; omega
  | .opt _, _, _, none => by simp [flatSer, nserOpt, boolLeafSlack]; omega
  | .opt t, h, π, some a => by
      have ih := flatSer_bits_32_le (w := w) h13 t h (π ++ [false]) a
      simp only [flatSer, nserOpt, boolLeafSlack, List.length_cons]; omega
  | .prod t u, h, π, v => by
      have ih1 := flatSer_bits_32_le (w := w) h13 t (Bool.and_eq_true_iff.1 h).1 (π ++ [false]) v.1
      have ih2 := flatSer_bits_32_le (w := w) h13 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]) v.2
      simp only [flatSer, nserProd, boolLeafSlack, List.length_append]; omega
  | .sum t u, h, π, .inl a => by
      have ih := flatSer_bits_32_le (w := w) h13 t (Bool.and_eq_true_iff.1 h).1 (π ++ [true]) a
      have hm : boolLeafSlack t ≤ max (boolLeafSlack t) (boolLeafSlack u) := Nat.le_max_left _ _
      simp only [flatSer, nserSum, boolLeafSlack, List.length_cons]; omega
  | .sum t u, h, π, .inr b => by
      have ih := flatSer_bits_32_le (w := w) h13 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]) b
      have hm : boolLeafSlack u ≤ max (boolLeafSlack t) (boolLeafSlack u) := Nat.le_max_right _ _
      simp only [flatSer, nserSum, boolLeafSlack, List.length_cons]; omega
  | .list _, h, _, _ | .tbl _, h, _, _ => Bool.noConfusion h

theorem boolLeafSlack_sessDom_le (ℓ : ℕ) (Pt : Type) (o : SessOp) :
    boolLeafSlack (sessDomTy ℓ Pt o) ≤ 64 := by
  rcases o with o | o | o | _ | _ | o | _
  · cases o <;> dsimp [sessDomTy, ReductionDsl.AtomicSymOp.dom, boolLeafSlack] <;> omega
  · cases o <;> dsimp [sessDomTy, ReductionDsl.AtomicGroupOp.dom, boolLeafSlack] <;> omega
  · cases o <;> dsimp [sessDomTy, ReductionDsl.AtomicSpqrKemOp.dom, boolLeafSlack] <;> omega
  · dsimp [sessDomTy, boolLeafSlack]; omega
  · dsimp [sessDomTy, boolLeafSlack]; omega
  · cases o <;> dsimp [sessDomTy, boolLeafSlack] <;> omega
  · dsimp [sessDomTy, boolLeafSlack]; omega

theorem sessDomSer_bits_32_le_pre {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (pre : List Bool) (o : SessOp) (ho : sessOpFlat o = true) (x : (sessDomTy ℓ Pt o).denote) :
    32 * ((sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pre o ho).bits x).length ≤
      2 * (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pre o ho).time x +
        ((sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pre o ho).bits x).length + 64 := by
  have h1 := flatSer_bits_32_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
    (sessDomTy ℓ Pt o) (sessDom_tyFlat o ho) [] x
  have h2 := boolLeafSlack_sessDom_le ℓ Pt o
  dsimp only [sessDomSer, prefixedFlatSer, nserPrefixed]
  rw [List.length_append]; omega

theorem sessDomSer_bits_32_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (o : SessOp) (ho : sessOpFlat o = true) (x : (sessDomTy ℓ Pt o).denote) :
    32 * ((sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho).bits x).length ≤
      2 * (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho).time x +
        ((sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho).bits x).length + 64 := by
  have h1 := flatSer_bits_32_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
    (sessDomTy ℓ Pt o) (sessDom_tyFlat o ho) [] x
  have h2 := boolLeafSlack_sessDom_le ℓ Pt o
  dsimp only [sessDomSer, prefixedFlatSer, nserPrefixed]
  rw [List.length_append]; omega

theorem sessCod_cap_16_le_ndesTD_2048 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (t : Ty (atomicSig ℓ Pt)) (hnt : t.NoTbl) (cap : ℕ)
    (hUnit : t = .unit → cap ≤ 2048) :
    16 * cap ≤ cap + ndesTD (sLayPt ℓ Pt t hnt) w cap + 32768 := by
  rcases t with b | _ | _ | _ | u | ⟨u, v⟩ | ⟨u, v⟩ | u | _
  · dsimp only [sLayPt, ndesTD, layK]; nlinarith
  · have hu := hUnit rfl; dsimp only [sLayPt, ndesTD, layK]; omega
  · dsimp only [sLayPt, ndesTD, layK]; omega
  · dsimp only [sLayPt, ndesTD, layK]; omega
  · dsimp only [sLayPt, ndesTD, layK]; nlinarith
  · have h1 : 1 ≤ layK (sLayPt ℓ Pt u hnt.1) := by cases sLayPt ℓ Pt u hnt.1 <;> simp [layK]
    have h2 : 1 ≤ layK (sLayPt ℓ Pt v hnt.2) := by cases sLayPt ℓ Pt v hnt.2 <;> simp [layK]
    dsimp only [sLayPt, ndesTD, layK]; nlinarith
  · dsimp only [sLayPt, ndesTD, layK]; nlinarith
  · dsimp only [sLayPt, ndesTD, layK]; nlinarith
  · exact False.elim hnt

theorem sessCod_cap_16_le_ndesTD {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (t : Ty (atomicSig ℓ Pt)) (hnt : t.NoTbl) (cap : ℕ)
    (hUnit : t = .unit → cap ≤ 1024) :
    16 * cap ≤ cap + ndesTD (sLayPt ℓ Pt t hnt) w cap + 16384 := by
  rcases t with b | _ | _ | _ | u | ⟨u, v⟩ | ⟨u, v⟩ | u | _
  · dsimp only [sLayPt, ndesTD, layK]; nlinarith
  · have hu := hUnit rfl; dsimp only [sLayPt, ndesTD, layK]; omega
  · dsimp only [sLayPt, ndesTD, layK]; omega
  · dsimp only [sLayPt, ndesTD, layK]; omega
  · dsimp only [sLayPt, ndesTD, layK]; nlinarith
  · have h1 : 1 ≤ layK (sLayPt ℓ Pt u hnt.1) := by cases sLayPt ℓ Pt u hnt.1 <;> simp [layK]
    have h2 : 1 ≤ layK (sLayPt ℓ Pt v hnt.2) := by cases sLayPt ℓ Pt v hnt.2 <;> simp [layK]
    dsimp only [sLayPt, ndesTD, layK]; nlinarith
  · dsimp only [sLayPt, ndesTD, layK]; nlinarith
  · dsimp only [sLayPt, ndesTD, layK]; nlinarith
  · exact False.elim hnt

theorem wtStageExtra_1024_le_ser_des {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hw64 : 64 ≤ w) (o : SessOp) (ho : sessOpFlat o = true)
    (x : (sessDomTy ℓ Pt o).denote) (pq : (sessPrimSpec ℓ Pt).Domain)
    (hbPrim : bPrim pq ≤ sessOpAnsCap ℓ o)
    (hbits : (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho).bits x =
      BitCodec.encode (.inl pq : (sessPrimSpec ℓ Pt + W).Domain))
    (codT : Ty (atomicSig ℓ Pt)) (hnt : codT.NoTbl)
    (hUnit : codT = .unit → sessOpAnsCap ℓ o ≤ 1024) :
    1024 * wtStageExtra (G := W) w bPrim 512 (.inl pq) ≤
      2 * (5 + (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho).time x + 5) +
        ((BitCodec.encode (.inl pq : (sessPrimSpec ℓ Pt + W).Domain)).length + sessOpAnsCap ℓ o) +
        4 + ndesTD (sLayPt ℓ Pt codT hnt) w (sessOpAnsCap ℓ o) + 12 := by
  dsimp only [wtStageExtra]
  by_cases hle : primCallWords w bPrim pq ≤ 512
  · have hz : primCallWords w bPrim pq - 512 = 0 := by omega
    rw [hz]; omega
  · have hdiv := primCallWords_le_div hw64 bPrim pq
    have hser := sessDomSer_bits_32_le (ℓ := ℓ) (Pt := Pt) (w := w) o ho x
    rw [hbits] at hser
    have hlenInl : (BitCodec.encode (.inl pq : (sessPrimSpec ℓ Pt + W).Domain)).length =
        (BitCodec.encode pq).length + 1 := rfl
    have hdes := sessCod_cap_16_le_ndesTD (ℓ := ℓ) (Pt := Pt) (w := w) codT hnt
      (sessOpAnsCap ℓ o) hUnit
    have hq32 : 32 * ((BitCodec.encode pq).length / 32) ≤ (BitCodec.encode pq).length :=
      Nat.mul_div_le _ 32
    have hb64 : 64 * (bPrim pq / 64) ≤ bPrim pq := Nat.mul_div_le _ 64
    omega

theorem layEncList_take_le {S : Sig} (enc : (b : S.Base) → S.den b → List Bool)
    {t : Ty S} (L : Lay t) :
    ∀ (xs : List t.denote) (n : ℕ),
      (layEncList enc L (xs.take n)).length ≤ (layEncList enc L xs).length
  | [], _ => by simp [layEncList]
  | _ :: _, 0 => by simp [layEncList]
  | x :: xs, n + 1 => by
      have ih := layEncList_take_le enc L xs n
      simp only [List.take_succ_cons, layEncList, List.length_cons, List.length_append]; omega

theorem range_map_getD_self {α : Type} (xs : List (Option α)) :
    (List.range xs.length).map (fun k => xs.getD k none) = xs := by
  refine List.ext_getElem (by simp) fun i _ h2 => ?_
  simp only [List.getElem_map, List.getElem_range, List.getD, List.getElem?_eq_getElem h2,
    Option.getD_some]

theorem getD_mem_or_none {α : Type} :
    ∀ (xs : List (Option α)) (k : ℕ), xs.getD k none = none ∨ xs.getD k none ∈ xs
  | [], _ => Or.inl rfl
  | _ :: _, 0 => Or.inr (List.Mem.head _)
  | _ :: xs, k + 1 =>
      match getD_mem_or_none xs k with
      | Or.inl h => Or.inl h
      | Or.inr h => Or.inr (List.Mem.tail _ h)

theorem sLay_list_map_layEnc {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {M : Type}
    [BitCodec M] {msgT : Ty (atomicSig ℓ Pt)} (hm : msgT.NoTbl) (decM : msgT.denote → M)
    (hM : ∀ x, layEnc (aEnc ℓ Pt) (sLay ℓ Pt msgT hm) x = BitCodec.encode (decM x)) :
    ∀ l : List msgT.denote,
      layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.list msgT) hm) l = BitCodec.encode (l.map decM)
  | [] => by simp only [sLay, layEnc, layEncList, List.map]; rfl
  | x :: xs => by
      have ih := sLay_list_map_layEnc hm decM hM xs
      simp only [sLay, layEnc] at ih
      simp only [sLay, layEnc, layEncList, List.map, hM x, ih]; rfl

theorem layEnc_sLay_none {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {t : Ty (atomicSig ℓ Pt)} (h : (Ty.opt t).NoTbl) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.opt t) h) none = [false] := by simp [sLay, layEnc]

theorem layEnc_sLay_some {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {t : Ty (atomicSig ℓ Pt)} (h : (Ty.opt t).NoTbl) (x : t.denote) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.opt t) h) (some x) =
      true :: layEnc (aEnc ℓ Pt) (sLay ℓ Pt t (show t.NoTbl from h)) x := by simp [sLay, layEnc]

theorem layEnc_sLay_prod {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {t u : Ty (atomicSig ℓ Pt)} (h : (Ty.prod t u).NoTbl) (x : (Ty.prod t u).denote) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.prod t u) h) x =
      layEnc (aEnc ℓ Pt) (sLay ℓ Pt t (show t.NoTbl from h.1)) x.1 ++
        layEnc (aEnc ℓ Pt) (sLay ℓ Pt u (show u.NoTbl from h.2)) x.2 := by simp [sLay, layEnc]

theorem layEnc_sLayPt_some {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {t : Ty (atomicSig ℓ Pt)} (h : (Ty.opt t).NoTbl) (x : t.denote) :
    layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (.opt t) h) (some x) =
      true :: layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h) x := by simp [sLayPt, layEnc]

theorem layEnc_sLayPt_prod {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {t u : Ty (atomicSig ℓ Pt)} (h : (Ty.prod t u).NoTbl) (x : (Ty.prod t u).denote) :
    layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (.prod t u) h) x =
      layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h.1) x.1 ++
        layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt u h.2) x.2 := by simp [sLayPt, layEnc]

theorem layEnc_sLayPt_list {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {t : Ty (atomicSig ℓ Pt)} (h : (Ty.list t).NoTbl) (xs : List t.denote) :
    layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (.list t) h) xs =
      layEncList (aEnc ℓ Pt) (sLayPt ℓ Pt t h) xs := by simp [sLayPt, layEnc]

theorem liftStaticC_queries_eq {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (wq : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t) :
    (liftStaticC c).queries wq ws = c.queries wq ws := by
  induction c <;> simp only [liftStaticC, Comp.queries, *]

theorem patchIdsInComp_queries_eq {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (wq : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t) :
    (patchIdsInComp c).queries wq ws = c.queries wq ws := by
  induction c with
  | ret _ => rfl
  | bind _ _ ihc ihk => simp only [patchIdsInComp, Comp.queries, ihc, ihk]
  | _ => exact liftStaticC_queries_eq wq ws _

theorem dynPatchInitOnlyRed_init_queries_eq {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O)
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : ReductionDsl.GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction O I G Cd rIn aIn aOut out)
    (wq : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    (dynPatchInitOnlyRed L R₀).init.queries wq ws = R₀.init.queries wq ws := by
  dsimp only [dynPatchInitOnlyRed, elimDynInitOnlyRed, mkInitOnlyDynRed]
  simp only [Comp.queries, comp_renameM_queries_eq, elimDynComp_queries,
    patchIdsInComp_queries_eq, Nat.zero_add]

/-! ## §5. Generic `wtSite` / `dynX` → `WCost` & `D`-Divisor `dynX` Transfer -/

@[expose] def wtSite {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (wt : (wireSpec I).Domain → ℕ) : SiteD O I :=
  ⟨fun _ _ => 0, fun _ _ => 0, fun g x => wt ⟨g, x⟩⟩

theorem exprWork_zero {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ),
      exprWork (fun _ _ => 0) e ρ = 0
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .mulK _ a, ρ | _, _, .divK _ a, ρ | _, _, .modK _ a, ρ | _, _, .not a, ρ
  | _, _, .fst a, ρ | _, _, .snd a, ρ | _, _, .inl a, ρ | _, _, .inr a, ρ
  | _, _, .some a, ρ | _, _, .len a, ρ | _, _, .tconst a, ρ | _, _, .op _ a, ρ => by
      simp [exprWork, exprWork_zero a ρ]
  | _, _, .add a b, ρ | _, _, .sub a b, ρ | _, _, .lt a b, ρ | _, _, .eqN a b, ρ
  | _, _, .and a b, ρ | _, _, .pair a b, ρ | _, _, .cons a b, ρ | _, _, .take a b, ρ
  | _, _, .appendL _ a b, ρ | _, _, .tget a b, ρ => by
      simp [exprWork, exprWork_zero a ρ, exprWork_zero b ρ]
  | _, _, .letE a b, ρ => by
      simp [exprWork, exprWork_zero a ρ, exprWork_zero b (.cons (a.eval ρ) ρ)]
  | _, _, .ite c a b, ρ | _, _, .tset c a b, ρ => by
      simp [exprWork, exprWork_zero c ρ, exprWork_zero a ρ, exprWork_zero b ρ]
  | _, _, .caseOpt e n s, ρ => by
      simp only [exprWork, exprWork_zero e ρ, Nat.zero_add]
      cases e.eval ρ with
      | none => exact exprWork_zero n ρ
      | some v => exact exprWork_zero s (.cons v ρ)
  | _, _, .caseSum e l r, ρ => by
      simp only [exprWork, exprWork_zero e ρ, Nat.zero_add]
      cases e.eval ρ with
      | inl a => exact exprWork_zero l (.cons a ρ)
      | inr b => exact exprWork_zero r (.cons b ρ)
  | _, _, .findB K l q, ρ | _, _, .anyB K l q, ρ | _, _, .mapB K l q, ρ => by
      simp only [exprWork, exprWork_zero l ρ, Nat.zero_add]
      exact Nat.eq_zero_of_le_zero
        ((loopX_le_mul K 0 (l.eval ρ) (fun x => (exprWork_zero q (.cons x ρ)).le)).trans (by simp))
  | _, _, .foldrB K l z f, ρ => by
      simp only [exprWork, exprWork_zero l ρ, exprWork_zero z ρ, Nat.zero_add]
      exact Nat.eq_zero_of_le_zero
        ((foldrX_le_length_mul _ 0
            (fun x acc => (exprWork_zero f (.cons x (.cons acc ρ))).le)
            ((l.eval ρ).take K) (z.eval ρ)).trans (by simp))

private theorem bdd_iter_auto {α : Type} (n : ℕ) (U : ℕ → Set α) (g : α → ℕ)
    (hU : ∀ k, (U k).Finite) : BddAbove {v | ∃ k < n, ∃ a ∈ U k, v = g a} := by
  refine Set.Finite.bddAbove ((Set.finite_Iio n).biUnion fun k _ => (hU k).image g) |>.mono ?_
  rintro v ⟨k, hk, a, ha, rfl⟩
  exact Set.mem_biUnion (x := k) hk ⟨a, ha, rfl⟩

private theorem bdd_fold_auto {α β : Type} (K : ℕ) (L : List α) (U : ℕ → Set β) (g : α → β → ℕ)
    (hU : ∀ k, (U k).Finite) :
    BddAbove {v | ∃ k < K, ∃ x ∈ L, ∃ acc ∈ U k, v = g x acc} := by
  refine Set.Finite.bddAbove ((Set.finite_Iio K).biUnion fun k _ =>
    (List.finite_toSet L).biUnion fun x _ => (hU k).image (g x)) |>.mono ?_
  rintro v ⟨k, hk, x, hx, acc, ha, rfl⟩
  exact Set.mem_biUnion (x := k) hk (Set.mem_biUnion (x := x) hx ⟨acc, ha, rfl⟩)

private theorem mul_sum_map_le_auto {α : Type} (D : ℕ) (f g : α → ℕ) :
    ∀ xs : List α, (∀ x ∈ xs, D * f x ≤ g x) → D * (xs.map f).sum ≤ (xs.map g).sum
  | [], _ => by simp
  | x :: xs, h => by
      have h1 := h x List.mem_cons_self
      have h2 := mul_sum_map_le_auto D f g xs (fun y hy => h y (List.mem_cons_of_mem x hy))
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]; omega

theorem wCost_of_dynX_wt {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} (hFin : GsuppFiniteAll I A) (wt : (wireSpec I).Domain → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      WCost (fun q' y => A q'.1 q'.2 y) wt (wireEval cm ρ) (dynX A (wtSite wt) cm ρ)
  | _, _, .ret _, _ => by simp [wireEval, dynX, wtSite, exprWork_zero, WCost]
  | _, _, .sample s e, ρ => by
      simp only [wireEval, dynX, wtSite, exprWork_zero, Nat.add_zero]
      exact wCost_wireCoins_zero (oa := I.smp.samp s (e.eval ρ))
  | _, _, .query g e, ρ => by
      simp only [wireEval, dynX, wtSite, exprWork_zero, Nat.zero_add]
      have hq : (query (spec := unifSpec + wireSpec I) (.inr ⟨g, e.eval ρ⟩) :
          OracleComp (unifSpec + wireSpec I) _) =
          (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, e.eval ρ⟩)) >>= pure) := by simp
      rw [hq]; simp only [WCost]; exact ⟨le_rfl, fun _ _ => trivial⟩
  | _, _, .bind c k, ρ => by
      dsimp only [wireEval, dynX]
      let S := (fun x => dynX A (wtSite wt) k (.cons x ρ)) '' gsupp I A (wireEval c ρ)
      have hbdd : BddAbove S := ((hFin (wireEval c ρ)).image _).bddAbove
      exact wCost_bind_gsupp (wireEval c ρ) (fun x => wireEval k (.cons x ρ))
        (dynX A (wtSite wt) c ρ) (fun x => dynX A (wtSite wt) k (.cons x ρ))
        (dynX A (wtSite wt) c ρ + sSup S) (wCost_of_dynX_wt hFin wt c ρ)
        (fun x _ => wCost_of_dynX_wt hFin wt k (.cons x ρ))
        (fun x hx => Nat.add_le_add_left (le_csSup hbdd ⟨x, hx, rfl⟩) _) (Nat.le_add_right _ _)
  | _, _, .ite b c d, ρ => by
      dsimp only [wireEval, dynX, wtSite]; rw [exprWork_zero, Nat.zero_add]
      split_ifs <;> exact wCost_of_dynX_wt hFin wt _ ρ
  | _, _, .caseOpt e n s, ρ => by
      dsimp only [wireEval, dynX, wtSite]; rw [exprWork_zero, Nat.zero_add]
      cases e.eval ρ with
      | none => exact wCost_of_dynX_wt hFin wt n ρ
      | some v => exact wCost_of_dynX_wt hFin wt s (.cons v ρ)
  | _, _, .caseSum e l r, ρ => by
      dsimp only [wireEval, dynX, wtSite]; rw [exprWork_zero, Nat.zero_add]
      cases e.eval ρ with
      | inl a => exact wCost_of_dynX_wt hFin wt l (.cons a ρ)
      | inr b => exact wCost_of_dynX_wt hFin wt r (.cons b ρ)
  | _, _, .iter n e body, ρ => by
      dsimp only [wireEval, dynX, wtSite]; rw [exprWork_zero, Nat.zero_add]
      let fsem := fun a => wireEval body (.cons a ρ)
      let S := {v | ∃ k < n, ∃ a ∈ gsupp I A (ReductionDsl.iterM fsem k (e.eval ρ)),
        v = dynX A (wtSite wt) body (.cons a ρ)}
      have hbdd : BddAbove S := bdd_iter_auto n
        (fun k => gsupp I A (ReductionDsl.iterM fsem k (e.eval ρ)))
        (fun a => dynX A (wtSite wt) body (.cons a ρ)) (fun _ => hFin _)
      have hStep : ∀ (k m : ℕ) (s₀ : _), m + k = n →
          s₀ ∈ gsupp I A (ReductionDsl.iterM fsem m (e.eval ρ)) →
          WCost (fun q' y => A q'.1 q'.2 y) wt (ReductionDsl.iterM fsem k s₀) (k * sSup S) := by
        intro k; induction k with
        | zero => intro _ _ _ _; simp [ReductionDsl.iterM, WCost]
        | succ k' ihk =>
            intro m s₀ _ hs₀; dsimp only [ReductionDsl.iterM]
            have hle : dynX A (wtSite wt) body (.cons s₀ ρ) ≤ sSup S :=
              le_csSup hbdd ⟨m, by omega, s₀, hs₀, rfl⟩
            rw [Nat.succ_mul, Nat.add_comm]
            refine wCost_bind_gsupp (fsem s₀) (ReductionDsl.iterM fsem k')
              (sSup S) (fun _ => k' * sSup S) (sSup S + k' * sSup S)
              (wCost_mono_rem (wCost_of_dynX_wt hFin wt body (.cons s₀ ρ)) hle)
              (fun s' hs' => ihk (m + 1) s' (by omega) ?_)
              (fun _ _ => le_rfl) (Nat.le_add_right _ _)
            have hEqM : ReductionDsl.iterM fsem (m + 1) (e.eval ρ) =
                (ReductionDsl.iterM fsem m (e.eval ρ) >>= fsem) := by
              simpa [ReductionDsl.iterM] using iterM_add fsem m 1 (e.eval ρ)
            rw [hEqM]; exact mem_gsupp_bind_of_mem hs₀ hs'
      exact hStep n 0 (e.eval ρ) (Nat.zero_add n) (by simp [ReductionDsl.iterM, gsupp])
  | _, _, .findM K l p, ρ => by
      dsimp only [wireEval, dynX, wtSite, loopX]; rw [exprWork_zero, Nat.zero_add]
      have haux : ∀ xs : List _,
          WCost (fun q' y => A q'.1 q'.2 y) wt
            (ReductionDsl.findML (fun x => wireEval p (.cons x ρ)) xs)
            ((xs.map (fun x => dynX A (wtSite wt) p (.cons x ρ))).sum) := by
        intro xs; induction xs with
        | nil => simp [ReductionDsl.findML, WCost]
        | cons x _ ihxs =>
            dsimp only [ReductionDsl.findML]; rw [List.map_cons, List.sum_cons]
            exact wCost_bind_add (wCost_of_dynX_wt hFin wt p (.cons x ρ))
              (fun b => by rcases b with _ | _; exacts [ihxs, by simp [WCost]])
      exact haux ((l.eval ρ).take K)
  | _, _, .anyM K l p, ρ => by
      dsimp only [wireEval, dynX, wtSite, loopX]; rw [exprWork_zero, Nat.zero_add]
      have haux : ∀ xs : List _,
          WCost (fun q' y => A q'.1 q'.2 y) wt
            (ReductionDsl.anyML (fun x => wireEval p (.cons x ρ)) xs)
            ((xs.map (fun x => dynX A (wtSite wt) p (.cons x ρ))).sum) := by
        intro xs; induction xs with
        | nil => simp [ReductionDsl.anyML, WCost]
        | cons x _ ihxs =>
            dsimp only [ReductionDsl.anyML]; rw [List.map_cons, List.sum_cons]
            exact wCost_bind_add (wCost_of_dynX_wt hFin wt p (.cons x ρ))
              (fun b => by rcases b with _ | _; exacts [ihxs, by simp [WCost]])
      exact haux ((l.eval ρ).take K)
  | _, _, .mapM K l f, ρ => by
      dsimp only [wireEval, dynX, wtSite, loopX]; rw [exprWork_zero, Nat.zero_add]
      have haux : ∀ xs : List _,
          WCost (fun q' y => A q'.1 q'.2 y) wt
            (ReductionDsl.mapML (fun x => wireEval f (.cons x ρ)) xs)
            ((xs.map (fun x => dynX A (wtSite wt) f (.cons x ρ))).sum) := by
        intro xs; induction xs with
        | nil => simp [ReductionDsl.mapML, WCost]
        | cons x _ ihxs =>
            dsimp only [ReductionDsl.mapML]; rw [List.map_cons, List.sum_cons]
            exact wCost_bind_add (wCost_of_dynX_wt hFin wt f (.cons x ρ))
              (fun _ => by simpa only [Nat.add_zero] using
                wCost_bind_add (b₂ := 0) ihxs (fun _ => by simp [WCost]))
      exact haux ((l.eval ρ).take K)
  | _, _, .consumeFirstM K l p mk, ρ => by
      dsimp only [wireEval, dynX, wtSite, loopX]; rw [exprWork_zero, Nat.zero_add]
      have haux : ∀ xs : List _,
          WCost (fun q' y => A q'.1 q'.2 y) wt
            (ReductionDsl.consumeFirstML (fun x => wireEval p (.cons x ρ))
              (fun x => mk.eval (.cons x ρ)) xs)
            ((xs.map (fun x => dynX A (wtSite wt) p (.cons x ρ) +
              exprWork (fun _ _ => 0) mk (.cons x ρ))).sum) := by
        intro xs; induction xs with
        | nil => simp [ReductionDsl.consumeFirstML, WCost]
        | cons x _ ihxs =>
            dsimp only [ReductionDsl.consumeFirstML]; rw [List.map_cons, List.sum_cons]
            exact wCost_bind_add
              (wCost_mono_rem (wCost_of_dynX_wt hFin wt p (.cons x ρ)) (Nat.le_add_right _ _))
              (fun b => by
                rcases b with _ | _
                · simpa only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using
                    wCost_bind_add (b₂ := 0) ihxs (fun _ => by simp [WCost])
                · simp [WCost])
      exact haux ((l.eval ρ).take K)
  | _, _, .foldM K l z f, ρ => by
      dsimp only [wireEval, dynX, wtSite]; rw [exprWork_zero, exprWork_zero, Nat.zero_add]
      let xs := (l.eval ρ).take K
      let fsem := fun x acc => wireEval f (.cons x (.cons acc ρ))
      let S := {v | ∃ k < K, ∃ x ∈ xs,
        ∃ acc ∈ gsupp I A (ReductionDsl.foldML fsem (z.eval ρ) ((l.eval ρ).take k)),
        v = dynX A (wtSite wt) f (.cons x (.cons acc ρ))}
      have hbdd : BddAbove S := bdd_fold_auto K xs
        (fun k => gsupp I A (ReductionDsl.foldML fsem (z.eval ρ) ((l.eval ρ).take k)))
        (fun x acc => dynX A (wtSite wt) f (.cons x (.cons acc ρ))) (fun _ => hFin _)
      have hLen : xs.length ≤ K := List.length_take_le K (l.eval ρ)
      have hStep : ∀ (pre suf : List _) (acc₀ : _),
          pre ++ suf = xs →
          acc₀ ∈ gsupp I A (ReductionDsl.foldML fsem (z.eval ρ) pre) →
          WCost (fun q' y => A q'.1 q'.2 y) wt
            (ReductionDsl.foldML fsem acc₀ suf) (suf.length * sSup S) := by
        intro pre suf; induction suf generalizing pre with
        | nil => intro _ _ _; simp [ReductionDsl.foldML, WCost]
        | cons x suf' ihs =>
            intro acc₀ hps hacc₀; dsimp only [ReductionDsl.foldML, List.length_cons]
            have hpre_lt : pre.length < K := by
              have := congrArg List.length hps
              simp only [List.length_append, List.length_cons] at this; omega
            have hx_mem : x ∈ xs := by rw [← hps]; simp
            have htake_eq : (l.eval ρ).take pre.length = pre := by
              have h1 : xs.take pre.length = pre := by
                rw [← hps, List.take_append_of_le_length le_rfl, List.take_length]
              simpa only [xs, List.take_take, Nat.min_eq_left (Nat.le_of_lt hpre_lt)] using h1
            have hle : dynX A (wtSite wt) f (.cons x (.cons acc₀ ρ)) ≤ sSup S :=
              le_csSup hbdd ⟨pre.length, hpre_lt, x, hx_mem, acc₀,
                by simpa only [htake_eq] using hacc₀, rfl⟩
            rw [Nat.succ_mul, Nat.add_comm]
            refine wCost_bind_gsupp (fsem x acc₀) (fun b => ReductionDsl.foldML fsem b suf')
              (sSup S) (fun _ => suf'.length * sSup S) (sSup S + suf'.length * sSup S)
              (wCost_mono_rem (wCost_of_dynX_wt hFin wt f (.cons x (.cons acc₀ ρ))) hle)
              (fun b hb => ihs (pre ++ [x]) b (by rw [List.append_assoc]; exact hps) ?_)
              (fun _ _ => le_rfl) (Nat.le_add_right _ _)
            rw [foldML_append_singleton]; exact mem_gsupp_bind_of_mem hacc₀ hb
      have h0 := hStep [] xs (z.eval ρ) rfl (by simp [ReductionDsl.foldML, gsupp])
      exact wCost_mono_rem h0 (Nat.mul_le_mul_right (sSup S) hLen)

theorem mul_dynX_wt_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} (hFin : GsuppFiniteAll I A) {W : SiteD O I}
    {wt : (wireSpec I).Domain → ℕ} {D : ℕ} (hD : 0 < D)
    (hq : ∀ g x, D * wt ⟨g, x⟩ ≤ W.q g x) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      D * dynX A (wtSite wt) cm ρ ≤ dynX A W cm ρ
  | _, _, .ret _, _ | _, _, .sample _ _, _ => by simp [dynX, wtSite, exprWork_zero]
  | _, _, .query g e, ρ => by
      simp only [dynX, wtSite, exprWork_zero, Nat.zero_add]
      exact (hq g (e.eval ρ)).trans (Nat.le_add_left _ _)
  | _, _, .bind c k, ρ => by
      dsimp only [dynX]; rw [Nat.mul_add]
      refine Nat.add_le_add (mul_dynX_wt_le hFin hD hq c ρ) ?_
      rw [Nat.mul_comm]
      refine (Nat.le_div_iff_mul_le hD).1 (csSup_le' ?_)
      rintro _ ⟨x, hx, rfl⟩
      have hbdd : BddAbove ((fun x => dynX A W k (.cons x ρ)) '' gsupp I A (wireEval c ρ)) :=
        ((hFin (wireEval c ρ)).image _).bddAbove
      refine (Nat.le_div_iff_mul_le hD).2 ?_
      rw [Nat.mul_comm]
      exact (mul_dynX_wt_le hFin hD hq k (.cons x ρ)).trans (le_csSup hbdd ⟨x, hx, rfl⟩)
  | _, _, .ite b c d, ρ => by
      dsimp only [dynX, wtSite]; rw [exprWork_zero, Nat.zero_add]
      split_ifs <;> exact (mul_dynX_wt_le hFin hD hq _ ρ).trans (Nat.le_add_left _ _)
  | _, _, .caseOpt e n s, ρ => by
      dsimp only [dynX, wtSite]; rw [exprWork_zero, Nat.zero_add]
      cases e.eval ρ with
      | none => exact (mul_dynX_wt_le hFin hD hq n ρ).trans (Nat.le_add_left _ _)
      | some v => exact (mul_dynX_wt_le hFin hD hq s (.cons v ρ)).trans (Nat.le_add_left _ _)
  | _, _, .caseSum e l r, ρ => by
      dsimp only [dynX, wtSite]; rw [exprWork_zero, Nat.zero_add]
      cases e.eval ρ with
      | inl a => exact (mul_dynX_wt_le hFin hD hq l (.cons a ρ)).trans (Nat.le_add_left _ _)
      | inr b => exact (mul_dynX_wt_le hFin hD hq r (.cons b ρ)).trans (Nat.le_add_left _ _)
  | _, _, .iter n e body, ρ => by
      dsimp only [dynX, wtSite]
      rw [exprWork_zero, Nat.zero_add, ← Nat.mul_assoc, Nat.mul_comm D n, Nat.mul_assoc]
      refine (Nat.mul_le_mul_left n ?_).trans (Nat.le_add_left _ _)
      have hbdd : BddAbove {v | ∃ k < n, ∃ a ∈ gsupp I A
          (ReductionDsl.iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)),
          v = dynX A W body (.cons a ρ)} := bdd_iter_auto n _ _ (fun _ => hFin _)
      rw [Nat.mul_comm]; refine (Nat.le_div_iff_mul_le hD).1 (csSup_le' ?_)
      rintro _ ⟨k, hk, a, ha, rfl⟩; refine (Nat.le_div_iff_mul_le hD).2 ?_
      rw [Nat.mul_comm]
      exact (mul_dynX_wt_le hFin hD hq body (.cons a ρ)).trans (le_csSup hbdd ⟨k, hk, a, ha, rfl⟩)
  | _, _, .findM K l p, ρ | _, _, .anyM K l p, ρ | _, _, .mapM K l p, ρ => by
      dsimp only [dynX, wtSite, loopX]; rw [exprWork_zero, Nat.zero_add]
      exact (mul_sum_map_le_auto D _ _ _ (fun x _ => mul_dynX_wt_le hFin hD hq p (.cons x ρ))).trans
        (Nat.le_add_left _ _)
  | _, _, .consumeFirstM K l p mk, ρ => by
      dsimp only [dynX, wtSite, loopX]; rw [exprWork_zero, Nat.zero_add]
      refine (mul_sum_map_le_auto D _ _ _ (fun x _ => ?_)).trans (Nat.le_add_left _ _)
      rw [exprWork_zero, Nat.add_zero]
      exact (mul_dynX_wt_le hFin hD hq p (.cons x ρ)).trans (Nat.le_add_right _ _)
  | _, _, .foldM K l z f, ρ => by
      dsimp only [dynX, wtSite]
      rw [exprWork_zero, exprWork_zero, Nat.zero_add, ← Nat.mul_assoc,
        Nat.mul_comm D K, Nat.mul_assoc]
      refine (Nat.mul_le_mul_left K ?_).trans (Nat.le_add_left _ _)
      have hbdd : BddAbove {v | ∃ k < K, ∃ x ∈ (l.eval ρ).take K, ∃ acc ∈ gsupp I A
          (ReductionDsl.foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
            (z.eval ρ) ((l.eval ρ).take k)),
          v = dynX A W f (.cons x (.cons acc ρ))} := bdd_fold_auto K _ _ _ (fun _ => hFin _)
      rw [Nat.mul_comm]; refine (Nat.le_div_iff_mul_le hD).1 (csSup_le' ?_)
      rintro _ ⟨k, hk, x, hx, acc, hacc, rfl⟩; refine (Nat.le_div_iff_mul_le hD).2 ?_
      rw [Nat.mul_comm]
      exact (mul_dynX_wt_le hFin hD hq f (.cons x (.cons acc ρ))).trans
        (le_csSup hbdd ⟨k, hk, x, hx, acc, hacc, rfl⟩)

theorem dynX_wt_le_div {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} (hFin : GsuppFiniteAll I A) {W : SiteD O I}
    {wt : (wireSpec I).Domain → ℕ} {D : ℕ} (hD : 0 < D)
    (hq : ∀ g x, D * wt ⟨g, x⟩ ≤ W.q g x)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) :
    dynX A (wtSite wt) cm ρ ≤ dynX A W cm ρ / D :=
  (Nat.le_div_iff_mul_le hD).2 (by rw [Nat.mul_comm]; exact mul_dynX_wt_le hFin hD hq cm ρ)

theorem dynX_zeroFS_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} (hFin : GsuppFiniteAll I A) (W : SiteD O I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      dynX A ⟨fun _ _ => 0, fun _ _ => 0, W.q⟩ cm ρ ≤ dynX A W cm ρ :=
  fun cm ρ => by
    simpa only [Nat.one_mul, wtSite] using
      mul_dynX_wt_le hFin (by decide : 0 < 1) (wt := fun q' => W.q q'.1 q'.2)
        (fun g x => by simp) cm ρ

end Computational.Proofs.WordRAM.Session.AutoSessBankedCore
