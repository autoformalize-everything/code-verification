/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CanonQueries -- proof-setup: allow-public-import WireQDom appears in public theorem signatures
public import Computational.Proofs.WordRAM.Compile.CompCompileOn -- proof-setup: allow-public-import QueriesIn, QueryCode, SampCode appear in public clamped compiler signatures
public import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn -- proof-setup: allow-public-import CompOps, ExtOKOn appear in public clamped compiler signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt -- proof-setup: allow-public-import WCost, PhaseOKG, WireIso appear in public phase-bound theorems
public import Computational.Proofs.WordRAM.Link.BankedChainStages -- proof-setup: allow-public-import PhaseQSpec, SplitQWithin, StagePhaseQBound, primCallWords appear in public signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap -- proof-setup: allow-public-import sessOpAnsCap appears in public sessBankedPrimCap/sessAllPrimCap
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib -- proof-setup: allow-public-import spkOpCapTight appears in public sessAllPrimCap_le_spkOpCapTight
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.Compose
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.Templates.Branch
import Computational.Proofs.WordRAM.Compile.Templates.Comp
import Computational.Proofs.WordRAM.Compile.Templates.Scalar
import Computational.Proofs.WordRAM.Form1.PhaseFromSpec
import Computational.Proofs.WordRAM.Form1.PhaseOKHalts

/-!
# Universal `StagePhaseQBound` & `PrimPhaseQBound` (`CoinPhaseQBound`) Compiler Bridges (`BankedSessionPhaseQ`)

**Not trusted.** Reduces `StagePhaseQBound` (`SplitQWithin`) and `PrimPhaseQBound` (`CoinQWithin`)
on compiled Word-RAM phases (`evalRAMPhase`) directly to query-dependent `WCost` bounds on DSL
`wireEval cm ρ`, with zero RAM instruction stepping:

1. **Per-`SessOp` `sessBankedPrimCap` & `sessAllPrimCap` + `primCallWords` Bounds (`§1`):**
   * Definitionally equal (`rfl`) to `SessionTouchedSlices.sessBankedPrimCap` and `sessAllPrimCap`.
   * Proves `primCallWords w bPrim pq - 512 = 0` across all fixed-size `SessOp`s.
2. **`SplitQWithin` & `PrimQWithin` ↔ `WCost` Decomposition (`§2`):**
   * Decomposes `SplitQWithin` under `restrictAnsAt` into 3 independent `WCost (ShortAnsAt ...)`
     obligations (`wtStagePrim`, `wtStageExtra`, `wtStageGame`), and `PrimQWithin` (`CoinQWithin`)
     into 2 `WCost (ShortAnsAt ...)` obligations, plus `evalRAMPhase` and `WireIso` transport.
3. **Unclamped & Clamped `PhaseOKG` → Query-Dependent `WCost` (`§3`):**
   * `phaseOKG_wCost_ramRunPhase_q`: handles all unclamped interfaces (`s1`, `CkaG`, `PrngG`) directly
     from existing `PhaseOKG` when `ShortAnsAt → Ans`.
   * `CompClampOKG` & `desSerOKG_clamped_wCost_ramRunPhase_q`: handles `FsG`, `Fig8G`, and `Fig8DFG`
     interfaces where `sLayPtDesCodeCap` / `codeQueryNPost` clamps `Nat` leaves `> capNat` in RAM
     without requiring `NatLeavesLt` on external `ShortAnsAt` answers, while reusing existing
     `CompOKG` on all challenger-free loops (`QueriesIn U_eq`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMCfg RAMMacros RAMProgram RAMSnapshot
  ShortAnsAt ansBudgetSum evalRAMPhase ramLoad ramRunPhase restrictAnsAt specAnsAt
  wordsFor)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty)
open SessionPrim (SessOp sessPrimSpec)
open Computational.Proofs.WordRAM.Compile.CanonQueries (WireQDom compQFit_of_queriesIn
  wireQDom_of_compQFit)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compileComp_okOn)
open Computational.Proofs.WordRAM.Compile.CompGen (codePrim eq_of_mem_gsupp_ret)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (AnswersInQ DesSerOKG GuardedQueriesWithin
  PhaseOKG WireQueriesWithin compQFit run_simulateQ_ansGuard_inl run_simulateQ_ansGuard_inr
  simulateQ_ansGuard_run_q wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.Compose (FramePre.mono_head)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen blockAt_cast codeCaseOpt
  codeCaseSum codeIte codeLet)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn compileExpr_okOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (CompMapCfmCode CompMapCfmOK QueryCode
  SampCode SampCodeOK asmExtCodeC concreteCompMapCfmCode concreteCompMapCfmCode_ok concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred FrameDiscipline Slots
  ansGuard exprFitsW guardRun gsupp numRegs wireEval wireEvalA wireSpec)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut ramLoad_pc)
open Computational.Proofs.WordRAM.Compile.Prims (execs)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (CompOKG CompOKGAt CompOKG_ret JSpec
  guardRun_obind guardRun_pure map_fst_obind obind_pure_comp)
open Computational.Proofs.WordRAM.Compile.Templates.Branch (caseOptArm caseSumArm iteHead_length
  payloadCopy_length sumHead_length)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (CompOKG_bind_of CompOKG_caseOpt_of
  CompOKG_caseSum_of CompOKG_ite_of armBindModel bindModel caseGenModel caseOptModel caseSumModel
  fits_bind iteModel)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin_length)
open Computational.Proofs.WordRAM.Compile.Transducer (blockSpec_supp obind_map_det)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt (WCost wCost_map_iff
  wCost_query_inr_bind wCost_simulateQ_wireIso wCost_where_iff)
open Computational.Proofs.WordRAM.Form1.PhaseFromSpec (haltCfg ramRunPhase_sim_eq)
open Computational.Proofs.WordRAM.Form1.PhaseOKHalts (mem_support_sim_map_some
  none_mem_support_sim_map)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (answersInQ_implWhere
  guardedQueriesWithin_of_compOK_eq shortAnsAt_wireIso_iff simulateQ_of_compOK_eq_q
  wireQueriesWithin_map_iff)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (implWhere specWhere)
open Computational.Proofs.WordRAM.Link.BankedChainStages (SplitQWithin primCallWords)
open Computational.Proofs.WordRAM.RamLib.Run (obind)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (sessOpAnsCap)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (spkOpCapTight)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (spkOpCap)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso ramRunPhase_transport)

/-! ## §1. `sessBankedPrimCap` & `sessAllPrimCap` (`rfl`-Equal to `SessionTouchedSlices`) -/

/-- Per-`SessOp` banked cap (`2 ^ 20` on `.spqrBraidSend`, `sessOpAnsCap ℓ` elsewhere). -/
@[expose] def sessBankedPrimCap (ℓ : ℕ) : SessOp → ℕ
  | .spqr .spqrBraidSend => 2 ^ 20
  | o => sessOpAnsCap ℓ o

/-- Uniform banked primitive cap across `s1`–`s4` (`9 * ℓ + 2 ^ 12` on `.aes256CbcDec`,
`1024` on `.spqrChainNextKey`, `spkOpCapTight ℓ (.spqr o)` on other `.spqr` ops, and `sessOpAnsCap ℓ`
elsewhere; equals `min` with `spkOpCapTight` across all `SessOp`s). -/
@[expose] def sessAllPrimCap (ℓ : ℕ) : SessOp → ℕ
  | .sym .aes256CbcDec => 9 * ℓ + 2 ^ 12
  | .spqr .spqrChainNextKey => 1024
  | .spqr o => spkOpCapTight ℓ (.spqr o)
  | o => sessOpAnsCap ℓ o

theorem sessAllPrimCap_ge_1024 (ℓ : ℕ) (o : SessOp) : 1024 ≤ sessAllPrimCap ℓ o := by
  have h := Computational.Proofs.WordRAM.Session.SessOpAnsCap.sessOpAnsCap_ge_1024 ℓ o
  rcases o with o | o | o | _ | _ | o | _
  · cases o <;> dsimp only [sessAllPrimCap] <;> omega
  · cases o <;> dsimp only [sessAllPrimCap] <;> omega
  · cases o <;> dsimp only [sessAllPrimCap, spkOpCapTight] <;> omega
  all_goals dsimp only [sessAllPrimCap]; omega

theorem sessAllPrimCap_le_bankedCap (ℓ : ℕ) (o : SessOp) :
    sessAllPrimCap ℓ o ≤ sessBankedPrimCap ℓ o := by
  rcases o with o | o | o | _ | _ | o | _
  · cases o <;> dsimp only [sessAllPrimCap, sessBankedPrimCap, sessOpAnsCap] <;> omega
  · cases o <;> dsimp only [sessAllPrimCap, sessBankedPrimCap] <;> omega
  · cases o <;> dsimp only [sessAllPrimCap, sessBankedPrimCap, sessOpAnsCap, spkOpCapTight] <;> omega
  all_goals dsimp only [sessAllPrimCap, sessBankedPrimCap]; omega

theorem sessAllPrimCap_le_opCap (ℓ : ℕ) (o : SessOp) :
    sessAllPrimCap ℓ o ≤ sessOpAnsCap ℓ o := by
  rcases o with o | o | o | _ | _ | o | _
  · cases o <;> dsimp only [sessAllPrimCap, sessOpAnsCap] <;> omega
  · cases o <;> dsimp only [sessAllPrimCap] <;> omega
  · cases o <;> dsimp only [sessAllPrimCap, sessOpAnsCap, spkOpCapTight] <;> omega
  all_goals dsimp only [sessAllPrimCap]; omega

theorem sessAllPrimCap_le_spkOpCapTight (ℓ : ℕ) (o : SessOp) :
    sessAllPrimCap ℓ o ≤ spkOpCapTight ℓ o := by
  rcases o with o | o | o | _ | _ | o | _
  · cases o <;> dsimp only [sessAllPrimCap, sessOpAnsCap, spkOpCapTight] <;> omega
  · cases o <;> dsimp only [sessAllPrimCap, sessOpAnsCap, spkOpCapTight] <;> omega
  · cases o <;> dsimp only [sessAllPrimCap, spkOpCapTight] <;> omega
  all_goals dsimp only [sessAllPrimCap, sessOpAnsCap, spkOpCapTight]; omega

theorem wordsFor_le_div64_succ {w : ℕ} (hw64 : 64 ≤ w) (m : ℕ) :
    wordsFor w m ≤ m / 64 + 1 := by
  unfold wordsFor
  split_ifs with h0
  · omega
  · have h1 : (m + w - 1) / w ≤ (m + 63) / 64 := by
      have hmul : ((m + w - 1) / w) * 64 ≤ ((m + w - 1) / w) * w :=
        Nat.mul_le_mul_left _ hw64
      have hdiv : ((m + w - 1) / w) * w ≤ m + w - 1 := Nat.div_mul_le_self _ _
      by_cases hq : (m + w - 1) / w = 0
      · omega
      · have hpos : 1 ≤ (m + w - 1) / w := by omega
        have hsub : w - 64 ≤ ((m + w - 1) / w) * (w - 64) :=
          by simpa using Nat.mul_le_mul_right (w - 64) hpos
        have h64 : ((m + w - 1) / w) * 64 ≤ m + 63 := by
          have : ((m + w - 1) / w) * w = ((m + w - 1) / w) * 64 + ((m + w - 1) / w) * (w - 64) := by
            rw [← Nat.mul_add, show 64 + (w - 64) = w by omega]
          omega
        exact (Nat.le_div_iff_mul_le (by decide)).2 h64
    omega

/-- General `primCallWords` upper bound at `64 ≤ w`: `≤ |encode pq| / 32 + bPrim pq / 64 + 4`. -/
theorem primCallWords_le_div {ιP : Type} {Prim : OracleSpec ιP} [BitCodec Prim.Domain]
    {w : ℕ} (hw64 : 64 ≤ w) (bPrim : Prim.Domain → ℕ) (pq : Prim.Domain) :
    primCallWords w bPrim pq ≤ (BitCodec.encode pq).length / 32 + bPrim pq / 64 + 4 := by
  have h1 := wordsFor_le_div64_succ hw64 ((BitCodec.encode pq).length + 1)
  have h2 := wordsFor_le_div64_succ hw64 ((BitCodec.encode pq).length + bPrim pq + 1)
  unfold primCallWords
  omega

/-! ## §2. `SplitQWithin` & `PrimQWithin` (`CoinQWithin`) ↔ `WCost` Bridges -/

/-- Tree-inductive `Prim` query-word accounting on `unifSpec + specAnsAt Prim bPrim`, definitionally
equal (`rfl`) to `BankedChainLinkers.CoinQWithin`. -/
@[expose] def PrimQWithin {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (w : ℕ) (bPrim : Prim.Domain → ℕ) (bPrimWords : ℕ) {α : Type}
    (oa : OracleComp (unifSpec + specAnsAt Prim bPrim) α) : ℕ → ℕ → Prop :=
  OracleComp.construct
    (C := fun _ => ℕ → ℕ → Prop)
    (fun _ _ _ => True)
    (fun q _ rec qP wEx =>
      match q with
      | .inl _ => ∀ v, rec v qP wEx
      | .inr pq =>
          let cw := primCallWords w bPrim pq
          1 ≤ qP ∧ cw ≤ bPrimWords + wEx ∧
            ∀ a, rec a (qP - 1) (wEx - (cw - bPrimWords)))
    oa

@[expose] def wtStagePrim {ιP ιG : Type} {Prim : OracleSpec ιP} {G : OracleSpec ιG} :
    (Prim + G).Domain → ℕ
  | .inl _ => 1
  | .inr _ => 0

@[expose] def wtStageExtra {ιP ιG : Type} {Prim : OracleSpec ιP} {G : OracleSpec ιG}
    [BitCodec Prim.Domain] (w : ℕ) (bPrim : Prim.Domain → ℕ) (bPrimWords : ℕ) :
    (Prim + G).Domain → ℕ
  | .inl pq => primCallWords w bPrim pq - bPrimWords
  | .inr _ => 0

@[expose] def wtStageGame {ιP ιG : Type} {Prim : OracleSpec ιP} {G : OracleSpec ιG} :
    (Prim + G).Domain → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- Exact equivalence between `SplitQWithin` under `restrictAnsAt` and 3 `WCost` bounds. -/
theorem splitQWithin_restrictAnsAt_iff_wCost3 {ιP ιG : Type}
    {Prim : OracleSpec ιP} {G : OracleSpec ιG}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (w : ℕ) (bPrim : Prim.Domain → ℕ) (ansG : G.Domain → ℕ) (bPrimWords : ℕ)
    {α : Type} (oa : OracleComp (unifSpec + (Prim + G)) α) (qPrim wExtra qGame : ℕ) :
    SplitQWithin w bPrim ansG bPrimWords
      (simulateQ (restrictAnsAt (spec := Prim + G) (ansBudgetSum bPrim ansG)) oa)
      qPrim wExtra qGame ↔
      WCost (ShortAnsAt (Prim + G) (ansBudgetSum bPrim ansG)) wtStagePrim oa qPrim ∧
      WCost (ShortAnsAt (Prim + G) (ansBudgetSum bPrim ansG))
        (wtStageExtra w bPrim bPrimWords) oa wExtra ∧
      WCost (ShortAnsAt (Prim + G) (ansBudgetSum bPrim ansG)) wtStageGame oa qGame := by
  let bW := ansBudgetSum bPrim ansG
  induction oa using OracleComp.inductionOn generalizing qPrim wExtra qGame with
  | pure a => simp [SplitQWithin, WCost]
  | query_bind t mx ih =>
    rcases t with u | (pq | gq)
    · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        restrictAnsAt]
      have hq : (query (spec := unifSpec + specAnsAt (Prim + G) bW) (.inl u) :
          OracleComp (unifSpec + specAnsAt (Prim + G) bW) (unifSpec.Range u)) =
          liftM ((unifSpec + specAnsAt (Prim + G) bW).query (.inl u)) := by simp
      rw [hq]
      simp only [SplitQWithin, WCost, construct_query_bind]
      constructor
      · intro h
        exact ⟨fun v => ((ih v _ _ _).1 (h v)).1, fun v => ((ih v _ _ _).1 (h v)).2.1,
          fun v => ((ih v _ _ _).1 (h v)).2.2⟩
      · rintro ⟨h1, h2, h3⟩ v
        exact (ih v _ _ _).2 ⟨h1 v, h2 v, h3 v⟩
    · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        restrictAnsAt, liftM, monadLift_self, id_eq, bind_map_left]
      have hq : (query (spec := unifSpec + specAnsAt (Prim + G) bW) (.inr (.inl pq)) :
          OracleComp (unifSpec + specAnsAt (Prim + G) bW) _) =
          liftM ((unifSpec + specAnsAt (Prim + G) bW).query (.inr (.inl pq))) := by simp
      rw [hq]
      simp only [SplitQWithin, WCost, construct_query_bind, wtStagePrim, wtStageExtra, wtStageGame,
        Nat.sub_zero]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨h1, fun a ha => ((ih a _ _ _).1 (h3 ⟨a, ha⟩)).1⟩,
          ⟨by omega, fun a ha => ((ih a _ _ _).1 (h3 ⟨a, ha⟩)).2.1⟩,
          ⟨Nat.zero_le _, fun a ha => ((ih a _ _ _).1 (h3 ⟨a, ha⟩)).2.2⟩⟩
      · rintro ⟨⟨h1, k1⟩, ⟨h2, k2⟩, ⟨_, k3⟩⟩
        refine ⟨h1, by omega, fun a => (ih a.1 _ _ _).2 ⟨k1 a.1 a.2, k2 a.1 a.2, k3 a.1 a.2⟩⟩
    · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        restrictAnsAt, liftM, monadLift_self, id_eq, bind_map_left]
      have hq : (query (spec := unifSpec + specAnsAt (Prim + G) bW) (.inr (.inr gq)) :
          OracleComp (unifSpec + specAnsAt (Prim + G) bW) _) =
          liftM ((unifSpec + specAnsAt (Prim + G) bW).query (.inr (.inr gq))) := by simp
      rw [hq]
      simp only [SplitQWithin, WCost, construct_query_bind, wtStagePrim, wtStageExtra, wtStageGame,
        Nat.sub_zero]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨Nat.zero_le _, fun a ha => ((ih a _ _ _).1 (h2 ⟨a, ha⟩)).1⟩,
          ⟨Nat.zero_le _, fun a ha => ((ih a _ _ _).1 (h2 ⟨a, ha⟩)).2.1⟩,
          ⟨h1, fun a ha => ((ih a _ _ _).1 (h2 ⟨a, ha⟩)).2.2⟩⟩
      · rintro ⟨⟨_, k1⟩, ⟨_, k2⟩, ⟨h3, k3⟩⟩
        refine ⟨h3, fun a => (ih a.1 _ _ _).2 ⟨k1 a.1 a.2, k2 a.1 a.2, k3 a.1 a.2⟩⟩

/-- Exact equivalence between `PrimQWithin` (`CoinQWithin`) under `restrictAnsAt` and 2 `WCost` bounds. -/
theorem primQWithin_restrictAnsAt_iff_wCost2 {ιP : Type} {Prim : OracleSpec ιP}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (w : ℕ) (bPrim : Prim.Domain → ℕ) (bPrimWords : ℕ)
    {α : Type} (oa : OracleComp (unifSpec + Prim) α) (qPrim wExtra : ℕ) :
    PrimQWithin w bPrim bPrimWords (simulateQ (restrictAnsAt (spec := Prim) bPrim) oa) qPrim wExtra ↔
      WCost (ShortAnsAt Prim bPrim) (fun _ => 1) oa qPrim ∧
      WCost (ShortAnsAt Prim bPrim) (fun pq => primCallWords w bPrim pq - bPrimWords) oa wExtra := by
  induction oa using OracleComp.inductionOn generalizing qPrim wExtra with
  | pure a => simp [PrimQWithin, WCost]
  | query_bind t mx ih =>
    rcases t with u | pq
    · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        restrictAnsAt]
      have hq : (query (spec := unifSpec + specAnsAt Prim bPrim) (.inl u) :
          OracleComp (unifSpec + specAnsAt Prim bPrim) (unifSpec.Range u)) =
          liftM ((unifSpec + specAnsAt Prim bPrim).query (.inl u)) := by simp
      rw [hq]
      simp only [PrimQWithin, WCost, construct_query_bind]
      exact ⟨fun h => ⟨fun v => ((ih v _ _).1 (h v)).1, fun v => ((ih v _ _).1 (h v)).2⟩,
        fun ⟨h1, h2⟩ v => (ih v _ _).2 ⟨h1 v, h2 v⟩⟩
    · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        restrictAnsAt, liftM, monadLift_self, id_eq, bind_map_left]
      have hq : (query (spec := unifSpec + specAnsAt Prim bPrim) (.inr pq) :
          OracleComp (unifSpec + specAnsAt Prim bPrim) _) =
          liftM ((unifSpec + specAnsAt Prim bPrim).query (.inr pq)) := by simp
      rw [hq]
      simp only [PrimQWithin, WCost, construct_query_bind]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, fun a ha => ((ih a _ _).1 (h3 ⟨a, ha⟩)).1⟩,
          ⟨by omega, fun a ha => ((ih a _ _).1 (h3 ⟨a, ha⟩)).2⟩⟩
      · rintro ⟨⟨h1, k1⟩, ⟨h2, k2⟩⟩
        exact ⟨h1, by omega, fun a => (ih a.1 _ _).2 ⟨k1 a.1 a.2, k2 a.1 a.2⟩⟩

theorem wCost_evalRAMPhase_iff {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {Ok : ∀ q : spec.Domain, spec.Range q → Prop} {wt : spec.Domain → ℕ}
    {r : ℕ} (w : ℕ) (M : RAMMacros) (p : RAMProgram r) (fuel : ℕ)
    (snap : RAMSnapshot r) (bs : List Bool) (rem : ℕ) :
    WCost Ok wt (evalRAMPhase (spec := spec) w M p fuel snap bs) rem ↔
      WCost Ok wt (ramRunPhase (spec := spec) w M p fuel snap bs) rem := by
  have heq : evalRAMPhase (spec := spec) w M p fuel snap bs =
      (fun o : Option (List Bool × RAMCfg r) => match o with
        | some (out, c) => (out, ⟨c.data, c.touched⟩)
        | none => ([], RAMSnapshot.empty r)) <$> ramRunPhase (spec := spec) w M p fuel snap bs := by
    unfold evalRAMPhase
    rw [map_eq_bind_pure_comp]
    refine bind_congr fun o => ?_
    rcases o with _ | ⟨out, c⟩ <;> rfl
  rw [heq, wCost_map_iff]

theorem wCost_evalRAMPhase_wireIso {S : Sig} {ι ιW : Type} {T : OracleSpec ι} {I : Iface S T}
    {W : OracleSpec ιW}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso (wireSpec I) W) (ansW : W.Domain → ℕ) (wtW : W.Domain → ℕ)
    (w : ℕ) (p : RAMProgram numRegs) (fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    (wt : (wireSpec I).Domain → ℕ) (hwt : ∀ g x, wtW (e.toQ ⟨g, x⟩) ≤ wt ⟨g, x⟩) (rem : ℕ)
    (h : WCost (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) wt
      (ramRunPhase (spec := wireSpec I) w RAMMacros.none p fuel snap bs) rem) :
    WCost (ShortAnsAt W ansW) wtW
      (evalRAMPhase (spec := W) w RAMMacros.none p fuel snap bs) rem := by
  rw [wCost_evalRAMPhase_iff, ramRunPhase_transport e]
  exact wCost_simulateQ_wireIso e
    (fun q a ha => (shortAnsAt_wireIso_iff e ansW q a).1 ha)
    (fun q => hwt q.1 q.2) _ rem h

/-! ## §3. Unclamped & Clamped `PhaseOKG` → Query-Dependent `WCost` -/

/-- Public 3-segment simulated phase equation (`pc.pre ++ body ++ pc.suf ++ [.halt]`). -/
theorem phase3_sim_eq {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {r : ℕ} {ι' : Type} {spec' : OracleSpec ι'}
    (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec'))
    (w : ℕ) (M : RAMMacros) (p : RAMProgram r) (fuel : ℕ) (snap : RAMSnapshot r) (bs : List Bool)
    {c0 : RAMCfg r} (hload : ramLoad w snap bs = some c0)
    {lP lB lS tP tB tS hw : ℕ} {PostP PostB PostS : RAMCfg r → RAMCfg r → Prop}
    {gP gS : RAMCfg r → RAMCfg r}
    (hP : BlockSpec (spec := wireSpec I) w M p 0 lP (fun c => c = c0) PostP tP
      (fun c => pure (some (gP c))))
    {V : Type} (Fz : OracleComp (unifSpec + wireSpec I) (Option (V × RAMCfg r)))
    (hB : BlockSpec (spec := wireSpec I) w M p lP lB (fun c => c = gP c0) PostB tB
      (fun _ => Option.map Prod.snd <$> Fz))
    (PreS : RAMCfg r → Prop)
    (hPreS : ∀ z, some z ∈ support Fz → z.2.pc = lP + lB → PreS z.2)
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
  have hP' := blockSpec_supp hP
  have hB' := blockSpec_supp hB
  have hB0 : BlockSpec (spec := wireSpec I) w M p (0 + lP) lB (fun c => c = gP c0)
      (fun c c' => PostB c c' ∧ some c' ∈ support (Option.map Prod.snd <$> Fz)) tB
      (fun _ => Option.map Prod.snd <$> Fz) := by
    rw [Nat.zero_add]; exact hB'
  have hPB := BlockSpec.seq hP' hB0 (by
    rintro c c' - rfl - ⟨-, hs⟩
    simpa [eq_comm] using hs)
  have hPB' := blockSpec_supp hPB
  have hS0 : BlockSpec (spec := wireSpec I) w M p (0 + (lP + lB)) lS PreS PostS tS
      (fun c => pure (some (gS c))) := by
    rw [Nat.zero_add]; exact hS
  have hPBS := BlockSpec.seq hPB' hS0 (by
    rintro c c' - rfl hc' ⟨-, hsupp⟩
    simp only [obind, pure_bind, support_map, Set.mem_image] at hsupp
    obtain ⟨o, ho, he⟩ := hsupp
    rcases o with _ | z
    · cases he
    · cases he
      exact hPreS z ho (by simpa using hc'))
  have hBlk := hPBS.congr_f (f' := fun _ => Option.map (gS ∘ Prod.snd) <$> Fz) (by
    rintro c ⟨-, hc⟩
    subst c
    change obind (pure (some (gP c0))) (fun _ => obind (Option.map Prod.snd <$> Fz)
      (fun c' => pure (some (gS c')))) = _
    simp only [obind, pure_bind]
    exact obind_map_det Fz Prod.snd gS)
  have hsim : ∀ c', some c' ∈ support (simulateQ impl (Option.map (gS ∘ Prod.snd) <$> Fz)) →
      ∃ z, some z ∈ support (simulateQ impl Fz) ∧ gS z.2 = c' := fun c' hc' =>
    (mem_support_sim_map_some impl _ Fz c').mp hc'
  rw [ramRunPhase_sim_eq impl w M p fuel snap bs hload hBlk (c0 := c0) rfl ptr len hhalt
    ((none_mem_support_sim_map impl _ Fz).not.mpr hnn)
    (fun c' hc' => by
      obtain ⟨z, hz, rfl⟩ := hsim c' hc'
      exact hfit z (Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset impl _ hz))
    (fun c' hc' => by
      obtain ⟨z, hz, rfl⟩ := hsim c' hc'
      exact hwords z (Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset impl _ hz))
    (hw := hw) (by omega)]
  rw [simulateQ_map, simulateQ_map, Functor.map_map]
  congr 1
  funext o
  cases o <;> rfl

theorem wCost_of_ansWCost_q {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Ans : AnsPred I} {Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    (hPA : ∀ g x y, Q_dom g x → P ⟨g, x⟩ y → Ans g x y)
    {wt : (wireSpec I).Domain → ℕ} {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α) :
    ∀ {B : ℕ}, WireQDom I Ans Q_dom oa → WCost (fun q y => Ans q.1 q.2 y) wt oa B → WCost P wt oa B := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _; simp [WCost]
  | query_bind t mx ih =>
    intro B hQ hW
    simp only [WireQDom, WCost, construct_query_bind] at hQ hW ⊢
    rcases t with u | ⟨g, x⟩
    · exact fun v => ih v (hQ v) (hW v)
    · refine ⟨hW.1, fun y hy => ?_⟩
      have hAy := hPA g x y hQ.1 hy
      exact ih y (hQ.2 y hAy) (hW.2 y hAy)

/-- **Unclamped query-dependent `WCost` from `PhaseOKG`** (covers all `s1`, `CkaG`, and `PrngG`
phases directly from existing `PhaseOKG` without re-walking `Comp`). -/
theorem phaseOKG_wCost_ramRunPhase_q {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (Ans : AnsPred I)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (p : RAMProgram numRegs) (fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOKG w RAMMacros.none enc Ans p fuel snap bs cm ρ m Rel)
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hPA : ∀ g x y, Q_dom g x → P ⟨g, x⟩ y → Ans g x y)
    (hQfit : compQFit Ans Q_dom cm ρ)
    (wt : (wireSpec I).Domain → ℕ) (B : ℕ)
    (hW : WCost (fun q y => Ans q.1 q.2 y) wt (wireEval cm ρ) B) :
    WCost P wt (ramRunPhase (spec := wireSpec I) w RAMMacros.none p fuel snap bs) B := by
  obtain ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len, hload, hP,
    hpre, hfits, hok, hS, hhalt, hF, hsuf⟩ := h
  obtain ⟨F, hEqA, hJ⟩ := hok ρ hb
  have hc0 : c0.pc = 0 := ramLoad_pc hload
  have hP1 : (gP c0).pc = lP := by
    obtain ⟨⟨hpc, -⟩, -⟩ := hP.post c0 ⟨hc0, rfl⟩ (gP c0) (by simp)
    simpa using hpc
  have hB1 : BlockSpec (spec := wireSpec I) w RAMMacros.none p lP lB (fun c => c = gP c0)
      (fun _ _ => True) (time ρ) (fun _ => Option.map Prod.snd <$> F (gP c0)) :=
    (hJ.toBlockSpec.mono (fun c hc => ⟨hc.1, by rw [hc.2]; exact ⟨hpre, hfits⟩⟩)
      (fun _ _ _ h => ⟨h.1, trivial⟩) le_rfl).congr_f (fun c hc => by rw [hc.2])
  have hexit : ∀ z, some z ∈ support (F (gP c0)) → z.2.pc = lP + lB ∧
      FrameDiscipline w enc t hb dst room (time ρ) (gP c0) z.1 z.2 ∧
      z.1 ∈ gsupp I Ans (wireEval cm ρ) := fun z hz =>
    let hp := hJ.post (gP c0) hP1 ⟨hpre, hfits⟩ z.1 z.2 hz
    ⟨hp.1, hp.2.2⟩
  have hGQ := wireEval_queriesWithin Ans Q_dom (fun _ => 0) (fun _ => 0) cm ρ hQfit
  have hAQ := answersInQ_implWhere Ans Q_dom P hPA
  have hEq := simulateQ_of_compOK_eq_q (implWhere P) Q_dom (fun _ => 0) Ans hAQ cm ρ (F (gP c0))
    (hEqA (gP c0)) hGQ
  have hnn : none ∉ support (simulateQ (implWhere P) (F (gP c0))) := by
    intro hn
    have h1 : none ∈ support (Option.map Prod.fst <$> simulateQ (implWhere P) (F (gP c0))) := by
      rw [support_map]; exact ⟨none, hn, rfl⟩
    rw [hEq, support_map] at h1
    obtain ⟨_, -, he⟩ := h1
    cases he
  have hsufz := fun z (hz : some z ∈ support (F (gP c0))) =>
    hsuf z.1 z.2 (hexit z hz).1 (hexit z hz).2.1 (hexit z hz).2.2
  have hPhaseEq := phase3_sim_eq (implWhere P) w RAMMacros.none p fuel snap bs hload hP (F (gP c0))
    hB1 PreS (fun z hz _ => (hsufz z hz).1) hS ptr len hhalt (by omega) hnn
    (fun z hz => (hsufz z hz).2.1) (fun z hz => (hsufz z hz).2.2.1)
  have hWP : WCost P wt (wireEval cm ρ) B :=
    wCost_of_ansWCost_q hPA (wireEval cm ρ) (wireQDom_of_compQFit I cm ρ hQfit) hW
  rw [← wCost_where_iff] at hWP
  have hWF : WCost (spec := specWhere (wireSpec I) P) (fun _ _ => True) wt
      (simulateQ (implWhere P) (F (gP c0))) B := by
    rw [← wCost_map_iff (Option.map Prod.fst), hEq, wCost_map_iff]
    exact hWP
  rw [← wCost_where_iff, hPhaseEq, wCost_map_iff]
  exact hWF

/-! ### Clamped Wire Simulation (`FsG`, `Fig8G`, `Fig8DFG`) -/

section Clamped

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Wire-level clamping map applying `clampTag g x` to `.inr ⟨g, x⟩` answers (coins unchanged). -/
@[expose] def clampWire
    (clampTag : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → (I.cod g).denote) :
    QueryImpl (unifSpec + wireSpec I) (OracleComp (unifSpec + wireSpec I))
  | .inl u => liftM ((unifSpec + wireSpec I).query (.inl u))
  | .inr ⟨g, x⟩ => do
      let a ← liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩))
      return clampTag g x a

/-- Answer-restricted clamped wire implementation into `specWhere (wireSpec I) P`. -/
@[expose] def clampImplWhere (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (clampTag : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → (I.cod g).denote) :
    QueryImpl (unifSpec + wireSpec I) (OracleComp (unifSpec + specWhere (wireSpec I) P))
  | .inl u => liftM ((unifSpec + specWhere (wireSpec I) P).query (.inl u))
  | .inr ⟨g, x⟩ => do
      let sub ← liftM ((unifSpec + specWhere (wireSpec I) P).query (.inr ⟨g, x⟩))
      return clampTag g x sub.1

private def clampWireRange
    (clampTag : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → (I.cod g).denote)
    (g : I.Tag) (x : (I.dom g).denote)
    (a : (unifSpec + wireSpec I).Range (.inr ⟨g, x⟩)) :
    (unifSpec + wireSpec I).Range (.inr ⟨g, x⟩) :=
  clampTag g x a

private def clampWhereRange (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (clampTag : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → (I.cod g).denote)
    (g : I.Tag) (x : (I.dom g).denote)
    (sub : (unifSpec + specWhere (wireSpec I) P).Range (.inr ⟨g, x⟩)) :
    (unifSpec + wireSpec I).Range (.inr ⟨g, x⟩) :=
  clampTag g x sub.1

private def whereVal (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (g : I.Tag) (x : (I.dom g).denote)
    (sub : (unifSpec + specWhere (wireSpec I) P).Range (.inr ⟨g, x⟩)) :
    (unifSpec + wireSpec I).Range (.inr ⟨g, x⟩) :=
  sub.1

private theorem simulateQ_clampWire_inl
    (clampTag : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → (I.cod g).denote)
    {α : Type} (u : unifSpec.Domain)
    (mx : (unifSpec + wireSpec I).Range (.inl u) → OracleComp (unifSpec + wireSpec I) α) :
    simulateQ (clampWire clampTag) (liftM ((unifSpec + wireSpec I).query (.inl u)) >>= mx) =
      liftM ((unifSpec + wireSpec I).query (.inl u)) >>=
        fun v => simulateQ (clampWire clampTag) (mx v) := by
  simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
  rfl

private theorem simulateQ_clampWire_inr
    (clampTag : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → (I.cod g).denote)
    {α : Type} (g : I.Tag) (x : (I.dom g).denote)
    (mx : (unifSpec + wireSpec I).Range (.inr ⟨g, x⟩) → OracleComp (unifSpec + wireSpec I) α) :
    simulateQ (clampWire clampTag) (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩)) >>= mx) =
      liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩)) >>=
        fun a => simulateQ (clampWire clampTag) (mx (clampWireRange clampTag g x a)) := by
  simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
  change (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩)) >>=
      fun a => pure (clampWireRange clampTag g x a)) >>=
      (fun u => simulateQ (clampWire clampTag) (mx u)) = _
  rw [bind_assoc]
  simp only [pure_bind]

private theorem simulateQ_clampImplWhere_inl
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (clampTag : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → (I.cod g).denote)
    {α : Type} (u : unifSpec.Domain)
    (mx : (unifSpec + wireSpec I).Range (.inl u) → OracleComp (unifSpec + wireSpec I) α) :
    simulateQ (clampImplWhere P clampTag) (liftM ((unifSpec + wireSpec I).query (.inl u)) >>= mx) =
      liftM ((unifSpec + specWhere (wireSpec I) P).query (.inl u)) >>=
        fun v => simulateQ (clampImplWhere P clampTag) (mx v) := by
  simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
  rfl

private theorem simulateQ_clampImplWhere_inr
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (clampTag : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → (I.cod g).denote)
    {α : Type} (g : I.Tag) (x : (I.dom g).denote)
    (mx : (unifSpec + wireSpec I).Range (.inr ⟨g, x⟩) → OracleComp (unifSpec + wireSpec I) α) :
    simulateQ (clampImplWhere P clampTag)
        (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩)) >>= mx) =
      liftM ((unifSpec + specWhere (wireSpec I) P).query (.inr ⟨g, x⟩)) >>=
        fun sub => simulateQ (clampImplWhere P clampTag) (mx (clampWhereRange P clampTag g x sub)) := by
  simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
  change (liftM ((unifSpec + specWhere (wireSpec I) P).query (.inr ⟨g, x⟩)) >>=
      fun sub => pure (clampWhereRange P clampTag g x sub)) >>=
      (fun u => simulateQ (clampImplWhere P clampTag) (mx u)) = _
  rw [bind_assoc]
  simp only [pure_bind]

private theorem simulateQ_implWhere_inl
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {α : Type} (u : unifSpec.Domain)
    (mx : (unifSpec + wireSpec I).Range (.inl u) → OracleComp (unifSpec + wireSpec I) α) :
    simulateQ (implWhere P) (liftM ((unifSpec + wireSpec I).query (.inl u)) >>= mx) =
      liftM ((unifSpec + specWhere (wireSpec I) P).query (.inl u)) >>=
        fun v => simulateQ (implWhere P) (mx v) := by
  simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
  rfl

private theorem simulateQ_implWhere_inr
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {α : Type} (g : I.Tag) (x : (I.dom g).denote)
    (mx : (unifSpec + wireSpec I).Range (.inr ⟨g, x⟩) → OracleComp (unifSpec + wireSpec I) α) :
    simulateQ (implWhere P) (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩)) >>= mx) =
      liftM ((unifSpec + specWhere (wireSpec I) P).query (.inr ⟨g, x⟩)) >>=
        fun sub => simulateQ (implWhere P) (mx (whereVal P g x sub)) := by
  simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
  change (whereVal P g x <$>
      liftM ((unifSpec + specWhere (wireSpec I) P).query (.inr ⟨g, x⟩))) >>=
      (fun u => simulateQ (implWhere P) (mx u)) = _
  rw [bind_map_left]

theorem simulateQ_implWhere_clampWire_eq (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (clampTag : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → (I.cod g).denote)
    {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α) :
    simulateQ (implWhere P) (simulateQ (clampWire clampTag) oa) =
      simulateQ (clampImplWhere P clampTag) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t mx ih =>
    rcases t with u | ⟨g, x⟩
    · rw [simulateQ_clampWire_inl, simulateQ_implWhere_inl, simulateQ_clampImplWhere_inl]
      exact bind_congr ih
    · rw [simulateQ_clampWire_inr, simulateQ_implWhere_inr, simulateQ_clampImplWhere_inr]
      exact bind_congr fun sub => ih (clampWhereRange P clampTag g x sub)

theorem wCost_clampImplWhere_of_ansWCost {A : AnsPred I}
    {Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {clampTag : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → (I.cod g).denote}
    (hClamp : ∀ g x a, Q_dom g x → P ⟨g, x⟩ a → A g x (clampTag g x a))
    {wt : (wireSpec I).Domain → ℕ} {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α) :
    ∀ {B : ℕ}, WireQDom I A Q_dom oa →
      WCost (fun q y => A q.1 q.2 y) wt oa B →
      WCost (spec := specWhere (wireSpec I) P) (fun _ _ => True) wt
        (simulateQ (clampImplWhere P clampTag) oa) B := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _; simp [WCost]
  | query_bind t mx ih =>
    intro B hQ hW
    simp only [WireQDom, WCost, construct_query_bind] at hQ hW
    rcases t with u | ⟨g, x⟩
    · rw [simulateQ_clampImplWhere_inl]
      simp only [WCost, construct_query_bind]
      exact fun v => ih v (hQ v) (hW v)
    · rw [simulateQ_clampImplWhere_inr]
      simp only [WCost, construct_query_bind]
      refine ⟨hW.1, fun sub _ => ?_⟩
      have hAc : A g x (clampWhereRange P clampTag g x sub) := hClamp g x sub.1 hQ.1 sub.2
      exact ih (clampWhereRange P clampTag g x sub) (hQ.2 _ hAc) (hW.2 _ hAc)

open Classical in
theorem guardedQueriesWithin_clampWire_of_wireQDom {A A₀ : AnsPred I}
    {Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {clampTag : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → (I.cod g).denote}
    (hA_clamp : ∀ g x a, Q_dom g x → A₀ g x a → A g x (clampTag g x a))
    {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α)
    (hQ : WireQDom I A Q_dom oa) :
    GuardedQueriesWithin I A₀ Q_dom (fun _ => 0) 0 (simulateQ (clampWire clampTag) oa) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [GuardedQueriesWithin, WireQueriesWithin]
  | query_bind t mx ih =>
    simp only [WireQDom, construct_query_bind] at hQ
    rcases t with u | ⟨g, x⟩
    · rw [simulateQ_clampWire_inl]
      unfold GuardedQueriesWithin
      rw [run_simulateQ_ansGuard_inl]
      simp only [WireQueriesWithin, construct_query_bind]
      exact fun v => ih v (hQ v)
    · rw [simulateQ_clampWire_inr]
      unfold GuardedQueriesWithin
      rw [run_simulateQ_ansGuard_inr]
      simp only [WireQueriesWithin, construct_query_bind, Nat.sub_zero]
      refine ⟨le_rfl, hQ.1, fun a => ?_⟩
      by_cases ha₀ : A₀ g x a
      · simp only [ha₀, ↓reduceIte]
        have hAc : A g x (clampWireRange clampTag g x a) := hA_clamp g x a hQ.1 ha₀
        exact ih (clampWireRange clampTag g x a) (hQ.2 _ hAc)
      · simp [ha₀]

private theorem wireEvalA₀_clamp_bind {A₀ : AnsPred I}
    {clampTag : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → (I.cod g).denote}
    {Γ : List (Ty S)} {t u : Ty S} (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u) (ρ : Env Γ) :
    (simulateQ (ansGuard I A₀) (simulateQ (clampWire clampTag) (wireEval (Comp.bind c k) ρ))).run =
      obind (simulateQ (ansGuard I A₀) (simulateQ (clampWire clampTag) (wireEval c ρ))).run
        (fun x => (simulateQ (ansGuard I A₀)
          (simulateQ (clampWire clampTag) (wireEval k (.cons x ρ)))).run) := by
  simp only [wireEval, simulateQ_bind, OptionT.run_bind, Option.elimM, obind]
  refine bind_congr fun o => ?_
  rcases o with _ | x <;> simp

open Classical in
private theorem ansGuard_run_eq_of_guarded {A A₀ : AnsPred I} {U_eq : I.Tag → Prop}
    (hEqAns : ∀ g x y, U_eq g → (A₀ g x y ↔ A g x y)) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α) :
    ∀ {rem : ℕ}, GuardedQueriesWithin I A (fun g _ => U_eq g) (fun _ => 0) rem oa →
      (simulateQ (ansGuard I A₀) oa).run = (simulateQ (ansGuard I A) oa).run := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _; rfl
  | query_bind t mx ih =>
    intro rem hG
    unfold GuardedQueriesWithin at hG
    rcases t with u | ⟨g, x⟩
    · rw [run_simulateQ_ansGuard_inl] at hG ⊢
      rw [run_simulateQ_ansGuard_inl]
      simp only [WireQueriesWithin, construct_query_bind] at hG
      exact bind_congr fun v => ih v (hG v)
    · rw [run_simulateQ_ansGuard_inr] at hG ⊢
      rw [run_simulateQ_ansGuard_inr]
      simp only [WireQueriesWithin, construct_query_bind, Nat.sub_zero] at hG
      obtain ⟨_, hU, hcont⟩ := hG
      refine bind_congr fun y => ?_
      have hiff := hEqAns g x y hU
      by_cases hy : A g x y
      · have hy0 : A₀ g x y := hiff.2 hy
        have hc := hcont y
        simp only [hy, hy0, ↓reduceIte] at hc ⊢
        exact ih y hc
      · have hy0 : ¬ A₀ g x y := fun h0 => hy (hiff.1 h0)
        simp [hy, hy0]

open Classical in
private theorem ansGuard_clampWire_eq_of_wireQDom {A A₀ : AnsPred I} {U_eq : I.Tag → Prop}
    {clampTag : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → (I.cod g).denote}
    (hEqAns : ∀ g x y, U_eq g → (A₀ g x y ↔ A g x y))
    (hId : ∀ g x a, U_eq g → clampTag g x a = a) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α) (hQ : WireQDom I A (fun g _ => U_eq g) oa) :
    (simulateQ (ansGuard I A₀) (simulateQ (clampWire clampTag) oa)).run =
      (simulateQ (ansGuard I A) oa).run := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t mx ih =>
    simp only [WireQDom, construct_query_bind] at hQ
    rcases t with u | ⟨g, x⟩
    · rw [run_simulateQ_ansGuard_inl (I := I) A u, simulateQ_clampWire_inl,
        run_simulateQ_ansGuard_inl]
      exact bind_congr fun v => ih v (hQ v)
    · rw [run_simulateQ_ansGuard_inr (I := I) A g x, simulateQ_clampWire_inr,
        run_simulateQ_ansGuard_inr]
      refine bind_congr fun a => ?_
      have hIdR : clampWireRange clampTag g x a = a := hId g x a hQ.1
      rw [hIdR]
      have hiff := hEqAns g x a hQ.1
      by_cases ha : A g x a
      · have ha₀ : A₀ g x a := hiff.2 ha
        simp only [ha, ha₀, ↓reduceIte]
        exact ih a (hQ.2 a ha)
      · have ha₀ : ¬ A₀ g x a := fun h0 => ha (hiff.1 h0)
        simp [ha, ha₀]

private theorem guardRun_eq_map_join_local (A : AnsPred I) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) (Option α)) :
    guardRun I A oa = Option.join <$> (simulateQ (ansGuard I A) oa).run := by
  unfold guardRun
  rw [map_eq_bind_pure_comp]
  rfl

variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- Strengthened `CompOKG` recording BOTH `CompOKGAt` (at `A`) and the unclamped `A₀`-guarded model
equation against `simulateQ (clampWire clampTag) (wireEval cm ρ)`. -/
@[expose] def CompClampOKG (A₀ : AnsPred I)
    (clampTag : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → (I.cod g).denote)
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (p : RAMProgram numRegs) (o len : ℕ) {Γ : List (Ty S)} {t : Ty S}
    (cm : Comp O I Γ t) (offs : Slots) (dst room : ℕ) (time : Env Γ → ℕ) : Prop :=
  ∀ (ρ : Env Γ) (hb : ℕ),
    ∃ F : RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (t.denote × RAMCfg numRegs)),
      CompOKGAt w RAMMacros.none enc A p o len cm offs dst room time ρ hb F ∧
      (∀ c, Option.map Prod.fst <$> guardRun I A₀ (F c) =
        (simulateQ (ansGuard I A₀) (simulateQ (clampWire clampTag) (wireEval cm ρ))).run)

theorem CompClampOKG.toCompOKG {A₀ clampTag w enc A p o len Γ t} {cm : Comp O I Γ t}
    {offs : Slots} {dst room : ℕ} {time : Env Γ → ℕ}
    (h : CompClampOKG (O := O) A₀ clampTag w enc A p o len cm offs dst room time) :
    CompOKG w RAMMacros.none enc A p o len cm offs dst room time :=
  fun ρ hb => let ⟨F, hAt, _⟩ := h ρ hb; ⟨F, hAt⟩

theorem CompClampOKG.mono_time {A₀ clampTag w enc A p o len Γ t} {cm : Comp O I Γ t}
    {offs : Slots} {dst room : ℕ} {t₁ t₂ : Env Γ → ℕ}
    (h : CompClampOKG (O := O) A₀ clampTag w enc A p o len cm offs dst room t₁)
    (hle : ∀ ρ, t₁ ρ ≤ t₂ ρ) :
    CompClampOKG (O := O) A₀ clampTag w enc A p o len cm offs dst room t₂ := by
  intro ρ hb
  obtain ⟨F, ⟨hEqA, hJ⟩, hEqA₀⟩ := h ρ hb
  exact ⟨F, ⟨hEqA, hJ.mono
    (fun _ ⟨hp, hf⟩ => ⟨FramePre.mono_head hp (hle ρ), hf⟩)
    (fun _ _ _ _ ⟨hd, hg⟩ => ⟨⟨hd.1, hd.2.1, hd.2.2.1.trans (Nat.add_le_add_left (hle ρ) _), hd.2.2.2⟩, hg⟩)
    (hle ρ)⟩, hEqA₀⟩

theorem CompClampOKG.congr {A₀ clampTag w enc A p o len Γ t} {cm cm' : Comp O I Γ t}
    {offs : Slots} {dst room : ℕ} {time : Env Γ → ℕ}
    (h : CompClampOKG (O := O) A₀ clampTag w enc A p o len cm offs dst room time)
    (hW : ∀ ρ, wireEval cm ρ = wireEval cm' ρ)
    (hfit' : ∀ ρ, Computational.Proofs.WordRAM.Compile.Interface.EnvFitsW w enc ρ →
      compFitsW w enc A cm' ρ → compFitsW w enc A cm ρ) :
    CompClampOKG (O := O) A₀ clampTag w enc A p o len cm' offs dst room time := by
  intro ρ hb
  obtain ⟨F, ⟨hEqA, hJ⟩, hEqA₀⟩ := h ρ hb
  refine ⟨F, ⟨fun c => ?_, hJ.mono (fun _ ⟨hp, hf⟩ => ⟨hp, hfit' ρ hp.2.2.2.2.2.2 hf⟩)
    (fun _ _ _ _ ⟨hd, hg⟩ => ⟨hd, by rwa [← hW ρ]⟩) le_rfl⟩, fun c => ?_⟩
  · rw [hEqA c]; unfold wireEvalA; rw [hW ρ]
  · rw [hEqA₀ c, hW ρ]

@[expose] def GenClampOKC (A₀ : AnsPred I)
    (clampTag : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → (I.cod g).denote)
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I) (B : ℕ)
    {Γ : List (Ty S)} {t : Ty S} (g : Gen) (len req : ℕ) (X : Env Γ → ℕ)
    (cm : Comp O I Γ t) : Prop :=
  (∀ offs dst o, (g offs dst o).length = len) ∧
  ∃ time : Env Γ → ℕ, (∀ ρ, time ρ ≤ B * cm.cost + X ρ) ∧
    ∀ (p : RAMProgram numRegs) (offs : Slots) (dst room o : ℕ), req ≤ room →
      BlockAt p o (g offs dst o) →
      CompClampOKG A₀ clampTag w enc A p o len cm offs dst room time

theorem GenClampOKC.mono_X {A₀ clampTag w enc A B Γ t g len req} {X X' : Env Γ → ℕ}
    {cm : Comp O I Γ t}
    (h : GenClampOKC (O := O) A₀ clampTag w enc A B g len req X cm)
    (hX : ∀ ρ, X ρ ≤ X' ρ) :
    GenClampOKC (O := O) A₀ clampTag w enc A B g len req X' cm :=
  ⟨h.1, let ⟨time, htb, hok⟩ := h.2; ⟨time, fun ρ => (htb ρ).trans (Nat.add_le_add_left (hX ρ) _), hok⟩⟩

@[expose] def PrimClampOKC (A₀ : AnsPred I)
    (clampTag : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → (I.cod g).denote)
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (g : Gen) (len req : ℕ) {d u : Ty S}
    (cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u) (Y : d.denote → ℕ) : Prop :=
  (∀ offs dst o, (g offs dst o).length = len) ∧
  ∀ Δ : List (Ty S), ∃ time : Env (d :: Δ) → ℕ,
    (∀ x ρ, time (.cons x ρ) ≤ Y x) ∧
    ∀ (p : RAMProgram numRegs) (offs : Slots) (dst room o : ℕ), req ≤ room →
      BlockAt p o (g offs dst o) →
      CompClampOKG (O := O) A₀ clampTag w enc A p o len (cmP Δ) offs dst room time

theorem PrimClampOKC.mono_time {A₀ clampTag w enc A g len req d u}
    {cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u} {Y₁ Y₂ : d.denote → ℕ}
    (h : PrimClampOKC (O := O) A₀ clampTag w enc A g len req cmP Y₁)
    (hle : ∀ x, Y₁ x ≤ Y₂ x) :
    PrimClampOKC (O := O) A₀ clampTag w enc A g len req cmP Y₂ :=
  ⟨h.1, fun Δ => let ⟨t, htb, hok⟩ := h.2 Δ; ⟨t, fun x ρ => (htb x ρ).trans (hle x), hok⟩⟩

@[expose] def QueryCodeClampOKOn (A₀ : AnsPred I)
    (clampTag : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → (I.cod g).denote)
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I) (B : ℕ)
    (U : I.Tag → Prop) (qc : QueryCode I) : Prop :=
  ∀ g, U g → PrimClampOKC (O := O) A₀ clampTag w enc A (qc.gQ g) (qc.lQ g) (qc.rQ g)
    (fun _ => Comp.query g (.var .zero)) (fun x => B * I.qCost g + qc.XQ g x)

/-- **Zero-work upgrade from `CompOKG` to `CompClampOKG`** on any `cm` (including `.ret`, `.sample`,
primitive `.query`, and ALL 6 loop forms!) whose queries stay inside `U_eq` where `A₀ = A` and
`clampTag = id`. -/
theorem compClampOKG_of_compOKG_noChal {A A₀ : AnsPred I} {U_eq : I.Tag → Prop}
    {clampTag : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → (I.cod g).denote}
    (hEqAns : ∀ g x y, U_eq g → (A₀ g x y ↔ A g x y))
    (hId : ∀ g x a, U_eq g → clampTag g x a = a)
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o len : ℕ} {Γ : List (Ty S)} {t : Ty S}
    {cm : Comp O I Γ t} {offs : Slots} {dst room : ℕ} {time : Env Γ → ℕ}
    (hOK : CompOKG w RAMMacros.none enc A p o len cm offs dst room time)
    (hU : QueriesIn U_eq cm) :
    CompClampOKG A₀ clampTag w enc A p o len cm offs dst room time := by
  intro ρ hb
  obtain ⟨F, hEqA, hJ⟩ := hOK ρ hb
  refine ⟨F, ⟨hEqA, hJ⟩, fun c => ?_⟩
  have hQfit := compQFit_of_queriesIn I (A := A) cm ρ hU
  have hGQ := wireEval_queriesWithin A (fun g _ => U_eq g) (fun _ => 0) (fun _ => 0) cm ρ hQfit
  have hGQF := guardedQueriesWithin_of_compOK_eq (hEqA c) hGQ
  have h1 : guardRun I A₀ (F c) = guardRun I A (F c) := by
    unfold guardRun
    rw [ansGuard_run_eq_of_guarded hEqAns (F c) hGQF]
  rw [h1, hEqA c]
  unfold wireEvalA
  exact (ansGuard_clampWire_eq_of_wireQDom hEqAns hId (wireEval cm ρ)
    (wireQDom_of_compQFit I cm ρ hQfit)).symm

theorem genClamp_bind {A₀ clampTag w enc A B Γ t u}
    (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u)
    {gc gk : Gen} {lc lk rc rk : ℕ} {Xc : Env Γ → ℕ} {Xk : Env (t :: Γ) → ℕ}
    (Y : Env Γ → ℕ)
    (hC : GenClampOKC A₀ clampTag w enc A B gc lc rc Xc c)
    (hK : GenClampOKC A₀ clampTag w enc A B gk lk rk Xk k)
    (hY : ∀ ρ, ∀ x ∈ gsupp I A (wireEval c ρ), Xk (.cons x ρ) ≤ Y ρ) (hB6 : 6 ≤ B) :
    GenClampOKC A₀ clampTag w enc A B (codeLet gc gk lc lk) (lc + lk + 6)
      (max 3 (max (rc + 1) (rk + 2))) (fun ρ => Xc ρ + Y ρ) (Comp.bind c k) := by
  obtain ⟨hlC, tc, hbC, okC⟩ := hC
  obtain ⟨hlK, tk, hbK, okK⟩ := hK
  have htkY : ∀ ρ x, x ∈ gsupp I A (wireEval c ρ) → tk (.cons x ρ) ≤ B * k.cost + Y ρ :=
    fun ρ x hx => (hbK (.cons x ρ)).trans (Nat.add_le_add_left (hY ρ x hx) _)
  refine ⟨fun offs dst o => by simp [codeLet, hlC, hlK, copyFin_length]; omega,
    fun ρ => tc ρ + (B * k.cost + Y ρ) + 6,
    fun ρ => by have := hbC ρ; simp only [Comp.cost, Nat.mul_add]; omega, ?_⟩
  intro p offs dst room o hr hblk ρ hb
  simp only [codeLet] at hblk
  have h1 := hblk.left.left
  have h2 := blockAt_cast (o + lc) hblk.left.right (by rw [hlC])
  have h3 := blockAt_cast (o + lc + lk) hblk.right
    (by simp only [List.length_append, hlC, hlK]; omega)
  obtain ⟨Fc, hAtC, hEq0C⟩ := okC p offs (dst + 1) (room - 1) o (by omega) h1 ρ hb
  have hAllK := fun x => okK p ((dst + 1) :: offs) (dst + 2) (room - 2) (o + lc) (by omega) h2
    (.cons x ρ) hb
  choose Fk hAtK hEq0K using hAllK
  refine ⟨bindModel dst Fc Fk,
    CompOKG_bind_of c k offs dst room o lc lk tc tk (fun ρ => B * k.cost + Y ρ) (by omega) htkY
      ρ hb hAtC hAtK h3,
    fun c₀ => ?_⟩
  unfold bindModel
  rw [guardRun_obind, wireEvalA₀_clamp_bind]
  refine (map_fst_obind _ (fun x s => guardRun I A₀ (obind (Fk x s)
      (fun vc => pure (some (vc.1, execs _ vc.2))))) _ (fun x s => ?_)).trans (by rw [hEq0C c₀])
  rw [guardRun_obind]
  simp only [guardRun_pure, obind_pure_comp, Functor.map_map, Option.map_map]
  exact hEq0K x s

theorem genClamp_queryAt {A₀ clampTag w enc A B Γ} (g : I.Tag) (e : Expr O Γ (I.dom g))
    {ge : Gen} {le re : ℕ} {Xe : Env Γ → ℕ} {gQ : Gen} {lQ rQ : ℕ}
    {XQ : (I.dom g).denote → ℕ}
    (hP : PrimClampOKC (O := O) A₀ clampTag w enc A gQ lQ rQ
      (fun _ => Comp.query g (.var .zero)) (fun x => B * I.qCost g + XQ x))
    (hE : Computational.Proofs.WordRAM.Compile.ExprCompile.GenOK w RAMMacros.none enc B ge le re Xe e) :
    GenClampOKC A₀ clampTag w enc A B (codePrim ge le gQ) (le + lQ + 6)
      (max 3 (max (re + 1) (rQ + 2))) (fun ρ => Xe ρ + (XQ (e.eval ρ) + 6))
      (Comp.query g e) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE
  obtain ⟨hlP, hPΓ⟩ := hP
  obtain ⟨tP, hbP, okP⟩ := hPΓ Γ
  refine ⟨fun offs dst o => by simp [codePrim, hlE, hlP, copyFin_length]; omega,
    fun ρ => tE ρ + tP (.cons (e.eval ρ) ρ) + 6,
    fun ρ => by
      have h1 := hbE ρ
      have h2 := hbP (e.eval ρ) ρ
      dsimp only at h1 h2
      simp only [Comp.cost, Nat.mul_add]
      omega,
    ?_⟩
  intro p offs dst room o hr hblk
  simp only [codePrim] at hblk
  have hE' := hblk.left.left
  have hP' := blockAt_cast (o + le) hblk.left.right (by rw [hlE])
  have hfin := blockAt_cast (o + le + lQ) hblk.right
    (by simp only [List.length_append, hlE, hlP]; omega)
  have hBindClamp : CompClampOKG A₀ clampTag w enc A p o (le + lQ + 6)
      (Comp.bind (Comp.ret e) (Comp.query g (.var .zero))) offs dst room
      (fun ρ => tE ρ + tP (.cons (e.eval ρ) ρ) + 6) := by
    intro ρ hb
    have hokE := CompOKG_ret (I := I) (A := A) e (okE p offs (dst + 1) (room - 1) o (by omega) hE')
    obtain ⟨Fc, hAtC⟩ := hokE ρ hb
    have hEq0C : ∀ c, Option.map Prod.fst <$> guardRun I A₀ (Fc c) =
        (simulateQ (ansGuard I A₀) (simulateQ (clampWire clampTag) (wireEval (Comp.ret e) ρ))).run := by
      intro c
      have hGQF := guardedQueriesWithin_of_compOK_eq (hAtC.1 c)
        (wireEval_queriesWithin A (fun _ _ => False) (fun _ => 0) (fun _ => 0) (Comp.ret e) ρ trivial)
      have h1 : guardRun I A₀ (Fc c) = guardRun I A (Fc c) := by
        unfold guardRun
        rw [ansGuard_run_eq_of_guarded (I := I) (A := A) (A₀ := A₀) (U_eq := fun _ => False)
          (fun _ _ _ h => False.elim h) (Fc c) hGQF]
      rw [h1, hAtC.1 c]; simp [wireEvalA, wireEval]
    have hAllK := fun x => okP p ((dst + 1) :: offs) (dst + 2) (room - 2) (o + le) (by omega) hP'
      (.cons x ρ) hb
    choose Fk hAtK hEq0K using hAllK
    refine ⟨bindModel dst Fc Fk,
      CompOKG_bind_of (Comp.ret e) (Comp.query g (.var .zero)) offs dst room o le lQ tE tP
        (fun ρ' => tP (.cons (e.eval ρ') ρ')) (by omega)
        (fun ρ' x hx => by rw [eq_of_mem_gsupp_ret hx])
        ρ hb hAtC hAtK hfin,
      fun c₀ => ?_⟩
    unfold bindModel
    rw [guardRun_obind, wireEvalA₀_clamp_bind]
    refine (map_fst_obind _ (fun x s => guardRun I A₀ (obind (Fk x s)
        (fun vc => pure (some (vc.1, execs _ vc.2))))) _ (fun x s => ?_)).trans (by rw [hEq0C c₀])
    rw [guardRun_obind]
    simp only [guardRun_pure, obind_pure_comp, Functor.map_map, Option.map_map]
    exact hEq0K x s
  refine hBindClamp.congr (fun ρ => by simp only [wireEval, Expr.eval]; rfl) ?_
  intro ρ he ⟨hx, hs⟩
  refine ⟨hx, fun x hxs => ?_⟩
  obtain rfl := eq_of_mem_gsupp_ret hxs
  exact ⟨exprFitsW_val w enc e ρ he hx, trivial, hs⟩

theorem genClamp_ite {A₀ clampTag w enc A B Γ t}
    (b : Expr O Γ .bool) (c d : Comp O I Γ t)
    {gb gc gd : Gen} {lb lc ld rb rc rd : ℕ} {Xb Xc Xd : Env Γ → ℕ}
    (hE : Computational.Proofs.WordRAM.Compile.ExprCompile.GenOK w RAMMacros.none enc B gb lb rb Xb b)
    (hC : GenClampOKC A₀ clampTag w enc A B gc lc rc Xc c)
    (hD : GenClampOKC A₀ clampTag w enc A B gd ld rd Xd d) (hB6 : 6 ≤ B) :
    GenClampOKC A₀ clampTag w enc A B (codeIte gb gc gd lb lc ld)
      (lb + 4 + (ld + 2 + lc)) (max 2 (max (rb + 1) (max rc rd)))
      (fun ρ => Xb ρ + if b.eval ρ then Xc ρ else Xd ρ) (Comp.ite b c d) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE
  obtain ⟨hlC, tC, hbC, okC⟩ := hC
  obtain ⟨hlD, tD, hbD, okD⟩ := hD
  refine ⟨fun offs dst o => by simp [codeIte, hlE, hlC, hlD, iteHead_length]; try omega,
    fun ρ => tE ρ + (if b.eval ρ then tC ρ else tD ρ) + 6,
    fun ρ => by
      have := hbE ρ; have := hbC ρ; have := hbD ρ
      have hc1 : B * c.cost ≤ B * max c.cost d.cost := Nat.mul_le_mul_left B (le_max_left _ _)
      have hc2 : B * d.cost ≤ B * max c.cost d.cost := Nat.mul_le_mul_left B (le_max_right _ _)
      simp only [Comp.cost, Nat.mul_add, Nat.mul_one]
      cases hbv : b.eval ρ
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte]; omega,
    ?_⟩
  intro p offs dst room o hr hblk ρ hb
  simp only [codeIte] at hblk
  have h1 := hblk.left.left.left.left.left
  have h2 := blockAt_cast (o + lb) hblk.left.left.left.left.right (by rw [hlE])
  have h3 := BlockAt.singleton (blockAt_cast (o + (lb + 4)) hblk.left.left.left.right
    (by simp [hlE, iteHead_length]))
  have h4 := blockAt_cast (o + (lb + 4) + 1) hblk.left.left.right
    (by simp [hlE, iteHead_length]; omega)
  have h5 := BlockAt.singleton (blockAt_cast (o + (lb + 4) + 1 + ld) hblk.left.right
    (by simp [hlE, hlD, iteHead_length]; omega))
  have h6 := blockAt_cast (o + (lb + 4) + ld + 2) hblk.right
    (by simp [hlE, hlD, iteHead_length]; omega)
  obtain ⟨gX, hX⟩ := okE p offs (dst + 1) (room - 1) o (by omega) h1 ρ hb (spec := wireSpec I)
  obtain ⟨FC, hAtC, hEq0C⟩ := okC p offs dst room (o + (lb + 4) + ld + 2) (by omega) h6 ρ hb
  obtain ⟨FD, hAtD, hEq0D⟩ := okD p offs dst room (o + (lb + 4) + 1) (by omega) h4 ρ hb
  refine ⟨iteModel dst o lb lc ld (b.eval ρ) gX FC FD,
    CompOKG_ite_of b c d offs dst room o lb lc ld tE tC tD (by omega) ρ hb hX h2 h3 hAtD h5 hAtC,
    fun c₀ => ?_⟩
  unfold iteModel
  cases hbv : b.eval ρ
  · simp only [Bool.false_eq_true, ↓reduceIte, wireEval, hbv]
    rw [guardRun_obind]
    simp only [guardRun_pure, obind_pure_comp, Functor.map_map, Option.map_map]
    exact hEq0D _
  · simp only [↓reduceIte, wireEval, hbv]
    exact hEq0C _

theorem genClamp_caseOpt {A₀ clampTag w enc A B Γ t u}
    (e : Expr O Γ (.opt t)) (n : Comp O I Γ u) (s : Comp O I (t :: Γ) u)
    {ge gn gs : Gen} {le ln ls re rn rs : ℕ} {Xe Xn : Env Γ → ℕ} {Xs : Env (t :: Γ) → ℕ}
    (hE : Computational.Proofs.WordRAM.Compile.ExprCompile.GenOK w RAMMacros.none enc B ge le re Xe e)
    (hN : GenClampOKC A₀ clampTag w enc A B gn ln rn Xn n)
    (hS : GenClampOKC A₀ clampTag w enc A B gs ls rs Xs s) (hB21 : 21 ≤ B) :
    GenClampOKC A₀ clampTag w enc A B (codeCaseOpt ge gn gs le ln ls)
      (le + 4 + (ln + 2 + (9 + ls + 6))) (max 4 (max (re + 1) (max rn (rs + 3))))
      (fun ρ => Xe ρ + Option.elim (e.eval ρ) (Xn ρ) (fun v => Xs (.cons v ρ)))
      (Comp.caseOpt e n s) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE
  obtain ⟨hlN, tN, hbN, okN⟩ := hN
  obtain ⟨hlS, tS, hbS, okS⟩ := hS
  refine ⟨fun offs dst o => by
      simp [codeCaseOpt, hlE, hlN, hlS, iteHead_length, payloadCopy_length, copyFin_length]; omega,
    fun ρ => tE ρ + (4 + (caseOptArm e tN tS ρ + 2)),
    fun ρ => by
      have := hbE ρ
      cases hev : e.eval ρ with
      | none =>
        have := hbN ρ
        simp only [caseOptArm, hev, Option.elim, Comp.cost, Nat.mul_add]
        have : B * n.cost ≤ B * max n.cost s.cost := Nat.mul_le_mul_left B (le_max_left _ _)
        omega
      | some v =>
        have := hbS (.cons v ρ)
        simp only [caseOptArm, hev, Option.elim, Comp.cost, Nat.mul_add]
        have : B * s.cost ≤ B * max n.cost s.cost := Nat.mul_le_mul_left B (le_max_right _ _)
        omega, ?_⟩
  intro p offs dst room o hr hblk ρ hb
  simp only [codeCaseOpt] at hblk
  have hE' := hblk.left.left.left.left.left.left.left
  have hH := blockAt_cast (o + le) hblk.left.left.left.left.left.left.right (by rw [hlE])
  have hbr := BlockAt.singleton (blockAt_cast (o + (le + 4)) hblk.left.left.left.left.left.right
    (by simp [hlE, iteHead_length]))
  have hN' := blockAt_cast (o + (le + 4) + 1) hblk.left.left.left.left.right
    (by simp [hlE, iteHead_length]; omega)
  have hj := BlockAt.singleton (blockAt_cast (o + (le + 4) + 1 + ln) hblk.left.left.left.right
    (by simp [hlE, hlN, iteHead_length]; omega))
  have hpcB := blockAt_cast (o + (le + 4) + ln + 2) hblk.left.left.right
    (by simp [hlE, hlN, iteHead_length]; omega)
  have hS' := blockAt_cast (o + (le + 4) + ln + 2 + 9) hblk.left.right
    (by simp [hlE, hlN, iteHead_length, payloadCopy_length]; omega)
  have hfin := blockAt_cast (o + (le + 4) + ln + 2 + 9 + ls) hblk.right
    (by simp [hlE, hlN, hlS, iteHead_length, payloadCopy_length]; omega)
  obtain ⟨gS, hSblk⟩ := okE p offs (dst + 1) (room - 1) o (by omega) hE' ρ hb (spec := wireSpec I)
  obtain ⟨FN, hAtN, hEq0N⟩ := okN p offs dst room (o + (le + 4) + 1) (by omega) hN' ρ hb
  have hAllB := fun v => okS p ((dst + 2) :: offs) (dst + 3) (room - 3)
    (o + (le + 4) + ln + 2 + 9) (by omega) hS' (.cons v ρ) hb
  choose FB hAtB hEq0B using hAllB
  refine ⟨caseOptModel dst o le ln ls (e.eval ρ) gS FN FB,
    CompOKG_caseOpt_of e n s offs dst room o le ln ls tE tN tS (by omega) ρ hb hSblk hH hbr hAtN
      hj hpcB hAtB hfin,
    fun c₀ => ?_⟩
  unfold caseOptModel caseGenModel
  cases hev : e.eval ρ with
  | none =>
    simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte, wireEval, hev]
    rw [guardRun_obind]
    simp only [guardRun_pure, obind_pure_comp, Functor.map_map, Option.map_map]
    exact hEq0N _
  | some v =>
    simp only [Option.isSome, ↓reduceIte, wireEval, hev, armBindModel]
    rw [guardRun_obind]
    simp only [guardRun_pure, obind_pure_comp, Functor.map_map, Option.map_map]
    exact hEq0B v _

theorem genClamp_caseSum {A₀ clampTag w enc A B Γ t u v}
    (e : Expr O Γ (.sum t u)) (l : Comp O I (t :: Γ) v) (r : Comp O I (u :: Γ) v)
    {ge gl gr : Gen} {le ll lr re rl rr : ℕ} {Xe : Env Γ → ℕ}
    {Xl : Env (t :: Γ) → ℕ} {Xr : Env (u :: Γ) → ℕ}
    (hE : Computational.Proofs.WordRAM.Compile.ExprCompile.GenOK w RAMMacros.none enc B ge le re Xe e)
    (hL : GenClampOKC A₀ clampTag w enc A B gl ll rl Xl l)
    (hR : GenClampOKC A₀ clampTag w enc A B gr lr rr Xr r) (hB24 : 24 ≤ B) :
    GenClampOKC A₀ clampTag w enc A B (codeCaseSum ge gl gr le ll lr)
      (le + 7 + ((9 + ll + 6) + 2 + (9 + lr + 6)))
      (max 4 (max (re + 1) (max (rl + 3) (rr + 3))))
      (fun ρ => Xe ρ + Sum.elim (fun a => Xl (.cons a ρ)) (fun b => Xr (.cons b ρ)) (e.eval ρ))
      (Comp.caseSum e l r) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE
  obtain ⟨hlL, tL, hbL, okL⟩ := hL
  obtain ⟨hlR, tR, hbR, okR⟩ := hR
  refine ⟨fun offs dst o => by
      simp [codeCaseSum, hlE, hlL, hlR, sumHead_length, payloadCopy_length, copyFin_length]; omega,
    fun ρ => tE ρ + (7 + (caseSumArm e tL tR ρ + 2)),
    fun ρ => by
      have := hbE ρ
      cases hev : e.eval ρ with
      | inl a =>
        have := hbL (.cons a ρ)
        simp only [caseSumArm, hev, Sum.elim_inl, Comp.cost, Nat.mul_add]
        have : B * l.cost ≤ B * max l.cost r.cost := Nat.mul_le_mul_left B (le_max_left _ _)
        omega
      | inr b =>
        have := hbR (.cons b ρ)
        simp only [caseSumArm, hev, Sum.elim_inr, Comp.cost, Nat.mul_add]
        have : B * r.cost ≤ B * max l.cost r.cost := Nat.mul_le_mul_left B (le_max_right _ _)
        omega, ?_⟩
  intro p offs dst room o hr hblk ρ hb
  simp only [codeCaseSum] at hblk
  have hE' := hblk.left.left.left.left.left.left.left.left.left
  have hH := blockAt_cast (o + le) hblk.left.left.left.left.left.left.left.left.right (by rw [hlE])
  have hbr := BlockAt.singleton (blockAt_cast (o + (le + 7))
    hblk.left.left.left.left.left.left.left.right (by simp [hlE, sumHead_length]))
  have hpcL := blockAt_cast (o + (le + 7) + 1) hblk.left.left.left.left.left.left.right
    (by simp [hlE, sumHead_length]; omega)
  have hL' := blockAt_cast (o + (le + 7) + 1 + 9) hblk.left.left.left.left.left.right
    (by simp [hlE, sumHead_length, payloadCopy_length]; omega)
  have hfinL := blockAt_cast (o + (le + 7) + 1 + 9 + ll) hblk.left.left.left.left.right
    (by simp [hlE, hlL, sumHead_length, payloadCopy_length]; omega)
  have hj := BlockAt.singleton (blockAt_cast (o + (le + 7) + 1 + (9 + ll + 6))
    hblk.left.left.left.right
    (by simp [hlE, hlL, sumHead_length, payloadCopy_length, copyFin_length]; omega))
  have hpcR := blockAt_cast (o + (le + 7) + (9 + ll + 6) + 2) hblk.left.left.right
    (by simp [hlE, hlL, sumHead_length, payloadCopy_length, copyFin_length]; omega)
  have hR' := blockAt_cast (o + (le + 7) + (9 + ll + 6) + 2 + 9) hblk.left.right
    (by simp [hlE, hlL, sumHead_length, payloadCopy_length, copyFin_length]; omega)
  have hfinR := blockAt_cast (o + (le + 7) + (9 + ll + 6) + 2 + 9 + lr) hblk.right
    (by simp [hlE, hlL, hlR, sumHead_length, payloadCopy_length, copyFin_length]; omega)
  obtain ⟨gS, hSblk⟩ := okE p offs (dst + 1) (room - 1) o (by omega) hE' ρ hb (spec := wireSpec I)
  have hAllL := fun a => okL p ((dst + 2) :: offs) (dst + 3) (room - 3)
    (o + (le + 7) + 1 + 9) (by omega) hL' (.cons a ρ) hb
  choose FL hAtL hEq0L using hAllL
  have hAllR := fun b => okR p ((dst + 2) :: offs) (dst + 3) (room - 3)
    (o + (le + 7) + (9 + ll + 6) + 2 + 9) (by omega) hR' (.cons b ρ) hb
  choose FR hAtR hEq0R using hAllR
  refine ⟨caseSumModel dst o le ll lr (e.eval ρ) gS FL FR,
    CompOKG_caseSum_of e l r offs dst room o le ll lr tE tL tR (by omega) ρ hb hSblk hH hbr hpcL
      hAtL hfinL hj hpcR hAtR hfinR,
    fun c₀ => ?_⟩
  unfold caseSumModel caseGenModel
  cases hev : e.eval ρ with
  | inl a =>
    simp only [Sum.isRight, Bool.false_eq_true, ↓reduceIte, wireEval, hev]
    rw [guardRun_obind]
    simp only [guardRun_pure, obind_pure_comp, Functor.map_map, Option.map_map]
    unfold armBindModel
    rw [guardRun_obind]
    simp only [guardRun_pure, obind_pure_comp, Functor.map_map, Option.map_map]
    exact hEq0L a _
  | inr b =>
    simp only [Sum.isRight, ↓reduceIte, wireEval, hev, armBindModel]
    rw [guardRun_obind]
    simp only [guardRun_pure, obind_pure_comp, Functor.map_map, Option.map_map]
    exact hEq0R b _

/-- Syntactic check that any `Comp` loop construct (`iter`, `findM`, `anyM`, `mapM`,
`consumeFirstM`, `foldM`) only issues queries in `U_eq` (challenger-free). -/
@[expose] def NoChalInLoops (U_eq : I.Tag → Prop) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Prop
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => True
  | _, _, .bind c k => NoChalInLoops U_eq c ∧ NoChalInLoops U_eq k
  | _, _, .ite _ c d => NoChalInLoops U_eq c ∧ NoChalInLoops U_eq d
  | _, _, .caseOpt _ n s => NoChalInLoops U_eq n ∧ NoChalInLoops U_eq s
  | _, _, .caseSum _ l r => NoChalInLoops U_eq l ∧ NoChalInLoops U_eq r
  | _, _, cm => QueriesIn U_eq cm

/-- **Full `compileComp` → `GenClampOKC`** for `concreteExtCodeC sc qc` whenever loop bodies are
challenger-free (`NoChalInLoops U_eq cm`). -/
theorem concreteCompileComp_clampOKOn {Uo : O.Op → Prop} {Uq U_eq : I.Tag → Prop}
    {A A₀ : AnsPred I}
    {clampTag : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → (I.cod g).denote}
    (hEqAns : ∀ g x y, U_eq g → (A₀ g x y ↔ A g x y))
    (hId : ∀ g x a, U_eq g → clampTag g x a = a)
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    {w B : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    (hE : ExtOKOn Uo w RAMMacros.none enc B E)
    (hsc : SampCodeOK (O := O) w RAMMacros.none enc A B sc)
    (hqcOK : QueryCodeOKOn (O := O) w RAMMacros.none enc A B Uq qc)
    (hqcClamp : QueryCodeClampOKOn (O := O) A₀ clampTag w enc A B Uq qc)
    (hB : 35 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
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
    Computational.Proofs.WordRAM.Compile.CompileSimOn.asmCompileComp_okOn_on
      E sc qc concreteCompMapCfmCode Uq hE hsc hqcOK hmcOK (by omega) hw hx ho hu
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
  | query g e X hXq =>
    intro hO hU _
    exact (genClamp_queryAt g e (hqcClamp g hU)
      (compileExpr_okOn E hE (by omega) hw e hO)).mono_X hXq
  | bind c k Xc Xk X _ _ hXY ihc ihk =>
    intro hO hU hL
    refine (genClamp_bind c k (fun ρ => X ρ - Xc ρ)
      (ihc hO.1 hU.1 hL.1) (ihk hO.2 hU.2 hL.2) ?_ (by omega)).mono_X (fun ρ => by
        have := (hXY ρ).1; omega)
    intro ρ x hx
    have h := (hXY ρ).2 x hx
    omega
  | ite b c d Xc Xd X _ _ hXite ihc ihd =>
    intro hO hU hL
    exact (genClamp_ite b c d (compileExpr_okOn E hE (by omega) hw b hO.1)
      (ihc hO.2.1 hU.1 hL.1) (ihd hO.2.2 hU.2 hL.2) (by omega)).mono_X hXite
  | caseOpt e n s Xn Xs X _ _ hXopt ihn ihs =>
    intro hO hU hL
    exact (genClamp_caseOpt e n s (compileExpr_okOn E hE (by omega) hw e hO.1)
      (ihn hO.2.1 hU.1 hL.1) (ihs hO.2.2 hU.2 hL.2) (by omega)).mono_X hXopt
  | caseSum e l r Xl Xr X _ _ hXsum ihl ihr =>
    intro hO hU hL
    exact (genClamp_caseSum e l r (compileExpr_okOn E hE (by omega) hw e hO.1)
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

/-- **Clamped query-dependent `WCost` from `DesSerOKG` + `GenClampOKC`** (requires ONLY `P → A₀`
length cap, NOT `NatLeavesLt`, while bounding `WCost` on `A`-guarded `wireEval cm ρ`!). -/
theorem desSerOKG_clamped_wCost_ramRunPhase_q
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
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hPA₀ : ∀ g x a, Q_dom g x → P ⟨g, x⟩ a → A₀ g x a)
    (hA_clamp : ∀ g x a, Q_dom g x → A₀ g x a → A g x (clampTag g x a))
    (hQfit : compQFit A Q_dom cm ρ)
    (wt : (wireSpec I).Domain → ℕ) (rem : ℕ)
    (hW : WCost (fun q y => A q.1 q.2 y) wt (wireEval cm ρ) rem) :
    WCost P wt (ramRunPhase (spec := wireSpec I) w RAMMacros.none
      (phaseProg pc (g pc.offs pc.dst pc.pre.length)) fuel snap bs) rem := by
  obtain ⟨hl, time, htb, hok⟩ := hClampGen
  let body := g pc.offs pc.dst pc.pre.length
  let p := phaseProg pc body
  have hbl : body.length = lB := hl pc.offs pc.dst pc.pre.length
  have hblk : BlockAt p pc.pre.length body := by
    intro i hi
    have : p = (pc.pre ++ body) ++ (pc.suf ++ [.halt pc.ptr pc.len]) := rfl
    simp only [p, phaseProg, List.append_assoc]
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  have hhalt : p[pc.pre.length + lB + pc.suf.length]? = some (.halt pc.ptr pc.len) := by
    simp only [p, phaseProg, List.append_assoc]
    rw [List.getElem?_append_right (by omega)]
    rw [show pc.pre.length + lB + pc.suf.length - pc.pre.length = lB + pc.suf.length by omega]
    rw [List.getElem?_append_right (by rw [hbl]; omega)]
    rw [show lB + pc.suf.length - body.length = pc.suf.length by rw [hbl]; omega]
    rw [List.getElem?_append_right le_rfl]
    simp
  have htime : time ρ ≤ tB := (htb ρ).trans hFB
  obtain ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, htP, htS, hP, hpre, hS, hsuf⟩ := hDS
  have hc0 : c0.pc = 0 := ramLoad_pc hload
  have hP1 : (gP c0).pc = pc.pre.length := by
    obtain ⟨⟨hpc, -⟩, -⟩ := hP.post c0 ⟨hc0, rfl⟩ (gP c0) (by simp)
    simpa using hpc
  have hpreT := FramePre.mono_head hpre htime
  obtain ⟨F, ⟨_, hJ⟩, hEqA₀⟩ := hok p pc.offs pc.dst pc.room pc.pre.length hroom hblk ρ hb
  have hB1 : BlockSpec (spec := wireSpec I) w RAMMacros.none p pc.pre.length lB
      (fun c => c = gP c0) (fun _ _ => True) (time ρ) (fun _ => Option.map Prod.snd <$> F (gP c0)) :=
    (hJ.toBlockSpec.mono (fun c hc => ⟨hc.1, by rw [hc.2]; exact ⟨hpreT, hfits⟩⟩)
      (fun _ _ _ h => ⟨h.1, trivial⟩) le_rfl).congr_f (fun c hc => by rw [hc.2])
  have hexit : ∀ z, some z ∈ support (F (gP c0)) → z.2.pc = pc.pre.length + lB ∧
      FrameDiscipline w enc t hb pc.dst pc.room (time ρ) (gP c0) z.1 z.2 ∧
      z.1 ∈ gsupp I A (wireEval cm ρ) := fun z hz =>
    let hp := hJ.post (gP c0) hP1 ⟨hpreT, hfits⟩ z.1 z.2 hz
    ⟨hp.1, hp.2.2⟩
  have hQdom := wireQDom_of_compQFit I cm ρ hQfit
  have hGQ0 := guardedQueriesWithin_clampWire_of_wireQDom hA_clamp (wireEval cm ρ) hQdom
  have hGQF0 : GuardedQueriesWithin I A₀ Q_dom (fun _ => 0) 0 (F (gP c0)) := by
    unfold GuardedQueriesWithin at hGQ0 ⊢
    have h1 := hGQ0
    rw [← hEqA₀ (gP c0), guardRun_eq_map_join_local, Functor.map_map,
      wireQueriesWithin_map_iff] at h1
    exact h1
  have hAQ0 := answersInQ_implWhere A₀ Q_dom P hPA₀
  have hEq : Option.map Prod.fst <$> simulateQ (implWhere P) (F (gP c0)) =
      some <$> simulateQ (clampImplWhere P clampTag) (wireEval cm ρ) := by
    have h := congrArg (simulateQ (implWhere P)) (hEqA₀ (gP c0))
    rw [guardRun_eq_map_join_local, simulateQ_map, simulateQ_map,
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
    rw [hEq, support_map] at h1
    obtain ⟨_, -, he⟩ := h1
    cases he
  have hsufz := fun z (hz : some z ∈ support (F (gP c0))) =>
    hsuf (time ρ) htime z.1 z.2 (hexit z hz).1 (hexit z hz).2.1 (hexit z hz).2.2
  have hPhaseEq := phase3_sim_eq (implWhere P) w RAMMacros.none p fuel snap bs hload hP (F (gP c0))
    hB1 PreS (fun z hz _ => (hsufz z hz).1) hS pc.ptr pc.len hhalt (by omega) hnn
    (fun z hz => (hsufz z hz).2.1) (fun z hz => (hsufz z hz).2.2.1)
  have hWClamp := wCost_clampImplWhere_of_ansWCost
    (fun g x a hq hp => hA_clamp g x a hq (hPA₀ g x a hq hp)) (wireEval cm ρ) hQdom hW
  have hWF : WCost (spec := specWhere (wireSpec I) P) (fun _ _ => True) wt
      (simulateQ (implWhere P) (F (gP c0))) rem := by
    rw [← wCost_map_iff (Option.map Prod.fst), hEq, wCost_map_iff]
    exact hWClamp
  rw [← wCost_where_iff, hPhaseEq, wCost_map_iff]
  exact hWF

end Clamped

end Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ
