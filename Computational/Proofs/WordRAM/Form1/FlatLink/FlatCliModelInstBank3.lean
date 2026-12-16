/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Composition.AbstractInSec
public import Computational.Specifications.LibsignalCli.CliBudgets
public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds -- proof-setup: allow-public-import redsHalted appears in exported flat-linked CLI Clause-1 theorems
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Tight27 -- proof-setup: allow-public-import cliHop1Transducer, cliHop1PhaseResidual_of_ramWidthOK, cliHop1QueryCodecSpecTotal appear in exported tight relocation bound
public import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList -- proof-setup: allow-public-import cliDslBA_hop1 appears in exported flat-linked CLI Clause-1 theorems
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import KeyIndMPrimRAMWithinWords, KeyIndMPrimSharedRoWitness, deqOnAnsAt appear in exported flat-linked CLI Clause-1 raw theorem
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocTransducer1BitsTight appears in exported tight CLI adapter relocation bound
import Computational.Proofs.E2E.Dsl.M4ReductionsIface
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Close
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Closed
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkTwoKind
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3Abort
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCore
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecAdv
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR1
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstStats
import Computational.Proofs.WordRAM.Form1.FlatLink.GenericStage
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerLink1
import ProofLib.Solvers

/-!
# Deliverable 1 — Concrete Flat 2-Stage CLI Clause-1 Bound (`D_cli_flat = 2 ^ 29 = 64 MiB`)

Untrusted, proofs only (`0` `sorry`, `std3` axioms only).
Instantiates `FlatBank3Abort.flatBank3Abort_keyInd_link_slack_sharedRo` with any Stage-1 adapter
(`flatLink_cli_clause1_of_stage1`) and specifically the Hop-1 CLI adapter
(`cliHop1_flatStage1_bundle`, `flatLink_cli_clause1_keyInd_raw{_sharedRo,}`,
`flatLink_cli_clause1_keyInd`), achieving `ramLinkFactor * D_A + 2 ^ 29` (`64 MiB`), split-aware
time slack inside `cliTimeKi`, and `KeyIndMPrimSharedRoWitness`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstBank3

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit AllQueriesFit BitCodec Fits GameAdvRAMWithinBudget
  OracleRAMTransducer RAMCfg RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram
  RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt ansBudgetSum evalRAMPhase ramCanonQueriesWhere
  ramLinkFactor ramRunHaltsAt ramTime ramTime0 ramTimeK ramQueryIOK restrictAnsAt stepFuel
  supportAnsAt wordsFor)
open _root_.SignalPqxdh (BoundedAdv CryptoWellFormedPrimitivesδ KeyIndAdversary
  KeyInd1KeyRealAdvantage QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 keyIndAnsBudget)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open CryptoVerification.SignalSession (realPEParams)
open CryptoVerification.E2E (CliGameAdversary CliGameAdversaryPerInstanceBounded
  UnreachedPqxdhPrimitives bhKindCounts bhQueryKind cliGameAdversaryReassoc keyIndReductionBudget
  modelPrims)
open CryptoVerification.E2E.RAM (BhCliG BhG adapterWire modelRAMTime modelRAMTimeByKind)
open CryptoVerification.E2E.Abstract (BhCliGA BhGA InSecKeyInd1KeyRealMPrim KeyIndMPrimRAMWithin
  MPrimGA cliAdapterStepCostMin cliAddrBudget cliAdvKMPrimCap cliGameAnsBudget cliModelPrimsA
  cliTimeAdapted cliTimeKi cliWireMin modelAddrBudget modelAdvKMPrimCap modelStepCostMin
  mprimAnsBudget sessionGameAnsBound sessionIOBound simMPrimAdv)
open _root_.ReductionDsl (atomicPureOps)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (TargetAdvPerInstanceBounded)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (modelPrims_spqrOutBounded
  shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge (cliRAMWidthOK_model_of_addrBudget
  keyIndMPrimRAMWithinWords_mono_D keyIndMPrimRAMWithin_mono_D lawful_x25519Pt
  realSessionGroupAndKemOK x25519Pt_fixed_width)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis
  (cliGameAnsBudget_le_sessionGameAnsBound)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile (cliHop1PhaseResidual_of_ramWidthOK
  cliHop1_handle_halts_canon_flat hop1KindMatchQBufOK)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst (adapterSampCodeR cliAdapterHop1PureSat
  cliAdapterHop1PureSat_queriesIn_active cliAdapterHop1PureSat_static_bounds cliHop1Transducer
  hop1EMF hop1EMF_extOKOn hop1OnlyBhQBufOK hop1StepMax hop1_stepMax_and_time_bounds
  isQueryBoundP_evalKernel_of_hop1Phases qStart_and_width_bounds
  simulateQ_simMPrimAdv_cliAdapterHop1PureSat_eq)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker (allBhKiQueriesFit_cliDslBA_hop1
  bhAnsBudgetTight_le_sessionGameAnsBound bhGoodAns eqOnAnsPred_simMPrimAdv_of_restrictHonest
  isQueryBoundP_cliGameAdversaryReassoc_counts lawful_bhCliGA_domain shortAnsNonemptyAt_hop1)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal (cliHop1QueryCodecSpecTotal)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (cliDslBA_hop1
  cliDslBA_hop1_allQueriesFit cliDslBA_hop1_perInstanceQueryBounds)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (AllBhKiQueriesFit
  KeyIndMPrimRAMWithinWords KeyIndMPrimSharedRoWitness bhAnsBudgetTight deqOnAnsAt deqOnAnsPred
  keyInd1KeyReal_advantage_eq_of_deqOnAnsAt keyIndMPrimSharedRoWitness_mono_D
  le_inSecKeyInd1KeyRealMPrim restrictAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle
  ramPhaseHaltsAt_of_stepAt ramPhaseHaltsStepAt_mono)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compTwoOpsInst
  haltedKindWideTransducer haltedKindWideTransducer_bundle haltedKindWideTransducer_noHkdf
  mprimMinBudget mprimMinBudget_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Close
  (haltedKindResidualWide17_of_obligations haltedKindResidualWide17_of_obligations_rc)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Closed (kindP6Obligations_spec17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (compKindQueryCodecSpec17)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery (aflIsQueryBoundP_mono_pred)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3Abort (fb3aCapsFiveOK_of_resamp
  fb3aTimeSlack_le_cliTimeKi flatBank3Abort_keyInd_link_slack_sharedRo)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCore (FB3AGeom FB3AParams)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecAdv (FB3AStage1Spec
  fb3aStepGlueA)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR1 (fb3aHonestW
  fb3aStage1QBufOK fb3aStepGlueBh fb3aStepGlueR1Mp)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstStats
  (cliHop1Transducer_relocBitsTight_le_tight haltedKindWideTransducer_relocBitsTight_le)
open Computational.Proofs.WordRAM.Form1.FlatLink.GenericStage (gs_bankSz_mul_16
  gs_bhTargetAdvPerInstanceBounded_to_flat gs_model_capsFit gs_model_nIO_lt_bankSz
  gs_model_ramWidthOK_kind gs_model_sr2_le_bankSz gs_ramPhaseCanonQueriesWhere_mono
  gs_ramProgram_len_le_bits gs_ramWidthOK_lt_two_pow gs_ramWidthOK_mono)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocTransducer1BitsTight)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz immCapC)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (wordsFor_le_self wordsFor_mono)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (liftPred)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (restrictHonest supportHonest)

attribute [local supp_simp] mem_support_bind_iff support_pure support_map Set.mem_singleton_iff

/-! ## §1. Tight `cliHop1Transducer` Bound & Shared Phase/Support Helpers -/

section TightHop1Reloc

/-- Flat 2-stage CLI Clause-1 additive description-bit cap: **`2 ^ 29` = `64 MiB`**
(`536,870,912` bits, down from `2 ^ 62` — with `> 79,700,000` bits headroom above the exact raw
bound `457,152,040` bits!). -/
abbrev D_cli_flat : ℕ := 2 ^ 29

private theorem ramPhaseHaltsStepAt_mono_mem_b3 {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S_mem : ℕ} {ansB : W.Domain → ℕ} {p : RAMProgram r}
    {memOK : Finset ℕ → Prop} {Post₁ Post₂ : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {inp : List Bool}
    (hImp : ∀ out sn, memOK sn.touched → Post₁ out sn → Post₂ out sn)
    (h : RAMPhaseHaltsStepAt W w p T Q S_mem ansB memOK Post₁ snap inp) :
    RAMPhaseHaltsStepAt W w p T Q S_mem ansB memOK Post₂ snap inp :=
  let ⟨c₀, hLoad, hRun⟩ := h
  ⟨c₀, hLoad, go T hRun⟩
where
  go : ∀ (fuel : ℕ) {c : RAMCfg r},
      ramRunHaltsAt W w p T Q S_mem ansB memOK Post₁ fuel c →
      ramRunHaltsAt W w p T Q S_mem ansB memOK Post₂ fuel c
    | 0, _, hf => nomatch hf
    | _ + 1, _, ⟨ht, hq, hs, hm, hpre, hnext⟩ =>
        ⟨ht, hq, hs, hm, hpre, fun st hst => match st, hnext st hst with
          | .fault, h => h
          | .halt out _, ⟨ht', hq', hs', hm', hp'⟩ => ⟨ht', hq', hs', hm', hImp out _ hm' hp'⟩
          | .next _, h => go _ h⟩

private theorem fb3aHonestW_imp_shortAnsAt {w : ℕ} {S : Setup} {ℓ : ℕ}
    (q : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Domain)
    (a : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Range q)
    (h : fb3aHonestW w S ℓ X25519Pt q a) :
    ShortAnsAt (MPrimGA ℓ X25519Pt + BhGA S ℓ)
      (ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
        (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)) q a := by
  rcases q with mq | bq
  · exact (shortAnsAt_sum_inl_iff _ _ (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ) mq a).2 h
  · exact (shortAnsAt_sum_inr_iff _ _ (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ) bq a).2 h.1

theorem supportHonest_subset_supportAnsAt_b3 {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansB : W.Domain → ℕ} {honestW : (q : W.Domain) → W.Range q → Prop}
    (hImp : ∀ q a, honestW q a → ShortAnsAt W ansB q a)
    {α : Type} (oa : OracleComp (unifSpec + W) α) :
    supportHonest honestW oa ⊆ supportAnsAt ansB oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro x hx; simpa [supportHonest, supportAnsAt] using hx
  | query_bind q mx ih =>
      intro x hx; rcases q with u | wq
      · simp only [supportHonest, supportAnsAt, simulateQ_bind, simulateQ_query,
          OracleQuery.input_query, OracleQuery.cont_query, id_map, restrictHonest, restrictAnsAt] at hx ⊢
        supp_norm; exact ⟨_, by simp, ih _ ‹_›⟩
      · simp only [supportHonest, supportAnsAt, simulateQ_bind, simulateQ_query,
          OracleQuery.input_query, OracleQuery.cont_query, restrictHonest, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind] at hx ⊢
        supp_norm; rename_i w _ _ hinv; exact ⟨⟨w.1, hImp wq w.1 w.2⟩, by simp, hinv⟩

private theorem evalRAMPhase_supportHonest_of_stepAt_b3 {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S_mem : ℕ} {ansB : W.Domain → ℕ}
    {honestW : (q : W.Domain) → W.Range q → Prop}
    (hImp : ∀ q a, honestW q a → ShortAnsAt W ansB q a)
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {p : RAMProgram r} {snap : RAMSnapshot r} {bs : List Bool}
    (hStep : RAMPhaseHaltsStepAt W w p T Q S_mem ansB memOK post snap bs) :
    ∀ pr ∈ supportHonest honestW (evalRAMPhase (spec := W) w RAMMacros.none p T snap bs),
      post pr.1 pr.2 := by
  intro pr hpr
  have hpr' := supportHonest_subset_supportAnsAt_b3 hImp _ hpr
  unfold supportAnsAt evalRAMPhase at hpr'
  rw [simulateQ_bind] at hpr'; supp_norm
  obtain ⟨out, c, rfl, _, _, _, _, hPost⟩ := ramPhaseHaltsAt_of_stepAt hStep _ ‹_›
  simp only [simulateQ_pure] at *; supp_norm
  exact hPost

private theorem cli_sr1_le_bankSz_b3 {w M nIO : ℕ} (hw64 : 64 ≤ w)
    (hW : RAMWidthOK w (16 * M) nIO) : M ≤ bankSz w := by
  have hPow := gs_bankSz_mul_16 hw64; have hWVal := gs_ramWidthOK_lt_two_pow hW
  have : 16 * M < (16 * M + nIO + 1) * (w + 1) := by bound_solve
  omega

private theorem cli_ramWidthOK_adapt_b3
    {S : Setup} {w ℓ qep : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {T_A n : ℕ}
    (hW : RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n)) :
    RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n) := by
  refine gs_ramWidthOK_mono ?_ hW
  unfold cliAddrBudget cliTimeAdapted modelAddrBudget; dsimp only; omega

private theorem cli_capsFit_b3 (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n c2_exec : ℕ) (hw64 : 64 ≤ w)
    (hSR1Le : ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n) ≤ bankSz w)
    (hW_kind : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hc2Le : c2_exec ≤ modelStepCostMin S ℓ qep b qStart qs) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let b_ki := keyIndReductionBudget S qStart b
    qTot < 2 ^ w ∧ c1_exec < 2 ^ w ∧ c2_exec < 2 ^ w ∧
    min b_ki.q_ro b_ki.q_total < 2 ^ w ∧ min S.N_send_tot b_ki.q_total < 2 ^ w ∧
    min S.N_recv_tot b_ki.q_total < 2 ^ w ∧ min b_ki.q_on b_ki.q_total < 2 ^ w ∧
    b_ki.q_total < 2 ^ w ∧ qTot < 2 ^ w ∧
    bhKindCounts b qStart qDR 0 < 2 ^ w ∧ bhKindCounts b qStart qDR 1 < 2 ^ w := by
  intro qDR qTot c1_exec b_ki
  have hPow := gs_bankSz_mul_16 hw64
  have hMod := gs_model_capsFit S ℓ qep b qStart qs w n c2_exec hw64 hW_kind hc2Le
  have hC1Lt : c1_exec < bankSz w := by
    have h1 : c1_exec + 1 ≤ ramTime c1_exec qTot (sessionIOBound ℓ qep n) := by
      unfold ramTime ramTimeK ramQueryIOK ramTime0; omega
    dsimp only [c1_exec, qTot, qDR] at h1 ⊢; omega
  exact ⟨hMod.2.2.2.2.2.2.1, by omega, hMod.1, hMod.2.1, hMod.2.2.1, hMod.2.2.2.1,
    hMod.2.2.2.2.1, hMod.2.2.2.2.2.1, hMod.2.2.2.2.2.2.1, hMod.2.2.2.2.2.2.2.1, hMod.2.2.2.2.2.2.2.2⟩

end TightHop1Reloc

/-! ## §2. Public Stage-1 Hop-1 Bundle (`cliHop1_flatStage1_bundle`) -/

section Stage1Bundle

/-- **Public Stage-1 CLI Hop-1 Phase & Coupling Bundle (`cliHop1_flatStage1_bundle`)** for flat
Bank-`0..3` CLI 2-stage linking (`FlatSessionPrologueCliInst` & `flatLink_cli_clause1_keyInd_raw_sharedRo`),
exposing ONLY public types (zero `CliElfLib`, zero private `FB3AStage1Spec`). -/
theorem cliHop1_flatStage1_bundle (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let nIO := sessionIOBound ℓ qep n
    let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let counts := bhKindCounts b qStart qDR
    let stepMax := hop1StepMax w S ℓ b qStart nIO
    let H := cliHop1PhaseResidual_of_ramWidthOK S ℓ qep b qStart qs w n hwWin hS hℓ hW
    let R₁ := cliHop1Transducer S ℓ qep b qStart qs w n hwWin
      (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ) H
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
      (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
    let ws := adapterWire S ℓ
    let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < ramTime c1_exec qTot nIO
    R₁.r ≤ 256 ∧
    relocTransducer1BitsTight R₁ ≤ 126500000 ∧
    R₁.initP.length ≤ 340 ∧
    R₁.handleP.length ≤ 91267 ∧
    R₁.finishP.length ≤ 114 ∧
    R₁.tInit + (∑ k : Fin 2, counts k * stepMax k) + R₁.tFin ≤ ramTime c1_exec qTot nIO ∧
    (∀ gq : (BhCliGA S ℓ).Domain,
      (BitCodec.encode gq).length ≤ n →
      stepFuel w R₁.tStep R₁.tStepK ws.game gq ≤ stepMax (bhQueryKind gq)) ∧
    (∃ (InvL : ℕ → (Fin 2 → ℕ) → RAMSnapshot R₁.r → Prop),
      (RAMPhaseHaltsStepAt W w R₁.initP R₁.tInit 0 H.w0.S_mem ansW memOK
        (fun _ snap₀ => InvL qTot counts snap₀)
        (RAMSnapshot.empty R₁.r) (BitCodec.encode ()) ∧
       RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) R₁.initP R₁.tInit ansW
        (RAMSnapshot.empty R₁.r) (BitCodec.encode ())) ∧
      (∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R₁.r) (gq : (BhCliGA S ℓ).Domain),
        InvL (m + 1) rem snap →
        0 < rem (bhQueryKind gq) →
        (BitCodec.encode gq).length ≤ n →
        let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
        let tH := stepFuel w R₁.tStep R₁.tStepK ws.game gq
        RAMPhaseHaltsStepAt W w R₁.handleP tH 1 H.w0.S_mem ansW memOK
          (fun out snap' =>
            out.length ≤ cliGameAnsBudget S ℓ qep gq ∧
            BitCodec.encode gq ++ out =
              BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
            InvL m rem' snap')
          snap (BitCodec.encode gq) ∧
        RAMPhaseCanonQueriesWhere W w (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq))
          R₁.handleP tH ansW snap (BitCodec.encode gq)) ∧
      (∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R₁.r) (bOut : Bool),
        InvL m rem snap →
        RAMPhaseHaltsStepAt W w R₁.finishP R₁.tFin 0 H.w0.S_mem ansW memOK
          (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail))
          snap (BitCodec.encode bOut) ∧
        RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) R₁.finishP R₁.tFin ansW
          snap (BitCodec.encode bOut))) ∧
    ∀ (A : CliGameAdversary S ℓ (BitVec 512)),
      CliGameAdversaryPerInstanceBounded A b qStart qs →
      AllQueriesFit n (cliGameAdversaryReassoc A) →
      IsQueryBoundP (cliGameAdversaryReassoc A)
        (fun t => (match t with | .inl _ => false | .inr _ => true) = true) qTot ∧
      (∀ k : Fin 2, IsQueryBoundP (cliGameAdversaryReassoc A)
        (fun t => (match t with | .inl _ => false | .inr gq => decide (bhQueryKind gq = k)) = true)
        (counts k)) ∧
      ∀ (X : UnreachedPqxdhPrimitives),
        CryptoWellFormedPrimitivesδ (modelPrims X realPEParams) →
        let MP := cliModelPrimsA ℓ (modelPrims X realPEParams)
        deqOnAnsPred (spec := BhG S ℓ)
          (fun q a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) q a ∧
            Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.BhAnsWordWFSat w S ℓ q a)
          (cliDslBA_hop1 S ℓ b qStart A)
          (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
            (R₁.evalKernel w RAMMacros.none ws (fun _ => cliGameAdversaryReassoc A) () qTot)) := by
  intro qDR qTot nIO c1_exec counts stepMax H R₁ W ansW ws memOK
  obtain ⟨hReloc, hLI, hLH, hLF, _⟩ :=
    cliHop1Transducer_relocBitsTight_le_tight S ℓ qep b qStart qs w n hwWin hS hℓ hW
  obtain ⟨hqSub2, hq192, _, _⟩ := qStart_and_width_bounds hwWin hℓ hW
  let hw0 := hwPos hwWin
  have hrR : R₁.r ≤ 256 := by show numRegs ≤ 256; unfold numRegs; decide
  obtain ⟨_, _, _, _, _, _, hFixFuel, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hHaltI, _, hHaltF⟩ := H.ok
  let P_base := compileRedB 35 w (hop1EMF ℓ w)
    (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0)
      (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc)
    (cliAdapterHop1PureSat S ℓ b qStart w hw0) H.w0.rc
  obtain ⟨hTimeLe, _, hStepFuelLe⟩ :=
    hop1_stepMax_and_time_bounds S ℓ qep b qStart qDR w n hwWin.1 P_base hFixFuel
  obtain ⟨hOps, _, _⟩ := cliAdapterHop1PureSat_static_bounds hS ℓ b hw0 hq192
  obtain ⟨_, _, hRemUpd, _, hHonestKernelEq⟩ :=
    AutoFlatlinkTwoKind.hop1_phaseOK_and_kernelEq S ℓ qep b qStart qs w n hwWin
      (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ) (cliAdapterHop1PureSat S ℓ b qStart w hw0)
      (Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched.hop1PureOpOK ℓ) hOps
      (hop1EMF_extOKOn ℓ w 35 hwWin.1 (by norm_num))
      (cliAdapterHop1PureSat_queriesIn_active S ℓ b qStart w hw0) H.w0 H.ok
  have hHandleFlat := cliHop1_handle_halts_canon_flat S ℓ qep b qStart qs w n hwWin hS hℓ hW
  let InvL : ℕ → (Fin 2 → ℕ) → RAMSnapshot R₁.r → Prop :=
    fun m rem snap => m ≤ qTot ∧ (∀ k, rem k ≤ counts k) ∧ memOK snap.touched ∧
      ∃ s, H.w0.InvN m rem snap s ∧ H.w0.Reach m s
  refine ⟨hrR, hReloc, hLI, hLH, hLF, hTimeLe, hStepFuelLe,
    ⟨InvL, ⟨?_, hHaltI.2⟩, ?_, ?_⟩, fun A hA hFitA => ?_⟩
  · exact ramPhaseHaltsStepAt_mono_mem_b3 (fun _ _ hm hp => ⟨le_rfl, fun _ => le_rfl, hm, hp⟩) hHaltI.1
  · intro m rem snap gq ⟨hqLe, hrem, hTch, s, hI, hR⟩ hpos hlen
    obtain ⟨hSH, hCH⟩ := hHandleFlat m rem snap s gq (Nat.lt_of_succ_le hqLe) hpos hrem hTch hI hR hlen
    exact ⟨ramPhaseHaltsStepAt_mono_mem_b3
      (fun _ _ hm ⟨hLenOut, hEnc, hp⟩ =>
        ⟨hLenOut, hEnc, Nat.le_of_succ_le hqLe, hRemUpd rem gq hrem, hm, hp⟩) hSH, hCH⟩
  · intro m rem snap bOut ⟨hqLe, hrem, hTch, s, hI, hR⟩
    exact hHaltF m rem snap s bOut hqLe hrem hTch hI hR
  · obtain ⟨hQTotA, hKindA⟩ := isQueryBoundP_cliGameAdversaryReassoc_counts S ℓ b qStart qs A hA
    refine ⟨aflIsQueryBoundP_mono_pred (fun q h => by cases q <;> simp [liftPred] at h ⊢) _ hQTotA,
      fun k => aflIsQueryBoundP_mono_pred (fun q h => by cases q <;> simp [liftPred] at h ⊢; exact h) _ (hKindA k),
      fun X hP => ?_⟩
    intro MP
    have hTreeEq := eqOnAnsPred_simMPrimAdv_of_restrictHonest S ℓ (modelPrims X realPEParams) hP
      (modelPrims_spqrOutBounded X realPEParams) (hHonestKernelEq A hA hFitA)
    have hEval := simulateQ_simMPrimAdv_cliAdapterHop1PureSat_eq S ℓ b hw0 hqSub2 MP A
    exact deqOnAnsPred.of_eqOnAnsPred
      ((congrArg (simulateQ (restrictAnsPred (bhGoodAns w S ℓ))) hEval).symm.trans hTreeEq)

end Stage1Bundle

/-! ## §3. Parametric & Concrete Flat 2-Stage CLI Clause-1 Closers (`D_cli_flat = 2 ^ 29`) -/

section Deliverable1CliClause1

/-- **Parametric Stage-1 Flat 2-Stage CLI Clause-1 Handshake Closer (`flatLink_cli_clause1_of_stage1`):**
links any native word-RAM CLI adversary `A` with any Stage-1 adapter `(B_A, R₁)` matching the
public `cliHop1_flatStage1_bundle` phase contract (`R₁.r ≤ 256`,
`relocTransducer1BitsTight R₁ ≤ D_r1_cap ≤ 206,000,000`, `totPhaseLen ≤ 200,000`,
`R₁.tInit + ∑ counts * stepMax + R₁.tFin ≤ ramTime c1_exec qTot nIO`), yielding
`KeyIndMPrimRAMWithin` at both `512 * D_A + (D_r1_cap + 330,652,040)` and
`ramLinkFactor * D_A + D_cli_flat` (`2 ^ 29`). -/
theorem flatLink_cli_clause1_of_stage1
    (S : Setup) (ℓ : ℕ) (hS : SetupFits32 S)
    (X : UnreachedPqxdhPrimitives)
    (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hqs : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (w n T_A D_A : ℕ) (hWin : RAMWordWindow w) (hnMin : cliWireMin ≤ n)
    (hW : RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n))
    (hFitsD : Fits w (ramLinkFactor * D_A + D_cli_flat))
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA_inst : CliGameAdversaryPerInstanceBounded A b qStart qs)
    (hA_ram : GameAdvRAMWithinBudget (BhCliGA S ℓ) w n (cliGameAnsBudget S ℓ qep) T_A
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) D_A
      (cliGameAdversaryReassoc A))
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hBh : TargetAdvPerInstanceBounded B_A b qStart qs)
    (hFitIOBA : AllGameQueriesFit (sessionIOBound ℓ qep n) B_A)
    (hFitKiBA : AllBhKiQueriesFit S ℓ n B_A)
    (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (D_r1_cap : ℕ) (hDr1Cap : D_r1_cap ≤ 206000000)
    (hRelocR1 : relocTransducer1BitsTight R₁ ≤ D_r1_cap)
    (hL1Tot : R₁.initP.length + R₁.handleP.length + R₁.finishP.length ≤ 200000)
    (S_mem : ℕ) (stepMax : Fin 2 → ℕ)
    (hTimeR1 :
      let qDR := ∑ k ∈ Finset.range qStart, qs k
      let qTot := b.q_total + qStart + qDR
      let nIO := sessionIOBound ℓ qep n
      let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
      let counts := bhKindCounts b qStart qDR
      R₁.tInit + (∑ k : Fin 2, counts k * stepMax k) + R₁.tFin ≤ ramTime c1_exec qTot nIO)
    (hStepFuel1 : ∀ gq : (BhCliGA S ℓ).Domain,
      (BitCodec.encode gq).length ≤ n →
      stepFuel w R₁.tStep R₁.tStepK (adapterWire S ℓ).game gq ≤ stepMax (bhQueryKind gq))
    (hPhases :
      let qDR := ∑ k ∈ Finset.range qStart, qs k
      let qTot := b.q_total + qStart + qDR
      let nIO := sessionIOBound ℓ qep n
      let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
      let counts := bhKindCounts b qStart qDR
      let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
      let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
        (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
      let ws := adapterWire S ℓ
      let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < ramTime c1_exec qTot nIO
      ∃ (InvL : ℕ → (Fin 2 → ℕ) → RAMSnapshot R₁.r → Prop),
        (RAMPhaseHaltsStepAt W w R₁.initP R₁.tInit 0 S_mem ansW memOK
          (fun _ snap₀ => InvL qTot counts snap₀)
          (RAMSnapshot.empty R₁.r) (BitCodec.encode ()) ∧
         RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) R₁.initP R₁.tInit ansW
          (RAMSnapshot.empty R₁.r) (BitCodec.encode ())) ∧
        (∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R₁.r) (gq : (BhCliGA S ℓ).Domain),
          InvL (m + 1) rem snap →
          0 < rem (bhQueryKind gq) →
          (BitCodec.encode gq).length ≤ n →
          let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
          let tH := stepFuel w R₁.tStep R₁.tStepK ws.game gq
          RAMPhaseHaltsStepAt W w R₁.handleP tH 1 S_mem ansW memOK
            (fun out snap' =>
              out.length ≤ cliGameAnsBudget S ℓ qep gq ∧
              BitCodec.encode gq ++ out =
                BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
              InvL m rem' snap')
            snap (BitCodec.encode gq) ∧
          RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO)
            R₁.handleP tH ansW snap (BitCodec.encode gq)) ∧
        (∀ (m : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot R₁.r) (bOut : Bool),
          InvL m rem snap →
          RAMPhaseHaltsStepAt W w R₁.finishP R₁.tFin 0 S_mem ansW memOK
            (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail))
            snap (BitCodec.encode bOut) ∧
          RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) R₁.finishP R₁.tFin ansW
            snap (BitCodec.encode bOut)))
    (hDeqBA :
      let P := modelPrims X realPEParams
      let MP := cliModelPrimsA ℓ P
      let qTot := b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k
      deqOnAnsPred (spec := BhG S ℓ)
        (fun q a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) q a ∧
          Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.BhAnsWordWFSat w S ℓ q a)
        B_A
        (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
          (R₁.evalKernel w RAMMacros.none (adapterWire S ℓ)
            (fun _ => cliGameAdversaryReassoc A) () qTot))) :
    let P := modelPrims X realPEParams
    let MP := cliModelPrimsA ℓ P
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let b_ki := keyIndReductionBudget S qStart b
    let T_ki := cliTimeKi S ℓ qep b qStart qs T_A n
    let cAdvK := cliAdvKMPrimCap S ℓ qep b qStart qs
    let Re := redsHalted (Pt := X25519Pt) S ℓ P realPEParams.C realPEParams.Q.K qep
      x25519DecT x25519EncT b qStart qDR qInst
    ∃ (T_exec c_exec W_exec : ℕ) (advK_ram : BoundedAdv (KeyIndAdversary S) b_ki),
      T_exec + 64 * c_exec + 12 * W_exec ≤ T_ki ∧
      c_exec ≤ cAdvK ∧
      KeyIndMPrimRAMWithinWords ℓ S MP w n T_exec (512 * D_A + (D_r1_cap + 330652040)) b_ki.q_total
        c_exec W_exec advK_ram.1.run ∧
      KeyIndMPrimRAMWithin ℓ X25519Pt S MP w n T_ki (512 * D_A + (D_r1_cap + 330652040)) b_ki.q_total
        cAdvK advK_ram.1.run ∧
      KeyIndMPrimRAMWithinWords ℓ S MP w n T_exec (ramLinkFactor * D_A + D_cli_flat) b_ki.q_total
        c_exec W_exec advK_ram.1.run ∧
      KeyIndMPrimRAMWithin ℓ X25519Pt S MP w n T_ki (ramLinkFactor * D_A + D_cli_flat) b_ki.q_total
        cAdvK advK_ram.1.run ∧
      deqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)
        (Re.kindRed.eval (fun _ => B_A) ()) advK_ram.1.run ∧
      KeyInd1KeyRealAdvantage S P ⟨Re.kindRed.eval (fun _ => B_A) ()⟩ =
        KeyInd1KeyRealAdvantage S P advK_ram.1 ∧
      KeyInd1KeyRealAdvantage S P ⟨Re.kindRed.eval (fun _ => B_A) ()⟩ ≤
        InSecKeyInd1KeyRealMPrim ℓ X25519Pt S MP w n T_ki (512 * D_A + (D_r1_cap + 330652040))
          b_ki cAdvK ∧
      KeyInd1KeyRealAdvantage S P ⟨Re.kindRed.eval (fun _ => B_A) ()⟩ ≤
        InSecKeyInd1KeyRealMPrim ℓ X25519Pt S MP w n T_ki (ramLinkFactor * D_A + D_cli_flat)
          b_ki cAdvK ∧
      KeyIndMPrimSharedRoWitness ℓ S MP w n T_ki (ramLinkFactor * D_A + D_cli_flat)
        b_ki cAdvK advK_ram := by
  intro P MP qDR qInst b_ki T_ki cAdvK Re
  let nAns := sessionGameAnsBound ℓ qep n
  let nIO := sessionIOBound ℓ qep n
  let qTot := b.q_total + qStart + qDR
  let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
  let counts := bhKindCounts b qStart qDR
  let ws := adapterWire S ℓ
  let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
    (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
  have hPt : ∀ p : X25519Pt, (BitCodec.encode p).length ≤ 512 := by
    obtain ⟨k, hk, hEq⟩ := x25519Pt_fixed_width; intro p; rw [hEq p]; exact hk
  have ⟨hw64, hw192⟩ := hWin
  have hSpqr := modelPrims_spqrOutBounded X realPEParams
  have hSG := realSessionGroupAndKemOK hℓ
  have hW_model := cliRAMWidthOK_model_of_addrBudget S ℓ qep b qStart qs w T_A n hW
  have hW_adapt := cli_ramWidthOK_adapt_b3 hW
  have hW_kind := gs_model_ramWidthOK_kind hW_model
  -- Unpack adversary `A`
  obtain ⟨⟨Sp_A, r_A, p_A, dOut_A, hProgBits, hCompA⟩, hFitA⟩ := hA_ram
  obtain ⟨hHaltsA, hCanonA, hEqA⟩ := hCompA () (by simp)
  -- Stage 1: build `S1 : FB3AStage1Spec` and zero-MPrim `hMpR1` directly from `hPhases`
  obtain ⟨InvL, ⟨hR1I_s, hR1I_c⟩, hR1H_sc, hR1F_sc⟩ := hPhases
  have hToFb3a : ∀ rawLen bs, hop1OnlyBhQBufOK S ℓ nIO rawLen bs →
      fb3aStage1QBufOK (Pt := X25519Pt) S ℓ nIO rawLen bs := fun _ _ ⟨hLen, bq, hBs⟩ => by
    rw [hBs]; exact ⟨hLen, bq, rfl⟩
  have hToNoFalse : ∀ rawLen bs, hop1OnlyBhQBufOK S ℓ nIO rawLen bs →
      (match bs with | false :: _ => False | _ => True) := fun _ _ ⟨_, _, hBs⟩ => by rw [hBs]; trivial
  let S1 : FB3AStage1Spec S ℓ X25519Pt w n (cliGameAnsBudget S ℓ qep) nIO qTot (ramTime c1_exec qTot nIO) ws R₁ :=
    { K := 2, kindOf := bhQueryKind, counts := counts, stepMax := stepMax
      qInit := 0, qKind := fun _ => 1, qFin := 0, Inv_loop := InvL, Inv_honest := InvL
      hEncQ := fun _ => rfl, hInEnc := rfl, hAOutEnc := fun _ => rfl, hOutDec := fun _ => rfl
      hStepLe := hStepFuel1
      hInitHalts := fun o ho => by
        obtain ⟨out, c, rfl, ht, hq, _, hMem, hInv⟩ := ramPhaseHaltsAt_of_stepAt hR1I_s o ho
        exact ⟨out, c, rfl, ht, hq, hMem, hInv⟩
      hInitCanon := gs_ramPhaseCanonQueriesWhere_mono hToFb3a hR1I_c
      hHandle := fun qRem' rem snap gq hInv hpos hlen => by
        obtain ⟨hSH, hCH⟩ := hR1H_sc qRem' rem snap gq hInv hpos hlen
        refine ⟨fun o ho => ?_, gs_ramPhaseCanonQueriesWhere_mono hToFb3a hCH⟩
        obtain ⟨out, c, rfl, ht, hq, _, hMem, hLenCli, hEnc, hInv'⟩ := ramPhaseHaltsAt_of_stepAt hSH o ho
        exact ⟨out, c, rfl, ht, hq, hMem, hEnc, hLenCli, hInv'⟩
      hFin := fun qRem rem snap bOut hInv => by
        obtain ⟨hFH, hFC⟩ := hR1F_sc qRem rem snap bOut hInv
        refine ⟨fun o ho => ?_, gs_ramPhaseCanonQueriesWhere_mono hToFb3a hFC⟩
        obtain ⟨out, c, rfl, ht, hq, _, hMem, hDec⟩ := ramPhaseHaltsAt_of_stepAt hFH o ho
        exact ⟨out, c, rfl, ht, hq, hMem, hDec⟩
      hInitHonest := fun p₀ hp₀ =>
        evalRAMPhase_supportHonest_of_stepAt_b3 fb3aHonestW_imp_shortAnsAt hR1I_s p₀ hp₀
      hHandleHonest := fun qRem' rem snap gq hInv hpos hlen p hp => by
        obtain ⟨hLenOut, hEnc, hInv'⟩ :=
          evalRAMPhase_supportHonest_of_stepAt_b3 fb3aHonestW_imp_shortAnsAt
            (hR1H_sc qRem' rem snap gq hInv hpos hlen).1 p hp
        exact ⟨hEnc, hLenOut, hInv'⟩ }
  obtain ⟨hTotA, hKindA⟩ := isQueryBoundP_cliGameAdversaryReassoc_counts S ℓ b qStart qs A hA_inst
  obtain ⟨hMpR1, _⟩ := isQueryBoundP_evalKernel_of_hop1Phases S ℓ w n nIO qTot c1_exec S_mem
    R₁ counts InvL hR1I_s hR1I_c
    (fun m rem snap gq hInv hpos hlen =>
      let ⟨hSH, hCH⟩ := hR1H_sc m rem snap gq hInv hpos hlen
      ⟨ramPhaseHaltsStepAt_mono le_rfl le_rfl (fun _ h => h) (fun _ _ h => h.2.2) hSH, hCH⟩)
    (fun m rem snap bOut hInv =>
      let ⟨hFH, hFC⟩ := hR1F_sc m rem snap bOut hInv
      ⟨ramPhaseHaltsStepAt_mono le_rfl le_rfl (fun _ h => h) (fun _ _ _ => trivial) hFH, hFC⟩)
    (cliGameAdversaryReassoc A) hFitA hKindA
  -- Stage 2: `haltedKindWideTransducer` + `relocTransducer1BitsTight ≤ 330.452M` + `KindChain`/`KindObs`
  let twoOps := compTwoOpsInst ℓ X25519Pt w hWin
  let qcs := compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin lawful_x25519Pt
    x25519Pt_fixed_width
  have hObl := @kindP6Obligations_spec17 X25519Pt _ _ _ _ _ S ℓ MP qep w n hWin b qStart qs
    lawful_x25519Pt x25519Pt_fixed_width hS hW_kind hSG.plain_bound
  let res2 := haltedKindResidualWide17_of_obligations S ℓ MP qep w n hWin b qStart qs twoOps
    lawful_x25519Pt x25519Pt_fixed_width hS hW_kind hObl
  have hrc2 := haltedKindResidualWide17_of_obligations_rc S ℓ MP qep w n hWin b qStart qs twoOps
    lawful_x25519Pt x25519Pt_fixed_width hS hW_kind hObl
  let R₂ := haltedKindWideTransducer S ℓ MP qep w n hWin b qStart qs twoOps qcs res2
  obtain ⟨S_R2, T_R2_tot, c2_exec, W_R2_tot, hr₂, hSR2, hc2Le, hBudR2, hChain0, hObs0, hB2⟩ :=
    haltedKindWideTransducer_bundle S ℓ lawful_x25519Pt x25519Pt_fixed_width hS P
      realPEParams.C realPEParams.Q.K qep x25519DecT x25519EncT
      CryptoGames.RFC7748.x25519Dh CryptoGames.RFC7748.x25519EncPt
      CryptoGames.RFC7748.x25519Delta hP hSpqr hSG b qStart qs hqs w n hWin
      (by unfold cliWireMin at hnMin; exact hnMin) hW_kind qcs res2
  obtain ⟨hRelocR2, hL2Tot, _, _, _, _, _, _⟩ :=
    haltedKindWideTransducer_relocBitsTight_le S ℓ MP qep w n hWin lawful_x25519Pt
      x25519Pt_fixed_width b qStart qs hW_kind res2 hrc2
  -- Geometry & numeric side conditions
  have hPow := gs_bankSz_mul_16 hw64
  have hNIOLt : 16 * nIO + 16 < bankSz w :=
    gs_model_nIO_lt_bankSz S ℓ qep b qStart qs w (cliTimeAdapted S ℓ qep b qStart qs T_A n) n hw64 hW_model
  have hnLeAns : n ≤ nAns := by dsimp [nAns, sessionGameAnsBound]; omega
  have hnAnsLeIO : nAns ≤ nIO := by dsimp [nIO, nAns, sessionIOBound]; omega
  let slotWords : ℕ := max (wordsFor w (nIO + nAns) + 1) 4
  have hSlotFit : 8 * slotWords ≤ bankSz w := by
    have hW1 : wordsFor w (nIO + nAns) ≤ nIO + nAns := wordsFor_le_self w (nIO + nAns)
    have hBank64 : 32 ≤ bankSz w := by
      have : 2 ^ 60 ≤ bankSz w := by unfold bankSz; bound_solve
      omega
    dsimp only [slotWords]; clear * - hW1 hBank64 hNIOLt hnAnsLeIO; omega
  let G_geom : FB3AGeom w slotWords := ⟨hw64, hw192, le_max_right _ _, hSlotFit⟩
  have hSR1Le : ramTime c1_exec qTot nIO ≤ bankSz w := cli_sr1_le_bankSz_b3 hw64 hW_adapt
  have hSR2Le : S_R2 ≤ bankSz w := gs_model_sr2_le_bankSz hw64 hW_kind hSR2
  let P_fb : FB3AParams :=
    { w := w, slotWords := slotWords, n_ki := n, n0 := n, nAns0 := nAns, nIO := nIO, nAns1 := nAns
      qFuel1 := qTot, c_R1_cap := c1_exec, c_R2_cap := c2_exec
      q_ro_cap := min b_ki.q_ro b_ki.q_total, q_send_cap := min S.N_send_tot b_ki.q_total
      q_recv_cap := min S.N_recv_tot b_ki.q_total, q_on_cap := min b_ki.q_on b_ki.q_total
      q_tot_cap := b_ki.q_total, qTot_bh_cap := qTot
      cnt0_cap := bhKindCounts b qStart qDR 0, cnt1_cap := bhKindCounts b qStart qDR 1
      r_A := r_A, p_A := p_A, R₁ := R₁, hr₁ := hr₁, R₂ := R₂, hr₂ := hr₂ }
  let tR1_sum := R₁.tInit + (∑ k : Fin S1.K, S1.counts k * S1.stepMax k) + R₁.tFin
  let T_exec := T_A + fb3aStepGlueA n nAns w * qTot + 2 * tR1_sum +
    fb3aStepGlueR1Mp * c1_exec + fb3aStepGlueBh nIO nAns * qTot +
    22 * nIO + 2 * T_R2_tot + 12 * c2_exec + 140 * b_ki.q_total + 450
  have hT_sl : T_exec + 64 * (c1_exec + c2_exec) + 12 * (4096 * c1_exec + W_R2_tot) ≤ T_ki :=
    fb3aTimeSlack_le_cliTimeKi S ℓ qep b qStart qs w n T_A tR1_sum T_R2_tot c2_exec W_R2_tot
      hw192 hTimeR1 hBudR2
  have hTLe : T_exec ≤ T_ki := by clear * - hT_sl; omega
  have hcLe : c1_exec + c2_exec ≤ cAdvK := by
    have h2 : c2_exec ≤ modelAdvKMPrimCap S ℓ qep b qStart qs := le_trans hc2Le (Nat.min_le_left _ _)
    unfold cAdvK cliAdvKMPrimCap; dsimp only [c1_exec, qDR] at *; clear * - h2; omega
  have hBh' : BhTargetAdvPerInstanceBounded S B_A b qStart qs :=
    ⟨hBh.1, hBh.2.1, hBh.2.2.1, hBh.2.2.2.1, hBh.2.2.2.2.1,
     hBh.2.2.2.2.2.1, hBh.2.2.2.2.2.2.1, hBh.2.2.2.2.2.2.2.1, hBh.2.2.2.2.2.2.2.2⟩
  obtain ⟨hBhTot, hBhK0, hBhK1⟩ := gs_bhTargetAdvPerInstanceBounded_to_flat hBh'
  obtain ⟨oa_resamp, hQB_res, hFit_res, hEq_res, hDeqRe⟩ := hB2 B_A hBh' hFitIOBA hFitKiBA
  have hCaps5_init := fb3aCapsFiveOK_of_resamp b_ki n c2_exec oa_resamp
    (simulateQ (simMPrimAdv ℓ X25519Pt MP (keyIndSpec S))
      (R₂.evalKernel w RAMMacros.none (CryptoVerification.E2E.RAM.kindWire S ℓ X25519Pt)
        (fun _ => B_A) () qTot))
    hQB_res hFit_res hEq_res
  have hDecEncG : ∀ gq : (BhCliGA S ℓ).Domain,
      1 ≤ (BitCodec.encode gq).length ∧ BitCodec.decode (BitCodec.encode gq) = some (gq, []) := fun gq =>
    ⟨by rcases gq with a | b
        · change 1 ≤ (false :: BitCodec.encode a).length; simp
        · change 1 ≤ (true :: BitCodec.encode b).length; simp,
     by simpa using lawful_bhCliGA_domain S ℓ gq []⟩
  have hLenA : p_A.length < 2 ^ w := by
    have h1 := gs_ramProgram_len_le_bits p_A
    unfold Fits ramLinkFactor D_cli_flat at hFitsD; clear * - h1 hProgBits hFitsD; omega
  change R₂.initP.length + R₂.handleP.length + R₂.finishP.length ≤ 600203 at hL2Tot
  have hPCImm : 28 * (R₁.initP.length + R₁.handleP.length + R₁.finishP.length +
      R₂.initP.length + R₂.handleP.length + R₂.finishP.length) + 12 * D_A + 2000 < immCapC := by
    have hPow192 : 2 ^ w ≤ 2 ^ 192 := by bound_solve
    unfold Fits ramLinkFactor D_cli_flat at hFitsD; unfold immCapC
    clear * - hL1Tot hL2Tot hFitsD hPow192; omega
  change relocTransducer1BitsTight R₂ ≤ 330452040 at hRelocR2
  have hRawLeFlat : 512 * D_A + (D_r1_cap + 330652040) ≤ ramLinkFactor * D_A + D_cli_flat := by
    unfold ramLinkFactor D_cli_flat; clear * - hDr1Cap; omega
  obtain ⟨advK_ram, hAdvK_words_raw, hAdvK_mprim_raw, hDeqKernel, hShared_raw⟩ :=
    flatBank3Abort_keyInd_link_slack_sharedRo (D_A := D_A) (D_B := 512 * D_A + (D_r1_cap + 330652040))
      P_fb G_geom hPt MP hP hSpqr b_ki
      (cliGameAnsBudget S ℓ qep) (cliGameAnsBudget_le_sessionGameAnsBound S ℓ qep n)
      (adapterWire S ℓ) (ramTime c1_exec qTot nIO) S_R2
      hSR1Le hSR2Le S1 (shortAnsNonemptyAt_hop1 S ℓ P hP hSpqr) hDecEncG
      (le_trans (Nat.le_add_right _ _) hProgBits) hPCImm (by dsimp only [P_fb]; clear * - hRelocR1 hRelocR2; omega) hLenA
      ⟨by dsimp only [P_fb]; omega, by dsimp only [P_fb]; omega, by dsimp only [P_fb]; omega⟩
      ⟨by dsimp only [P_fb]; omega, by dsimp only [P_fb]; omega, by dsimp only [P_fb]; omega⟩
      (by dsimp only [P_fb]; omega) (by dsimp only [P_fb]; omega) (by dsimp only [P_fb]; omega)
      (fun gq => bhAnsBudgetTight_le_sessionGameAnsBound S ℓ qep n gq)
      (le_trans (Nat.add_le_add_right (wordsFor_mono w (by dsimp only [P_fb]; omega)) 1) (le_max_left _ _))
      (le_max_left _ _) (cli_capsFit_b3 S ℓ qep b qStart qs w n c2_exec hw64 hSR1Le hW_kind hc2Le)
      ⟨Nat.min_le_left _ _, Nat.min_le_left _ _, Nat.min_le_left _ _, le_rfl, Nat.min_le_left _ _⟩
      dOut_A hTLe hcLe hChain0 hObs0 (mprimMinBudget ℓ) (fun _ => Nat.min_le_right _ _)
      (mprimMinBudget_shortAnsAt ℓ X25519Pt hPt MP hP hSpqr)
      (haltedKindWideTransducer_noHkdf S ℓ MP qep w n hWin b qStart qs hW_kind qcs res2)
      (gs_ramPhaseCanonQueriesWhere_mono hToNoFalse hR1I_c)
      (fun qRem' rem snap gq hInv hpos hlen =>
        gs_ramPhaseCanonQueriesWhere_mono hToNoFalse (hR1H_sc qRem' rem snap gq hInv hpos hlen).2)
      (fun qRem rem snap bOut hInv =>
        gs_ramPhaseCanonQueriesWhere_mono hToNoFalse (hR1F_sc qRem rem snap bOut hInv).2)
      (cliGameAdversaryReassoc A) hHaltsA hCanonA hEqA hTotA hKindA hFitA hMpR1
      B_A hDeqBA
      (aflIsQueryBoundP_mono_pred (fun q h => by cases q <;> simp [liftPred, SignalPqxdh.isGameQuery] at h ⊢) _ hBhTot)
      hBhK1 hBhK0 hFitIOBA hCaps5_init le_rfl
  have hDeqTotal : deqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)
      (Re.kindRed.eval (fun _ => B_A) ()) advK_ram.1.run :=
    hDeqRe.trans ((deqOnAnsAt.of_eqOnAnsAt hEq_res).trans hDeqKernel)
  have hAdvEq := keyInd1KeyReal_advantage_eq_of_deqOnAnsAt hP hDeqTotal
  have hAdvK_mprim_flat := keyIndMPrimRAMWithin_mono_D hRawLeFlat hAdvK_mprim_raw
  exact ⟨T_exec, c1_exec + c2_exec, 4096 * c1_exec + W_R2_tot, advK_ram,
    hT_sl, hcLe, hAdvK_words_raw, hAdvK_mprim_raw,
    keyIndMPrimRAMWithinWords_mono_D hRawLeFlat hAdvK_words_raw, hAdvK_mprim_flat,
    hDeqTotal, hAdvEq,
    hAdvEq.le.trans (le_inSecKeyInd1KeyRealMPrim (MP := MP) advK_ram hAdvK_mprim_raw),
    hAdvEq.le.trans (le_inSecKeyInd1KeyRealMPrim (MP := MP) advK_ram hAdvK_mprim_flat),
    keyIndMPrimSharedRoWitness_mono_D hRawLeFlat hShared_raw⟩

/-- **Deliverable 1 (Shared-RO Headline Bundle) — Flat 2-Stage CLI Clause-1 Handshake Bound:**
exposes `KeyIndMPrimRAMWithin`, `deqOnAnsAt`, and pre-simulation `KeyIndMPrimSharedRoWitness` at
`ramLinkFactor * D_A + D_cli_flat` (`2 ^ 29`) for `CliHeadlineClosed`. -/
theorem flatLink_cli_clause1_keyInd_raw_sharedRo
    (S : Setup) (ℓ : ℕ) (hS : SetupFits32 S)
    (X : UnreachedPqxdhPrimitives)
    (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hqs : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (w n T_A D_A : ℕ) (hWin : RAMWordWindow w) (hnMin : cliWireMin ≤ n)
    (hW : RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n))
    (hFitsD : Fits w (ramLinkFactor * D_A + D_cli_flat))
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
    let T_ki := cliTimeKi S ℓ qep b qStart qs T_A n
    let cAdvK := cliAdvKMPrimCap S ℓ qep b qStart qs
    let Re := redsHalted (Pt := X25519Pt) S ℓ P realPEParams.C realPEParams.Q.K qep
      x25519DecT x25519EncT b qStart qDR qInst
    ∃ (advK_ram : BoundedAdv (KeyIndAdversary S) b_ki),
      KeyIndMPrimRAMWithin ℓ X25519Pt S MP w n T_ki (ramLinkFactor * D_A + D_cli_flat) b_ki.q_total
        cAdvK advK_ram.1.run ∧
      deqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)
        (Re.kindRed.eval (fun _ => cliDslBA_hop1 S ℓ b qStart A) ()) advK_ram.1.run ∧
      KeyIndMPrimSharedRoWitness ℓ S MP w n T_ki (ramLinkFactor * D_A + D_cli_flat)
        b_ki cAdvK advK_ram := by
  have hW_adapt := cli_ramWidthOK_adapt_b3 hW
  let H1 := cliHop1PhaseResidual_of_ramWidthOK S ℓ qep b qStart qs w n hWin hS hℓ hW_adapt
  let R₁ := cliHop1Transducer S ℓ qep b qStart qs w n hWin
    (cliHop1QueryCodecSpecTotal S ℓ w hWin hℓ) H1
  obtain ⟨hr₁, hRelocR1, hL1I, hL1H, hL1F, hTimeR1, hStepFuel1, ⟨InvL, hI, hH, hF⟩, hBundleA⟩ :=
    cliHop1_flatStage1_bundle S ℓ qep b qStart qs w n hWin hS hℓ hW_adapt
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    (cliDslBA_hop1_perInstanceQueryBounds S ℓ A b qStart qs hA_inst).2
  have hKM2Only : ∀ (k : Fin 2) rawLen bs,
      hop1KindMatchQBufOK S ℓ (sessionIOBound ℓ qep n) k rawLen bs →
      hop1OnlyBhQBufOK S ℓ (sessionIOBound ℓ qep n) rawLen bs := fun _ _ _ ⟨bq, _, hL, hRL, hBs⟩ =>
    ⟨by omega, bq, hBs⟩
  obtain ⟨_, _, _, advK_ram, _, _, _, _, _, hMprim, hDeq, _, _, _, hShared⟩ :=
    flatLink_cli_clause1_of_stage1 S ℓ hS X hP qep hℓ b qStart qs hqs w n T_A D_A hWin hnMin
      hW hFitsD A hA_inst hA_ram (cliDslBA_hop1 S ℓ b qStart A)
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      (cliDslBA_hop1_allQueriesFit S ℓ qep n b qStart A hA_ram.2).1
      (allBhKiQueriesFit_cliDslBA_hop1 S ℓ qep n b qStart A hA_ram.2)
      R₁ hr₁ 126500000 (by decide) hRelocR1 (by dsimp only [R₁, H1]; omega) H1.w0.S_mem
      (hop1StepMax w S ℓ b qStart (sessionIOBound ℓ qep n)) hTimeR1 hStepFuel1
      ⟨InvL, hI, fun m rem snap gq hInv hpos hlen =>
        let ⟨hSH, hCH⟩ := hH m rem snap gq hInv hpos hlen
        ⟨hSH, gs_ramPhaseCanonQueriesWhere_mono (hKM2Only (bhQueryKind gq)) hCH⟩, hF⟩
      ((hBundleA A hA_inst hA_ram.2).2.2 X hP)
  exact ⟨advK_ram, hMprim, hDeq, hShared⟩

end Deliverable1CliClause1

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstBank3
