/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.PhaseFromSpec
import Computational.Proofs.WordRAM.Form1.PhaseOKHalts
import Computational.Proofs.WordRAM.Form1.PqTagCapAuth

/-!
# `PQ-AU-RES-mk` (`#8`) & `PQ-AU-RES-int` (`#10`) Resource & Query-Cap Closers (`AuthMkIntRes`)

Untrusted proof module (`std3` axioms only; zero `sorry`/`admit`/`axiom`/`native_decide`).

Closes the single-stage `Auth` resource/execution (`chain_halts` + `honestResp`) and `queryCaps`
obligations for **`Auth.msgk` (`#8`)** and **`Auth.int` (`#10`)**:

1. **Conjoined-Guard (`P ∧ Ans`) Phase Halting, `< canonSpace` Touched, & `evalKernel` Bridges (§1):**
   Proves `guardRun_and` (`guardRun I (P ∧ A) oa = guardRun I P (guardRun I A oa)`) and
   `wireEvalA_and`, upgrading `PhaseOKG ... Ans` and `KernelSim1 ... Ans` directly to
   `GuardedQueriesWithin I (P ∧ Ans) Q_dom` without modifying `Ans` in `compFitsW` or `PhaseOKG`.
   This resolves the `.spqrInitSend` → `firstMsgADE` → `.aeadEnc` budget chain at `authAnsCap = 2 ^ 23`
    cleanly (along `ShortAnsAt pqChalAnsBudget`, `.spqrInitSend (32B, 32B)` has budget `263,320` bits,
   keeping `pqMsg ≤ 29,258`B, `ad ≤ 180,000`B, and `pqPrimAnsBudget (.aeadEnc ...) < 6.8e6 ≤ 2 ^ 23`).
2. **`AuShortPTag` / `AuMkShortDom` / `AuHmShortDom` & `ShortAnsAt` / Honest Answer Bridges (§2):**
   Discharges `ShortAnsAt pqChalAnsBudget → nativeAnsAG ... (auPrf*CapG authAnsCap)` via
   `PqQuerySerG.auPrf{Mk,Hmac}CapG_of_shortAnsAt`, plus `mkAnsHonest_shortAnsAt`,
   `intAnsHonest_shortAnsAt`, and `unitInHonest` `authNIO` input bounds.
3. **Per-Phase Executed-Query Bounds (`pqCanonQFix` / `pqCanonQKind`) on `canonAuMkR` & `canonAuHmR` (§3):**
   Bounds syntactic `.queries (fun _ => 1) (fun _ => 0)` on `init` (`0`), `finish` (`≤ pqCanonQFix`),
   and online `handle` (`kk = 0`, `≤ pqCanonQKind 0`), and proves `0` queries (`GuardedQueriesWithin ... 0`)
   on offline `handle` (`kk = 1`, `.roQuery` and `.roRootQuery` AVL shadow arms).
4. **Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130`) Non-Vacuity Witnesses (§4).**
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits OracleRAMTransducer RAMCfg RAMMacros
  RAMProgram RAMSnapshot ShortAnsAt TransducerWireSpec ansBudgetSum evalRAMPhase ramLoad ramRunPhase
  restrictAnsAt specAnsAt wordsFor)
open _root_.ReductionDsl (Comp CostedReduction Env Expr GameCodec Iface Ops PB Sig Ty Var
  pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary AuthQuery BoundedAdv Bytes QueryBudget Setup authSpec
  prfHmacSpec prfMsgKeysSpec primSpec)
open _root_.SignalPqxdh.NativeCodecs (enc)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec hmacPrfOracle msgKeyPrfOracle pqPrfHmacIface
  pqPrfMkIface)
open _root_.SignalPqxdh.Security (authKindCounts stepCostBudgetRAM stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (authGame intWire mkWire)
open Computational.Proofs.WordRAM.RamLib.Run (obind_pure_some)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred FrameDiscipline ansGuard gsupp guardRun
  numRegs wireEval wireEvalA wireSpec)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut ramLoad_pc)
open Computational.Proofs.WordRAM.Compile.Simulation (map_some_inj wireRedR)
open Computational.Proofs.WordRAM.Compile.StatefulChal (implA unguard_compose)
open Computational.Proofs.WordRAM.Compile.Transducer (blockSpec_supp obind_map_det)
open Computational.Proofs.WordRAM.Compile.CompileSim (AnswersInQ GuardedQueriesWithin PhaseOKG
  WireQueriesWithin compQFit compileRedB run_simulateQ_ansGuard_inl run_simulateQ_ansGuard_inr
  simulateQ_ansGuard_run_q wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso simulateQ_evalKernel_transport)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqPrfHmacAnsBridge pqPrfMkAnsBridge)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len encode_nat_len_le
  shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (implWhere specWhere supportWhere
  supportWhere_eq_support_simulateQ supportWhere_mono)
open Computational.Proofs.WordRAM.Form1.PhaseFromSpec (haltCfg ramRunPhase_sim_eq)
open Computational.Proofs.WordRAM.Form1.PhaseOKHalts (mem_support_sim_map_some
  none_mem_support_sim_map phase3_sim_halts)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (WireSec)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths ansBridgeReSamp canonAuthPTag
  canonPrfHmacC canonPrfHmacC_queries canonPrfHmacR canonPrfMkC canonPrfMkC_queries canonPrfMkR
  pqPrfHmacWireSecW pqPrfMkWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (CanonDom1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuHmR canonAuMkR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auPrfHmacCapG auPrfHmacCapG_of_shortAnsAt
  auPrfMkCapG auPrfMkCapG_of_shortAnsAt isVarAuthPTag nativeAnsAG pqECNatPrfHmacG pqECNatPrfMkG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap canonAuHmNatRC
  canonAuMkNatRC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded IntAnsHonest
  MkAnsHonest RAMPhaseHaltsAt UnboundedAuthSide UnitInHonest authNIO intChalPreds liftChalPred
  mkChalPreds pqChalAnsBudget pqPrimAnsBudget supportHonest)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQFix pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (evalRAMPhase_honest_of_where
  ramPhaseHaltsAt_of_where)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (RightQueriesWithin
  answersInQ_implWhere evalRAMPhase_honest_wireIso guardedQueriesWithin_of_compOK_eq
  ramPhaseHaltsAt_wireIso ramRunPhase_where_queries_le rightQueriesWithin_map_iff
  rightQueriesWithin_query_inl rightQueriesWithin_query_inr rightQueriesWithin_simulateQ_of_guarded
  shortAnsAt_wireIso_iff simulateQ_of_compOK_eq_q touched_card_le_of_lt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes (queries_unit_le_cost wirePred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (primAnsHonest_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves (auHmJ auHmWS auMkJ auMkWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (supportWhere_sub_ans_of_guardedQueriesWithin
  wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (AuthIntQC AuthMkQC
  canonAuthHeadlineFuels canonAuthHeadlineReds)

/-! ## 1. Conjoined-Guard (`P ∧ Ans`) Phase Halting, `< canonSpace` Touched, & `evalKernel` Bridges -/

section GuardAndBridge

open Classical

variable {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}

private theorem guardRun_pure_none {I : Iface S₀ T} (P : AnsPred I) {α : Type} :
    guardRun I P (pure none : OracleComp (unifSpec + wireSpec I) (Option α)) = pure none := by
  unfold guardRun
  simp

private theorem guardRun_inl {I : Iface S₀ T} (B : AnsPred I) {α : Type} (u : unifSpec.Domain)
    (mx : (unifSpec + wireSpec I).Range (.inl u) → OracleComp (unifSpec + wireSpec I) (Option α)) :
    guardRun I B (liftM ((unifSpec + wireSpec I).query (.inl u)) >>= mx) =
      liftM ((unifSpec + wireSpec I).query (.inl u)) >>= fun v => guardRun I B (mx v) := by
  unfold guardRun
  rw [run_simulateQ_ansGuard_inl, bind_assoc]

private theorem guardRun_inr {I : Iface S₀ T} (B : AnsPred I) {α : Type} (g : I.Tag)
    (x : (I.dom g).denote)
    (mx : (unifSpec + wireSpec I).Range (.inr ⟨g, x⟩) →
      OracleComp (unifSpec + wireSpec I) (Option α)) :
    guardRun I B (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩)) >>= mx) =
      liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩)) >>= fun y =>
        if B g x y then guardRun I B (mx y) else pure none := by
  unfold guardRun
  rw [run_simulateQ_ansGuard_inr, bind_assoc]
  refine bind_congr fun y => ?_
  by_cases hy : B g x y <;> simp [hy]

/-- Conjoining two answer guards equals running them sequentially (`guardRun I P ∘ guardRun I A`). -/
theorem guardRun_and (I : Iface S₀ T) (P A : AnsPred I) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) (Option α)) :
    guardRun I (fun g x y => P g x y ∧ A g x y) oa = guardRun I P (guardRun I A oa) := by
  induction oa using OracleComp.inductionOn with
  | pure o =>
      cases o <;> simp [guardRun]
  | query_bind t mx ih =>
      rcases t with u | ⟨g, x⟩
      · rw [guardRun_inl, guardRun_inl, guardRun_inl]
        exact bind_congr ih
      · rw [guardRun_inr, guardRun_inr, guardRun_inr]
        refine bind_congr fun y => ?_
        by_cases hP : P g x y <;> by_cases hA : A g x y
        · simp [hP, hA, ih y]
        · simp only [hP, hA, and_false, ↓reduceIte, guardRun_pure_none]
        · simp [hP, hA]
        · simp [hP, hA]

/-- `Option.map f` commutes with `guardRun`. -/
theorem map_option_guardRun (I : Iface S₀ T) (P : AnsPred I) {α β : Type} (f : α → β)
    (oa : OracleComp (unifSpec + wireSpec I) (Option α)) :
    Option.map f <$> guardRun I P oa = guardRun I P (Option.map f <$> oa) := by
  induction oa using OracleComp.inductionOn with
  | pure o =>
      cases o <;> simp [guardRun]
  | query_bind t mx ih =>
      rcases t with u | ⟨g, x⟩
      · rw [map_bind, guardRun_inl, guardRun_inl, map_bind]
        exact bind_congr ih
      · rw [map_bind, guardRun_inr, guardRun_inr, map_bind]
        refine bind_congr fun y => ?_
        by_cases hP : P g x y
        · simp [hP, ih y]
        · simp [hP]

/-- `(simulateQ (ansGuard I A) oa).run` equals `guardRun I A (some <$> oa)`. -/
theorem run_ansGuard_eq_guardRun_some (I : Iface S₀ T) (A : AnsPred I) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α) :
    (simulateQ (ansGuard I A) oa).run = guardRun I A (some <$> oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      simp [guardRun]
  | query_bind t mx ih =>
      rcases t with u | ⟨g, x⟩
      · rw [map_bind, guardRun_inl, run_simulateQ_ansGuard_inl]
        exact bind_congr ih
      · rw [map_bind, guardRun_inr, run_simulateQ_ansGuard_inr]
        refine bind_congr fun y => ?_
        by_cases hA : A g x y <;> simp [hA, ih y]

/-- `wireEvalA` under `P ∧ A` factors through `guardRun I P (wireEvalA I A cm ρ)`. -/
theorem wireEvalA_and (I : Iface S₀ T) (P A : AnsPred I) {Γ : List (Ty S₀)} {t : Ty S₀}
    (cm : Comp O I Γ t) (ρ : Env Γ) :
    wireEvalA I (fun g x y => P g x y ∧ A g x y) cm ρ =
      guardRun I P (wireEvalA I A cm ρ) := by
  unfold wireEvalA
  rw [run_ansGuard_eq_guardRun_some, run_ansGuard_eq_guardRun_some, guardRun_and]

/-- Upgrades `CompOKG`'s `hEqA` from `A` to `P ∧ A`. -/
theorem compOK_guardRun_and {I : Iface S₀ T} {P A : AnsPred I} {Γ : List (Ty S₀)} {t : Ty S₀}
    {cm : Comp O I Γ t} {ρ : Env Γ} {β : Type}
    {Fz : OracleComp (unifSpec + wireSpec I) (Option (t.denote × β))}
    (hEqA : Option.map Prod.fst <$> guardRun I A Fz = wireEvalA I A cm ρ) :
    Option.map Prod.fst <$> guardRun I (fun g x y => P g x y ∧ A g x y) Fz =
      wireEvalA I (fun g x y => P g x y ∧ A g x y) cm ρ := by
  rw [guardRun_and, map_option_guardRun, hEqA, wireEvalA_and]

/-- Upgrades `(simulateQ (ansGuard I A) X).run = (simulateQ (ansGuard I A) Y).run` to `P ∧ A`. -/
theorem run_ansGuard_and_eq {I : Iface S₀ T} {P A : AnsPred I} {α : Type}
    {X Y : OracleComp (unifSpec + wireSpec I) α}
    (h : (simulateQ (ansGuard I A) X).run = (simulateQ (ansGuard I A) Y).run) :
    (simulateQ (ansGuard I (fun g x y => P g x y ∧ A g x y)) X).run =
      (simulateQ (ansGuard I (fun g x y => P g x y ∧ A g x y)) Y).run := by
  rw [run_ansGuard_eq_guardRun_some, run_ansGuard_eq_guardRun_some, guardRun_and, guardRun_and,
    ← run_ansGuard_eq_guardRun_some, ← run_ansGuard_eq_guardRun_some, h]

section PhaseShortBridge

variable {I : Iface S₀ T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

private theorem phase3_sim_eq_guarded {r : ℕ} {ι' : Type} {spec' : OracleSpec ι'}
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
    simp only [obind_pure_some, support_map, Set.mem_image] at hsupp
    obtain ⟨o, ho, he⟩ := hsupp
    rcases o with _ | z
    · cases he
    · cases he
      exact hPreS z ho (by simpa using hc'))
  have hBlk := hPBS.congr_f (f' := fun _ => Option.map (gS ∘ Prod.snd) <$> Fz) (by
    rintro c ⟨-, rfl⟩
    simp only [obind_pure_some]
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
  congr 1; funext o; cases o <;> rfl

/-- **Master conjoined-guard (`P ∧ Ans`) `PhaseOKG` halting + query-cap + `wireAnsPred Ans`
support-inclusion bridge:** requires `GuardedQueriesWithin I (P ∧ Ans) Q_dom (fun _ => 1) Q`
instead of `compQFit Ans Q_dom`, while keeping `PhaseOKG` at `Ans` unchanged. -/
theorem phaseOKG_where_halts_and_sub_guarded (w : ℕ) (M : RAMMacros)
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
        ∃ v ∈ supportWhere P (wireEval cm ρ), v ∈ gsupp I Ans (wireEval cm ρ) ∧
          Rel (out, ⟨c.data, c.touched⟩) (m v) := by
  set PA : AnsPred I := fun g x y => P ⟨g, x⟩ y ∧ Ans g x y
  obtain ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len, hload, hP,
    hpre, hfits, hok, hS, hhalt, hF, hsuf⟩ := h
  obtain ⟨F, hEqA, hJ⟩ := hok ρ hb
  have hEqPA : Option.map Prod.fst <$> guardRun I PA (F (gP c0)) = wireEvalA I PA cm ρ :=
    compOK_guardRun_and (hEqA (gP c0))
  have hc0 : c0.pc = 0 := ramLoad_pc hload
  have hP1 : (gP c0).pc = lP := by
    obtain ⟨⟨hpc, -⟩, -⟩ := hP.post c0 ⟨hc0, rfl⟩ (gP c0) (by simp)
    simpa using hpc
  have hB1 : BlockSpec (spec := wireSpec I) w M p lP lB (fun c => c = gP c0) (fun _ _ => True)
      (time ρ) (fun _ => Option.map Prod.snd <$> F (gP c0)) :=
    (hJ.toBlockSpec.mono (fun c hc => ⟨hc.1, by rw [hc.2]; exact ⟨hpre, hfits⟩⟩)
      (fun _ _ _ h' => ⟨h'.1, trivial⟩) le_rfl).congr_f (fun c hc => by rw [hc.2])
  have hexit : ∀ z, some z ∈ support (F (gP c0)) → z.2.pc = lP + lB ∧
      FrameDiscipline w enc t hb dst room (time ρ) (gP c0) z.1 z.2 ∧
      z.1 ∈ gsupp I Ans (wireEval cm ρ) := fun z hz =>
    let hp := hJ.post (gP c0) hP1 ⟨hpre, hfits⟩ z.1 z.2 hz
    ⟨hp.1, hp.2.2⟩
  have hAQ : AnswersInQ (implWhere (spec := wireSpec I) P) Q_dom PA :=
    answersInQ_implWhere PA Q_dom P (fun g x y hq hp => ⟨hp, hPA g x y hq hp⟩)
  have hEq := simulateQ_of_compOK_eq_q (implWhere P) Q_dom (fun _ => 1) PA hAQ cm ρ (F (gP c0))
    hEqPA hGQ
  have hnn : none ∉ support (simulateQ (implWhere P) (F (gP c0))) := by
    intro hn
    have h1 : none ∈ support (Option.map Prod.fst <$> simulateQ (implWhere P) (F (gP c0))) := by
      rw [support_map]; exact ⟨none, hn, rfl⟩
    rw [hEq, support_map] at h1
    obtain ⟨_, -, he⟩ := h1; cases he
  have hval : ∀ z, some z ∈ support (simulateQ (implWhere P) (F (gP c0))) →
      z.1 ∈ support (simulateQ (implWhere P) (wireEval cm ρ)) := by
    intro z hz
    have h1 : some z.1 ∈ support (Option.map Prod.fst <$> simulateQ (implWhere P) (F (gP c0))) := by
      rw [support_map]; exact ⟨some z, hz, rfl⟩
    rw [hEq, support_map] at h1
    obtain ⟨v, hv, he⟩ := h1; cases he; exact hv
  have hsufz := fun z (hz : some z ∈ support (F (gP c0))) =>
    hsuf z.1 z.2 (hexit z hz).1 (hexit z hz).2.1 (hexit z hz).2.2
  have hPhaseEq := phase3_sim_eq_guarded (implWhere P) w M p fuel snap bs hload hP (F (gP c0)) hB1
    PreS (fun z hz _ => (hsufz z hz).1) hS ptr len hhalt (by omega) hnn
    (fun z hz => (hsufz z hz).2.1) (fun z hz => (hsufz z hz).2.2.1)
  have hAQ_ans : AnswersInQ (implWhere (spec := wireSpec I) (wireAnsPred (I := I) Ans))
      (fun _ _ => True) Ans :=
    answersInQ_implWhere Ans (fun _ _ => True) (wireAnsPred (I := I) Ans) (fun _ _ _ _ hy => hy)
  have hGQ_ans := wireEval_queriesWithin Ans (fun _ _ => True) (fun _ => 1) (fun _ => 0) cm ρ
    (Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe.compQFit_true Ans cm ρ)
  have hEq_ans := simulateQ_of_compOK_eq_q (implWhere (wireAnsPred (I := I) Ans)) (fun _ _ => True)
    (fun _ => 1) Ans hAQ_ans cm ρ (F (gP c0)) (hEqA (gP c0)) hGQ_ans
  have hnn_ans : none ∉ support (simulateQ (implWhere (wireAnsPred (I := I) Ans)) (F (gP c0))) := by
    intro hn
    have h1 : none ∈ support (Option.map Prod.fst <$>
        simulateQ (implWhere (wireAnsPred (I := I) Ans)) (F (gP c0))) := by
      rw [support_map]; exact ⟨none, hn, rfl⟩
    rw [hEq_ans, support_map] at h1
    obtain ⟨_, -, he⟩ := h1; cases he
  have hPhaseEq_ans := phase3_sim_eq_guarded (implWhere (wireAnsPred (I := I) Ans)) w M p fuel snap
    bs hload hP (F (gP c0)) hB1 PreS (fun z hz _ => (hsufz z hz).1) hS ptr len hhalt (by omega)
    hnn_ans (fun z hz => (hsufz z hz).2.1) (fun z hz => (hsufz z hz).2.2.1)
  have hSubPA := supportWhere_sub_ans_of_guardedQueriesWithin PA Q_dom (fun _ => 1)
    (guardedQueriesWithin_of_compOK_eq hEqPA hGQ) P (fun g x y hq hp => ⟨hp, hPA g x y hq hp⟩)
  have hSubAns : supportWhere (wireAnsPred (I := I) PA) (F (gP c0)) ⊆
      supportWhere (wireAnsPred (I := I) Ans) (F (gP c0)) :=
    supportWhere_mono (fun _ _ hpa => hpa.2) (F (gP c0))
  have hRQ_wire : RightQueriesWithin (simulateQ (implWhere P) (wireEval cm ρ)) Q := by
    refine rightQueriesWithin_simulateQ_of_guarded (implWhere P) ?_ ?_ Q_dom PA hAQ _ hGQ
    · intro u; exact rightQueriesWithin_query_inl u 0
    · intro g x
      simp only [implWhere]
      rw [rightQueriesWithin_map_iff]
      exact rightQueriesWithin_query_inr (spec := specWhere (wireSpec I) P) ⟨g, x⟩ 0
  have hRQ_F : RightQueriesWithin (simulateQ (implWhere P) (F (gP c0))) Q := by
    rw [← rightQueriesWithin_map_iff (Option.map Prod.fst), hEq, rightQueriesWithin_map_iff]
    exact hRQ_wire
  have hRQ_phase : RightQueriesWithin
      (simulateQ (implWhere P) (ramRunPhase (spec := wireSpec I) w M p fuel snap bs)) Q := by
    rw [hPhaseEq, rightQueriesWithin_map_iff]
    exact hRQ_F
  intro o ho
  have ho_sim : o ∈ support (simulateQ (implWhere P)
      (ramRunPhase (spec := wireSpec I) w M p fuel snap bs)) := by
    rwa [← supportWhere_eq_support_simulateQ]
  have ho_ans : o ∈ supportWhere (wireAnsPred (I := I) Ans)
      (ramRunPhase (spec := wireSpec I) w M p fuel snap bs) := by
    rw [supportWhere_eq_support_simulateQ, hPhaseEq_ans, support_map]
    have ho_sim' := ho_sim
    rw [hPhaseEq, support_map] at ho_sim'
    obtain ⟨oz, hoz, rfl⟩ := ho_sim'
    rw [← supportWhere_eq_support_simulateQ] at hoz ⊢
    exact ⟨oz, hSubAns (hSubPA hoz), rfl⟩
  obtain ⟨z, hz, rfl, htime⟩ := phase3_sim_halts
    (implWhere P) w M p fuel snap bs hload hP (F (gP c0)) hB1 PreS
    (fun z hz _ => (hsufz z hz).1) hS ptr len hhalt (by omega) hnn
    (fun z hz => (hsufz z hz).2.1) (fun z hz => (hsufz z hz).2.2.1) o ho_sim
  have hzr := Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset (implWhere P) _ hz
  have hq_le := ramRunPhase_where_queries_le P w M p fuel snap bs Q hRQ_phase ho
  refine ⟨ho_ans, _, _, rfl, by omega, hq_le, z.1, ?_, (hexit z hzr).2.2, (hsufz z hzr).2.2.2⟩
  rw [supportWhere_eq_support_simulateQ]
  exact hval z hz

/-- **One-shot `RAMPhaseHaltsAt` builder from `PhaseOKG ... Ans` + `GuardedQueriesWithin (ShortAnsAt ∧ Ans)`
+ `wireAnsPred Ans` `< Sp` touched bound + `WireIso`.** -/
theorem ramPhaseHaltsAt_of_phaseOKG_short_wireIso {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso (wireSpec I) W)
    (w : ℕ) (M : RAMMacros) (enc : (b : S₀.Base) → S₀.den b → List Bool) (Ans : AnsPred I)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (p : RAMProgram numRegs) (fuel Q Sp : ℕ) (ansW : W.Domain → ℕ)
    (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (post : List Bool → RAMSnapshot numRegs → Prop)
    (hOK : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel)
    (hPA : ∀ g x y, Q_dom g x →
      ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y → Ans g x y)
    (hGQ : GuardedQueriesWithin I
      (fun g x y => ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y ∧ Ans g x y)
      Q_dom (fun _ => 1) Q (wireEval cm ρ))
    (hTouch : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (I := I) Ans)
        (ramRunPhase (spec := wireSpec I) w M p fuel snap bs) →
      ∀ a ∈ c_end.touched, a < Sp)
    (hPost : ∀ out (s : RAMSnapshot numRegs) v,
      (∀ a ∈ s.touched, a < Sp) →
      v ∈ supportWhere (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) (wireEval cm ρ) →
      v ∈ gsupp I Ans (wireEval cm ρ) →
      Rel (out, s) (m v) → post out s) :
    RAMPhaseHaltsAt W w M p fuel Q Sp ansW post snap bs := by
  refine ramPhaseHaltsAt_wireIso e ?_
  refine ramPhaseHaltsAt_of_where w M p fuel Q Sp (ansW ∘ e.toQ) post snap bs
    (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) (fun _ _ h => h) ?_
  intro o ho
  obtain ⟨ho_ans, out, c, rfl, htime, hq, v, hvW, hvg, hrel⟩ :=
    phaseOKG_where_halts_and_sub_guarded w M enc Ans Q_dom p fuel Q snap bs cm ρ m Rel hOK
      (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) hPA hGQ o ho
  have ht := hTouch ho_ans
  exact ⟨out, c, rfl, htime, hq, touched_card_le_of_lt ht le_rfl,
    hPost out ⟨c.data, c.touched⟩ v ht hvW hvg hrel⟩

/-- Variant of `ramPhaseHaltsAt_of_phaseOKG_short_wireIso` also forwarding a run-side output fact
`X out` (such as `out = BitCodec.encode ((authGame S).decR t out)`) from `wireAnsPred Ans` runs. -/
theorem ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out {ιW : Type} {W : OracleSpec ιW}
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
    (hPA : ∀ g x y, Q_dom g x →
      ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y → Ans g x y)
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
      v ∈ gsupp I Ans (wireEval cm ρ) →
      Rel (out, s) (m v) → post out s) :
    RAMPhaseHaltsAt W w M p fuel Q Sp ansW post snap bs := by
  refine ramPhaseHaltsAt_wireIso e ?_
  refine ramPhaseHaltsAt_of_where w M p fuel Q Sp (ansW ∘ e.toQ) post snap bs
    (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) (fun _ _ h => h) ?_
  intro o ho
  obtain ⟨ho_ans, out, c, rfl, htime, hq, v, hvW, hvg, hrel⟩ :=
    phaseOKG_where_halts_and_sub_guarded w M enc Ans Q_dom p fuel Q snap bs cm ρ m Rel hOK
      (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) hPA hGQ o ho
  obtain ⟨ht, hx⟩ := hRun ho_ans
  exact ⟨out, c, rfl, htime, hq, touched_card_le_of_lt ht le_rfl,
    hPost out ⟨c.data, c.touched⟩ v ht hx hvW hvg hrel⟩

private theorem wireQueriesWithin_guardRun_anti {I₁ : Iface S₀ T} {A₁ A₂ : AnsPred I₁}
    (hImp : ∀ g x y, A₁ g x y → A₂ g x y)
    (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop) (wt : I₁.Tag → ℕ)
    {α : Type} (oa : OracleComp (unifSpec + wireSpec I₁) (Option α)) {rem : ℕ}
    (h : WireQueriesWithin I₁ Q wt (guardRun I₁ A₂ oa) rem) :
    WireQueriesWithin I₁ Q wt (guardRun I₁ A₁ oa) rem := by
  induction oa using OracleComp.inductionOn generalizing rem with
  | pure o => cases o <;> simp [guardRun, WireQueriesWithin]
  | query_bind t mx ih =>
      rcases t with u | ⟨g, x⟩
      · rw [guardRun_inl] at h ⊢
        simp only [WireQueriesWithin, construct_query_bind] at h ⊢
        exact fun v => ih v (h v)
      · rw [guardRun_inr] at h ⊢
        simp only [WireQueriesWithin, construct_query_bind] at h ⊢
        refine ⟨h.1, h.2.1, fun y => ?_⟩
        by_cases h1 : A₁ g x y
        · have h2 : A₂ g x y := hImp g x y h1
          have hy := h.2.2 y
          simp only [h2, ↓reduceIte] at hy
          simp only [h1, ↓reduceIte]
          exact ih y hy
        · simp [h1]

/-- Antitonicity of `GuardedQueriesWithin` in the answer guard `A`: restricting `A` (`A₁ → A₂`)
only prunes branches earlier via `ansGuard`. -/
theorem guardedQueriesWithin_anti_ans {I₁ : Iface S₀ T} {A₁ A₂ : AnsPred I₁}
    (hImp : ∀ g x y, A₁ g x y → A₂ g x y)
    (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop) (wt : I₁.Tag → ℕ)
    {α : Type} (oa : OracleComp (unifSpec + wireSpec I₁) α) {rem : ℕ}
    (h : GuardedQueriesWithin I₁ A₂ Q wt rem oa) :
    GuardedQueriesWithin I₁ A₁ Q wt rem oa := by
  unfold GuardedQueriesWithin at h ⊢
  rw [run_ansGuard_eq_guardRun_some] at h ⊢
  exact wireQueriesWithin_guardRun_anti hImp Q wt (some <$> oa) h

/-- **Honest-run `evalRAMPhase` bridge from the SAME `GuardedQueriesWithin (ShortAnsAt ∧ Ans)`!**
Because `honestW → ShortAnsAt`, callers prove `GuardedQueriesWithin (ShortAnsAt ∧ Ans)` once and get
BOTH worst-case `RAMPhaseHaltsAt` AND honest-run `supportHonest honestW` output guarantees. -/
theorem evalRAMPhase_honest_of_phaseOKG_short_wireIso {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso (wireSpec I) W)
    (w : ℕ) (M : RAMMacros) (enc : (b : S₀.Base) → S₀.den b → List Bool) (Ans : AnsPred I)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (p : RAMProgram numRegs) (fuel Q : ℕ) (ansW : W.Domain → ℕ)
    (honestW : (q : W.Domain) → W.Range q → Prop)
    (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (X : List Bool → Prop) (post : List Bool → RAMSnapshot numRegs → Prop)
    (hOK : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel)
    (hHShort : ∀ q a, honestW q a → ShortAnsAt W ansW q a)
    (hPA : ∀ g x y, Q_dom g x →
      ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y → Ans g x y)
    (hGQ : GuardedQueriesWithin I
      (fun g x y => ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y ∧ Ans g x y)
      Q_dom (fun _ => 1) Q (wireEval cm ρ))
    (hOut : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (I := I) Ans)
        (ramRunPhase (spec := wireSpec I) w M p fuel snap bs) → X out)
    (hPost : ∀ out (s : RAMSnapshot numRegs) v,
      X out →
      v ∈ supportWhere (fun q y => ∃ a, honestW (e.toQ q) a ∧ e.ansBack q a = y) (wireEval cm ρ) →
      v ∈ gsupp I Ans (wireEval cm ρ) →
      Rel (out, s) (m v) → post out s) :
    ∀ pr ∈ supportHonest honestW (evalRAMPhase (spec := W) w M p fuel snap bs),
      post pr.1 pr.2 := by
  let P_hon : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop :=
    fun q y => ∃ a, honestW (e.toQ q) a ∧ e.ansBack q a = y
  have hHonToShort : ∀ g x y, P_hon ⟨g, x⟩ y →
      ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y := by
    rintro g x _ ⟨a, ha, rfl⟩
    exact (shortAnsAt_wireIso_iff e ansW ⟨g, x⟩ a).mp (hHShort _ a ha)
  have hGQ_hon : GuardedQueriesWithin I (fun g x y => P_hon ⟨g, x⟩ y ∧ Ans g x y)
      Q_dom (fun _ => 1) Q (wireEval cm ρ) :=
    guardedQueriesWithin_anti_ans (fun g x y ⟨hp, ha⟩ => ⟨hHonToShort g x y hp, ha⟩) Q_dom
      (fun _ => 1) (wireEval cm ρ) hGQ
  refine evalRAMPhase_honest_wireIso e P_hon honestW (fun _ a h => ⟨a, h, rfl⟩) ?_
  refine evalRAMPhase_honest_of_where w M p fuel snap bs P_hon P_hon (fun _ _ h => h) post ?_
  intro o ho
  obtain ⟨ho_ans, out, c, rfl, -, -, v, hvW, hvg, hrel⟩ :=
    phaseOKG_where_halts_and_sub_guarded w M enc Ans Q_dom p fuel Q snap bs cm ρ m Rel hOK
      P_hon (fun g x y hq hp => hPA g x y hq (hHonToShort g x y hp)) hGQ_hon o ho
  exact ⟨out, c, rfl, hPost out ⟨c.data, c.touched⟩ v (hOut ho_ans) hvW hvg hrel⟩

end PhaseShortBridge

/-- Conjoined-guard `eq_of_implA_q`: upgrades `simulateQ (implA I Ans) X = simulateQ (implA I Ans) Y`
using `GuardedQueriesWithin I (P ∧ Ans) Q` instead of `GuardedQueriesWithin I Ans Q`. -/
theorem eq_of_implA_short_q {I : Iface S₀ T}
    (P Ans : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (wt : I.Tag → ℕ) (rem : ℕ) {ι' : Type} {spec' : OracleSpec ι'}
    (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec'))
    (hP : AnswersInQ impl Q P) (hA : AnswersInQ impl Q Ans)
    {α : Type} (d : α) {X Y : OracleComp (unifSpec + wireSpec I) α}
    (h : simulateQ (implA I Ans) X = simulateQ (implA I Ans) Y)
    (hQY : GuardedQueriesWithin I (fun g x y => P g x y ∧ Ans g x y) Q wt rem Y) :
    simulateQ impl X = simulateQ impl Y := by
  set PA : AnsPred I := fun g x y => P g x y ∧ Ans g x y
  have h1A : (simulateQ (ansGuard I Ans) X).run = (simulateQ (ansGuard I Ans) Y).run := by
    have h1' : simulateQ (ansGuard I Ans) X = simulateQ (ansGuard I Ans) Y := by
      rw [← unguard_compose Ans, QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose, h]
    exact congrArg OptionT.run h1'
  have h1 : (simulateQ (ansGuard I PA) X).run = (simulateQ (ansGuard I PA) Y).run :=
    run_ansGuard_and_eq h1A
  have hPA : AnswersInQ impl Q PA := fun g x hqx y hy => ⟨hP g x hqx y hy, hA g x hqx y hy⟩
  have hQX : GuardedQueriesWithin I PA Q wt rem X := by
    unfold GuardedQueriesWithin at hQY ⊢
    rwa [h1]
  have h2 := congrArg (simulateQ impl) h1
  rw [simulateQ_ansGuard_run_q impl Q wt PA hPA X hQX,
    simulateQ_ansGuard_run_q impl Q wt PA hPA Y hQY] at h2
  exact map_some_inj d h2

set_option linter.style.haveILetI false in
/-- `IsQueryBoundP` transfers from `wirePred` on `oa` to `liftChalPred p` after
`simulateQ (restrictAnsAt ansW ∘ₛ B_ws.wireIso.impl)`. -/
theorem isQueryBoundP_simulateQ_restrictAnsAt_wireSec {ιW ιT : Type}
    {W : OracleSpec.{0, 0} ιW} {T' : OracleSpec.{0, 0} ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {J : Iface pqAtomicSig T'} (B_ws : WireSec W T' J) (ansW : W.Domain → ℕ)
    (p : W.Domain → Bool) {α : Type} (oa : OracleComp (unifSpec + wireSpec J) α) {m : ℕ}
    (h : IsQueryBoundP oa (fun q => wirePred B_ws p q = true) m) :
    letI := B_ws.domCodec
    letI := B_ws.pairCodec
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := W) ansW ∘ₛ B_ws.wireIso.impl) oa)
      (fun q => liftChalPred (W := specAnsAt W ansW) p q = true) m :=
  AuthC3aRes.isQueryBoundP_simulateQ_restrictAnsAt_wireSec B_ws ansW p oa h

/-- **Combined 1-stage `IsQueryBoundP` transport under `KernelSim1` + conjoined-guard `CanonDom1`!**
Uses `CanonDom1` (`structure`) and `W`-side `ShortAnsAt` (`∃ a, ShortAnsAt W ansW ... ∧ ansBack = y`)
so elaboration needs zero `letI` and never unfolds `wireRedR`. -/
theorem isQueryBoundP_evalKernel_restrictAnsAt_of_kernelSim1_short {ιG ιW ιT : Type}
    {G : OracleSpec.{0, 0} ιG} {W : OracleSpec.{0, 0} ιW} {T' : OracleSpec.{0, 0} ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {I : Iface pqAtomicSig T'} (B_ws : WireSec W T' I) (f : SampFn I)
    (Ans : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (ansW : W.Domain → ℕ)
    (p : W.Domain → Bool) {m : ℕ}
    {Cd : GameCodec pqAtomicSig G} {rIn out : Ty pqAtomicSig}
    (Rd : CostedReduction pqAtomicOps I G Cd rIn .unit .bool out)
    (wire : TransducerWireSpec G W T' rIn.denote Unit Bool out.denote)
    (R : OracleRAMTransducer) (w qFuel : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (hAns : ∀ g x' (a : W.Range (B_ws.toQ g x')), Q g x' →
      ShortAnsAt W ansW (B_ws.toQ g x') a → Ans g x' (B_ws.ansBack g x' a))
    (hSim : KernelSim1 B_ws f Ans Rd wire R w qFuel oa x)
    (hDom : CanonDom1 f
      (fun g x' y =>
        (∃ a : W.Range (B_ws.toQ g x'), ShortAnsAt W ansW (B_ws.toQ g x') a ∧
          B_ws.ansBack g x' a = y) ∧ Ans g x' y)
      Q Rd oa x)
    (hBound : IsQueryBoundP (wireRedR (reSampR f Rd) (fun _ => oa) x)
      (fun q => wirePred (B_ws.reSamp f) p q = true) m) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := W) ansW)
        (R.evalKernel w RAMMacros.none wire (fun _ => oa) x qFuel))
      (fun q => liftChalPred (W := specAnsAt W ansW) p q = true) m :=
  letI := (B_ws.reSamp f).domCodec
  letI := (B_ws.reSamp f).pairCodec
  by
    set P_short : AnsPred (reSampI I f) :=
      fun g x' y => ∃ a : W.Range (B_ws.toQ g x'),
        ShortAnsAt W ansW (B_ws.toQ g x') a ∧ B_ws.ansBack g x' a = y
    have hUnpack : ∀ g x' y,
        y ∈ support ((restrictAnsAt (spec := W) ansW ∘ₛ (B_ws.reSamp f).wireIso.impl) (.inr ⟨g, x'⟩)) →
        ∃ a : W.Range (B_ws.toQ g x'), ShortAnsAt W ansW (B_ws.toQ g x') a ∧
          y = B_ws.ansBack g x' a := by
      intro g x' y hy
      change y ∈ support (simulateQ (restrictAnsAt (spec := W) ansW)
        (B_ws.ansBack g x' <$>
          (query (spec := unifSpec + W) (.inr (B_ws.toQ g x')) :
            OracleComp (unifSpec + W) (W.Range (B_ws.toQ g x'))))) at hy
      rw [simulateQ_map, support_map] at hy
      obtain ⟨a0, ha0, rfl⟩ := hy
      have hsim : simulateQ (restrictAnsAt (spec := W) ansW)
          (query (spec := unifSpec + W) (.inr (B_ws.toQ g x')) :
            OracleComp (unifSpec + W) (W.Range (B_ws.toQ g x'))) =
          Subtype.val <$>
            (query (spec := unifSpec + specAnsAt W ansW) (.inr (B_ws.toQ g x')) :
              OracleComp (unifSpec + specAnsAt W ansW)
                { a : W.Range (B_ws.toQ g x') // ShortAnsAt W ansW (B_ws.toQ g x') a }) := by
        change simulateQ (restrictAnsAt (spec := W) ansW)
          (liftM ((unifSpec + W).query (.inr (B_ws.toQ g x')))) = _
        simp [restrictAnsAt]
      rw [hsim, support_map] at ha0
      obtain ⟨⟨a, haShort⟩, -, rfl⟩ := ha0
      exact ⟨a, haShort, rfl⟩
    have hImplP : AnswersInQ (I := reSampI I f)
        (restrictAnsAt (spec := W) ansW ∘ₛ (B_ws.reSamp f).wireIso.impl) Q P_short := by
      intro g x' _ y hy
      obtain ⟨a, ha, rfl⟩ := hUnpack g x' y hy
      exact ⟨a, ha, rfl⟩
    have hImplA : AnswersInQ (I := reSampI I f)
        (restrictAnsAt (spec := W) ansW ∘ₛ (B_ws.reSamp f).wireIso.impl) Q Ans := by
      intro g x' hqx y hy
      obtain ⟨a, ha, rfl⟩ := hUnpack g x' y hy
      exact hAns g x' a hqx ha
    have hEq : simulateQ (restrictAnsAt (spec := W) ansW)
          (R.evalKernel w RAMMacros.none wire (fun _ => oa) x qFuel) =
        simulateQ (restrictAnsAt (spec := W) ansW ∘ₛ (B_ws.reSamp f).wireIso.impl)
          (wireRedR (reSampR f Rd) (fun _ => oa) x) := by
      rw [simulateQ_evalKernel_transport (B_ws.reSamp f).wireIso R w RAMMacros.none wire
        (wireBridgeT (reSampI I f)) (fun _ => oa) x qFuel]
      exact eq_of_implA_short_q P_short Ans Q (fun _ => 0) 0
        (restrictAnsAt (spec := W) ansW ∘ₛ (B_ws.reSamp f).wireIso.impl)
        hImplP hImplA wire.cOut.defaultVal hSim hDom.out
    exact (congrArg (fun m' => IsQueryBoundP m'
      (fun q => liftChalPred (W := specAnsAt W ansW) p q = true) m) hEq).mpr
      (isQueryBoundP_simulateQ_restrictAnsAt_wireSec (B_ws.reSamp f) ansW p
        (wireRedR (reSampR f Rd) (fun _ => oa) x) hBound)

end GuardAndBridge

/-! ## 2. `AuShortPTag` / `AuMkShortDom` / `AuHmShortDom` & `ShortAnsAt` / Honest Answer Bridges -/

section ShortAnsBridges

/-- Variable-query argument bounds ensuring `pqPrimAnsBudget (t.enc x) ≤ authAnsCap` (`2 ^ 23`)
under the `Auth` game wire cap `n ≤ ramWireMax = 2 ^ 20` (`UnboundedAuthSide.2.2.1` for `#8`/`#10`,
where query byte-blobs satisfy `.length ≤ 2 ^ 20 / 9 = 116508 ≤ 131072`), with wide margins
(`B_mk = 16384`, `B_ad = 180000`, `B_msg = 131072`) so `.sendOPK` / `.recvOPK` discharge without
needing bundle-PK length checks! -/
@[expose] def AuShortPTag : (t : AuthPTag) → t.dom.denote → Prop
  | .inr (.spqrInitSend _ _), (k, r) => k.length ≤ 32 ∧ r.length ≤ 32
  | .inr (.spqrInitRecv _ _), (k, m) => k.length ≤ 32 ∧ m.length ≤ 131072
  | .inr (.aeadEnc _ _ _), ((ck, mk, iv), ad, pt) =>
      ck.length ≤ 16384 ∧ mk.length ≤ 16384 ∧ iv.length ≤ 16384 ∧
      ad.length ≤ 180000 ∧ pt.length ≤ 131072
  | .inr (.aeadDec _ _ _), ((ck, mk, iv), ad, ct) =>
      ck.length ≤ 16384 ∧ mk.length ≤ 16384 ∧ iv.length ≤ 16384 ∧
      ad.length ≤ 180000 ∧ ct.length ≤ 131072
  | _, _ => True

@[expose] def AuMkShortDom : (g : pqPrfMkIface.Tag) → (pqPrfMkIface.dom g).denote → Prop
  | .inl t, x => AuShortPTag t x
  | .inr _, _ => True

@[expose] def AuHmShortDom : (g : pqPrfHmacIface.Tag) → (pqPrfHmacIface.dom g).denote → Prop
  | .inl t, x => AuShortPTag t x
  | .inr _, _ => True

private theorem enc_nat_14_18_le :
    (BitCodec.encode (14 : Nat)).length ≤ 12 ∧
    (BitCodec.encode (15 : Nat)).length ≤ 12 ∧
    (BitCodec.encode (17 : Nat)).length ≤ 12 ∧
    (BitCodec.encode (18 : Nat)).length ≤ 12 := by
  have hle : ∀ n : Nat, n < 2 ^ 5 - 1 → (BitCodec.encode n).length ≤ 12 := fun n hn => by
    have h1 := encode_nat_len_le n
    have h2 : Nat.log 2 (n + 1) < 5 := Nat.log_lt_of_lt_pow (by positivity) (by omega)
    omega
  exact ⟨hle 14 (by decide), hle 15 (by decide), hle 17 (by decide), hle 18 (by decide)⟩

theorem auShortPTag_budget_le_authAnsCap (t : AuthPTag) (x : t.dom.denote)
    (hx : AuShortPTag t x) (hVar : isVarAuthPTag t = true) :
    pqPrimAnsBudget (t.enc x) ≤ authAnsCap := by
  obtain ⟨h14, h15, h17, h18⟩ := enc_nat_14_18_le
  have hcap : authAnsCap = 8388608 := by unfold authAnsCap; decide
  rcases t with t0 | t0
  · cases t0 <;> cases hVar
  · cases t0 with
    | spqrInitSend p c =>
        rcases x with ⟨k, r⟩
        obtain ⟨hk, hr⟩ := hx
        change 2 * (enc (14 : Nat) ++ enc k ++ enc r).length + 2 ^ 18 ≤ authAnsCap
        simp only [List.length_append, enc, hcap]
        rw [encode_bytes_len k, encode_bytes_len r]
        omega
    | spqrInitRecv p c =>
        rcases x with ⟨k, m⟩
        obtain ⟨hk, hm⟩ := hx
        change 2 * (enc (15 : Nat) ++ enc k ++ enc m).length + 2 ^ 18 ≤ authAnsCap
        simp only [List.length_append, enc, hcap]
        rw [encode_bytes_len k, encode_bytes_len m]
        omega
    | aeadEnc a m c =>
        rcases x with ⟨⟨ck, mk, iv⟩, ad, pt⟩
        obtain ⟨hck, hmk, hiv, had, hpt⟩ := hx
        change 2 * (enc (17 : Nat) ++ (enc ck ++ enc mk ++ enc iv) ++ enc ad ++ enc pt).length +
          2 ^ 18 ≤ authAnsCap
        simp only [List.length_append, enc, hcap]
        rw [encode_bytes_len ck, encode_bytes_len mk, encode_bytes_len iv,
          encode_bytes_len ad, encode_bytes_len pt]
        omega
    | aeadDec a c m =>
        rcases x with ⟨⟨ck, mk, iv⟩, ad, ct⟩
        obtain ⟨hck, hmk, hiv, had, hct⟩ := hx
        change 2 * (enc (18 : Nat) ++ (enc ck ++ enc mk ++ enc iv) ++ enc ad ++ enc ct).length +
          2 ^ 18 ≤ authAnsCap
        simp only [List.length_append, enc, hcap]
        rw [encode_bytes_len ck, encode_bytes_len mk, encode_bytes_len iv,
          encode_bytes_len ad, encode_bytes_len ct]
        omega
    | _ => cases hVar

set_option linter.style.haveILetI false in
/-- **`ShortAnsAt pqChalAnsBudget → nativeAnsAG ... (auPrfMkCapG authAnsCap)`** on `AuMkShortDom`. -/
theorem auMk_shortAnsAt_to_nativeAnsAG (w : ℕ) (hw : 6 ≤ w) :
    letI := (auMkWS w hw).domCodec
    letI := (auMkWS w hw).pairCodec
    ∀ g x y, AuMkShortDom g x →
      ShortAnsAt (wireSpec (auMkJ w hw)) (pqChalAnsBudget ∘ (auMkWS w hw).wireIso.toQ) ⟨g, x⟩ y →
      nativeAnsAG (ansBridgeReSamp pqPrfMkAnsBridge (pqBaseSampFn w (by omega)))
        (auPrfMkCapG authAnsCap) g x y :=
  letI := (auMkWS w hw).domCodec
  letI := (auMkWS w hw).pairCodec
  fun g x y hDom hShort => by
    have hFwd : ShortAnsAt (primSpec + prfMsgKeysSpec) pqChalAnsBudget
        (pqPrfMkAnsBridge.toQ g x) (pqPrfMkAnsBridge.ansFwd g x y) := by
      rcases g with _ | _ <;> exact hShort
    exact auPrfMkCapG_of_shortAnsAt g x y hFwd fun hVar => by
      rcases g with t | _
      · exact auShortPTag_budget_le_authAnsCap t x hDom hVar
      · cases hVar

set_option linter.style.haveILetI false in
/-- **`ShortAnsAt pqChalAnsBudget → nativeAnsAG ... (auPrfHmacCapG authAnsCap)`** on `AuHmShortDom`. -/
theorem auHm_shortAnsAt_to_nativeAnsAG (w : ℕ) (hw : 0 < w) :
    letI := (auHmWS w hw).domCodec
    letI := (auHmWS w hw).pairCodec
    ∀ g x y, AuHmShortDom g x →
      ShortAnsAt (wireSpec (auHmJ w hw)) (pqChalAnsBudget ∘ (auHmWS w hw).wireIso.toQ) ⟨g, x⟩ y →
      nativeAnsAG (ansBridgeReSamp pqPrfHmacAnsBridge (pqBaseSampFn w hw))
        (auPrfHmacCapG authAnsCap) g x y :=
  letI := (auHmWS w hw).domCodec
  letI := (auHmWS w hw).pairCodec
  fun g x y hDom hShort => by
    have hFwd : ShortAnsAt (primSpec + prfHmacSpec) pqChalAnsBudget
        (pqPrfHmacAnsBridge.toQ g x) (pqPrfHmacAnsBridge.ansFwd g x y) := by
      rcases g with _ | _ <;> exact hShort
    exact auPrfHmacCapG_of_shortAnsAt g x y hFwd fun hVar => by
      rcases g with t | _
      · exact auShortPTag_budget_le_authAnsCap t x hDom hVar
      · cases hVar

/-- **`MkAnsHonest` answers fit `pqChalAnsBudget`.** -/
theorem mkAnsHonest_shortAnsAt (q : (primSpec + prfMsgKeysSpec).Domain)
    (a : (primSpec + prfMsgKeysSpec).Range q) (h : MkAnsHonest q a) :
    ShortAnsAt (primSpec + prfMsgKeysSpec) pqChalAnsBudget q a :=
  AuthC3aRes.mkAnsHonest_shortAnsAt q a h

/-- **`IntAnsHonest` answers fit `pqChalAnsBudget`.** -/
theorem intAnsHonest_shortAnsAt (q : (primSpec + prfHmacSpec).Domain)
    (a : (primSpec + prfHmacSpec).Range q) (h : IntAnsHonest q a) :
    ShortAnsAt (primSpec + prfHmacSpec) pqChalAnsBudget q a :=
  AuthC3aRes.intAnsHonest_shortAnsAt q a h

theorem unitInHonest_mk_fit (S : Setup) (n : ℕ) (u : Unit) (_ : UnitInHonest u) :
    ((mkWire (authGame S)).cIn.encode u).length ≤ authNIO n := by
  change ([] : List Bool).length ≤ authNIO n
  exact Nat.zero_le _

theorem unitInHonest_int_fit (S : Setup) (n : ℕ) (u : Unit) (_ : UnitInHonest u) :
    ((intWire (authGame S)).cIn.encode u).length ≤ authNIO n := by
  change ([] : List Bool).length ≤ authNIO n
  exact Nat.zero_le _

end ShortAnsBridges

/-! ## 3. Zero-Query Structural Helper & Per-Phase Executed-Query Bounds (`canonAuMkR`, `canonAuHmR`) -/

section PhaseQueryBounds

open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)

/-- Any computation with `cm.queries (fun _ => 1) (fun _ => 0) = 0` trivially satisfies
`compQFit A Q cm ρ` for **any** `A` and `Q`! -/
theorem compQFit_of_queries_zero {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} (A : AnsPred I₁) (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (cm : Comp O₁ I₁ Γ t) (ρ : Env Γ),
      cm.queries (fun _ => 1) (fun _ => 0) = 0 → compQFit A Q cm ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .query _ _, _, hq => by simp [Comp.queries] at hq
  | _, _, .bind c k, ρ, hq => by
      simp only [Comp.queries, Nat.add_eq_zero_iff] at hq
      exact ⟨compQFit_of_queries_zero A Q c ρ hq.1,
        fun x _ => compQFit_of_queries_zero A Q k (.cons x ρ) hq.2⟩
  | _, _, .ite _ c d, ρ, hq => by
      simp only [Comp.queries, Nat.max_eq_zero_iff] at hq; dsimp only [compQFit]
      split_ifs <;> [exact compQFit_of_queries_zero A Q c ρ hq.1; exact compQFit_of_queries_zero A Q d ρ hq.2]
  | _, _, .caseOpt e n s, ρ, hq => by
      simp only [Comp.queries, Nat.max_eq_zero_iff] at hq; dsimp only [compQFit]
      cases e.eval ρ <;> [exact compQFit_of_queries_zero A Q n ρ hq.1; exact compQFit_of_queries_zero A Q s _ hq.2]
  | _, _, .caseSum e l r, ρ, hq => by
      simp only [Comp.queries, Nat.max_eq_zero_iff] at hq; dsimp only [compQFit]
      cases e.eval ρ <;> [exact compQFit_of_queries_zero A Q l _ hq.1; exact compQFit_of_queries_zero A Q r _ hq.2]
  | _, _, .iter _ _ body, ρ, hq => by
      simp only [Comp.queries, Nat.mul_eq_zero] at hq; intro _ _ a _
      rcases hq with rfl | hb <;> [omega; exact compQFit_of_queries_zero A Q body (.cons a ρ) hb]
  | _, _, .findM _ _ p, ρ, hq | _, _, .anyM _ _ p, ρ, hq
  | _, _, .mapM _ _ p, ρ, hq | _, _, .consumeFirstM _ _ p _, ρ, hq => by
      simp only [Comp.queries, Nat.mul_eq_zero] at hq; intro x hx
      rcases hq with rfl | hp <;> [simp at hx; exact compQFit_of_queries_zero A Q p (.cons x ρ) hp]
  | _, _, .foldM _ _ _ f, ρ, hq => by
      simp only [Comp.queries, Nat.mul_eq_zero] at hq; intro _ _ x _ acc _
      rcases hq with rfl | hf <;> [omega; exact compQFit_of_queries_zero A Q f (.cons x (.cons acc ρ)) hf]

/-- Monotonicity of `WireQueriesWithin` in the remaining query budget. -/
theorem wireQueriesWithin_mono {S₁ : Sig} {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface S₁ T₁}
    (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop) (wt : I₁.Tag → ℕ)
    {α : Type} (oa : OracleComp (unifSpec + wireSpec I₁) α) {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂)
    (h : WireQueriesWithin I₁ Q wt oa r₁) : WireQueriesWithin I₁ Q wt oa r₂ := by
  induction oa using OracleComp.inductionOn generalizing r₁ r₂ with
  | pure _ => trivial
  | query_bind t mx ih =>
      simp only [WireQueriesWithin, construct_query_bind] at h ⊢
      rcases t with u | ⟨g, x⟩
      · exact fun v => ih v hle (h v)
      · exact ⟨h.1.trans hle, h.2.1, fun y => ih y (Nat.sub_le_sub_right hle _) (h.2.2 y)⟩

/-- Monotonicity of `GuardedQueriesWithin` in the remaining query budget. -/
theorem guardedQueriesWithin_mono {S₁ : Sig} {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface S₁ T₁}
    (A : AnsPred I₁) (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop) (wt : I₁.Tag → ℕ)
    {α : Type} (oa : OracleComp (unifSpec + wireSpec I₁) α) {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂)
    (h : GuardedQueriesWithin I₁ A Q wt r₁ oa) : GuardedQueriesWithin I₁ A Q wt r₂ oa :=
  wireQueriesWithin_mono Q wt _ hle h

/-- Any computation with `cm.queries (fun _ => 1) (fun _ => 0) = 0` satisfies
`GuardedQueriesWithin I A Q (fun _ => 1) Q_cap (wireEval cm ρ)` for every `Q_cap`! -/
theorem guardedQueriesWithin_of_queries_zero {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type}
    {T₁ : OracleSpec ι₁} {I₁ : Iface S₁ T₁}
    (A : AnsPred I₁) (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop) (Q_cap : ℕ)
    {Γ : List (Ty S₁)} {t : Ty S₁} (cm : Comp O₁ I₁ Γ t) (ρ : Env Γ)
    (hz : cm.queries (fun _ => 1) (fun _ => 0) = 0) :
    GuardedQueriesWithin I₁ A Q (fun _ => 1) Q_cap (wireEval cm ρ) := by
  have h0 := wireEval_queriesWithin A Q (fun _ => 1) (fun _ => 0) cm ρ
    (compQFit_of_queries_zero A Q cm ρ hz)
  rw [hz] at h0
  exact guardedQueriesWithin_mono A Q (fun _ => 1) _ (Nat.zero_le Q_cap) h0

end PhaseQueryBounds

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes
