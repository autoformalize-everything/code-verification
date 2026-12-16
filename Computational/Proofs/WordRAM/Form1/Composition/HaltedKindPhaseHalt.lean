/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`PhaseOKG`, `PhaseOK`, `WireIso`, `supportWhere` in statements)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
-- proof-setup: allow-public-import (`ramMPrimCountAt`, `RAMPhaseMPrimCountAt` in statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
-- proof-setup: allow-public-import (`Comp.queriesAt` in statements)
public import Computational.Proofs.ReductionDsl.KindedQueries
import Computational.Proofs.WordRAM.Form1.GenOKCAt
import Computational.Proofs.WordRAM.Form1.PhaseFromSpec
import Computational.Proofs.WordRAM.Form1.PhaseOKHalts
import Computational.Proofs.WordRAM.Compile.BlobAIQ
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-!
# Weighted per-path `MPrim` query counts for compiled phases (`HaltedKindPhaseHalt`, C11B)

Untrusted, proofs only.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMCfg RAMMacros RAMProgram RAMSnapshot RAMStep ShortAnsAt
  packBits ramInstrPreCost ramLoad ramRunPhase ramRunWithin ramStep ramStepWithin wordsFor
  unpackWords)
open _root_.ReductionDsl (Comp Env Iface Ops Sig Ty)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred FrameDiscipline gsupp numRegs
  wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.CompileSim (GuardedQueriesWithin WireQueriesWithin
  compQFit run_simulateQ_ansGuard_inl run_simulateQ_ansGuard_inr wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (implWhere specWhere supportWhere
  supportWhere_subset_support)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso ramRunWithin_transport)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (ramMPrimCountAt
  RAMPhaseMPrimCountAt)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK blockSpec_supp obind_map_det)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut ramLoad_pc)
open Computational.Proofs.WordRAM.Form1.PhaseFromSpec (haltCfg ramRunPhase_sim_eq)
open Computational.Proofs.WordRAM.Form1.PhaseOKHalts (mem_support_sim_map_some
  none_mem_support_sim_map)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (answersInQ_implWhere compQFit_true
  shortAnsAt_wireIso_iff simulateQ_of_compOK_eq_q)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (supportAnsAt_eq_supportWhere)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec)
open Computational.Proofs.WordRAM.RamLib.Run (obind_pure_some)

/-! ## 1. Weighted, answer-filtered per-path query cost (`WCost`) -/

/-- Every path of `oa` whose `spec` answers satisfy `Ok` spends at most `rem` in query weights
`wt q` (coins are free). -/
@[expose] def WCost {ι : Type} {spec : OracleSpec ι} (Ok : ∀ q : spec.Domain, spec.Range q → Prop)
    (wt : spec.Domain → ℕ) {α : Type} (oa : OracleComp (unifSpec + spec) α) : ℕ → Prop :=
  OracleComp.construct (C := fun _ => ℕ → Prop) (fun _ _ => True)
    (fun q _ r rem => match q with
      | .inl _ => ∀ u, r u rem
      | .inr q => wt q ≤ rem ∧ ∀ a, Ok q a → r a (rem - wt q)) oa

section WCostLemmas

variable {ι : Type} {spec : OracleSpec ι} {Ok : ∀ q : spec.Domain, spec.Range q → Prop}
  {wt : spec.Domain → ℕ}

private theorem query_eq_liftM {ι' : Type} {sp : OracleSpec ι'} (q : sp.Domain) :
    (query (spec := sp) q : OracleComp sp (sp.Range q)) = liftM (sp.query q) := by simp

theorem wCost_pure {α : Type} (a : α) (rem : ℕ) : WCost Ok wt (pure a : OracleComp _ α) rem := by
  simp [WCost]

theorem wCost_mono {α : Type} {oa : OracleComp (unifSpec + spec) α} {m n : ℕ}
    (h : WCost Ok wt oa m) (hle : m ≤ n) : WCost Ok wt oa n := by
  induction oa using OracleComp.inductionOn generalizing m n with
  | pure _ => simp [WCost]
  | query_bind t _ ih =>
    simp only [WCost, construct_query_bind] at h ⊢
    rcases t with u | q
    · exact fun v => ih v (h v) hle
    · exact ⟨by omega, fun a ha => ih a (h.2 a ha) (by omega)⟩

theorem wCost_map_iff {α β : Type} (f : α → β) (oa : OracleComp (unifSpec + spec) α) (rem : ℕ) :
    WCost Ok wt (f <$> oa) rem ↔ WCost Ok wt oa rem := by
  induction oa using OracleComp.inductionOn generalizing rem with
  | pure _ => simp [WCost]
  | query_bind t _ ih =>
    simp only [map_bind, WCost, construct_query_bind]
    rcases t with u | q
    · exact forall_congr' fun v => ih v rem
    · exact and_congr_right fun _ => forall_congr' fun a => imp_congr_right fun _ => ih a _

theorem wCost_of_bind {α β : Type} {oa : OracleComp (unifSpec + spec) α}
    {ob : α → OracleComp (unifSpec + spec) β} {rem : ℕ}
    (hb : WCost Ok wt (oa >>= ob) rem) {a : α} (ha : a ∈ supportWhere Ok oa) :
    ∃ r ≤ rem, WCost Ok wt (ob a) r := by
  induction oa using OracleComp.inductionOn generalizing rem with
  | pure _ =>
    simp only [supportWhere, construct_pure, Set.mem_singleton_iff] at ha
    exact ⟨rem, le_rfl, by subst ha; simpa using hb⟩
  | query_bind t _ ih =>
    rw [bind_assoc] at hb
    simp only [WCost, supportWhere, construct_query_bind] at hb ha
    rcases t with u | q
    · obtain ⟨v, hv⟩ := Set.mem_iUnion.1 ha; exact ih v (hb v) hv
    · obtain ⟨y, hy, hv⟩ := by simpa [Set.mem_iUnion] using ha
      obtain ⟨r, hr, h⟩ := ih y (hb.2 y hy) hv
      exact ⟨r, by omega, h⟩

theorem wCost_query_inr_bind {β : Type} (q : spec.Domain)
    {ob : spec.Range q → OracleComp (unifSpec + spec) β} {rem : ℕ} :
    WCost Ok wt ((query (spec := unifSpec + spec) (.inr q) :
        OracleComp (unifSpec + spec) (spec.Range q)) >>= ob) rem ↔
      wt q ≤ rem ∧ ∀ a, Ok q a → WCost Ok wt (ob a) (rem - wt q) := by
  rw [query_eq_liftM]; simp only [WCost, construct_query_bind]

theorem mem_supportWhere_query_inr_bind {β : Type} (q : spec.Domain)
    {ob : spec.Range q → OracleComp (unifSpec + spec) β} {b : β} :
    b ∈ supportWhere Ok ((query (spec := unifSpec + spec) (.inr q) :
        OracleComp (unifSpec + spec) (spec.Range q)) >>= ob) ↔
      ∃ a, Ok q a ∧ b ∈ supportWhere Ok (ob a) := by
  rw [query_eq_liftM]; simp only [supportWhere, construct_query_bind, Set.mem_iUnion, exists_prop]

theorem wCost_where_iff {α : Type} (oa : OracleComp (unifSpec + spec) α) (rem : ℕ) :
    WCost (spec := specWhere spec Ok) (fun _ _ => True) wt (simulateQ (implWhere Ok) oa) rem ↔
      WCost Ok wt oa rem := by
  induction oa using OracleComp.inductionOn generalizing rem with
  | pure _ => simp [WCost]
  | query_bind t _ ih =>
    rcases t with u | q
    · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, implWhere]
      rw [query_eq_liftM]; simp only [WCost, construct_query_bind]
      exact forall_congr' fun v => ih v rem
    · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, implWhere,
        liftM, monadLift_self, id_eq, bind_map_left]
      rw [wCost_query_inr_bind]; simp only [WCost, construct_query_bind]
      exact and_congr_right fun _ =>
        ⟨fun h a ha => (ih a _).1 (h ⟨a, ha⟩ trivial), fun h a _ => (ih a.1 _).2 (h a.1 a.2)⟩

end WCostLemmas

/-! ## 2. `WCost` from guarded wire bounds, and along a `WireIso` -/

theorem wCost_of_guarded {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {wt : I.Tag → ℕ} (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hPA : ∀ g x y, Q g x → P ⟨g, x⟩ y → A g x y) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α) :
    ∀ rem, GuardedQueriesWithin I A Q wt rem oa → WCost P (fun q => wt q.1) oa rem := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _; simp [WCost]
  | query_bind t _ ih =>
    intro rem h
    unfold GuardedQueriesWithin at h
    rcases t with u | ⟨g, x⟩
    · rw [run_simulateQ_ansGuard_inl] at h
      simp only [WireQueriesWithin, WCost, construct_query_bind] at h ⊢
      exact fun v => ih v rem (h v)
    · rw [run_simulateQ_ansGuard_inr] at h
      simp only [WireQueriesWithin, WCost, construct_query_bind] at h ⊢
      exact ⟨h.1, fun y hy => ih y _ (by simpa [GuardedQueriesWithin, WireQueriesWithin, hPA g x y h.2.1 hy] using h.2.2 y)⟩

theorem wCost_simulateQ_wireIso {ιS ιS' : Type} {S₀ : OracleSpec ιS} {S' : OracleSpec ιS'}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec S'.Domain] [BitCodec (Σ q : S'.Domain, S'.Range q)]
    (e : WireIso S₀ S')
    {Ok : ∀ q : S₀.Domain, S₀.Range q → Prop} {Ok' : ∀ q : S'.Domain, S'.Range q → Prop}
    {wt : S₀.Domain → ℕ} {wt' : S'.Domain → ℕ}
    (hOk : ∀ q a, Ok' (e.toQ q) a → Ok q (e.ansBack q a)) (hwt : ∀ q, wt' (e.toQ q) ≤ wt q)
    {α : Type} (oa : OracleComp (unifSpec + S₀) α) :
    ∀ rem, WCost Ok wt oa rem → WCost Ok' wt' (simulateQ e.impl oa) rem := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _; simp [WCost]
  | query_bind t _ ih =>
    intro rem h
    simp only [WCost, construct_query_bind] at h
    rcases t with u | q
    · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        WireIso.impl_inl]
      rw [query_eq_liftM]; simp only [WCost]; exact fun v => ih v rem (h v)
    · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        WireIso.impl, liftM, monadLift_self, id_eq, bind_map_left]
      rw [wCost_query_inr_bind]
      have hw := hwt q
      exact ⟨by omega, fun a ha => wCost_mono (ih _ _ (h.2 _ (hOk q a ha))) (by omega)⟩

/-! ## 3. `WCost` on `ramRunWithin` ⇒ `ramMPrimCountAt` -/

section RamCount

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : ℕ}

theorem ramStepWithin_query_casesT (w : ℕ) (M : RAMMacros) (maxTime : ℕ)
    (p : RAMProgram r) (c : RAMCfg r) {ptr len o ol : Fin r}
    (hpc : p[c.pc]? = some (.query ptr len o ol)) :
    (∀ s ∈ support (ramStepWithin (spec := spec) w M maxTime p c), s = .fault) ∨
    ∃ (q : spec.Domain) (rest : List Bool) (k : spec.Range q → RAMStep r),
      c.time + 1 + wordsFor w (c.data.regs len) ≤ maxTime ∧
      BitCodec.decode (α := spec.Domain)
          (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rest) ∧
      (∀ ans c', k ans = .next c' →
        c'.time = c.time + 1 + wordsFor w (c.data.regs len) +
          (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q', spec.Range q'))).length) ∧
      ramStepWithin (spec := spec) w M maxTime p c =
        ((query (spec := unifSpec + spec) (.inr q) : OracleComp (unifSpec + spec) (spec.Range q)) >>=
          fun ans => pure (k ans)) := by
  have pull_if (P : Prop) [Decidable P] (x y : RAMStep r) :
      (if P then (pure x : OracleComp (unifSpec + spec) (RAMStep r)) else pure y) =
        pure (if P then x else y) := by split_ifs <;> rfl
  unfold ramStepWithin; simp only [hpc]
  split_ifs with hpre
  · by_cases hf : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len))
    · rcases hd : BitCodec.decode (α := spec.Domain)
          (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with _ | ⟨q, rest⟩
      · left; unfold ramStep; simp [hpc, hf, hd]
      · right
        obtain ⟨k₀, hk₀, hst⟩ : ∃ k₀ : spec.Range q → RAMStep r,
            (∀ ans c', k₀ ans = .next c' → c'.time = c.time + 1 + wordsFor w (c.data.regs len) +
              (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q', spec.Range q'))).length) ∧
            ramStep (spec := spec) w M p c = ((query (spec := unifSpec + spec) (.inr q) :
              OracleComp (unifSpec + spec) (spec.Range q)) >>= fun ans => pure (k₀ ans)) := by
          unfold ramStep; simp only [hpc, hf, ↓reduceIte, hd, pull_if]
          exact ⟨_, fun ans c' h => by split_ifs at h; cases h; rfl, rfl⟩
        rw [hst, bind_assoc]
        refine ⟨q, rest, fun ans => match k₀ ans with
            | .next c' => if c'.time ≤ maxTime then .next c' else .fault
            | .halt out c' => if c'.time ≤ maxTime then .halt out c' else .fault
            | .fault => .fault,
          by simpa [ramInstrPreCost, Nat.add_assoc] using hpre, rfl, ?_,
          bind_congr fun ans => by simp only [pure_bind]; cases k₀ ans <;> simp [pull_if]⟩
        intro ans c' h; cases hka : k₀ ans <;> simp only [hka] at h
        · split_ifs at h; cases h; exact hk₀ ans _ hka
        · split_ifs at h
        · cases h
    · left; unfold ramStep; simp [hpc, hf]
  · left; simp

theorem ramMPrimCountAt_of_wCost (ansB : spec.Domain → ℕ) (wt : spec.Domain → ℕ)
    (hHead : ∀ (bs : List Bool) (q : spec.Domain) (rest : List Bool),
      BitCodec.decode (α := spec.Domain) bs = some (q, rest) → bs.head? = some false → 1 ≤ wt q)
    (w : ℕ) (p : RAMProgram r) (maxTime : ℕ) :
    ∀ (fuel rem : ℕ) (c : RAMCfg r),
      WCost (ShortAnsAt spec ansB) wt (ramRunWithin w RAMMacros.none p maxTime fuel c) rem →
      ramMPrimCountAt spec w p maxTime ansB fuel rem c
  | 0, _, _, _ => trivial
  | fuel + 1, rem, c, hW => by
    simp only [ramRunWithin] at hW
    intro st hst
    rw [supportAnsAt_eq_supportWhere] at hst
    rcases st with c' | ⟨_, _⟩ | _
    · dsimp only
      split
      · rename_i ptr len o ol hpc
        rcases ramStepWithin_query_casesT (spec := spec) w RAMMacros.none maxTime p c hpc with
          hF | ⟨q, rest, _, _, hd, _, hstep⟩
        · exact nomatch hF _ (supportWhere_subset_support _ _ hst)
        · rw [hstep, bind_assoc, wCost_query_inr_bind] at hW
          rw [hstep, mem_supportWhere_query_inr_bind] at hst
          obtain ⟨a, ha, hka⟩ := hst
          simp only [supportWhere, construct_pure, Set.mem_singleton_iff] at hka
          have hc := hW.2 a ha; rw [pure_bind, ← hka] at hc
          split_ifs with hh
          · have h1 := hHead _ q rest hd hh
            exact ⟨by omega, ramMPrimCountAt_of_wCost ansB wt hHead w p maxTime fuel _ _
              (wCost_mono hc (by omega))⟩
          · exact ramMPrimCountAt_of_wCost ansB wt hHead w p maxTime fuel _ _
              (wCost_mono hc (by omega))
      · obtain ⟨r', hr, h⟩ := wCost_of_bind hW hst
        exact ramMPrimCountAt_of_wCost ansB wt hHead w p maxTime fuel _ _ (wCost_mono h hr)
    · trivial
    · trivial

end RamCount

/-! ## 4. `ρ`-specialized guarded wire bound (`Comp.queriesAt`) -/

theorem wireEval_queriesWithinAt {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (wt : I.Tag → ℕ) (wsmp : I.smp.Samp → ℕ) {Γ : List (Ty S)} {t : Ty S}
    (cm : Comp O I Γ t) :
    ∀ (ρ : Env Γ), compQFit A Q cm ρ →
      GuardedQueriesWithin I A Q wt (cm.queriesAt wt wsmp ρ) (wireEval cm ρ) := by
  induction cm with
  | ret _ => intro _ _; exact GuardedQueriesWithin.pure _ _
  | bind c k ihc ihk =>
    intro ρ hc; simp only [Comp.queriesAt]
    rcases hpe : c.pureEval? ρ with _ | x
    · exact GuardedQueriesWithin.bind (ihc ρ hc.1) fun x hx =>
        wireEval_queriesWithin A Q wt wsmp k (.cons x ρ) (hc.2 x hx)
    · have hpure := Computational.Proofs.WordRAM.Form1.GenOKCAt.wireEval_eq_pure_of_pureEval?
        c ρ hpe
      have hx : x ∈ gsupp I A (wireEval c ρ) := hpure ▸
        Computational.Proofs.WordRAM.Compile.BlobAIQ.mem_gsupp_pure_self A x
      refine GuardedQueriesWithin.bind (ihc ρ hc.1) fun y hy => ?_
      obtain rfl := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_pure (hpure ▸ hy)
      exact ihk (.cons y ρ) (hc.2 y hx)
  | ite b _ _ ihc ihd =>
    intro ρ hc; simp only [wireEval, Comp.queriesAt, compQFit] at hc ⊢
    split <;> [exact ihc ρ (by simpa [*] using hc); exact ihd ρ (by simpa [*] using hc)]
  | caseOpt e _ _ ihn ihs =>
    intro ρ hc; simp only [wireEval, Comp.queriesAt, compQFit] at hc ⊢
    rcases he : e.eval ρ with _ | x <;> simp only [he] at hc ⊢
    · exact ihn ρ hc
    · exact ihs (.cons x ρ) hc
  | caseSum e _ _ ihl ihr =>
    intro ρ hc; simp only [wireEval, Comp.queriesAt, compQFit] at hc ⊢
    rcases he : e.eval ρ with x | y <;> simp only [he] at hc ⊢
    · exact ihl (.cons x ρ) hc
    · exact ihr (.cons y ρ) hc
  | sample _ _ | query _ _ | iter _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _
  | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
    exact fun ρ hc => wireEval_queriesWithin A Q wt wsmp _ ρ hc

/-! ## 5. `PhaseOK` ⇒ weighted phase cost ⇒ `RAMPhaseMPrimCountAt` -/

section PhaseCount

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

theorem phaseOK_wCost_ramRunPhase (w : ℕ) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (Ans : AnsPred I)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (p : RAMProgram numRegs) (fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOK w M enc Ans p fuel snap bs cm ρ m Rel)
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hPA : ∀ g x y, Q_dom g x → P ⟨g, x⟩ y → Ans g x y)
    (wt : I.Tag → ℕ) (B : ℕ) (hGQ : GuardedQueriesWithin I Ans Q_dom wt B (wireEval cm ρ)) :
    WCost P (fun q => wt q.1) (ramRunPhase (spec := wireSpec I) w M p fuel snap bs) B := by
  obtain ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len, hload, hP,
    hpre, hfits, hok, hS, hhalt, hF, hsuf⟩ := h
  obtain ⟨F, hEqA, hJ, hB⟩ := hok ρ hb
  have hP1 : (gP c0).pc = lP := by
    obtain ⟨⟨hpc, -⟩, -⟩ := hP.post c0 ⟨ramLoad_pc hload, rfl⟩ (gP c0) (by simp); simpa using hpc
  have hB0 : BlockSpec (spec := wireSpec I) w M p (0 + lP) lB (fun c => c = gP c0)
      (fun _ c' => some c' ∈ support (Option.map Prod.snd <$> F (gP c0))) (time ρ)
      (fun _ => Option.map Prod.snd <$> F (gP c0)) := by
    rw [Nat.zero_add]
    exact (blockSpec_supp ((hB.mono (Pre' := fun c => c.pc = lP ∧ c = gP c0)
      (Post' := fun _ c' => c'.pc = lP + lB ∧ True)
      (fun _ hc => ⟨hc.1, hc.2 ▸ ⟨hpre, hfits⟩⟩) (fun _ _ _ h => ⟨h.1, trivial⟩) le_rfl).congr_f
      (f' := fun _ => Option.map Prod.snd <$> F (gP c0)) fun _ hc => by rw [hc.2])).mono
      (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.2⟩) le_rfl
  have hPB := BlockSpec.seq (blockSpec_supp hP) hB0 fun _ _ _ h1 _ h2 => by
    subst h1; simpa [eq_comm] using h2.2
  have hsufz : ∀ z, some z ∈ support (F (gP c0)) → PreS z.2 ∧
      Fits w ((gS z.2).data.regs ptr + wordsFor w ((gS z.2).data.regs len)) ∧
      wordsFor w ((gS z.2).data.regs len) ≤ hw := fun z hz => by
    have hpc : z.2.pc = lP + lB := ((hB.post (gP c0) ⟨hP1, hpre, hfits⟩ z.2
      (by rw [support_map]; exact ⟨some z, hz, rfl⟩)).1).1
    have hs := hsuf z.1 z.2 hpc (hJ (gP c0) ⟨hpre, hfits⟩ z.1 z.2 hz)
    exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
  have hS0 : BlockSpec (spec := wireSpec I) w M p (0 + (lP + lB)) lS PreS (fun _ _ => True) tS
      (fun c => pure (some (gS c))) := by rw [Nat.zero_add]; exact hS
  have hBlk := (BlockSpec.seq (blockSpec_supp hPB) hS0 (by
    rintro _ _ - rfl - ⟨-, hs⟩
    simp only [obind_pure_some, support_map, Set.mem_image] at hs
    obtain ⟨_ | z, ho, he⟩ := hs
    · cases he
    · cases he; exact (hsufz z ho).1)).congr_f (f' := fun _ => Option.map (gS ∘ Prod.snd) <$> F (gP c0))
    (by rintro _ ⟨-, rfl⟩; simp only [obind_pure_some]; exact obind_map_det _ Prod.snd gS)
  have hEq := simulateQ_of_compOK_eq_q (implWhere P) Q_dom wt Ans
    (answersInQ_implWhere Ans Q_dom P hPA) cm ρ (F (gP c0)) (hEqA (gP c0)) hGQ
  have hnn : none ∉ support (simulateQ (implWhere P) (F (gP c0))) := fun hn => by
    have h1 : none ∈ support (Option.map Prod.fst <$> simulateQ (implWhere P) (F (gP c0))) := by
      rw [support_map]; exact ⟨none, hn, rfl⟩
    rw [hEq, support_map] at h1; obtain ⟨_, -, he⟩ := h1; cases he
  have hsim := fun c' hc' => (mem_support_sim_map_some (implWhere P) (gS ∘ Prod.snd) (F (gP c0)) c').1 hc'
  have hPhaseEq := ramRunPhase_sim_eq (implWhere P) w M p fuel snap bs hload hBlk (c0 := c0) rfl
    ptr len hhalt ((none_mem_support_sim_map (implWhere P) _ _).not.2 hnn)
    (fun c' hc' => let ⟨z, hz, he⟩ := hsim c' hc'; he ▸ (hsufz z (Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset _ _ hz)).2.1)
    (fun c' hc' => let ⟨z, hz, he⟩ := hsim c' hc'; he ▸ (hsufz z (Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset _ _ hz)).2.2)
    (hw := hw) (by omega)
  rw [← wCost_where_iff, hPhaseEq, simulateQ_map, simulateQ_map, wCost_map_iff, wCost_map_iff,
    ← wCost_map_iff (Option.map Prod.fst), hEq, wCost_map_iff]
  exact (wCost_where_iff _ _).2 (wCost_of_guarded P hPA _ B hGQ)

theorem ramPhaseMPrimCountAt_queriesAt_of_phaseOK {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso (wireSpec I) W) (ansW : W.Domain → ℕ) (wtW : W.Domain → ℕ)
    (hHead : ∀ (bs : List Bool) (q : W.Domain) (rest : List Bool),
      BitCodec.decode (α := W.Domain) bs = some (q, rest) → bs.head? = some false → 1 ≤ wtW q)
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (Ans : AnsPred I)
    (p : RAMProgram numRegs) (fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOK w RAMMacros.none enc Ans p fuel snap bs cm ρ m Rel)
    (hPA : ∀ g x y, ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y → Ans g x y)
    (wt : I.Tag → ℕ) (hwt : ∀ g x, wtW (e.toQ ⟨g, x⟩) ≤ wt g) :
    RAMPhaseMPrimCountAt W w p fuel (cm.queriesAt wt (fun _ => 0) ρ) ansW snap bs := by
  have h1 := phaseOK_wCost_ramRunPhase w RAMMacros.none enc Ans (fun _ _ => True) p fuel snap bs
    cm ρ m Rel h (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) (fun g x y _ hy => hPA g x y hy) wt _
    (wireEval_queriesWithinAt Ans (fun _ _ => True) wt (fun _ => 0) cm ρ (compQFit_true Ans cm ρ))
  intro c0 hload
  simp only [ramRunPhase, hload] at h1
  have h2 := wCost_simulateQ_wireIso e (Ok' := ShortAnsAt W ansW) (wt' := wtW)
    (fun q a ha => (shortAnsAt_wireIso_iff e ansW q a).1 ha) (fun q => hwt q.1 q.2) _ _ h1
  rw [← ramRunWithin_transport e] at h2
  exact ramMPrimCountAt_of_wCost ansW wtW hHead w p fuel fuel _ c0 h2

end PhaseCount

/-! ## 6. Head-`false` decodes in a sum spec are left queries -/

theorem decode_sum_head_false_isLeft {α β : Type} [BitCodec α] [BitCodec β] (bs : List Bool)
    (q : α ⊕ β) (rest : List Bool) (h : BitCodec.decode (α := α ⊕ β) bs = some (q, rest))
    (hh : bs.head? = some false) : q.isLeft = true := by
  rcases bs with _ | ⟨b, bs⟩
  · simp at hh
  · obtain rfl : b = false := by simpa using hh
    change ((BitCodec.decode (α := α) bs).map fun (a, tail) => ((.inl a : α ⊕ β), tail)) =
      some (q, rest) at h
    rcases hd : BitCodec.decode (α := α) bs with _ | ⟨a, tail⟩ <;> rw [hd] at h
    · simp at h
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h); rfl

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt
