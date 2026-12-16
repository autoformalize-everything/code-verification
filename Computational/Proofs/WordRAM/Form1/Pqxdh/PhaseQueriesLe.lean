/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`PhaseOK`, `PhaseOKG`, `WireIso`, `RAMPhaseHaltsAt` in statements)
public import Computational.Proofs.WordRAM.Form1.PhaseOKGHalts
-- proof-setup: allow-public-import (`WireIso` in statements)
public import Computational.Proofs.WordRAM.Session.WireTransport
-- proof-setup: allow-public-import (`RAMPhaseHaltsAt`, `ShortAnsAt`, `supportAnsAt` in statements)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge

/-!
# Per-phase oracle-query bounds and `WireIso` transport for `PhaseOK` / `PhaseOKG` (`PhaseQueriesLe`)

Untrusted, proofs only. Extends `PhaseOKHalts.phaseOK_where_halts` and
`PhaseOKGHalts.phaseOKG_where_halts` with the halting configuration's oracle-query count bound
`c.queries ≤ cm.queries (fun _ => 1) (fun _ => 0)` (including a query-conditioned `compQFit`
variant `phaseOKG_q_where_halts_queries`), plus `WireIso` pullbacks (`ramPhaseHaltsAt_wireIso`,
`evalRAMPhase_honest_wireIso`) and one-shot `RAMPhaseHaltsAt` builders.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMCfg RAMMacros RAMProgram RAMSnapshot RAMStep ShortAnsAt
  evalRAMPhase ramLiftCoins ramLoad ramRunPhase ramRunWithin ramStep ramStepWithin supportAnsAt
  wordsFor)
open _root_.ReductionDsl (Comp Env Iface Ops Sig Ty)
open Computational.Proofs.WordRAM.RamLib.Run (obind obind_pure_some)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred FrameDiscipline ansGuard gsupp guardRun
  numRegs wireEval wireEvalA wireSpec)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut ramLoad_pc ramLoad_time)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK blockSpec_supp obind_map_det)
open Computational.Proofs.WordRAM.Compile.CompileSim (AnswersInQ GuardedQueriesWithin PhaseOKG
  WireQueriesWithin compQFit simulateQ_ansGuard_run_q wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (implWhere supportWhere
  supportWhere_eq_support_simulateQ supportWhere_mono)
open Computational.Proofs.WordRAM.Form1.PhaseFromSpec (haltCfg ramRunPhase_sim_eq)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso evalRAMPhase_transport
  ramRunPhase_transport)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (RAMPhaseHaltsAt supportHonest)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (ramPhaseHaltsAt_of_where
  supportAnsAt_eq_supportWhere supportHonest_eq_supportWhere)

/-! ## 1. Right-query count predicate (`RightQueriesWithin`) -/

/-- Every path of `oa` issues at most `rem` `.inr` queries (coin `.inl` queries cost `0`). -/
@[expose] def RightQueriesWithin {ι : Type} {spec : OracleSpec ι} {α : Type}
    (oa : OracleComp (unifSpec + spec) α) : ℕ → Prop :=
  OracleComp.construct
    (C := fun _ => ℕ → Prop)
    (fun _ _ => True)
    (fun q _ r rem => match q with
      | .inl _ => ∀ u, r u rem
      | .inr _ => 1 ≤ rem ∧ ∀ a, r a (rem - 1))
    oa

section RightQueries

variable {ι : Type} {spec : OracleSpec ι}

theorem rightQueriesWithin_mono {α : Type} {oa : OracleComp (unifSpec + spec) α} {m n : ℕ}
    (h : RightQueriesWithin oa m) (hle : m ≤ n) : RightQueriesWithin oa n := by
  induction oa using OracleComp.inductionOn generalizing m n with
  | pure a => simp [RightQueriesWithin]
  | query_bind t mx ih =>
    simp only [RightQueriesWithin, construct_query_bind] at h ⊢
    rcases t with u | q
    · exact fun v => ih v (h v) hle
    · exact ⟨by omega, fun a => ih a (h.2 a) (by omega)⟩

theorem rightQueriesWithin_map_iff {α β : Type} (f : α → β)
    (oa : OracleComp (unifSpec + spec) α) (rem : ℕ) :
    RightQueriesWithin (f <$> oa) rem ↔ RightQueriesWithin oa rem := by
  induction oa using OracleComp.inductionOn generalizing rem with
  | pure a => simp [RightQueriesWithin]
  | query_bind t mx ih =>
    simp only [map_bind, RightQueriesWithin, construct_query_bind]
    rcases t with u | q
    · exact forall_congr' fun v => ih v rem
    · exact and_congr_right fun _ => forall_congr' fun a => ih a (rem - 1)

theorem rightQueriesWithin_bind {α β : Type} {oa : OracleComp (unifSpec + spec) α}
    {ob : α → OracleComp (unifSpec + spec) β} {n₁ n₂ : ℕ}
    (ha : RightQueriesWithin oa n₁)
    (hb : ∀ a ∈ support oa, RightQueriesWithin (ob a) n₂) :
    RightQueriesWithin (oa >>= ob) (n₁ + n₂) := by
  induction oa using OracleComp.inductionOn generalizing n₁ with
  | pure a =>
    simp only [pure_bind]
    exact rightQueriesWithin_mono (hb a (by simp)) (by omega)
  | query_bind t mx ih =>
    simp only [RightQueriesWithin, construct_query_bind] at ha
    rw [bind_assoc]
    simp only [RightQueriesWithin, construct_query_bind]
    rcases t with u | q
    · intro v
      exact ih v (ha v) fun a ha' => hb a (by rw [mem_support_bind_iff]; exact ⟨v, by simp, ha'⟩)
    · refine ⟨by omega, fun y => ?_⟩
      have heq : n₁ + n₂ - 1 = n₁ - 1 + n₂ := by have := ha.1; omega
      rw [heq]
      exact ih y (ha.2 y) fun a ha' =>
        hb a (by rw [mem_support_bind_iff]; exact ⟨y, by simp, ha'⟩)

theorem rightQueriesWithin_of_bind_zero {α β : Type} {oa : OracleComp (unifSpec + spec) α}
    {ob : α → OracleComp (unifSpec + spec) β} {rem : ℕ}
    (h0 : RightQueriesWithin oa 0) (hb : RightQueriesWithin (oa >>= ob) rem)
    {a : α} (ha : a ∈ support oa) : RightQueriesWithin (ob a) rem := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    simp only [support_pure, Set.mem_singleton_iff] at ha
    subst ha
    simpa using hb
  | query_bind t mx ih =>
    simp only [RightQueriesWithin, construct_query_bind] at h0
    rw [bind_assoc] at hb
    simp only [RightQueriesWithin, construct_query_bind] at hb
    rcases t with u | q
    · rw [mem_support_bind_iff] at ha
      obtain ⟨v, -, ha'⟩ := ha
      exact ih v (h0 v) (hb v) ha'
    · omega

theorem rightQueriesWithin_ramLiftCoins {α : Type} (oa : OracleComp unifSpec α) :
    RightQueriesWithin (simulateQ (ramLiftCoins spec) oa) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [RightQueriesWithin]
  | query_bind u mx ih =>
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, ramLiftCoins]
    change RightQueriesWithin
      (liftM ((unifSpec + spec).query (.inl u)) >>= fun v => simulateQ (ramLiftCoins spec) (mx v)) 0
    simp only [RightQueriesWithin, construct_query_bind]
    exact ih

theorem rightQueriesWithin_simulateQ_zero {ι' : Type} {spec' : OracleSpec ι'}
    (impl : QueryImpl (unifSpec + spec) (OracleComp (unifSpec + spec')))
    (hInl : ∀ u, RightQueriesWithin (impl (.inl u)) 0) {α : Type}
    {oa : OracleComp (unifSpec + spec) α} (h0 : RightQueriesWithin oa 0) :
    RightQueriesWithin (simulateQ impl oa) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [RightQueriesWithin]
  | query_bind t mx ih =>
    simp only [RightQueriesWithin, construct_query_bind] at h0
    rcases t with u | q
    · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
      exact rightQueriesWithin_bind (hInl u) fun v _ => ih v (h0 v)
    · omega

theorem rightQueriesWithin_query_inl (u : ℕ) (rem : ℕ) :
    RightQueriesWithin
      (query (spec := unifSpec + spec) (.inl u) :
        OracleComp (unifSpec + spec) (unifSpec.Range u)) rem := by
  have hq : (query (spec := unifSpec + spec) (.inl u) :
      OracleComp (unifSpec + spec) (unifSpec.Range u)) =
      (liftM ((unifSpec + spec).query (.inl u)) >>= pure) := by simp
  rw [hq]
  simp only [RightQueriesWithin, construct_query_bind]
  intro _
  simp

theorem rightQueriesWithin_query_inr (q : spec.Domain) (rem : ℕ) :
    RightQueriesWithin
      (query (spec := unifSpec + spec) (.inr q) :
        OracleComp (unifSpec + spec) (spec.Range q)) (rem + 1) := by
  have hq : (query (spec := unifSpec + spec) (.inr q) :
      OracleComp (unifSpec + spec) (spec.Range q)) =
      (liftM ((unifSpec + spec).query (.inr q)) >>= pure) := by simp
  rw [hq]
  simp only [RightQueriesWithin, construct_query_bind]
  refine ⟨by omega, fun _ => ?_⟩
  simp

end RightQueries

/-! ## 2. `ramRunWithin` / `ramRunPhase` query count from `RightQueriesWithin` -/

section RamQueries

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : ℕ}

private theorem ramStep_cases (w : ℕ) (M : RAMMacros) (p : RAMProgram r) (c : RAMCfg r) :
    (RightQueriesWithin (ramStep (spec := spec) w M p c) 0 ∧
      ∀ s ∈ support (ramStep (spec := spec) w M p c),
        (∀ c', s = .next c' → c'.queries = c.queries) ∧
        (∀ out c', s = .halt out c' → c'.queries = c.queries)) ∨
    ∃ (q : spec.Domain) (k : spec.Range q → RAMStep r),
      ramStep (spec := spec) w M p c =
        ((query (spec := unifSpec + spec) (.inr q) : OracleComp (unifSpec + spec) (spec.Range q)) >>=
          fun ans => pure (k ans)) ∧
      ∀ ans, (∀ c', k ans = .next c' → c'.queries = c.queries + 1) ∧
        (∀ out c', k ans = .halt out c' → c'.queries = c.queries + 1) := by
  unfold ramStep
  dsimp only
  split
  · left; simp [RightQueriesWithin]
  · left; split_ifs <;> simp [RightQueriesWithin]
  · left; simp [RightQueriesWithin]
  · left; split_ifs <;> simp [RightQueriesWithin]
  · left; simp [RightQueriesWithin]
  · left; simp [RightQueriesWithin]
  · left; simp [RightQueriesWithin]
  · left; simp [RightQueriesWithin]
  · left
    refine ⟨?_, ?_⟩
    · exact rightQueriesWithin_bind (n₁ := 0) (n₂ := 0) (rightQueriesWithin_query_inl _ 0)
        fun _ _ => by split_ifs <;> simp [RightQueriesWithin]
    · intro s hs
      rw [mem_support_bind_iff] at hs
      obtain ⟨v, -, hs⟩ := hs
      split_ifs at hs <;> simp at hs <;> subst hs <;> simp
  · split_ifs with hf
    · cases BitCodec.decode (α := spec.Domain) _ with
      | none => left; simp [RightQueriesWithin]
      | some qr =>
        obtain ⟨q, _⟩ := qr
        right
        dsimp only
        have pull_if (P : Prop) [Decidable P] (x y : RAMStep r) :
            (if P then (pure x : OracleComp (unifSpec + spec) (RAMStep r)) else pure y) =
              pure (if P then x else y) := by split_ifs <;> rfl
        simp only [pull_if]
        refine ⟨q, _, rfl, fun ans => ?_⟩
        split_ifs <;> simp
    · left; simp [RightQueriesWithin]
  · split_ifs with hf
    · left
      refine ⟨?_, ?_⟩
      · exact rightQueriesWithin_bind (n₁ := 0) (n₂ := 0) (rightQueriesWithin_ramLiftCoins _)
          fun o _ => by rcases o with _ | bits <;> [simp [RightQueriesWithin];
            (dsimp only; split_ifs <;> simp [RightQueriesWithin])]
      · intro s hs
        rw [mem_support_bind_iff] at hs
        obtain ⟨o, -, hs⟩ := hs
        rcases o with _ | bits
        · simp at hs; subst hs; simp
        · dsimp only at hs; split_ifs at hs <;> simp at hs <;> subst hs <;> simp
    · left; simp [RightQueriesWithin]
  · left; split_ifs <;> simp [RightQueriesWithin]

private theorem ramStepWithin_cases (w : ℕ) (M : RAMMacros) (maxTime : ℕ) (p : RAMProgram r)
    (c : RAMCfg r) :
    (RightQueriesWithin (ramStepWithin (spec := spec) w M maxTime p c) 0 ∧
      ∀ s ∈ support (ramStepWithin (spec := spec) w M maxTime p c),
        (∀ c', s = .next c' → c'.queries = c.queries) ∧
        (∀ out c', s = .halt out c' → c'.queries = c.queries)) ∨
    ∃ (q : spec.Domain) (k : spec.Range q → RAMStep r),
      ramStepWithin (spec := spec) w M maxTime p c =
        ((query (spec := unifSpec + spec) (.inr q) : OracleComp (unifSpec + spec) (spec.Range q)) >>=
          fun ans => pure (k ans)) ∧
      ∀ ans, (∀ c', k ans = .next c' → c'.queries = c.queries + 1) ∧
        (∀ out c', k ans = .halt out c' → c'.queries = c.queries + 1) := by
  unfold ramStepWithin
  split
  · left; simp [RightQueriesWithin]
  · split_ifs with hpre
    · rcases ramStep_cases (spec := spec) w M p c with ⟨h0, hsupp⟩ | ⟨q, k, hstep, hk⟩
      · left
        refine ⟨?_, ?_⟩
        · exact rightQueriesWithin_bind (n₁ := 0) (n₂ := 0) h0 fun s _ => by
            cases s with
            | next c' => dsimp only; split_ifs <;> simp [RightQueriesWithin]
            | halt out c' => dsimp only; split_ifs <;> simp [RightQueriesWithin]
            | fault => simp [RightQueriesWithin]
        · intro s hs
          rw [mem_support_bind_iff] at hs
          obtain ⟨s₀, hs₀, hs⟩ := hs
          have hq := hsupp s₀ hs₀
          cases s₀ with
          | next c' => dsimp only at hs; split_ifs at hs <;> simp at hs <;> subst hs <;> simp [hq.1 c' rfl]
          | halt out c' => dsimp only at hs; split_ifs at hs <;> simp at hs <;> subst hs <;> simp [hq.2 out c' rfl]
          | fault => simp at hs; subst hs; simp
      · right
        rw [hstep, bind_assoc]
        refine ⟨q, fun ans => match k ans with
          | .next c' => if c'.time ≤ maxTime then .next c' else .fault
          | .halt out c' => if c'.time ≤ maxTime then .halt out c' else .fault
          | .fault => .fault, ?_, fun ans => ?_⟩
        · refine bind_congr fun ans => ?_
          rw [pure_bind]
          cases h : k ans with
          | next c' => simp only [h]; split_ifs <;> rfl
          | halt out c' => simp only [h]; split_ifs <;> rfl
          | fault => simp only [h]
        · have hka := hk ans
          cases h : k ans with
          | next c₁ => simp only [h]; split_ifs <;> simp [hka.1 c₁ h]
          | halt out₁ c₁ => simp only [h]; split_ifs <;> simp [hka.2 out₁ c₁ h]
          | fault => simp only [h]; simp
    · left; simp [RightQueriesWithin]

/-- Simulated `ramRunWithin` increments `c.queries` by at most the `.inr`-query cap `Q`. -/
theorem ramRunWithin_sim_queries_le {ι' : Type} {spec' : OracleSpec ι'}
    (impl : QueryImpl (unifSpec + spec) (OracleComp (unifSpec + spec')))
    (hInl : ∀ u, RightQueriesWithin (impl (.inl u)) 0)
    (hInr : ∀ q, ∃ (q' : spec'.Domain) (f : spec'.Range q' → spec.Range q),
      impl (.inr q) =
        f <$> (query (spec := unifSpec + spec') (.inr q') :
          OracleComp (unifSpec + spec') (spec'.Range q')))
    (w : ℕ) (M : RAMMacros) (p : RAMProgram r) (maxTime : ℕ) :
    ∀ (n Q : ℕ) (c : RAMCfg r) (out : List Bool) (c' : RAMCfg r),
      RightQueriesWithin (simulateQ impl (ramRunWithin (spec := spec) w M p maxTime n c)) Q →
      some (out, c') ∈ support (simulateQ impl (ramRunWithin (spec := spec) w M p maxTime n c)) →
      c'.queries ≤ c.queries + Q
  | 0, _, _, _, _, _, hmem => by simp [ramRunWithin] at hmem
  | n + 1, Q, c, out, c', hRQ, hmem => by
    unfold ramRunWithin at hRQ hmem
    rw [simulateQ_bind] at hRQ hmem
    rcases ramStepWithin_cases (spec := spec) w M maxTime p c with ⟨h0, hsupp⟩ | ⟨q, k, hstep, hk⟩
    · have h0' : RightQueriesWithin (simulateQ impl (ramStepWithin w M maxTime p c)) 0 :=
        rightQueriesWithin_simulateQ_zero impl hInl h0
      rw [mem_support_bind_iff] at hmem
      obtain ⟨s, hs, hcont⟩ := hmem
      have hRcont := rightQueriesWithin_of_bind_zero h0' hRQ hs
      have hs0 := Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset impl _ hs
      have hqs := hsupp s hs0
      cases s with
      | next c₁ =>
        have hle := ramRunWithin_sim_queries_le impl hInl hInr w M p maxTime n Q c₁ out c'
          hRcont hcont
        have hq1 := hqs.1 c₁ rfl
        omega
      | halt out₁ c₁ =>
        have hq1 := hqs.2 out₁ c₁ rfl
        simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Option.some.injEq,
          Prod.mk.injEq] at hcont
        obtain ⟨_, rfl⟩ := hcont
        omega
      | fault => simp at hcont
    · obtain ⟨q', f, hq⟩ := hInr q
      have hsim : simulateQ impl (ramStepWithin w M maxTime p c) =
          ((query (spec := unifSpec + spec') (.inr q') :
              OracleComp (unifSpec + spec') (spec'.Range q')) >>=
            fun a' => pure (k (f a'))) := by
        rw [hstep, simulateQ_bind]
        have hq0 : simulateQ impl
            (query (spec := unifSpec + spec) (.inr q) : OracleComp (unifSpec + spec) (spec.Range q)) =
            impl (.inr q) := by
          simp
        rw [hq0, hq, bind_map_left]
        refine bind_congr fun a' => ?_
        simp
      rw [hsim, bind_assoc] at hRQ hmem
      have hq_lift : (query (spec := unifSpec + spec') (.inr q') :
          OracleComp (unifSpec + spec') (spec'.Range q')) =
          liftM ((unifSpec + spec').query (.inr q')) := by simp
      rw [hq_lift] at hRQ
      simp only [RightQueriesWithin, construct_query_bind, pure_bind] at hRQ
      obtain ⟨hQ1, hQcont⟩ := hRQ
      rw [mem_support_bind_iff] at hmem
      obtain ⟨a', -, hcont⟩ := hmem
      have hRa : RightQueriesWithin
          (simulateQ impl (match k (f a') with
            | .next c₁ => ramRunWithin w M p maxTime n c₁
            | .halt out₁ c₁ => pure (some (out₁, c₁))
            | .fault => pure none)) (Q - 1) := hQcont a'
      rw [pure_bind] at hcont
      have hka := hk (f a')
      cases hkf : k (f a') with
      | next c₁ =>
        rw [hkf] at hRa hcont
        have hle := ramRunWithin_sim_queries_le impl hInl hInr w M p maxTime n (Q - 1) c₁ out c'
          hRa hcont
        have hq1 := hka.1 c₁ hkf
        omega
      | halt out₁ c₁ =>
        have hq1 := hka.2 out₁ c₁ hkf
        rw [hkf] at hcont
        simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Option.some.injEq,
          Prod.mk.injEq] at hcont
        obtain ⟨_, rfl⟩ := hcont
        omega
      | fault =>
        rw [hkf] at hcont
        simp at hcont

private theorem ramLoad_queries {w : ℕ} {snap : RAMSnapshot r} {bs : List Bool} {c0 : RAMCfg r}
    (h : ramLoad w snap bs = some c0) : c0.queries = 0 := by
  unfold ramLoad at h
  dsimp only at h
  split_ifs at h with hf
  cases h
  rfl

/-- Simulated `ramRunPhase` bounds `c.queries ≤ Q` whenever `RightQueriesWithin … Q` holds. -/
theorem ramRunPhase_sim_queries_le {ι' : Type} {spec' : OracleSpec ι'}
    (impl : QueryImpl (unifSpec + spec) (OracleComp (unifSpec + spec')))
    (hInl : ∀ u, RightQueriesWithin (impl (.inl u)) 0)
    (hInr : ∀ q, ∃ (q' : spec'.Domain) (f : spec'.Range q' → spec.Range q),
      impl (.inr q) =
        f <$> (query (spec := unifSpec + spec') (.inr q') :
          OracleComp (unifSpec + spec') (spec'.Range q')))
    (w : ℕ) (M : RAMMacros) (p : RAMProgram r) (fuel : ℕ) (snap : RAMSnapshot r) (bs : List Bool)
    (Q : ℕ) (hRQ : RightQueriesWithin (simulateQ impl (ramRunPhase (spec := spec) w M p fuel snap bs)) Q)
    {out : List Bool} {c : RAMCfg r}
    (hmem : some (out, c) ∈ support (simulateQ impl (ramRunPhase (spec := spec) w M p fuel snap bs))) :
    c.queries ≤ Q := by
  unfold ramRunPhase at hRQ hmem
  rcases hload : ramLoad w snap bs with _ | c0
  · rw [hload] at hmem; simp at hmem
  · rw [hload] at hRQ hmem
    have hle := ramRunWithin_sim_queries_le impl hInl hInr w M p fuel fuel Q c0 out c hRQ hmem
    have hq0 := ramLoad_queries hload
    omega

/-- `implWhere P` satisfies the coin/query hypotheses of `ramRunPhase_sim_queries_le`. -/
theorem ramRunPhase_where_queries_le (P : ∀ q : spec.Domain, spec.Range q → Prop)
    (w : ℕ) (M : RAMMacros) (p : RAMProgram r) (fuel : ℕ) (snap : RAMSnapshot r) (bs : List Bool)
    (Q : ℕ)
    (hRQ : RightQueriesWithin
      (simulateQ (implWhere P) (ramRunPhase (spec := spec) w M p fuel snap bs)) Q)
    {out : List Bool} {c : RAMCfg r}
    (hmem : some (out, c) ∈ supportWhere P (ramRunPhase (spec := spec) w M p fuel snap bs)) :
    c.queries ≤ Q := by
  rw [supportWhere_eq_support_simulateQ] at hmem
  refine ramRunPhase_sim_queries_le (implWhere P) ?_ ?_ w M p fuel snap bs Q hRQ hmem
  · intro u
    exact rightQueriesWithin_query_inl u 0
  · intro q
    exact ⟨q, Subtype.val, rfl⟩

end RamQueries

/-! ## 3. `PhaseOK` / `PhaseOKG` halting with `c.queries ≤ cm.queries (fun _ => 1) (fun _ => 0)` -/

section CompQueries

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Trivial `compQFit` at `Q := fun _ _ => True`. -/
theorem compQFit_true (A : AnsPred I) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) :
    ∀ ρ : Env Γ, compQFit A (fun _ _ => True) cm ρ := by
  induction cm with
  | ret _ => intro _; trivial
  | bind _ _ ihc ihk => intro ρ; exact ⟨ihc ρ, fun x _ => ihk (.cons x ρ)⟩
  | ite b _ _ ihc ihd =>
    intro ρ; simp only [compQFit]; split <;> [exact ihc ρ; exact ihd ρ]
  | caseOpt e _ _ ihn ihs =>
    intro ρ; simp only [compQFit]; cases e.eval ρ <;> [exact ihn ρ; exact ihs _]
  | caseSum e _ _ ihl ihr =>
    intro ρ; simp only [compQFit]; cases e.eval ρ <;> [exact ihl _; exact ihr _]
  | sample _ _ => intro _; trivial
  | query _ _ => intro _; trivial
  | iter _ _ _ ih => intro _ _ _ _ _; exact ih _
  | findM _ _ _ ih => intro _ _ _; exact ih _
  | anyM _ _ _ ih => intro _ _ _; exact ih _
  | mapM _ _ _ ih => intro _ _ _; exact ih _
  | consumeFirstM _ _ _ _ ih => intro _ _ _; exact ih _
  | foldM _ _ _ _ ih => intro _ _ _ _ _ _ _; exact ih _

theorem wireQueriesWithin_map_iff (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (wt : I.Tag → ℕ)
    {α β : Type} (f : α → β) (oa : OracleComp (unifSpec + wireSpec I) α) (rem : ℕ) :
    WireQueriesWithin I Q wt (f <$> oa) rem ↔ WireQueriesWithin I Q wt oa rem := by
  induction oa using OracleComp.inductionOn generalizing rem with
  | pure a => simp [WireQueriesWithin]
  | query_bind t mx ih =>
    simp only [map_bind, WireQueriesWithin, construct_query_bind]
    rcases t with u | ⟨g, x⟩
    · exact forall_congr' fun v => ih v rem
    · exact and_congr_right fun _ => and_congr_right fun _ =>
        forall_congr' fun y => ih y (rem - wt g)

private theorem guardRun_eq_map_join (A : AnsPred I) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) (Option α)) :
    guardRun I A oa = Option.join <$> (simulateQ (ansGuard I A) oa).run := by
  unfold guardRun
  rw [map_eq_bind_pure_comp]
  rfl

/-- Transfer `GuardedQueriesWithin` from `wireEval cm ρ` to a `CompOK`/`CompOKG` model `Fz`. -/
theorem guardedQueriesWithin_of_compOK_eq {A : AnsPred I}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {wt : I.Tag → ℕ} {rem : ℕ}
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {ρ : Env Γ} {β : Type}
    {Fz : OracleComp (unifSpec + wireSpec I) (Option (t.denote × β))}
    (hEqA : Option.map Prod.fst <$> guardRun I A Fz = wireEvalA I A cm ρ)
    (hW : GuardedQueriesWithin I A Q wt rem (wireEval cm ρ)) :
    GuardedQueriesWithin I A Q wt rem Fz := by
  unfold GuardedQueriesWithin at hW ⊢
  have hW' : WireQueriesWithin I Q wt (wireEvalA I A cm ρ) rem := hW
  rw [← hEqA, guardRun_eq_map_join, Functor.map_map, wireQueriesWithin_map_iff] at hW'
  exact hW'

/-- Query-conditioned `CompOK` transport under `GuardedQueriesWithin` (needs only `AnswersInQ`). -/
theorem simulateQ_of_compOK_eq_q {ι' : Type} {spec' : OracleSpec ι'}
    (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec'))
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (wt : I.Tag → ℕ) (A : AnsPred I)
    (hA : AnswersInQ impl Q A) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ)
    {β : Type} (Fz : OracleComp (unifSpec + wireSpec I) (Option (t.denote × β))) {rem : ℕ}
    (hEqA : Option.map Prod.fst <$> guardRun I A Fz = wireEvalA I A cm ρ)
    (hW : GuardedQueriesWithin I A Q wt rem (wireEval cm ρ)) :
    Option.map Prod.fst <$> simulateQ impl Fz = some <$> simulateQ impl (wireEval cm ρ) := by
  have hWF := guardedQueriesWithin_of_compOK_eq hEqA hW
  have h := congrArg (simulateQ impl) hEqA
  rw [guardRun_eq_map_join, simulateQ_map, simulateQ_map,
    simulateQ_ansGuard_run_q impl Q wt A hA Fz hWF, Functor.map_map, Functor.map_map] at h
  unfold wireEvalA at h
  rw [simulateQ_ansGuard_run_q impl Q wt A hA (wireEval cm ρ) hW] at h
  exact h

/-- `GuardedQueriesWithin` with unit tag weights bounds `.inr` queries after `simulateQ impl`. -/
theorem rightQueriesWithin_simulateQ_of_guarded {ι' : Type} {spec' : OracleSpec ι'}
    (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp (unifSpec + spec')))
    (hInl : ∀ u, RightQueriesWithin (impl (.inl u)) 0)
    (hInr : ∀ g x, RightQueriesWithin (impl (.inr ⟨g, x⟩)) 1)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (A : AnsPred I) (hA : AnswersInQ impl Q A)
    {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α) {rem : ℕ}
    (hW : GuardedQueriesWithin I A Q (fun _ => 1) rem oa) :
    RightQueriesWithin (simulateQ impl oa) rem := by
  induction oa using OracleComp.inductionOn generalizing rem with
  | pure a => simp [RightQueriesWithin]
  | query_bind t mx ih =>
    rcases t with u | ⟨g, x⟩
    · unfold GuardedQueriesWithin at hW
      rw [Computational.Proofs.WordRAM.Compile.CompileSim.run_simulateQ_ansGuard_inl] at hW
      simp only [WireQueriesWithin, construct_query_bind] at hW
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
      simpa using rightQueriesWithin_bind (n₁ := 0) (n₂ := rem) (hInl u) fun v _ => ih v (hW v)
    · unfold GuardedQueriesWithin at hW
      rw [Computational.Proofs.WordRAM.Compile.CompileSim.run_simulateQ_ansGuard_inr] at hW
      simp only [WireQueriesWithin, construct_query_bind] at hW
      obtain ⟨h1, hqx, hcont⟩ := hW
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
      have hadd : 1 + (rem - 1) = rem := by omega
      rw [← hadd]
      refine rightQueriesWithin_bind (hInr g x) fun y hy => ?_
      have hAy : A g x y := hA g x hqx y hy
      have hcy : GuardedQueriesWithin I A Q (fun _ => 1) (rem - 1) (mx y) := by
        have := hcont y; simp only [hAy, ↓reduceIte] at this; exact this
      exact ih y hcy

theorem answersInQ_implWhere (Ans : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hPA : ∀ g x y, Q g x → P ⟨g, x⟩ y → Ans g x y) :
    AnswersInQ (implWhere (spec := wireSpec I) P) Q Ans := by
  intro g x hqx y hy
  simp only [implWhere, support_map, Set.mem_image] at hy
  obtain ⟨⟨y', hy'⟩, -, rfl⟩ := hy
  exact hPA g x y' hqx hy'

section PhaseSimEq

variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

theorem phase3_sim_eq {r : ℕ} {ι' : Type} {spec' : OracleSpec ι'}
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
    (Computational.Proofs.WordRAM.Form1.PhaseOKHalts.mem_support_sim_map_some impl _ Fz c').mp hc'
  rw [ramRunPhase_sim_eq impl w M p fuel snap bs hload hBlk (c0 := c0) rfl ptr len hhalt
    ((Computational.Proofs.WordRAM.Form1.PhaseOKHalts.none_mem_support_sim_map impl _ Fz).not.mpr hnn)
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

/-- **Query-conditioned `PhaseOKG` halting with query bound** over `supportWhere P`: needs `P ⇒ Ans`
only on queries satisfying `Q_dom` (`compQFit Ans Q_dom cm ρ`). -/
theorem phaseOKG_q_where_halts_queries (w : ℕ) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (Ans : AnsPred I)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (p : RAMProgram numRegs) (fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel)
    (hQfit : compQFit Ans Q_dom cm ρ)
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hPA : ∀ g x y, Q_dom g x → P ⟨g, x⟩ y → Ans g x y) :
    ∀ o ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M p fuel snap bs),
      ∃ out c, o = some (out, c) ∧ c.time ≤ fuel ∧
        c.queries ≤ cm.queries (fun _ => 1) (fun _ => 0) ∧
        ∃ v ∈ supportWhere P (wireEval cm ρ), v ∈ gsupp I Ans (wireEval cm ρ) ∧
          Rel (out, ⟨c.data, c.touched⟩) (m v) := by
  obtain ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len, hload, hP,
    hpre, hfits, hok, hS, hhalt, hF, hsuf⟩ := h
  obtain ⟨F, hEqA, hJ⟩ := hok ρ hb
  have hc0 : c0.pc = 0 := ramLoad_pc hload
  have hP1 : (gP c0).pc = lP := by
    obtain ⟨⟨hpc, -⟩, -⟩ := hP.post c0 ⟨hc0, rfl⟩ (gP c0) (by simp)
    simpa using hpc
  have hB1 : BlockSpec (spec := wireSpec I) w M p lP lB (fun c => c = gP c0) (fun _ _ => True)
      (time ρ) (fun _ => Option.map Prod.snd <$> F (gP c0)) :=
    (hJ.toBlockSpec.mono (fun c hc => ⟨hc.1, by rw [hc.2]; exact ⟨hpre, hfits⟩⟩)
      (fun _ _ _ h => ⟨h.1, trivial⟩) le_rfl).congr_f (fun c hc => by rw [hc.2])
  have hexit : ∀ z, some z ∈ support (F (gP c0)) → z.2.pc = lP + lB ∧
      FrameDiscipline w enc t hb dst room (time ρ) (gP c0) z.1 z.2 ∧
      z.1 ∈ gsupp I Ans (wireEval cm ρ) := fun z hz =>
    let hp := hJ.post (gP c0) hP1 ⟨hpre, hfits⟩ z.1 z.2 hz
    ⟨hp.1, hp.2.2⟩
  have hGQ := wireEval_queriesWithin Ans Q_dom (fun _ => 1) (fun _ => 0) cm ρ hQfit
  have hAQ := answersInQ_implWhere Ans Q_dom P hPA
  have hEq := simulateQ_of_compOK_eq_q (implWhere P) Q_dom (fun _ => 1) Ans hAQ cm ρ (F (gP c0))
    (hEqA (gP c0)) hGQ
  have hnn : none ∉ support (simulateQ (implWhere P) (F (gP c0))) := by
    intro hn
    have h1 : none ∈ support (Option.map Prod.fst <$> simulateQ (implWhere P) (F (gP c0))) := by
      rw [support_map]; exact ⟨none, hn, rfl⟩
    rw [hEq, support_map] at h1
    obtain ⟨_, -, he⟩ := h1
    cases he
  have hval : ∀ z, some z ∈ support (simulateQ (implWhere P) (F (gP c0))) →
      z.1 ∈ support (simulateQ (implWhere P) (wireEval cm ρ)) := by
    intro z hz
    have h1 : some z.1 ∈ support (Option.map Prod.fst <$> simulateQ (implWhere P) (F (gP c0))) := by
      rw [support_map]; exact ⟨some z, hz, rfl⟩
    rw [hEq, support_map] at h1
    obtain ⟨v, hv, he⟩ := h1
    cases he
    exact hv
  have hsufz := fun z (hz : some z ∈ support (F (gP c0))) =>
    hsuf z.1 z.2 (hexit z hz).1 (hexit z hz).2.1 (hexit z hz).2.2
  have hPhaseEq := phase3_sim_eq (implWhere P) w M p fuel snap bs hload hP (F (gP c0)) hB1 PreS
    (fun z hz _ => (hsufz z hz).1) hS ptr len hhalt (by omega) hnn
    (fun z hz => (hsufz z hz).2.1) (fun z hz => (hsufz z hz).2.2.1)
  have hRQ_wire : RightQueriesWithin (simulateQ (implWhere P) (wireEval cm ρ))
      (cm.queries (fun _ => 1) (fun _ => 0)) := by
    refine rightQueriesWithin_simulateQ_of_guarded (implWhere P) ?_ ?_ Q_dom Ans hAQ _ hGQ
    · intro u
      exact rightQueriesWithin_query_inl u 0
    · intro g x
      simp only [implWhere]
      rw [rightQueriesWithin_map_iff]
      exact rightQueriesWithin_query_inr (spec := RestrictSupport.specWhere (wireSpec I) P)
        ⟨g, x⟩ 0
  have hRQ_F : RightQueriesWithin (simulateQ (implWhere P) (F (gP c0)))
      (cm.queries (fun _ => 1) (fun _ => 0)) := by
    rw [← rightQueriesWithin_map_iff (Option.map Prod.fst), hEq, rightQueriesWithin_map_iff]
    exact hRQ_wire
  have hRQ_phase : RightQueriesWithin
      (simulateQ (implWhere P) (ramRunPhase (spec := wireSpec I) w M p fuel snap bs))
      (cm.queries (fun _ => 1) (fun _ => 0)) := by
    rw [hPhaseEq, rightQueriesWithin_map_iff]
    exact hRQ_F
  intro o ho
  have ho_sim : o ∈ support (simulateQ (implWhere P)
      (ramRunPhase (spec := wireSpec I) w M p fuel snap bs)) := by
    rwa [← supportWhere_eq_support_simulateQ]
  obtain ⟨z, hz, rfl, htime⟩ := Computational.Proofs.WordRAM.Form1.PhaseOKHalts.phase3_sim_halts
    (implWhere P) w M p fuel snap bs hload hP (F (gP c0)) hB1 PreS
    (fun z hz _ => (hsufz z hz).1) hS ptr len hhalt (by omega) hnn
    (fun z hz => (hsufz z hz).2.1) (fun z hz => (hsufz z hz).2.2.1) o ho_sim
  have hzr := Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset (implWhere P) _ hz
  have hq_le := ramRunPhase_where_queries_le P w M p fuel snap bs
    (cm.queries (fun _ => 1) (fun _ => 0)) hRQ_phase ho
  refine ⟨_, _, rfl, by omega, hq_le, z.1, ?_, (hexit z hzr).2.2, (hsufz z hzr).2.2.2⟩
  rw [supportWhere_eq_support_simulateQ]
  exact hval z hz

/-- **`PhaseOKG` halting with query bound** over `supportWhere P`, for any `P ⇒ Ans`. -/
theorem phaseOKG_where_halts_queries (w : ℕ) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (Ans : AnsPred I)
    (p : RAMProgram numRegs) (fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel)
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hPA : ∀ g x y, P ⟨g, x⟩ y → Ans g x y) :
    ∀ o ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M p fuel snap bs),
      ∃ out c, o = some (out, c) ∧ c.time ≤ fuel ∧
        c.queries ≤ cm.queries (fun _ => 1) (fun _ => 0) ∧
        ∃ v ∈ supportWhere P (wireEval cm ρ), v ∈ gsupp I Ans (wireEval cm ρ) ∧
          Rel (out, ⟨c.data, c.touched⟩) (m v) :=
  phaseOKG_q_where_halts_queries w M enc Ans (fun _ _ => True) p fuel snap bs cm ρ m Rel
    h (compQFit_true Ans cm ρ) P (fun g x y _ => hPA g x y)

/-- **`PhaseOK` halting with query bound** over `supportWhere P`, for any `P ⇒ Ans`. -/
theorem phaseOK_where_halts_queries (w : ℕ) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (Ans : AnsPred I)
    (p : RAMProgram numRegs) (fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOK w M enc Ans p fuel snap bs cm ρ m Rel)
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hPA : ∀ g x y, P ⟨g, x⟩ y → Ans g x y) :
    ∀ o ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M p fuel snap bs),
      ∃ out c, o = some (out, c) ∧ c.time ≤ fuel ∧
        c.queries ≤ cm.queries (fun _ => 1) (fun _ => 0) ∧
        ∃ v ∈ supportWhere P (wireEval cm ρ), Rel (out, ⟨c.data, c.touched⟩) (m v) := by
  obtain ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len, hload, hP,
    hpre, hfits, hok, hS, hhalt, hF, hsuf⟩ := h
  obtain ⟨F, hEqA, hJ, hB⟩ := hok ρ hb
  have hc0 : c0.pc = 0 := ramLoad_pc hload
  have hP1 : (gP c0).pc = lP := by
    obtain ⟨⟨hpc, -⟩, -⟩ := hP.post c0 ⟨hc0, rfl⟩ (gP c0) (by simp)
    simpa using hpc
  have hB1 : BlockSpec (spec := wireSpec I) w M p lP lB (fun c => c = gP c0) (fun _ _ => True)
      (time ρ) (fun _ => Option.map Prod.snd <$> F (gP c0)) :=
    (hB.mono (fun c hc => ⟨hc.1, by rw [hc.2]; exact ⟨hpre, hfits⟩⟩)
      (fun _ _ _ h => ⟨h.1, trivial⟩) le_rfl).congr_f (fun c hc => by rw [hc.2])
  have hexit : ∀ z, some z ∈ support (F (gP c0)) → z.2.pc = lP + lB ∧
      FrameDiscipline w enc t hb dst room (time ρ) (gP c0) z.1 z.2 := by
    intro z hz
    refine ⟨?_, hJ (gP c0) ⟨hpre, hfits⟩ z.1 z.2 hz⟩
    have hz' : some z.2 ∈ support (Option.map Prod.snd <$> F (gP c0)) := by
      rw [support_map]; exact ⟨some z, hz, rfl⟩
    exact (hB.post (gP c0) ⟨hP1, hpre, hfits⟩ z.2 hz').1.1
  have hGQ := wireEval_queriesWithin Ans (fun _ _ => True) (fun _ => 1) (fun _ => 0) cm ρ
    (compQFit_true Ans cm ρ)
  have hAQ := answersInQ_implWhere Ans (fun _ _ => True) P (fun g x y _ => hPA g x y)
  have hEq := simulateQ_of_compOK_eq_q (implWhere P) (fun _ _ => True) (fun _ => 1) Ans hAQ cm ρ
    (F (gP c0)) (hEqA (gP c0)) hGQ
  have hnn : none ∉ support (simulateQ (implWhere P) (F (gP c0))) := by
    intro hn
    have h1 : none ∈ support (Option.map Prod.fst <$> simulateQ (implWhere P) (F (gP c0))) := by
      rw [support_map]; exact ⟨none, hn, rfl⟩
    rw [hEq, support_map] at h1
    obtain ⟨_, -, he⟩ := h1
    cases he
  have hval : ∀ z, some z ∈ support (simulateQ (implWhere P) (F (gP c0))) →
      z.1 ∈ support (simulateQ (implWhere P) (wireEval cm ρ)) := by
    intro z hz
    have h1 : some z.1 ∈ support (Option.map Prod.fst <$> simulateQ (implWhere P) (F (gP c0))) := by
      rw [support_map]; exact ⟨some z, hz, rfl⟩
    rw [hEq, support_map] at h1
    obtain ⟨v, hv, he⟩ := h1
    cases he
    exact hv
  have hsufz := fun z (hz : some z ∈ support (F (gP c0))) =>
    hsuf z.1 z.2 (hexit z hz).1 (hexit z hz).2
  have hPhaseEq := phase3_sim_eq (implWhere P) w M p fuel snap bs hload hP (F (gP c0)) hB1 PreS
    (fun z hz _ => (hsufz z hz).1) hS ptr len hhalt hF hnn
    (fun z hz => (hsufz z hz).2.1) (fun z hz => (hsufz z hz).2.2.1)
  have hRQ_wire : RightQueriesWithin (simulateQ (implWhere P) (wireEval cm ρ))
      (cm.queries (fun _ => 1) (fun _ => 0)) := by
    refine rightQueriesWithin_simulateQ_of_guarded (implWhere P) ?_ ?_ (fun _ _ => True) Ans hAQ _ hGQ
    · intro u
      exact rightQueriesWithin_query_inl u 0
    · intro g x
      simp only [implWhere]
      rw [rightQueriesWithin_map_iff]
      exact rightQueriesWithin_query_inr (spec := RestrictSupport.specWhere (wireSpec I) P)
        ⟨g, x⟩ 0
  have hRQ_F : RightQueriesWithin (simulateQ (implWhere P) (F (gP c0)))
      (cm.queries (fun _ => 1) (fun _ => 0)) := by
    rw [← rightQueriesWithin_map_iff (Option.map Prod.fst), hEq, rightQueriesWithin_map_iff]
    exact hRQ_wire
  have hRQ_phase : RightQueriesWithin
      (simulateQ (implWhere P) (ramRunPhase (spec := wireSpec I) w M p fuel snap bs))
      (cm.queries (fun _ => 1) (fun _ => 0)) := by
    rw [hPhaseEq, rightQueriesWithin_map_iff]
    exact hRQ_F
  intro o ho
  have ho_sim : o ∈ support (simulateQ (implWhere P)
      (ramRunPhase (spec := wireSpec I) w M p fuel snap bs)) := by
    rwa [← supportWhere_eq_support_simulateQ]
  obtain ⟨z, hz, rfl, htime⟩ := Computational.Proofs.WordRAM.Form1.PhaseOKHalts.phase3_sim_halts
    (implWhere P) w M p fuel snap bs hload hP (F (gP c0)) hB1 PreS
    (fun z hz _ => (hsufz z hz).1) hS ptr len hhalt hF hnn
    (fun z hz => (hsufz z hz).2.1) (fun z hz => (hsufz z hz).2.2.1) o ho_sim
  have hzr := Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset (implWhere P) _ hz
  have hq_le := ramRunPhase_where_queries_le P w M p fuel snap bs
    (cm.queries (fun _ => 1) (fun _ => 0)) hRQ_phase ho
  refine ⟨_, _, rfl, by omega, hq_le, z.1, ?_, (hsufz z hzr).2.2.2⟩
  rw [supportWhere_eq_support_simulateQ]
  exact hval z hz

end PhaseSimEq

end CompQueries

/-! ## 4. `WireIso` transport & one-shot `RAMPhaseHaltsAt` / `supportHonest` builders -/

section Transport

variable {ιS ιS' : Type} {S₀ : OracleSpec ιS} {S' : OracleSpec ιS'}
  [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
  [BitCodec S'.Domain] [BitCodec (Σ q : S'.Domain, S'.Range q)]

/-- `ShortAnsAt` pulls back along a `WireIso`. -/
theorem shortAnsAt_wireIso_iff (e : WireIso S₀ S') (ansW : S'.Domain → ℕ)
    (q : S₀.Domain) (a : S'.Range (e.toQ q)) :
    ShortAnsAt S' ansW (e.toQ q) a ↔ ShortAnsAt S₀ (ansW ∘ e.toQ) q (e.ansBack q a) := by
  unfold ShortAnsAt
  rw [e.encQA_eq q a, e.encQ_eq q]
  rfl

/-- `supportWhere` pulls back along `e.impl` whenever `P'` pulls back to `P`. -/
theorem supportWhere_wireIso_subset (e : WireIso S₀ S')
    (P : ∀ q : S₀.Domain, S₀.Range q → Prop) (P' : ∀ q' : S'.Domain, S'.Range q' → Prop)
    (hPP : ∀ (q : S₀.Domain) (a : S'.Range (e.toQ q)), P' (e.toQ q) a → P q (e.ansBack q a))
    {α : Type} (oa : OracleComp (unifSpec + S₀) α) :
    supportWhere P' (simulateQ e.impl oa) ⊆ supportWhere P oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t mx ih =>
    rcases t with u | q
    · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        WireIso.impl]
      change (⋃ v, supportWhere P' (simulateQ e.impl (mx v))) ⊆ ⋃ v, supportWhere P (mx v)
      exact Set.iUnion_mono fun v => ih v
    · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        WireIso.impl]
      change (⋃ (a : S'.Range (e.toQ q)) (_ : P' (e.toQ q) a),
          supportWhere P' (simulateQ e.impl (mx (e.ansBack q a)))) ⊆
        ⋃ (y : S₀.Range q) (_ : P q y), supportWhere P (mx y)
      intro z hz
      simp only [Set.mem_iUnion] at hz ⊢
      obtain ⟨a, ha, hz'⟩ := hz
      exact ⟨e.ansBack q a, hPP q a ha, ih (e.ansBack q a) hz'⟩

/-- `RAMPhaseHaltsAt` transports forward along a `WireIso`. -/
theorem ramPhaseHaltsAt_wireIso (e : WireIso S₀ S') {r : ℕ} {w : ℕ} {M : RAMMacros}
    {p : RAMProgram r} {T Q Sp : ℕ} {ansW : S'.Domain → ℕ}
    {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseHaltsAt S₀ w M p T Q Sp (ansW ∘ e.toQ) post snap bs) :
    RAMPhaseHaltsAt S' w M p T Q Sp ansW post snap bs := by
  intro o ho
  rw [supportAnsAt_eq_supportWhere, ramRunPhase_transport e] at ho
  have ho' := supportWhere_wireIso_subset e
    (ShortAnsAt S₀ (ansW ∘ e.toQ)) (ShortAnsAt S' ansW)
    (fun q a ha => (shortAnsAt_wireIso_iff e ansW q a).mp ha) _ ho
  rw [← supportAnsAt_eq_supportWhere] at ho'
  exact h o ho'

/-- `supportHonest` on `evalRAMPhase` pulls back along a `WireIso`. -/
theorem evalRAMPhase_honest_wireIso (e : WireIso S₀ S') {r : ℕ} {w : ℕ} {M : RAMMacros}
    {p : RAMProgram r} {T : ℕ} {snap : RAMSnapshot r} {bs : List Bool}
    (honestW₀ : ∀ q : S₀.Domain, S₀.Range q → Prop)
    (honestW' : ∀ q' : S'.Domain, S'.Range q' → Prop)
    (hH : ∀ (q : S₀.Domain) (a : S'.Range (e.toQ q)),
      honestW' (e.toQ q) a → honestW₀ q (e.ansBack q a))
    {post : List Bool → RAMSnapshot r → Prop}
    (h : ∀ pr ∈ supportHonest honestW₀ (evalRAMPhase (spec := S₀) w M p T snap bs),
      post pr.1 pr.2) :
    ∀ pr ∈ supportHonest honestW' (evalRAMPhase (spec := S') w M p T snap bs),
      post pr.1 pr.2 := by
  intro pr hpr
  rw [supportHonest_eq_supportWhere, evalRAMPhase_transport e] at hpr
  have hpr' := supportWhere_wireIso_subset e honestW₀ honestW' hH _ hpr
  rw [← supportHonest_eq_supportWhere] at hpr'
  exact h pr hpr'

/-- Bounding every touched address below `B ≤ Sp` bounds `touched.card ≤ Sp`. -/
theorem touched_card_le_of_lt {s : Finset ℕ} {B Sp : ℕ} (h : ∀ a ∈ s, a < B) (hB : B ≤ Sp) :
    s.card ≤ Sp := by
  have hsub : s ⊆ Finset.range B := fun a ha => Finset.mem_range.mpr (h a ha)
  exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range]; exact hB)

end Transport

section Builders

variable {S : Sig} {O : Ops S} {ι ιW : Type} {T : OracleSpec ι} {I : Iface S T}
  {W : OracleSpec ιW}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]

/-- **One-shot `RAMPhaseHaltsAt` builder from query-conditioned `PhaseOKG` + touched bound +
`WireIso`.** -/
theorem ramPhaseHaltsAt_of_phaseOKG_q_wireIso (e : WireIso (wireSpec I) W)
    (w : ℕ) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (Ans : AnsPred I)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (p : RAMProgram numRegs) (fuel Q Sp : ℕ) (ansW : W.Domain → ℕ)
    (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (post : List Bool → RAMSnapshot numRegs → Prop)
    (hOK : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel)
    (hQfit : compQFit Ans Q_dom cm ρ)
    (hPA : ∀ g x y, Q_dom g x →
      ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y → Ans g x y)
    (hQ : cm.queries (fun _ => 1) (fun _ => 0) ≤ Q)
    (hTouch : ∀ o ∈ supportWhere (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ))
        (ramRunPhase (spec := wireSpec I) w M p fuel snap bs),
      ∀ out c, o = some (out, c) → ∀ a ∈ c.touched, a < Sp)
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
  obtain ⟨out, c, hsome, htime, hq, v, hvW, hvg, hrel⟩ :=
    phaseOKG_q_where_halts_queries w M enc Ans Q_dom p fuel snap bs cm ρ m Rel hOK hQfit
      (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) hPA o ho
  have ht := hTouch o ho out c hsome
  exact ⟨out, c, hsome, htime, hq.trans hQ, touched_card_le_of_lt ht le_rfl,
    hPost out ⟨c.data, c.touched⟩ v ht hvW hvg hrel⟩

/-- **One-shot `RAMPhaseHaltsAt` builder from `PhaseOKG` + touched bound + `WireIso`.** -/
theorem ramPhaseHaltsAt_of_phaseOKG_wireIso (e : WireIso (wireSpec I) W)
    (w : ℕ) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (Ans : AnsPred I)
    (p : RAMProgram numRegs) (fuel Q Sp : ℕ) (ansW : W.Domain → ℕ)
    (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (post : List Bool → RAMSnapshot numRegs → Prop)
    (hOK : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel)
    (hPA : ∀ g x y, ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y → Ans g x y)
    (hQ : cm.queries (fun _ => 1) (fun _ => 0) ≤ Q)
    (hTouch : ∀ o ∈ supportWhere (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ))
        (ramRunPhase (spec := wireSpec I) w M p fuel snap bs),
      ∀ out c, o = some (out, c) → ∀ a ∈ c.touched, a < Sp)
    (hPost : ∀ out (s : RAMSnapshot numRegs) v,
      (∀ a ∈ s.touched, a < Sp) →
      v ∈ supportWhere (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) (wireEval cm ρ) →
      v ∈ gsupp I Ans (wireEval cm ρ) →
      Rel (out, s) (m v) → post out s) :
    RAMPhaseHaltsAt W w M p fuel Q Sp ansW post snap bs :=
  ramPhaseHaltsAt_of_phaseOKG_q_wireIso e w M enc Ans (fun _ _ => True) p fuel Q Sp ansW snap bs
    cm ρ m Rel post hOK (compQFit_true Ans cm ρ) (fun g x y _ => hPA g x y) hQ hTouch hPost

/-- **One-shot `RAMPhaseHaltsAt` builder from `PhaseOK` + touched bound + `WireIso`.** -/
theorem ramPhaseHaltsAt_of_phaseOK_wireIso (e : WireIso (wireSpec I) W)
    (w : ℕ) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (Ans : AnsPred I)
    (p : RAMProgram numRegs) (fuel Q Sp : ℕ) (ansW : W.Domain → ℕ)
    (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (post : List Bool → RAMSnapshot numRegs → Prop)
    (hOK : PhaseOK w M enc Ans p fuel snap bs cm ρ m Rel)
    (hPA : ∀ g x y, ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y → Ans g x y)
    (hQ : cm.queries (fun _ => 1) (fun _ => 0) ≤ Q)
    (hTouch : ∀ o ∈ supportWhere (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ))
        (ramRunPhase (spec := wireSpec I) w M p fuel snap bs),
      ∀ out c, o = some (out, c) → ∀ a ∈ c.touched, a < Sp)
    (hPost : ∀ out (s : RAMSnapshot numRegs) v,
      (∀ a ∈ s.touched, a < Sp) →
      v ∈ supportWhere (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) (wireEval cm ρ) →
      Rel (out, s) (m v) → post out s) :
    RAMPhaseHaltsAt W w M p fuel Q Sp ansW post snap bs := by
  refine ramPhaseHaltsAt_wireIso e ?_
  refine ramPhaseHaltsAt_of_where w M p fuel Q Sp (ansW ∘ e.toQ) post snap bs
    (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) (fun _ _ h => h) ?_
  intro o ho
  obtain ⟨out, c, hsome, htime, hq, v, hvW, hrel⟩ :=
    phaseOK_where_halts_queries w M enc Ans p fuel snap bs cm ρ m Rel hOK
      (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) hPA o ho
  have ht := hTouch o ho out c hsome
  exact ⟨out, c, hsome, htime, hq.trans hQ, touched_card_le_of_lt ht le_rfl,
    hPost out ⟨c.data, c.touched⟩ v ht hvW hrel⟩

end Builders

end Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
