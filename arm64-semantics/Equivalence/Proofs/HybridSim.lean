/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Equivalence.Spec.Refinement
import ProofLib.Process.ElfInit

/-!
# `Equivalence.Proofs.HybridSim`: Stuttering Simulation, Big-Step Lifting, & Prophecy Elimination

- **Layer / Role**: `Equivalence` untrusted proof theory (`Role::Proof`, `0` TCB).
- **Purpose & Key Exports**:
  - `StepsPlus` and `TraceMonotone`: non-empty step closure and trace-prefix monotonicity.
  - `ObsLag` / `LagHolds` and `MemCoupling`: buffered observation tracking and ghost running-peak
    memory coupling (`peakA`) for relative peak-memory bounds (`M_B = c * M_A + b`).
  - `IsHybridSimOn` / `IsHybridSim`: forward stuttering simulation from candidate `B` to reference
    `A` with well-founded stutter rank `(α, lt)` — requiring **zero determinism** on `A` or `B`.
  - `hasBehavior_refines_of_hybridSim` & `elfInteractiveRefines_of_hybridSim`: full 5-case
    adequacy (`terminates`, `reacts`, `diverges`, `oom`, `wrong`).
  - `det_collapse_of_hasBehavior_refines`: proves `ElfInteractiveRefines` collapses back to full
    demonic termination (`ProcessRunsTo`) and exact observable equality whenever `A` terminates
    safely and is observationally deterministic.
  - `BigStepHybridSim` & `hasBehavior_refines_of_bigStep`: lifts demonic unary `StepReaches` blocks
    on `B` into `IsHybridSim` via lexicographic rank `(TransGen lt, InnerLt)`.
  - `hybridSim_trans` & `hasBehavior_refines_via_mediator`: Mode 4 mediator composition.
  - `prophecy_elim`: zero-TCB prophecy elimination for early internal choices in `A` resolved late
    in `B`.
-/

set_option autoImplicit false

namespace Equivalence.Proofs

open Arm64 Arm64.Process Equivalence

/-! ## 1. Step Closure & Trace Monotonicity Helpers -/

/-- Transitive (one-or-more step) closure of `Arm64.Step`. -/
public inductive StepsPlus (prog : Program) : State → State → Prop where
  | single {s1 s2 : State} (h : Step prog s1 s2) : StepsPlus prog s1 s2
  | step {s1 s2 s3 : State} (h1 : Step prog s1 s2) (h2 : StepsPlus prog s2 s3) :
      StepsPlus prog s1 s3

/-- Transitivity of reflexive-transitive `Steps`. -/
public theorem steps_trans {prog : Program} {s1 s2 s3 : State}
    (h12 : Steps prog s1 s2) (h23 : Steps prog s2 s3) : Steps prog s1 s3 := by
  induction h12 with
  | refl _ => exact h23
  | step h _ ih => exact .step h (ih h23)

/-- Any non-empty `StepsPlus` embeds into `Steps`. -/
public theorem StepsPlus.toSteps {prog : Program} {s1 s2 : State}
    (h : StepsPlus prog s1 s2) : Steps prog s1 s2 := by
  induction h with
  | single hs => exact .step hs (.refl _)
  | step hs _ ih => exact .step hs ih

/-- Transitivity of `StepsPlus`. -/
public theorem StepsPlus.trans {prog : Program} {s1 s2 s3 : State}
    (h12 : StepsPlus prog s1 s2) (h23 : StepsPlus prog s2 s3) : StepsPlus prog s1 s3 := by
  induction h12 with
  | single hs => exact .step hs h23
  | step hs _ ih => exact .step hs (ih h23)

/-- Compose `Steps` followed by `StepsPlus`. -/
public theorem StepsPlus.of_steps_plus {prog : Program} {s1 s2 s3 : State}
    (h12 : Steps prog s1 s2) (h23 : StepsPlus prog s2 s3) : StepsPlus prog s1 s3 := by
  induction h12 with
  | refl _ => exact h23
  | step hs _ ih => exact .step hs (ih h23)

/-- Compose one `Step` followed by `Steps`. -/
public theorem StepsPlus.of_step_steps {prog : Program} {s1 s2 s3 : State}
    (h1 : Step prog s1 s2) (h2 : Steps prog s2 s3) : StepsPlus prog s1 s3 := by
  induction h2 generalizing s1 with
  | refl _ => exact .single h1
  | step h2' _ ih => exact .step h1 (ih h2')

/-- Compose `StepsPlus` followed by `Steps`. -/
public theorem StepsPlus.of_plus_steps {prog : Program} {s1 s2 s3 : State}
    (h12 : StepsPlus prog s1 s2) (h23 : Steps prog s2 s3) : StepsPlus prog s1 s3 := by
  induction h12 with
  | single hs => exact StepsPlus.of_step_steps hs h23
  | step hs _ ih => exact .step hs (ih h23)

/-- Extract a finite step chain `(n, f)` (`n ≥ 1`) witnessing `StepsPlus prog s1 s2`. -/
theorem StepsPlus.toChain {prog : Program} {s1 s2 : State} (h : StepsPlus prog s1 s2) :
    ∃ (n : Nat) (f : Nat → State),
      0 < n ∧ f 0 = s1 ∧ f n = s2 ∧ ∀ i, i < n → Step prog (f i) (f (i + 1)) := by
  induction h with
  | @single a b hab =>
      refine ⟨1, fun i => if i = 0 then a else b, Nat.zero_lt_one, rfl, rfl, ?_⟩
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      exact hab
  | @step a b c hab _ ih =>
      rcases ih with ⟨n, f, hn, hf0, hfn, hstep⟩
      refine ⟨n + 1, fun i => match i with | 0 => a | j + 1 => f j, Nat.succ_pos n, rfl, hfn, ?_⟩
      intro i hi
      cases i with
      | zero => simpa [hf0] using hab
      | succ j => exact hstep j (by omega)

/-- Every single `Step prog` transition extends `s.trace` monotonically (never mutating past
    events). -/
@[expose] public def TraceMonotone (prog : Program) : Prop :=
  ∀ s s', Step prog s s' → s.trace <+: s'.trace

/-- `Observer.projectTrace` is a list homomorphism (`++` distributes). -/
public theorem projectTrace_append {Ev Out : Type} (obs : Observer Ev Out)
    (t1 t2 : List TraceEvent) :
    obs.projectTrace (t1 ++ t2) = obs.projectTrace t1 ++ obs.projectTrace t2 :=
  List.filterMap_append

/-- `Observer.projectTrace` preserves list prefixes. -/
public theorem projectTrace_prefix {Ev Out : Type} (obs : Observer Ev Out)
    {t1 t2 : List TraceEvent} (h : t1 <+: t2) :
    obs.projectTrace t1 <+: obs.projectTrace t2 := by
  rcases h with ⟨suf, rfl⟩
  exact ⟨obs.projectTrace suf, (projectTrace_append obs t1 suf).symm⟩

private theorem step_status_running {prog : Program} {s s' : State}
    (h : Step prog s s') : s.status = .Running := by
  cases h <;> assumption

private theorem term_status_ne_running {s : State} {out : ProcessOutcome}
    (hT : ProcessTerminatedOutcome s out) : s.status ≠ .Running := by
  rcases hT with ⟨_, hEx, _⟩ | ⟨_, hSig, _⟩
  · intro hR; change s.status = _ at hEx; rw [hR] at hEx; cases hEx
  · intro hR; change s.status = _ at hSig; rw [hR] at hSig; cases hSig

private theorem term_status_ne_oom {s : State} {out : ProcessOutcome}
    (hT : ProcessTerminatedOutcome s out) : s.status ≠ .OutOfMemory := by
  rcases hT with ⟨_, hEx, _⟩ | ⟨_, hSig, _⟩
  · intro hO; change s.status = _ at hEx; rw [hO] at hEx; cases hEx
  · intro hO; change s.status = _ at hSig; rw [hO] at hSig; cases hSig

private theorem term_not_wrong {s : State} {out : ProcessOutcome}
    (hT : ProcessTerminatedOutcome s out) : ¬ IsWrongState s := by
  intro hW
  rcases hT with ⟨_, hEx, _⟩ | ⟨_, hSig, _⟩
  · change s.status = _ at hEx
    rcases hW with h | h | ⟨_, h⟩ | ⟨h, _⟩ <;> (rw [hEx] at h; cases h)
  · change s.status = _ at hSig
    rcases hW with h | h | ⟨_, h⟩ | ⟨h, _⟩ <;> (rw [hSig] at h; cases h)

private theorem run_trace_prefix {prog : Program} (hMono : TraceMonotone prog)
    {run : Nat → State} (hStep : ∀ n, Step prog (run n) (run (n + 1)))
    {i j : Nat} (hij : i ≤ j) :
    (run i).trace <+: (run j).trace := by
  induction hij with
  | refl => exact List.prefix_refl _
  | @step k _ ih => exact ih.trans (hMono _ _ (hStep k))

private theorem prefix_of_prefix_range_map {Ev : Type} {stream : Nat → Ev}
    {xs ys : List Ev} (hpre : xs <+: ys)
    (hy : ys = (List.range ys.length).map stream) :
    xs = (List.range xs.length).map stream := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    have hiy : i < ys.length := Nat.lt_of_lt_of_le hi1 hpre.length_le
    have h1 : xs[i]'hi1 = ys[i]'hiy := hpre.getElem hi1
    rw [h1]
    have h2 : ys[i]'hiy = ((List.range ys.length).map stream)[i]'(by simp; exact hiy) := by
      congr 1
    rw [h2]
    simp

private theorem prefix_antisymm {α : Type} {xs ys : List α}
    (h1 : xs <+: ys) (h2 : ys <+: xs) : xs = ys := by
  rcases h1 with ⟨a, rfl⟩
  rcases h2 with ⟨b, hb⟩
  have hlen : a.length + b.length = 0 := by
    have := congrArg List.length hb
    simp only [List.length_append] at this
    omega
  have ha : a = [] := List.eq_nil_of_length_eq_zero (by omega)
  simp [ha]

/-! ## 2. Observation Buffering (`ObsLag`) & Relative Memory Coupling (`MemCoupling`) -/

/-- Buffered observation lag between reference `A` and candidate `B`:
    either `A` is ahead by `buf` or `B` is ahead by `buf`. -/
public inductive ObsLag (Ev : Type) where
  | aheadA (buf : List Ev)
  | aheadB (buf : List Ev)
  deriving DecidableEq, Repr, Inhabited

/-- Exact trace-prefix equation witnessed by `lag : ObsLag Ev`. -/
@[expose] public def LagHolds {Ev Out : Type} (obs : Observer Ev Out)
    (lag : ObsLag Ev) (sA sB : State) : Prop :=
  match lag with
  | .aheadA buf => obs.projectTrace sB.trace ++ buf = obs.projectTrace sA.trace
  | .aheadB buf => obs.projectTrace sA.trace ++ buf = obs.projectTrace sB.trace

public theorem lagHolds_sync {Ev Out : Type} {obs : Observer Ev Out} {sA sB : State}
    (h : obs.projectTrace sA.trace = obs.projectTrace sB.trace) :
    LagHolds obs (.aheadA []) sA sB := by
  simp [LagHolds, h]

public theorem lagHolds_aheadB_appendB {Ev Out : Type} {obs : Observer Ev Out}
    {buf δ : List Ev} {sA sB sB' : State}
    (h : LagHolds obs (.aheadB buf) sA sB)
    (hB : obs.projectTrace sB'.trace = obs.projectTrace sB.trace ++ δ) :
    LagHolds obs (.aheadB (buf ++ δ)) sA sB' := by
  simp only [LagHolds] at h ⊢
  rw [hB, ← h, List.append_assoc]

public theorem lagHolds_aheadA_appendA {Ev Out : Type} {obs : Observer Ev Out}
    {buf δ : List Ev} {sA sA' sB : State}
    (h : LagHolds obs (.aheadA buf) sA sB)
    (hA : obs.projectTrace sA'.trace = obs.projectTrace sA.trace ++ δ) :
    LagHolds obs (.aheadA (buf ++ δ)) sA' sB := by
  simp only [LagHolds] at h ⊢
  rw [hA, ← h, List.append_assoc]

public theorem lagHolds_drainB {Ev Out : Type} {obs : Observer Ev Out}
    {buf rest : List Ev} {sA sA' sB : State}
    (h : LagHolds obs (.aheadB (buf ++ rest)) sA sB)
    (hA : obs.projectTrace sA'.trace = obs.projectTrace sA.trace ++ buf) :
    LagHolds obs (.aheadB rest) sA' sB := by
  simp only [LagHolds] at h ⊢
  rw [hA, List.append_assoc, h]

public theorem lagHolds_drainA {Ev Out : Type} {obs : Observer Ev Out}
    {buf rest : List Ev} {sA sB sB' : State}
    (h : LagHolds obs (.aheadA (buf ++ rest)) sA sB)
    (hB : obs.projectTrace sB'.trace = obs.projectTrace sB.trace ++ buf) :
    LagHolds obs (.aheadA rest) sA sB' := by
  simp only [LagHolds] at h ⊢
  rw [hB, List.append_assoc, h]

/-- Linear physical-memory scaling parameters `M_B = mult * M_A + add` used by `MemCoupling`. -/
public structure MemScale where
  mult : Nat := 1
  add  : Nat := 0
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Convert a linear `MemScale` into a `Nat → MemLimit` budget policy. -/
@[expose] public def MemScale.toBudget (ms : MemScale) : Nat → MemLimit :=
  MemLimit.scaled ms.mult ms.add

/-- Composition of two `Nat → MemLimit` budget policies (`b2` after `b1`). -/
@[expose] public def budgetComp (b2 b1 : Nat → MemLimit) (mA : Nat) : MemLimit :=
  match b1 mA with
  | .finite mB => b2 mB
  | .unlimited => .unlimited

public theorem withPhysMem_withPhysMem (m2 m1 : Nat) (inputs : ProcessInputs) :
    withPhysMem m2 (withPhysMem m1 inputs) = withPhysMem m2 inputs := rfl

public theorem withPhysMem_self (inputs : ProcessInputs) :
    withPhysMem inputs.init.physMemAvail inputs = inputs := by
  cases inputs with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ init =>
    cases init; rfl

/-- `MemLimit.finite n ≤ MemLimit.unlimited` always holds (`n ≤ ∞`). -/
public theorem memLimit_finite_le_unlimited (n : Nat) :
    MemLimit.finite n ≤ MemLimit.unlimited := trivial

/-- Ghost memory-coupling witness carried across hybrid proofs:
    `peakA` is a monotone running upper bound on `A`'s dynamic memory usage so far (`≤ mA0`),
    so delayed frees in `B` (e.g. Rust `Drop` after C `free`) keep `usedB ≤ c * peakA + b ≤ M_B`. -/
public structure MemCoupling (ms : MemScale) (mA0 : Nat) (sA sB : State) : Type where
  peakA    : Nat
  usedA_le : mA0 - sA.physMemAvail ≤ peakA
  peakA_le : peakA ≤ mA0
  usedB_le : (ms.mult * mA0 + ms.add) - sB.physMemAvail ≤ ms.mult * peakA + ms.add

@[expose] public def MemCoupling.init (ms : MemScale) (mA0 : Nat) {sA sB : State}
    (hA : sA.physMemAvail = mA0) (hB : sB.physMemAvail = ms.mult * mA0 + ms.add) :
    MemCoupling ms mA0 sA sB :=
  { peakA := 0
    usedA_le := by omega
    peakA_le := Nat.zero_le _
    usedB_le := by omega }

@[expose] public def MemCoupling.raisePeak {ms : MemScale} {mA0 : Nat} {sA sB : State}
    (mc : MemCoupling ms mA0 sA sB) (p' : Nat) (hge : mc.peakA ≤ p') (hle : p' ≤ mA0) :
    MemCoupling ms mA0 sA sB :=
  { peakA := p'
    usedA_le := Nat.le_trans mc.usedA_le hge
    peakA_le := hle
    usedB_le := by
      have hmul : ms.mult * mc.peakA ≤ ms.mult * p' := Nat.mul_le_mul_left _ hge
      have := mc.usedB_le
      omega }

@[expose] public def MemCoupling.stepA {ms : MemScale} {mA0 : Nat} {sA sA' sB : State}
    (mc : MemCoupling ms mA0 sA sB) :
    MemCoupling ms mA0 sA' sB :=
  { peakA := max mc.peakA (mA0 - sA'.physMemAvail)
    usedA_le := Nat.le_max_right _ _
    peakA_le := Nat.max_le.mpr ⟨mc.peakA_le, Nat.sub_le _ _⟩
    usedB_le := by
      have hmul : ms.mult * mc.peakA ≤ ms.mult * max mc.peakA (mA0 - sA'.physMemAvail) :=
        Nat.mul_le_mul_left _ (Nat.le_max_left _ _)
      have := mc.usedB_le
      omega }

@[expose] public def MemCoupling.stepB {ms : MemScale} {mA0 : Nat} {sA sB sB' : State}
    (mc : MemCoupling ms mA0 sA sB)
    (hB : (ms.mult * mA0 + ms.add) - sB'.physMemAvail ≤ ms.mult * mc.peakA + ms.add) :
    MemCoupling ms mA0 sA sB' :=
  { peakA := mc.peakA
    usedA_le := mc.usedA_le
    peakA_le := mc.peakA_le
    usedB_le := hB }

public theorem MemCoupling.usedB_le_budget {ms : MemScale} {mA0 : Nat} {sA sB : State}
    (mc : MemCoupling ms mA0 sA sB) :
    (ms.mult * mA0 + ms.add) - sB.physMemAvail ≤ ms.mult * mA0 + ms.add := by
  have hmul : ms.mult * mc.peakA ≤ ms.mult * mA0 := Nat.mul_le_mul_left _ mc.peakA_le
  have := mc.usedB_le
  omega

/-! ## 3. Small-Step Hybrid Stuttering Simulation (`IsHybridSimOn` / `IsHybridSim`) -/

/-- Forward stuttering simulation from candidate step relation `stepB` (a sub-relation of
    `Step Program.linux`, allowing prophecy-filtered transitions) to reference `Step Program.linux`:
    - `I k progA sA sB` tracks well-founded stutter rank `k : α` and flag `progA : Bool`
      recording whether `A` has already taken at least one `Step` since the last sync reset.
    - Branch 1 (Sync Reset): `obs.projectTrace sA'.trace = obs.projectTrace sB'.trace`, `A` has
      made `≥ 1` total step since the previous sync reset, `k'` resets freely, and `progA' = false`.
    - Branch 2 (Bounded Stutter / Buffering): `lt k' k` strictly decreases the well-founded rank,
      letting `B` stutter or buffer ahead/behind while forbidding infinite silent livelock. -/
public structure IsHybridSimOn {Ev Out α : Type}
    (lt : α → α → Prop) (hwf : WellFounded lt)
    (stepB : State → State → Prop) (obs : Observer Ev Out)
    (I : α → Bool → State → State → Prop) : Prop where
  stepB_sub : ∀ s s', stepB s s' → Step Program.linux s s'
  noWrongB  : ∀ k progA sA sB, I k progA sA sB →
    sB.status = .Running ∨ ∃ outB, ProcessTerminatedOutcome sB outB
  termMatch : ∀ k progA sA sB outB, I k progA sA sB → ProcessTerminatedOutcome sB outB →
    ∃ sA' outA, Steps Program.linux sA sA' ∧ ProcessTerminatedOutcome sA' outA ∧
      obs.projectTrace sA'.trace = obs.projectTrace sB.trace ∧
      obs.outcome outA = obs.outcome outB
  stepMatch : ∀ k progA sA sB, I k progA sA sB → sB.status = .Running →
    (∃ sB', Step Program.linux sB sB') ∧
    ∀ sB', stepB sB sB' →
      -- Sync reset (`obs` aligned, ≥ 1 total step in `A` since last reset; rank resets freely):
      (∃ k' sA',
        (StepsPlus Program.linux sA sA' ∨ (progA = true ∧ Steps Program.linux sA sA')) ∧
        obs.projectTrace sA'.trace = obs.projectTrace sB'.trace ∧
        I k' false sA' sB') ∨
      -- Stutter / buffered step (`lt k' k` strictly decreases):
      (∃ k' progA' sA',
        lt k' k ∧
        ((StepsPlus Program.linux sA sA' ∧ progA' = true) ∨ (sA' = sA ∧ progA' = progA)) ∧
        I k' progA' sA' sB')

/-- Standard hybrid stuttering simulation over unfiltered `Step Program.linux`. -/
public abbrev IsHybridSim {Ev Out α : Type}
    (lt : α → α → Prop) (hwf : WellFounded lt)
    (obs : Observer Ev Out)
    (I : α → Bool → State → State → Prop) : Prop :=
  IsHybridSimOn lt hwf (Step Program.linux) obs I

/-- Reflexive-transitive closure of an arbitrary step relation `stepB`. -/
public inductive StepsOn (stepB : State → State → Prop) : State → State → Prop where
  | refl (s : State) : StepsOn stepB s s
  | step {s1 s2 s3 : State} (h1 : stepB s1 s2) (h2 : StepsOn stepB s2 s3) : StepsOn stepB s1 s3

private theorem stepsOn_sim {Ev Out α : Type} {lt : α → α → Prop} {hwf : WellFounded lt}
    {stepB : State → State → Prop} {obs : Observer Ev Out}
    {I : α → Bool → State → State → Prop}
    (hSim : IsHybridSimOn lt hwf stepB obs I)
    {sB sB' : State} (hSteps : StepsOn stepB sB sB') :
    ∀ k progA sA, I k progA sA sB →
      ∃ k' progA' sA', Steps Program.linux sA sA' ∧ I k' progA' sA' sB' := by
  induction hSteps with
  | refl s =>
      intro k progA sA hI
      exact ⟨k, progA, sA, .refl sA, hI⟩
  | @step s1 s2 s3 h12 _ ih =>
      intro k progA sA hI
      have hrun : s1.status = .Running := step_status_running (hSim.stepB_sub _ _ h12)
      rcases (hSim.stepMatch k progA sA s1 hI hrun).2 s2 h12 with
        ⟨k1, sA1, hA1, _, hI1⟩ | ⟨k1, p1, sA1, _, hA1, hI1⟩
      · have hStepsA : Steps Program.linux sA sA1 := by
          rcases hA1 with hp | ⟨_, hs⟩
          · exact hp.toSteps
          · exact hs
        rcases ih k1 false sA1 hI1 with ⟨kf, pf, sAf, hRest, hIf⟩
        exact ⟨kf, pf, sAf, steps_trans hStepsA hRest, hIf⟩
      · have hStepsA : Steps Program.linux sA sA1 := by
          rcases hA1 with ⟨hp, _⟩ | ⟨rfl, _⟩
          · exact hp.toSteps
          · exact .refl sA1
        rcases ih k1 p1 sA1 hI1 with ⟨kf, pf, sAf, hRest, hIf⟩
        exact ⟨kf, pf, sAf, steps_trans hStepsA hRest, hIf⟩

/-- Core infinite-run lifting: any infinite `stepB`-run of `B` lifts to an infinite
    `Step Program.linux`-run `runA` of `A` with infinitely many exact-trace sync points
    `posA j ↔ syncB j`. -/
private theorem infRun_lift_of_hybridSimOn {Ev Out α : Type}
    {lt : α → α → Prop} {hwf : WellFounded lt}
    {stepB : State → State → Prop} {obs : Observer Ev Out}
    {I : α → Bool → State → State → Prop}
    (hSim : IsHybridSimOn lt hwf stepB obs I)
    {k0 : α} {s0A s0B : State} (hInit : I k0 false s0A s0B)
    {runB : Nat → State} (hB0 : runB 0 = s0B)
    (hBStep : ∀ n, stepB (runB n) (runB (n + 1))) :
    ∃ (runA : Nat → State) (syncB posA : Nat → Nat),
      runA 0 = s0A ∧
      (∀ m, Step Program.linux (runA m) (runA (m + 1))) ∧
      (∀ j, syncB j < syncB (j + 1)) ∧
      (∀ j, posA j < posA (j + 1)) ∧
      (∀ j, obs.projectTrace (runA (posA (j + 1))).trace =
            obs.projectTrace (runB (syncB (j + 1))).trace) := by
  let StepRec (n : Nat) :=
    { t : α × Bool × State × Bool // I t.1 t.2.1 t.2.2.1 (runB n) }
  have hStepNext : ∀ (n : Nat) (cur : StepRec n),
      ∃ nxt : StepRec (n + 1),
        (nxt.1.2.2.2 = true ∧ nxt.1.2.1 = false ∧
          (StepsPlus Program.linux cur.1.2.2.1 nxt.1.2.2.1 ∨
            (cur.1.2.1 = true ∧ Steps Program.linux cur.1.2.2.1 nxt.1.2.2.1)) ∧
          obs.projectTrace nxt.1.2.2.1.trace = obs.projectTrace (runB (n + 1)).trace) ∨
        (nxt.1.2.2.2 = false ∧ lt nxt.1.1 cur.1.1 ∧
          ((StepsPlus Program.linux cur.1.2.2.1 nxt.1.2.2.1 ∧ nxt.1.2.1 = true) ∨
            (nxt.1.2.2.1 = cur.1.2.2.1 ∧ nxt.1.2.1 = cur.1.2.1))) := by
    intro n cur
    have hrun : (runB n).status = .Running := step_status_running (hSim.stepB_sub _ _ (hBStep n))
    rcases (hSim.stepMatch cur.1.1 cur.1.2.1 cur.1.2.2.1 (runB n) cur.2 hrun).2
        (runB (n + 1)) (hBStep n) with
      ⟨k', sA', hA', hObs, hI'⟩ | ⟨k', p', sA', hlt, hA', hI'⟩
    · exact ⟨⟨(k', false, sA', true), hI'⟩, Or.inl ⟨rfl, rfl, hA', hObs⟩⟩
    · exact ⟨⟨(k', p', sA', false), hI'⟩, Or.inr ⟨rfl, hlt, hA'⟩⟩
  let seq : (n : Nat) → StepRec n :=
    Nat.rec ⟨(k0, false, s0A, false), by simpa [hB0] using hInit⟩
      (fun n cur => Classical.choose (hStepNext n cur))
  have hSeqStep : ∀ n,
      ((seq (n + 1)).1.2.2.2 = true ∧ (seq (n + 1)).1.2.1 = false ∧
        (StepsPlus Program.linux (seq n).1.2.2.1 (seq (n + 1)).1.2.2.1 ∨
          ((seq n).1.2.1 = true ∧ Steps Program.linux (seq n).1.2.2.1 (seq (n + 1)).1.2.2.1)) ∧
        obs.projectTrace (seq (n + 1)).1.2.2.1.trace = obs.projectTrace (runB (n + 1)).trace) ∨
      ((seq (n + 1)).1.2.2.2 = false ∧ lt (seq (n + 1)).1.1 (seq n).1.1 ∧
        ((StepsPlus Program.linux (seq n).1.2.2.1 (seq (n + 1)).1.2.2.1 ∧ (seq (n + 1)).1.2.1 = true) ∨
          ((seq (n + 1)).1.2.2.1 = (seq n).1.2.2.1 ∧ (seq (n + 1)).1.2.1 = (seq n).1.2.1))) :=
    fun n => Classical.choose_spec (hStepNext n (seq n))
  have hNextSync : ∀ a, (seq a).1.2.1 = false →
      ∃ b, a < b ∧ (seq b).1.2.2.2 = true ∧ (seq b).1.2.1 = false ∧
        StepsPlus Program.linux (seq a).1.2.2.1 (seq b).1.2.2.1 ∧
        obs.projectTrace (seq b).1.2.2.1.trace = obs.projectTrace (runB b).trace := by
    intro a hpa
    have aux : ∀ (x : α) (hacc : Acc lt x) (m : Nat),
        a ≤ m → (seq m).1.1 = x →
        Steps Program.linux (seq a).1.2.2.1 (seq m).1.2.2.1 →
        ((seq m).1.2.1 = true → StepsPlus Program.linux (seq a).1.2.2.1 (seq m).1.2.2.1) →
        ∃ b, m < b ∧ (seq b).1.2.2.2 = true ∧ (seq b).1.2.1 = false ∧
          StepsPlus Program.linux (seq a).1.2.2.1 (seq b).1.2.2.1 ∧
          obs.projectTrace (seq b).1.2.2.1.trace = obs.projectTrace (runB b).trace := by
      intro x hacc
      induction hacc with
      | intro x _ ih =>
        intro m ham hxm hStepsM hProgM
        rcases hSeqStep m with
          ⟨hSync, hP', hA', hObs⟩ | ⟨_, hlt, hA'⟩
        · refine ⟨m + 1, Nat.lt_succ_self m, hSync, hP', ?_, hObs⟩
          rcases hA' with hp | ⟨hPm, hs⟩
          · exact StepsPlus.of_steps_plus hStepsM hp
          · exact StepsPlus.of_plus_steps (hProgM hPm) hs
        · have hlt' : lt (seq (m + 1)).1.1 x := hxm ▸ hlt
          have hSteps1 : Steps Program.linux (seq a).1.2.2.1 (seq (m + 1)).1.2.2.1 := by
            rcases hA' with ⟨hp, _⟩ | ⟨heq, _⟩
            · exact steps_trans hStepsM hp.toSteps
            · rw [heq]; exact hStepsM
          have hProg1 : (seq (m + 1)).1.2.1 = true →
              StepsPlus Program.linux (seq a).1.2.2.1 (seq (m + 1)).1.2.2.1 := by
            intro hp1
            rcases hA' with ⟨hp, _⟩ | ⟨heq, hpeq⟩
            · exact StepsPlus.of_steps_plus hStepsM hp
            · rw [heq]; exact hProgM (hpeq ▸ hp1)
          rcases ih (seq (m + 1)).1.1 hlt' (m + 1) (Nat.le_succ_of_le ham) rfl hSteps1 hProg1 with
            ⟨b, hmb, hSync, hP', hPlus, hObs⟩
          exact ⟨b, Nat.lt_trans (Nat.lt_succ_self m) hmb, hSync, hP', hPlus, hObs⟩
    exact aux (seq a).1.1 (hwf.apply _) a (Nat.le_refl a) rfl (.refl _)
      (fun h => by rw [hpa] at h; cases h)
  let SyncRec := { n : Nat // (seq n).1.2.1 = false }
  let syncRec : Nat → SyncRec :=
    Nat.rec ⟨0, rfl⟩ fun _ cur =>
      let h := hNextSync cur.1 cur.2
      ⟨Classical.choose h, (Classical.choose_spec h).2.2.1⟩
  let syncB : Nat → Nat := fun j => (syncRec j).1
  have hSyncSpec : ∀ j,
      syncB j < syncB (j + 1) ∧
      StepsPlus Program.linux (seq (syncB j)).1.2.2.1 (seq (syncB (j + 1))).1.2.2.1 ∧
      obs.projectTrace (seq (syncB (j + 1))).1.2.2.1.trace =
        obs.projectTrace (runB (syncB (j + 1))).trace := by
    intro j
    have hs := Classical.choose_spec (hNextSync (syncRec j).1 (syncRec j).2)
    exact ⟨hs.1, hs.2.2.2.1, hs.2.2.2.2⟩
  let segLen : Nat → Nat := fun j => Classical.choose (hSyncSpec j).2.1.toChain
  let segFn : (j : Nat) → Nat → State := fun j =>
    Classical.choose (Classical.choose_spec (hSyncSpec j).2.1.toChain)
  have hSegSpec : ∀ j,
      0 < segLen j ∧
      segFn j 0 = (seq (syncB j)).1.2.2.1 ∧
      segFn j (segLen j) = (seq (syncB (j + 1))).1.2.2.1 ∧
      ∀ i, i < segLen j → Step Program.linux (segFn j i) (segFn j (i + 1)) :=
    fun j => Classical.choose_spec (Classical.choose_spec (hSyncSpec j).2.1.toChain)
  let posA : Nat → Nat := Nat.rec 0 (fun j acc => acc + segLen j)
  have hPosLt : ∀ j, posA j < posA (j + 1) := by
    intro j; change posA j < posA j + segLen j; have := (hSegSpec j).1; omega
  have hLocate : ∀ m : Nat, ∃ j : Nat, posA j ≤ m ∧ m < posA (j + 1) := by
    intro m
    induction m with
    | zero => exact ⟨0, Nat.le_refl 0, hPosLt 0⟩
    | succ m ih =>
        rcases ih with ⟨j, hj1, hj2⟩
        by_cases hlt : m + 1 < posA (j + 1)
        · exact ⟨j, Nat.le_succ_of_le hj1, hlt⟩
        · have heq : m + 1 = posA (j + 1) := by omega
          exact ⟨j + 1, by omega, by rw [heq]; exact hPosLt (j + 1)⟩
  let segOf : Nat → Nat := fun m => Classical.choose (hLocate m)
  have hSegOf : ∀ m, posA (segOf m) ≤ m ∧ m < posA (segOf m + 1) :=
    fun m => Classical.choose_spec (hLocate m)
  have hPosMono : ∀ a b, a ≤ b → posA a ≤ posA b := by
    intro a b hab
    induction hab with
    | refl => exact Nat.le_refl _
    | @step k _ ih => exact Nat.le_trans ih (Nat.le_of_lt (hPosLt k))
  have hSegUnique : ∀ m j, posA j ≤ m → m < posA (j + 1) → segOf m = j := by
    intro m j h1 h2
    have ⟨s1, s2⟩ := hSegOf m
    apply Classical.byContradiction
    intro hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := hPosMono (segOf m + 1) j hlt; omega
    · have := hPosMono (j + 1) (segOf m) hgt; omega
  let runA : Nat → State := fun m => segFn (segOf m) (m - posA (segOf m))
  have hRunAPos : ∀ j, runA (posA j) = (seq (syncB j)).1.2.2.1 := by
    intro j
    have hj : segOf (posA j) = j := hSegUnique (posA j) j (Nat.le_refl _) (hPosLt j)
    simp only [runA, hj, Nat.sub_self]
    exact (hSegSpec j).2.1
  refine ⟨runA, syncB, posA, ?_, ?_, fun j => (hSyncSpec j).1, hPosLt, ?_⟩
  · exact hRunAPos 0
  · intro m
    let j := segOf m
    have hjm1 : posA j ≤ m := (hSegOf m).1
    have hjm2 : m < posA (j + 1) := (hSegOf m).2
    have hSubLt : m - posA j < segLen j := by
      change m < posA j + segLen j at hjm2; omega
    have hStepCur : Step Program.linux (segFn j (m - posA j)) (segFn j (m - posA j + 1)) :=
      (hSegSpec j).2.2.2 (m - posA j) hSubLt
    by_cases hNextIn : m + 1 < posA (j + 1)
    · have hj1 : segOf (m + 1) = j := hSegUnique (m + 1) j (Nat.le_succ_of_le hjm1) hNextIn
      have hArith : m + 1 - posA j = m - posA j + 1 := by omega
      change Step Program.linux (segFn j (m - posA j))
        (segFn (segOf (m + 1)) (m + 1 - posA (segOf (m + 1))))
      rw [hj1, hArith]; exact hStepCur
    · have hEqEnd : m + 1 = posA (j + 1) := by omega
      have hSubEq : m - posA j + 1 = segLen j := by
        change m + 1 = posA j + segLen j at hEqEnd; omega
      have hEnd : segFn j (m - posA j + 1) = (seq (syncB (j + 1))).1.2.2.1 := by
        rw [hSubEq]; exact (hSegSpec j).2.2.1
      have hNext : runA (m + 1) = (seq (syncB (j + 1))).1.2.2.1 := by
        rw [hEqEnd]; exact hRunAPos (j + 1)
      change Step Program.linux (segFn j (m - posA j)) (runA (m + 1))
      rw [hNext, ← hEnd]; exact hStepCur
  · intro j
    rw [hRunAPos (j + 1)]
    exact (hSyncSpec j).2.2

/-- Soundness of `IsHybridSimOn` on finite runs (`StepsOn stepB`) and infinite `stepB`-runs. -/
public theorem hasBehavior_refines_of_hybridSimOn {Ev Out α : Type}
    {lt : α → α → Prop} {hwf : WellFounded lt}
    {stepB : State → State → Prop} {obs : Observer Ev Out}
    {I : α → Bool → State → State → Prop}
    (hMono : TraceMonotone Program.linux)
    (hSim : IsHybridSimOn lt hwf stepB obs I)
    {k0 : α} {s0A s0B : State} (hInit : I k0 false s0A s0B) :
    (∀ sf, StepsOn stepB s0B sf → ¬ IsWrongState sf) ∧
    (∀ sf, StepsOn stepB s0B sf → sf.status ≠ .OutOfMemory) ∧
    (∀ sf rawOut, StepsOn stepB s0B sf → ProcessTerminatedOutcome sf rawOut →
      HasBehavior obs s0A (.terminates (obs.projectTrace sf.trace) (obs.outcome rawOut))) ∧
    (∀ (runB : Nat → State) (stream : Nat → Ev),
      runB 0 = s0B → (∀ n, stepB (runB n) (runB (n + 1))) →
      (∀ n, obs.projectTrace (runB n).trace =
        (List.range (obs.projectTrace (runB n).trace).length).map stream) →
      (∀ k, ∃ n, k ≤ (obs.projectTrace (runB n).trace).length) →
      HasBehavior obs s0A (.reacts stream)) ∧
    (∀ (runB : Nat → State) (tr : List Ev),
      runB 0 = s0B → (∀ n, stepB (runB n) (runB (n + 1))) →
      (∃ N, ∀ n, N ≤ n → obs.projectTrace (runB n).trace = tr) →
      HasBehavior obs s0A (.diverges tr)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro sf hSteps hWrong
    rcases stepsOn_sim hSim hSteps k0 false s0A hInit with ⟨kf, pf, sAf, _, hIf⟩
    rcases hSim.noWrongB kf pf sAf sf hIf with hRun | ⟨outB, hTerm⟩
    · rcases hWrong with h | h | ⟨_, h⟩ | ⟨_, hStuck⟩
      · rw [hRun] at h; cases h
      · rw [hRun] at h; cases h
      · rw [hRun] at h; cases h
      · exact hStuck (hSim.stepMatch kf pf sAf sf hIf hRun).1
    · exact term_not_wrong hTerm hWrong
  · intro sf hSteps hOom
    rcases stepsOn_sim hSim hSteps k0 false s0A hInit with ⟨kf, pf, sAf, _, hIf⟩
    rcases hSim.noWrongB kf pf sAf sf hIf with hRun | ⟨outB, hTerm⟩
    · rw [hRun] at hOom; cases hOom
    · exact term_status_ne_oom hTerm hOom
  · intro sf rawOut hSteps hTerm
    rcases stepsOn_sim hSim hSteps k0 false s0A hInit with ⟨kf, pf, sAf, hStepsA, hIf⟩
    rcases hSim.termMatch kf pf sAf sf rawOut hIf hTerm with ⟨sA', outA, hRest, hTermA, hTr, hOut⟩
    exact ⟨sA', outA, steps_trans hStepsA hRest, hTermA, hTr, hOut⟩
  · intro runB stream hB0 hBStep hBPre hBUnb
    rcases infRun_lift_of_hybridSimOn hSim hInit hB0 hBStep with
      ⟨runA, syncB, posA, hA0, hAStep, hSyncLt, hPosLt, hSyncObs⟩
    have hSyncGe : ∀ j, j ≤ syncB j := by
      intro j; induction j with | zero => exact Nat.zero_le _ | succ k ih => have := hSyncLt k; omega
    have hPosGe : ∀ j, j ≤ posA j := by
      intro j; induction j with | zero => exact Nat.zero_le _ | succ k ih => have := hPosLt k; omega
    refine ⟨runA, hA0, hAStep, ?_, ?_⟩
    · intro m
      have hmLe : m ≤ posA (m + 1) := Nat.le_trans (Nat.le_succ m) (hPosGe (m + 1))
      have hPreA : obs.projectTrace (runA m).trace <+: obs.projectTrace (runA (posA (m + 1))).trace :=
        projectTrace_prefix obs (run_trace_prefix hMono hAStep hmLe)
      rw [hSyncObs m] at hPreA
      exact prefix_of_prefix_range_map hPreA (hBPre (syncB (m + 1)))
    · intro k
      rcases hBUnb k with ⟨n, hn⟩
      have hnLe : n ≤ syncB (n + 1) := Nat.le_trans (Nat.le_succ n) (hSyncGe (n + 1))
      have hBStepReal : ∀ i, Step Program.linux (runB i) (runB (i + 1)) :=
        fun i => hSim.stepB_sub _ _ (hBStep i)
      have hPreB : obs.projectTrace (runB n).trace <+: obs.projectTrace (runB (syncB (n + 1))).trace :=
        projectTrace_prefix obs (run_trace_prefix hMono hBStepReal hnLe)
      have hLenLe : (obs.projectTrace (runB n).trace).length ≤
          (obs.projectTrace (runB (syncB (n + 1))).trace).length := hPreB.length_le
      refine ⟨posA (n + 1), ?_⟩
      rw [hSyncObs n]
      exact Nat.le_trans hn hLenLe
  · intro runB tr hB0 hBStep ⟨N, hN⟩
    rcases infRun_lift_of_hybridSimOn hSim hInit hB0 hBStep with
      ⟨runA, syncB, posA, hA0, hAStep, hSyncLt, hPosLt, hSyncObs⟩
    have hSyncGe : ∀ j, j ≤ syncB j := by
      intro j; induction j with | zero => exact Nat.zero_le _ | succ k ih => have := hSyncLt k; omega
    have hPosGe : ∀ j, j ≤ posA j := by
      intro j; induction j with | zero => exact Nat.zero_le _ | succ k ih => have := hPosLt k; omega
    refine ⟨runA, hA0, hAStep, posA (N + 1), ?_⟩
    intro m hm
    have hPre1 : obs.projectTrace (runA (posA (N + 1))).trace <+: obs.projectTrace (runA m).trace :=
      projectTrace_prefix obs (run_trace_prefix hMono hAStep hm)
    have hMLe : m ≤ posA (N + m + 1) := by
      have := hPosGe (N + m + 1); omega
    have hPre2 : obs.projectTrace (runA m).trace <+: obs.projectTrace (runA (posA (N + m + 1))).trace :=
      projectTrace_prefix obs (run_trace_prefix hMono hAStep hMLe)
    rw [hSyncObs N, hN (syncB (N + 1)) (Nat.le_trans (Nat.le_succ N) (hSyncGe (N + 1)))] at hPre1
    rw [hSyncObs (N + m), hN (syncB (N + m + 1)) (by have := hSyncGe (N + m + 1); omega)] at hPre2
    exact prefix_antisymm hPre2 hPre1

private theorem steps_to_stepsOn {prog : Program} {s1 s2 : State}
    (h : Steps prog s1 s2) : StepsOn (Step prog) s1 s2 := by
  induction h with
  | refl s => exact .refl s
  | step h1 _ ih => exact .step h1 ih

/-- **Core Adequacy Theorem**: any `IsHybridSim` implies unconditional fault-freedom, OOM-freedom,
    and full 5-case behavioral refinement `HasBehavior B ⊆ HasBehavior A`. -/
public theorem hasBehavior_refines_of_hybridSim {Ev Out α : Type}
    {lt : α → α → Prop} {hwf : WellFounded lt}
    {obs : Observer Ev Out}
    {I : α → Bool → State → State → Prop}
    (hMono : TraceMonotone Program.linux)
    (hSim : IsHybridSim lt hwf obs I)
    {k0 : α} {s0A s0B : State} (hInit : I k0 false s0A s0B) :
    (∀ tr, ¬ HasBehavior obs s0B (.wrong tr)) ∧
    (∀ tr, ¬ HasBehavior obs s0B (.oom tr)) ∧
    (∀ beh, HasBehavior obs s0B beh → HasBehavior obs s0A beh) := by
  have ⟨hNoW, hNoO, hTerm, hReact, hDiv⟩ := hasBehavior_refines_of_hybridSimOn hMono hSim hInit
  have hNotW : ∀ tr, ¬ HasBehavior obs s0B (.wrong tr) := by
    rintro tr ⟨sf, hSt, hW, _⟩; exact hNoW sf (steps_to_stepsOn hSt) hW
  have hNotO : ∀ tr, ¬ HasBehavior obs s0B (.oom tr) := by
    rintro tr ⟨sf, hSt, hO, _⟩; exact hNoO sf (steps_to_stepsOn hSt) hO
  refine ⟨hNotW, hNotO, ?_⟩
  intro beh hBeh
  cases beh with
  | terminates tr out =>
      rcases hBeh with ⟨sf, rawOut, hSt, hT, rfl, rfl⟩
      exact hTerm sf rawOut (steps_to_stepsOn hSt) hT
  | reacts stream =>
      rcases hBeh with ⟨runB, h0, hStep, hPre, hUnb⟩
      exact hReact runB stream h0 hStep hPre hUnb
  | diverges tr =>
      rcases hBeh with ⟨runB, h0, hStep, hStab⟩
      exact hDiv runB tr h0 hStep hStab
  | oom tr => exact absurd hBeh (hNotO tr)
  | wrong tr => exact absurd hBeh (hNotW tr)

/-- Lift a per-input `IsHybridSim` (under any `budget : Nat → MemLimit`, including both
    `MemLimit.scaled` and `MemLimit.noLimit`) to whole-binary `ElfInteractiveRefines`. -/
public theorem elfInteractiveRefines_of_hybridSim {Ev Out : Type}
    {elfB elfA : List (BitVec 8)} {pre : ProcessInputs → Prop}
    {obs : Observer Ev Out} {budget : Nat → MemLimit}
    (hMono : TraceMonotone Program.linux)
    (imgA imgB : ElfImage)
    (hParseA : ElfImage.parse elfA = .ok imgA)
    (hParseB : ElfImage.parse elfB = .ok imgB)
    (hInputs : ∀ inputs, pre inputs →
      ∃ s0A, imgA.loadState inputs = .ok s0A ∧
        ∃ minB : Nat, MemLimit.finite minB ≤ budget inputs.init.physMemAvail ∧
          ∀ mB, minB ≤ mB →
            ∃ s0B,
              imgB.loadState (withPhysMem mB inputs) = .ok s0B ∧
              (∀ tr, ¬ HasBehavior obs s0B (.wrong tr)) ∧
              ((∀ tr, ¬ HasBehavior obs s0A (.wrong tr)) →
               (∀ tr, ¬ HasBehavior obs s0A (.oom tr)) →
                ∃ (α : Type) (lt : α → α → Prop) (hwf : WellFounded lt)
                  (I : α → Bool → State → State → Prop) (k0 : α),
                  IsHybridSim lt hwf obs I ∧ I k0 false s0A s0B)) :
    ElfInteractiveRefines elfB elfA pre obs budget := by
  refine ⟨imgA, imgB, hParseA, hParseB, ?_⟩
  intro inputs hpre
  rcases hInputs inputs hpre with ⟨s0A, hLoadA, minB, hMinLe, hForAll⟩
  refine ⟨s0A, hLoadA, minB, hMinLe, fun mB hmB => ?_⟩
  rcases hForAll mB hmB with ⟨s0B, hLoadB, hNoW, hSimEx⟩
  refine ⟨s0B, hLoadB, hNoW, ?_⟩
  intro hANoW hANoO
  rcases hSimEx hANoW hANoO with ⟨α, lt, hwf, I, k0, hSim, hInit⟩
  have ⟨_, hBNoO, hRef⟩ := hasBehavior_refines_of_hybridSim hMono hSim hInit
  exact ⟨hBNoO, hRef⟩

/-- Any finite or custom memory-limit refinement immediately implies unlimited-memory
    (`MemLimit.noLimit`, `∞`) refinement. -/
public theorem elfInteractiveRefines_to_noLimit {Ev Out : Type}
    {elfB elfA : List (BitVec 8)} {pre : ProcessInputs → Prop}
    {obs : Observer Ev Out} {budget : Nat → MemLimit}
    (h : ElfInteractiveRefines elfB elfA pre obs budget) :
    ElfInteractiveRefines elfB elfA pre obs MemLimit.noLimit := by
  rcases h with ⟨imgA, imgB, hPA, hPB, hAll⟩
  refine ⟨imgA, imgB, hPA, hPB, fun inputs hpre => ?_⟩
  rcases hAll inputs hpre with ⟨s0A, hLA, minB, _, hForAll⟩
  exact ⟨s0A, hLA, minB, trivial, hForAll⟩

/-! ## 4. Reflexivity, Transitivity, & Deterministic Collapse -/

/-- Upward `physMemAvail` monotonicity for `HasBehavior`: raising initial `physMemAvail` by
    `delta` on an OOM-free, fault-free state preserves fault-freedom, OOM-freedom, and all
    observable 5-case behaviors. -/
public theorem hasBehavior_refines_of_physMem_add {Ev Out : Type} {obs : Observer Ev Out}
    (hMono : TraceMonotone Program.linux) {s0A : State} (delta : Nat)
    (hANoW : ∀ tr, ¬ HasBehavior obs s0A (.wrong tr))
    (hANoO : ∀ tr, ¬ HasBehavior obs s0A (.oom tr)) :
    (∀ tr, ¬ HasBehavior obs (s0A.setPhysMemAvail (s0A.physMemAvail + delta)) (.wrong tr)) ∧
    (∀ tr, ¬ HasBehavior obs (s0A.setPhysMemAvail (s0A.physMemAvail + delta)) (.oom tr)) ∧
    (∀ beh, HasBehavior obs (s0A.setPhysMemAvail (s0A.physMemAvail + delta)) beh →
      HasBehavior obs s0A beh) := by
  let emptyLt : Unit → Unit → Prop := fun _ _ => False
  have hEmptyWf : WellFounded emptyLt := ⟨fun u => Acc.intro u fun _ h => False.elim h⟩
  let I : Unit → Bool → State → State → Prop := fun _ _ sA sB =>
    Steps Program.linux s0A sA ∧ sB = sA.setPhysMemAvail (sA.physMemAvail + delta)
  have hSim : IsHybridSim emptyLt hEmptyWf obs I := by
    refine ⟨fun _ _ h => h, ?_, ?_, ?_⟩
    · rintro _ _ sA sB ⟨hReachA, rfl⟩
      cases hst : sA.status with
      | Running => exact Or.inl hst
      | Exited code => exact Or.inr ⟨ProcessOutcome.ofOsState code sA.os, Or.inl ⟨code, hst, rfl⟩⟩
      | Signaled sig => exact Or.inr ⟨ProcessOutcome.ofOsSignal sig sA.os, Or.inr ⟨sig, hst, rfl⟩⟩
      | Halted => exact absurd ⟨sA, hReachA, Or.inl hst, rfl⟩ (hANoW _)
      | Panicked => exact absurd ⟨sA, hReachA, Or.inr (Or.inl hst), rfl⟩ (hANoW _)
      | Exception msg => exact absurd ⟨sA, hReachA, Or.inr (Or.inr (Or.inl ⟨msg, hst⟩)), rfl⟩ (hANoW _)
      | OutOfMemory => exact absurd ⟨sA, hReachA, hst, rfl⟩ (hANoO _)
    · rintro _ _ sA sB outB ⟨_, rfl⟩ hTermB
      refine ⟨sA, outB, .refl sA, ?_, rfl, rfl⟩
      rcases hTermB with ⟨c, hEx, hOut⟩ | ⟨sig, hSig, hOut⟩
      · exact Or.inl ⟨c, hEx, hOut⟩
      · exact Or.inr ⟨sig, hSig, hOut⟩
    · rintro _ _ sA sB ⟨hReachA, rfl⟩ hRunB
      have hRunA : sA.status = .Running := hRunB
      have hProgA : ∃ sA', Step Program.linux sA sA' := by
        apply Classical.byContradiction
        intro hStuck
        exact hANoW _ ⟨sA, hReachA, Or.inr (Or.inr (Or.inr ⟨hRunA, hStuck⟩)), rfl⟩
      refine ⟨?_, ?_⟩
      · rcases hProgA with ⟨sA', hStepA⟩
        rcases AtomSep.Process.step_pureMem_physMem_sim (sA.physMemAvail + delta) hStepA with
          ⟨hOomA', _⟩ | ⟨sB', hStepB, _⟩
        · exact absurd ⟨sA', steps_trans hReachA (.step hStepA (.refl _)), hOomA', rfl⟩ (hANoO _)
        · exact ⟨sB', hStepB⟩
      · intro sB' hStepB
        have hSimBack := AtomSep.Process.step_pureMem_physMem_sim sA.physMemAvail hStepB
        have hReset : (sA.setPhysMemAvail (sA.physMemAvail + delta)).setPhysMemAvail
            sA.physMemAvail = sA := rfl
        rw [hReset] at hSimBack
        rcases hSimBack with ⟨_, hBack⟩ | ⟨sA', hStepA, hOomA' | ⟨m2', hEqA', hPm⟩⟩
        · have ⟨sA', hStepA, hOomA'⟩ := hBack (Nat.le_add_right _ _)
          exact absurd ⟨sA', steps_trans hReachA (.step hStepA (.refl _)), hOomA', rfl⟩ (hANoO _)
        · exact absurd ⟨sA', steps_trans hReachA (.step hStepA (.refl _)), hOomA', rfl⟩ (hANoO _)
        · have hDelta : sB'.physMemAvail = m2' + delta := hPm delta rfl
          have hPhysA' : sA'.physMemAvail = m2' := by rw [hEqA']; rfl
          have hEqB' : sB' = sA'.setPhysMemAvail (sA'.physMemAvail + delta) := by
            rw [hPhysA', ← hDelta, hEqA']
            rfl
          have hTrEq : obs.projectTrace sA'.trace = obs.projectTrace sB'.trace := by
            rw [hEqA']; rfl
          exact Or.inl ⟨(), sA', Or.inl (.single hStepA), hTrEq,
            ⟨steps_trans hReachA (.step hStepA (.refl _)), hEqB'⟩⟩
  exact hasBehavior_refines_of_hybridSim hMono hSim (k0 := ()) ⟨.refl s0A, rfl⟩

/-- Behavioral refinement is reflexive (at budget `1 * mA + 0`) for any parsed, loadable,
    fault-free binary whose precondition is closed under increasing `physMemAvail` — even under
    arbitrary non-determinism. -/
public theorem elfInteractiveRefines_refl {Ev Out : Type}
    {elfA : List (BitVec 8)} {pre : ProcessInputs → Prop}
    {obs : Observer Ev Out}
    (hMono : TraceMonotone Program.linux)
    (imgA : ElfImage) (hParse : ElfImage.parse elfA = .ok imgA)
    (hPreShift : ∀ inputs m, pre inputs → inputs.init.physMemAvail ≤ m →
      pre (withPhysMem m inputs))
    (hLoad : ∀ inputs, pre inputs →
      ∃ s0A, imgA.loadState inputs = .ok s0A ∧ ∀ tr, ¬ HasBehavior obs s0A (.wrong tr)) :
    ElfInteractiveRefines elfA elfA pre obs (MemLimit.scaled 1 0) := by
  refine ⟨imgA, imgA, hParse, hParse, ?_⟩
  intro inputs hpre
  rcases hLoad inputs hpre with ⟨s0A, hLA, _⟩
  have hPhys0 : s0A.physMemAvail = inputs.init.physMemAvail := by
    have hMap := AtomSep.Process.loadState_with_physMemAvail imgA inputs inputs.init.physMemAvail
    have hId : ({ inputs with init := { inputs.init with physMemAvail := inputs.init.physMemAvail } } :
        ProcessInputs) = inputs := withPhysMem_self inputs
    rw [hId, hLA] at hMap
    have hEq := Except.ok.inj hMap
    rw [hEq]; rfl
  refine ⟨s0A, hLA, inputs.init.physMemAvail, by change inputs.init.physMemAvail ≤ 1 * inputs.init.physMemAvail + 0; omega, ?_⟩
  intro mB hmB
  have hMap := AtomSep.Process.loadState_with_physMemAvail imgA inputs mB
  rw [hLA] at hMap
  have hLB : imgA.loadState (withPhysMem mB inputs) = .ok (s0A.setPhysMemAvail mB) := hMap
  rcases hLoad (withPhysMem mB inputs) (hPreShift inputs mB hpre hmB) with ⟨s0B', hLB', hNoWB'⟩
  have hEqB : s0B' = s0A.setPhysMemAvail mB := by rw [hLB] at hLB'; exact (Except.ok.inj hLB').symm
  subst hEqB
  refine ⟨s0A.setPhysMemAvail mB, hLB, hNoWB', ?_⟩
  intro hANoW hANoO
  have hEqM : mB = s0A.physMemAvail + (mB - inputs.init.physMemAvail) := by omega
  rw [hEqM]
  have ⟨_, hBNoO, hRef⟩ :=
    hasBehavior_refines_of_physMem_add hMono (mB - inputs.init.physMemAvail) hANoW hANoO
  exact ⟨hBNoO, hRef⟩

/-- Whole-binary behavioral refinement composes transitively across arbitrary `Nat → MemLimit`
    budget policies (covering finite-to-finite, finite-to-unlimited, unlimited-to-finite, and
    unlimited-to-unlimited compositions via `budgetComp`). -/
public theorem elfInteractiveRefines_trans {Ev Out : Type}
    {elfC elfB elfA : List (BitVec 8)}
    {preA preB : ProcessInputs → Prop}
    {obs : Observer Ev Out} {b1 b2 : Nat → MemLimit}
    (hPre : ∀ inputs mB, preA inputs → preB (withPhysMem mB inputs))
    (hCB : ElfInteractiveRefines elfC elfB preB obs b2)
    (hBA : ElfInteractiveRefines elfB elfA preA obs b1) :
    ElfInteractiveRefines elfC elfA preA obs (budgetComp b2 b1) := by
  rcases hBA with ⟨imgA, imgB1, hPA, hPB1, hBA'⟩
  rcases hCB with ⟨imgB2, imgC, hPB2, hPC, hCB'⟩
  have hImgEq : imgB2 = imgB1 := by rw [hPB1] at hPB2; exact (Except.ok.inj hPB2).symm
  subst hImgEq
  refine ⟨imgA, imgC, hPA, hPC, ?_⟩
  intro inputs hpreA
  rcases hBA' inputs hpreA with ⟨s0A, hLA, minB, hMinBLe, hForAllB⟩
  refine ⟨s0A, hLA, ?_⟩
  have stepB : ∀ mB, minB ≤ mB →
      ∃ minC : Nat, MemLimit.finite minC ≤ b2 mB ∧
        ∀ mC, minC ≤ mC →
          ∃ s0C, imgC.loadState (withPhysMem mC inputs) = .ok s0C ∧
            (∀ tr, ¬ HasBehavior obs s0C (.wrong tr)) ∧
            ((∀ tr, ¬ HasBehavior obs s0A (.wrong tr)) →
             (∀ tr, ¬ HasBehavior obs s0A (.oom tr)) →
              (∀ tr, ¬ HasBehavior obs s0C (.oom tr)) ∧
              (∀ beh, HasBehavior obs s0C beh → HasBehavior obs s0A beh)) := by
    intro mB hmB
    rcases hForAllB mB hmB with ⟨s0B1, hLB1, hBNoW, hBARef⟩
    rcases hCB' (withPhysMem mB inputs) (hPre inputs mB hpreA) with ⟨s0B2, hLB2, minC, hMinCLe, hForAllC⟩
    have hsEq : s0B2 = s0B1 := by rw [hLB1] at hLB2; exact (Except.ok.inj hLB2).symm
    subst hsEq
    refine ⟨minC, hMinCLe, fun mC hmC => ?_⟩
    rcases hForAllC mC hmC with ⟨s0C, hLC, hCNoW, hCBRef⟩
    rw [withPhysMem_withPhysMem] at hLC
    refine ⟨s0C, hLC, hCNoW, ?_⟩
    intro hANoW hANoO
    have ⟨hBNoO, hBSubA⟩ := hBARef hANoW hANoO
    have ⟨hCNoO, hCSubB⟩ := hCBRef hBNoW hBNoO
    exact ⟨hCNoO, fun beh h => hBSubA beh (hCSubB beh h)⟩
  dsimp only [budgetComp]
  cases hlim1 : b1 inputs.init.physMemAvail with
  | finite k =>
      rw [hlim1] at hMinBLe
      exact stepB k hMinBLe
  | unlimited =>
      rcases stepB minB (Nat.le_refl minB) with ⟨minC, _, hForAllC⟩
      exact ⟨minC, trivial, hForAllC⟩

private theorem noInf_of_stepReachesTrace {prog : Program}
    {done : State → List Effect → Prop} {s : State} {tr : List Effect}
    (h : StepReachesTrace prog done s tr)
    (hDoneStop : ∀ sf trf, done sf trf → sf.status ≠ .Running) :
    ∀ run : Nat → State, run 0 = s → ¬ (∀ n, Step prog (run n) (run (n + 1))) := by
  induction h with
  | here hdone =>
      intro run h0 hstep
      have hrun := step_status_running (hstep 0)
      rw [h0] at hrun
      exact hDoneStop _ _ hdone hrun
  | step _ _ hnext ih =>
      intro run h0 hstep
      have hstep0 := hstep 0
      rw [h0] at hstep0
      exact ih (run 1) hstep0 (fun n => run (n + 1)) rfl (fun n => hstep (n + 1))

private theorem noWrong_noOom_of_processRunsTo {Ev Out : Type}
    {obs : Observer Ev Out} {s0 : State}
    (hRun : ProcessRunsTo Program.linux s0 (fun _ => True)) :
    (∀ tr, ¬ HasBehavior obs s0 (.wrong tr)) ∧
    (∀ tr, ¬ HasBehavior obs s0 (.oom tr)) ∧
    (∀ stream, ¬ HasBehavior obs s0 (.reacts stream)) ∧
    (∀ tr, ¬ HasBehavior obs s0 (.diverges tr)) := by
  have hReach : ∀ sf, Steps Program.linux s0 sf →
      (∃ out, ProcessTerminatedOutcome sf out) ∨ (sf.status = .Running ∧ ∃ s', Step Program.linux sf s') := by
    have aux : ∀ s tr, StepReachesTrace Program.linux
        (fun sf _ => (∃ out, ProcessTerminatedOutcome sf out ∧ True ∧ True) ∨
          (sf.status = .OutOfMemory ∧ False)) s tr →
        ∀ sf, Steps Program.linux s sf →
          (∃ out, ProcessTerminatedOutcome sf out) ∨ (sf.status = .Running ∧ ∃ s', Step Program.linux sf s') := by
      intro s tr hsr
      induction hsr with
      | here hdone =>
          intro sf hst
          rcases hdone with ⟨out, hT, _, _⟩ | ⟨_, hF⟩
          · cases hst with
            | refl _ => exact Or.inl ⟨out, hT⟩
            | step h1 _ => exact absurd (step_status_running h1) (term_status_ne_running hT)
          · exact False.elim hF
      | step hrun hprog _ ih =>
          intro sf hst
          cases hst with
          | refl _ => exact Or.inr ⟨hrun, hprog⟩
          | step h1 hrest => exact ih _ h1 sf hrest
    exact aux s0 [] hRun
  have hDoneStop : ∀ sf (trf : List Effect),
      ((∃ out, ProcessTerminatedOutcome sf out ∧ True ∧ True) ∨
        (sf.status = .OutOfMemory ∧ False)) → sf.status ≠ .Running := by
    intro sf _ h
    rcases h with ⟨_, hT, _, _⟩ | ⟨_, hF⟩
    · exact term_status_ne_running hT
    · exact False.elim hF
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro tr ⟨sf, hst, hW, _⟩
    rcases hReach sf hst with ⟨out, hT⟩ | ⟨hR, hP⟩
    · exact term_not_wrong hT hW
    · rcases hW with h | h | ⟨_, h⟩ | ⟨_, hS⟩
      · rw [hR] at h; cases h
      · rw [hR] at h; cases h
      · rw [hR] at h; cases h
      · exact hS hP
  · rintro tr ⟨sf, hst, hO, _⟩
    rcases hReach sf hst with ⟨out, hT⟩ | ⟨hR, _⟩
    · exact term_status_ne_oom hT hO
    · rw [hR] at hO; cases hO
  · rintro stream ⟨run, h0, hStep, _, _⟩
    exact noInf_of_stepReachesTrace hRun hDoneStop run h0 hStep
  · rintro tr ⟨run, h0, hStep, _⟩
    exact noInf_of_stepReachesTrace hRun hDoneStop run h0 hStep

/-- Any infinite `TraceMonotone` execution exhibits either `.reacts stream` or `.diverges tr`. -/
private theorem hasBehavior_of_infRun {Ev Out : Type}
    {obs : Observer Ev Out} (hMono : TraceMonotone Program.linux)
    {s0 : State} {run : Nat → State} (h0 : run 0 = s0)
    (hStep : ∀ n, Step Program.linux (run n) (run (n + 1))) :
    (∃ stream, HasBehavior obs s0 (.reacts stream)) ∨
    (∃ tr, HasBehavior obs s0 (.diverges tr)) := by
  let f : Nat → List Ev := fun n => obs.projectTrace (run n).trace
  have hfPre : ∀ i j, i ≤ j → f i <+: f j :=
    fun i j hij => projectTrace_prefix obs (run_trace_prefix hMono hStep hij)
  by_cases hUnb : ∀ k, ∃ n, k ≤ (f n).length
  · left
    let stream : Nat → Ev := fun k =>
      let n := Classical.choose (hUnb (k + 1))
      (f n)[k]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Classical.choose_spec (hUnb (k + 1))))
    refine ⟨stream, run, h0, hStep, ?_, hUnb⟩
    intro n
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range]
      let m := Classical.choose (hUnb (i + 1))
      have hm : i + 1 ≤ (f m).length := Classical.choose_spec (hUnb (i + 1))
      rcases Nat.le_total n m with hnm | hmn
      · exact (hfPre n m hnm).getElem hi1
      · exact ((hfPre m n hmn).getElem (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hm)).symm
  · right
    have hBnd : ∃ B, ∀ n, (f n).length ≤ B := by
      have ⟨k, hk⟩ := Classical.not_forall.mp hUnb
      refine ⟨k, fun n => ?_⟩
      apply Classical.byContradiction
      intro hgt
      exact hk ⟨n, by omega⟩
    have hMax : ∀ (B : Nat), (∀ n, (f n).length ≤ B) → ∃ N, ∀ n, (f n).length ≤ (f N).length := by
      intro B
      induction B with
      | zero => intro h; exact ⟨0, fun n => by have := h n; omega⟩
      | succ B ih =>
          intro h
          by_cases hHit : ∃ N, (f N).length = B + 1
          · rcases hHit with ⟨N, hN⟩
            exact ⟨N, fun n => by have := h n; omega⟩
          · exact ih (fun n => by
              have := h n
              by_cases heq : (f n).length = B + 1
              · exact absurd ⟨n, heq⟩ hHit
              · omega)
    rcases hBnd with ⟨B, hB⟩
    rcases hMax B hB with ⟨N, hN⟩
    refine ⟨f N, run, h0, hStep, N, ?_⟩
    intro n hn
    rcases hfPre N n hn with ⟨suf, hsuf⟩
    have hLen := hN n
    have hSuf0 : suf.length = 0 := by
      have := congrArg List.length hsuf
      simp only [List.length_append] at this
      omega
    have hNil : suf = [] := List.eq_nil_of_length_eq_zero hSuf0
    simpa [hNil] using hsuf.symm

/-- Absence of `.wrong`, `.oom`, `.reacts`, and `.diverges` implies full demonic termination
    `ProcessRunsTo Program.linux s0 (fun _ => True)`. -/
public theorem processRunsTo_of_noBadBehaviors {Ev Out : Type}
    {obs : Observer Ev Out} (hMono : TraceMonotone Program.linux) {s0 : State}
    (hNoW : ∀ tr, ¬ HasBehavior obs s0 (.wrong tr))
    (hNoO : ∀ tr, ¬ HasBehavior obs s0 (.oom tr))
    (hNoR : ∀ stream, ¬ HasBehavior obs s0 (.reacts stream))
    (hNoD : ∀ tr, ¬ HasBehavior obs s0 (.diverges tr)) :
    ProcessRunsTo Program.linux s0 (fun _ => True) := by
  apply Classical.byContradiction
  intro hNot
  let done : State → List Effect → Prop := fun sf _ =>
    (∃ out, ProcessTerminatedOutcome sf out ∧ True ∧ True) ∨ (sf.status = .OutOfMemory ∧ False)
  have hNextBad : ∀ s tr, Steps Program.linux s0 s → ¬ StepReachesTrace Program.linux done s tr →
      ∃ s', Step Program.linux s s' ∧ ¬ StepReachesTrace Program.linux done s' (tr ++ stepEffects Program.linux s s') := by
    intro s tr hSt hBad
    have hNotDone : ¬ done s tr := fun hd => hBad (.here hd)
    have hNotOom : s.status ≠ .OutOfMemory := fun hO =>
      hNoO (obs.projectTrace s.trace) ⟨s, hSt, hO, rfl⟩
    have hNotWrong : ¬ IsWrongState s := fun hW =>
      hNoW (obs.projectTrace s.trace) ⟨s, hSt, hW, rfl⟩
    have hRun : s.status = .Running := by
      cases hst : s.status with
      | Running => rfl
      | Halted => exact absurd (Or.inl hst) hNotWrong
      | Panicked => exact absurd (Or.inr (Or.inl hst)) hNotWrong
      | Exception msg => exact absurd (Or.inr (Or.inr (Or.inl ⟨msg, hst⟩))) hNotWrong
      | OutOfMemory => exact absurd hst hNotOom
      | Exited code =>
          exact absurd (Or.inl ⟨ProcessOutcome.ofOsState code s.os, Or.inl ⟨code, hst, rfl⟩, trivial, trivial⟩) hNotDone
      | Signaled sig =>
          exact absurd (Or.inl ⟨ProcessOutcome.ofOsSignal sig s.os, Or.inr ⟨sig, hst, rfl⟩, trivial, trivial⟩) hNotDone
    have hProg : ∃ s', Step Program.linux s s' := by
      apply Classical.byContradiction
      intro hStuck
      exact hNotWrong (Or.inr (Or.inr (Or.inr ⟨hRun, hStuck⟩)))
    apply Classical.byContradiction
    intro hAll
    apply hBad
    apply StepReachesTrace.step hRun hProg
    intro s' hs'
    apply Classical.byContradiction
    intro hBad'
    exact hAll ⟨s', hs', hBad'⟩
  let BadState := { p : State × List Effect // Steps Program.linux s0 p.1 ∧ ¬ StepReachesTrace Program.linux done p.1 p.2 }
  let badSeq : Nat → BadState :=
    Nat.rec ⟨(s0, []), .refl s0, hNot⟩ fun _ cur =>
      let h := hNextBad cur.1.1 cur.1.2 cur.2.1 cur.2.2
      let s' := Classical.choose h
      let hs := Classical.choose_spec h
      ⟨(s', cur.1.2 ++ stepEffects Program.linux cur.1.1 s'),
        steps_trans cur.2.1 (.step hs.1 (.refl _)), hs.2⟩
  let run : Nat → State := fun n => (badSeq n).1.1
  have hStep : ∀ n, Step Program.linux (run n) (run (n + 1)) := fun n =>
    (Classical.choose_spec (hNextBad (badSeq n).1.1 (badSeq n).1.2 (badSeq n).2.1 (badSeq n).2.2)).1
  rcases hasBehavior_of_infRun (obs := obs) hMono (run := run) rfl hStep with
    ⟨stream, hR⟩ | ⟨tr, hD⟩
  · exact hNoR stream hR
  · exact hNoD tr hD

/-- **Deterministic Collapse Theorem**: whenever reference `s0A` terminates safely
    (`ProcessRunsTo Program.linux s0A (fun _ => True)`) and is observationally deterministic under
    `obs`, directional refinement `B ⊑ A` automatically yields full demonic termination of `s0B`
    AND exact agreement on every pair of terminated runs `(sfA, sfB)`. -/
public theorem det_collapse_of_hasBehavior_refines {Ev Out : Type}
    {obs : Observer Ev Out} (hMono : TraceMonotone Program.linux)
    {s0A s0B : State}
    (hRunA : ProcessRunsTo Program.linux s0A (fun _ => True))
    (hDetA : ∀ sf1 out1 sf2 out2,
      Steps Program.linux s0A sf1 → ProcessTerminatedOutcome sf1 out1 →
      Steps Program.linux s0A sf2 → ProcessTerminatedOutcome sf2 out2 →
      obs.projectTrace sf1.trace = obs.projectTrace sf2.trace ∧
      obs.outcome out1 = obs.outcome out2)
    (hNoWB : ∀ tr, ¬ HasBehavior obs s0B (.wrong tr))
    (hRef : (∀ tr, ¬ HasBehavior obs s0A (.wrong tr)) →
            (∀ tr, ¬ HasBehavior obs s0A (.oom tr)) →
            (∀ tr, ¬ HasBehavior obs s0B (.oom tr)) ∧
            (∀ beh, HasBehavior obs s0B beh → HasBehavior obs s0A beh)) :
    ProcessRunsTo Program.linux s0B (fun _ => True) ∧
    ∀ sfA outA sfB outB,
      Steps Program.linux s0A sfA → ProcessTerminatedOutcome sfA outA →
      Steps Program.linux s0B sfB → ProcessTerminatedOutcome sfB outB →
      obs.projectTrace sfA.trace = obs.projectTrace sfB.trace ∧
      obs.outcome outA = obs.outcome outB := by
  have ⟨hANoW, hANoO, hANoR, hANoD⟩ := noWrong_noOom_of_processRunsTo (obs := obs) hRunA
  have ⟨hBNoO, hSub⟩ := hRef hANoW hANoO
  have hBNoR : ∀ stream, ¬ HasBehavior obs s0B (.reacts stream) :=
    fun stream h => hANoR stream (hSub _ h)
  have hBNoD : ∀ tr, ¬ HasBehavior obs s0B (.diverges tr) :=
    fun tr h => hANoD tr (hSub _ h)
  refine ⟨processRunsTo_of_noBadBehaviors hMono hNoWB hBNoO hBNoR hBNoD, ?_⟩
  intro sfA outA sfB outB hStA hTA hStB hTB
  have hBehB : HasBehavior obs s0B
      (.terminates (obs.projectTrace sfB.trace) (obs.outcome outB)) :=
    ⟨sfB, outB, hStB, hTB, rfl, rfl⟩
  rcases hSub _ hBehB with ⟨sfA', outA', hStA', hTA', hTr', hOut'⟩
  have ⟨hEqTr, hEqOut⟩ := hDetA sfA outA sfA' outA' hStA hTA hStA' hTA'
  exact ⟨hEqTr.trans hTr', hEqOut.trans hOut'⟩

/-! ## 5. Big-Step Lifting (`BigStepHybridSim` → `IsHybridSim`) -/

/-- Transitive closure of a binary relation `lt` (always well-founded when `lt` is well-founded). -/
private inductive TransGen {α : Type} (lt : α → α → Prop) : α → α → Prop where
  | single {a b : α} (h : lt a b) : TransGen lt a b
  | tail {a b c : α} (h1 : TransGen lt a b) (h2 : lt b c) : TransGen lt a c

private theorem TransGen.trans {α : Type} {lt : α → α → Prop} {a b c : α}
    (h1 : TransGen lt a b) (h2 : TransGen lt b c) : TransGen lt a c := by
  induction h2 with
  | single h => exact .tail h1 h
  | tail _ h ih => exact .tail ih h

private theorem wf_transGen {α : Type} {lt : α → α → Prop} (hwf : WellFounded lt) :
    WellFounded (TransGen lt) := by
  refine ⟨fun x => ?_⟩
  have hAcc : ∀ a, Acc lt a → ∀ b, TransGen lt b a → Acc (TransGen lt) b := by
    intro a ha
    induction ha with
    | intro a _ ih =>
      intro b hba
      cases hba with
      | single h =>
          exact Acc.intro b fun c hcb => ih b h c hcb
      | tail hbd hda =>
          exact ih _ hda b hbd
  exact Acc.intro x (hAcc x (hwf.apply x))

/-- Well-founded sub-derivation order on states inside a `StepReaches prog done` block. -/
private inductive InnerRank (prog : Program) : Type where
  | idle
  | inBlock (done : State → Prop) (s : State) (h : StepReaches prog done s)

private inductive InnerLt (prog : Program) : InnerRank prog → InnerRank prog → Prop where
  | enter (done : State → Prop) (s : State) (h : StepReaches prog done s) :
      InnerLt prog (.inBlock done s h) .idle
  | step (done : State → Prop) {s s' : State}
      (hnot : ¬ done s) (hstep : Step prog s s')
      (h : StepReaches prog done s) (h' : StepReaches prog done s') :
      InnerLt prog (.inBlock done s' h') (.inBlock done s h)

private theorem innerLt_wf (prog : Program) : WellFounded (InnerLt prog) := by
  have hBlock : ∀ (done : State → Prop) (s : State) (h : StepReaches prog done s),
      Acc (InnerLt prog) (.inBlock done s h) := by
    intro done s h
    induction h with
    | @here s hdone =>
        refine Acc.intro _ fun y hy => ?_
        cases hy with
        | step _ hnot _ _ _ => exact absurd hdone hnot
    | @step s _ _ _ ih =>
        refine Acc.intro _ fun y hy => ?_
        cases hy with
        | step _ _ hstep _ _ => exact ih _ hstep
  refine ⟨fun x => ?_⟩
  cases x with
  | inBlock done s h => exact hBlock done s h
  | idle =>
      refine Acc.intro (InnerRank.idle) fun y hy => ?_
      cases hy with
      | enter done s h => exact hBlock done s h

/-- Big-step hybrid simulation: at every coupling point `J k progA sA sB` where `sB` is `.Running`,
    either:
    - take a 0-step stutter on `B` (e.g. advancing `A` via Mode 2) strictly decreasing `lt k' k`, or
    - execute a `≥ 1`-step demonic `StepReaches Program.linux doneB` block on `B` (Mode 1 / Mode 3)
      and re-establish `J` at every exit state `sB'` satisfying `doneB sB'`. -/
public structure BigStepHybridSim {Ev Out α : Type}
    (lt : α → α → Prop) (hwf : WellFounded lt)
    (obs : Observer Ev Out)
    (J : α → Bool → State → State → Prop) : Prop where
  noWrongB  : ∀ k progA sA sB, J k progA sA sB →
    sB.status = .Running ∨ ∃ outB, ProcessTerminatedOutcome sB outB
  termMatch : ∀ k progA sA sB outB, J k progA sA sB → ProcessTerminatedOutcome sB outB →
    ∃ sA' outA, Steps Program.linux sA sA' ∧ ProcessTerminatedOutcome sA' outA ∧
      obs.projectTrace sA'.trace = obs.projectTrace sB.trace ∧
      obs.outcome outA = obs.outcome outB
  bigStep   : ∀ k progA sA sB, J k progA sA sB → sB.status = .Running →
    (∃ k' progA' sA',
      lt k' k ∧
      ((StepsPlus Program.linux sA sA' ∧ progA' = true) ∨ (sA' = sA ∧ progA' = progA)) ∧
      J k' progA' sA' sB) ∨
    (∃ doneB : State → Prop,
      (∃ sB', Step Program.linux sB sB') ∧
      (∀ sB', Step Program.linux sB sB' → StepReaches Program.linux doneB sB') ∧
      ∀ sB', doneB sB' →
        (∃ k' sA',
          (StepsPlus Program.linux sA sA' ∨ (progA = true ∧ Steps Program.linux sA sA')) ∧
          obs.projectTrace sA'.trace = obs.projectTrace sB'.trace ∧
          J k' false sA' sB') ∨
        (∃ k' progA' sA',
          lt k' k ∧
          ((StepsPlus Program.linux sA sA' ∧ progA' = true) ∨ (sA' = sA ∧ progA' = progA)) ∧
          J k' progA' sA' sB'))

private theorem bigStep_unwind {Ev Out α : Type}
    {lt : α → α → Prop} {hwf : WellFounded lt}
    {obs : Observer Ev Out}
    {J : α → Bool → State → State → Prop}
    (hBig : BigStepHybridSim lt hwf obs J)
    {k : α} {progA : Bool} {sA sB : State}
    (hJ : J k progA sA sB) (hRun : sB.status = .Running) :
    ∃ (k1 : α) (progA1 : Bool) (sA1 : State) (doneB : State → Prop),
      (k1 = k ∨ TransGen lt k1 k) ∧
      ((StepsPlus Program.linux sA sA1 ∧ progA1 = true) ∨ (sA1 = sA ∧ progA1 = progA)) ∧
      (∃ sB', Step Program.linux sB sB') ∧
      (∀ sB', Step Program.linux sB sB' → StepReaches Program.linux doneB sB') ∧
      ∀ sB', doneB sB' →
        (∃ k' sA',
          (StepsPlus Program.linux sA1 sA' ∨ (progA1 = true ∧ Steps Program.linux sA1 sA')) ∧
          obs.projectTrace sA'.trace = obs.projectTrace sB'.trace ∧
          J k' false sA' sB') ∨
        (∃ k' progA' sA',
          lt k' k1 ∧
          ((StepsPlus Program.linux sA1 sA' ∧ progA' = true) ∨ (sA' = sA1 ∧ progA' = progA1)) ∧
          J k' progA' sA' sB') := by
  have aux : ∀ (x : α), Acc lt x → ∀ (pA : Bool) (sA0 : State), J x pA sA0 sB →
      ∃ (k1 : α) (progA1 : Bool) (sA1 : State) (doneB : State → Prop),
        (k1 = x ∨ TransGen lt k1 x) ∧
        ((StepsPlus Program.linux sA0 sA1 ∧ progA1 = true) ∨ (sA1 = sA0 ∧ progA1 = pA)) ∧
        (∃ sB', Step Program.linux sB sB') ∧
        (∀ sB', Step Program.linux sB sB' → StepReaches Program.linux doneB sB') ∧
        ∀ sB', doneB sB' →
          (∃ k' sA',
            (StepsPlus Program.linux sA1 sA' ∨ (progA1 = true ∧ Steps Program.linux sA1 sA')) ∧
            obs.projectTrace sA'.trace = obs.projectTrace sB'.trace ∧
            J k' false sA' sB') ∨
          (∃ k' progA' sA',
            lt k' k1 ∧
            ((StepsPlus Program.linux sA1 sA' ∧ progA' = true) ∨ (sA' = sA1 ∧ progA' = progA1)) ∧
            J k' progA' sA' sB') := by
    intro x hacc
    induction hacc with
    | intro x _ ih =>
      intro pA sA0 hJx
      rcases hBig.bigStep x pA sA0 sB hJx hRun with
        ⟨k', pA', sA', hlt, hA', hJ'⟩ | ⟨doneB, hProg, hReach, hPost⟩
      · rcases ih k' hlt pA' sA' hJ' with ⟨k1, p1, sA1, doneB, hOrd, hA1, hProg, hReach, hPost⟩
        have hOrd' : k1 = x ∨ TransGen lt k1 x := by
          rcases hOrd with rfl | ht
          · exact Or.inr (.single hlt)
          · exact Or.inr (.tail ht hlt)
        have hAcomp : (StepsPlus Program.linux sA0 sA1 ∧ p1 = true) ∨ (sA1 = sA0 ∧ p1 = pA) := by
          rcases hA' with ⟨hp', rfl⟩ | ⟨rfl, rfl⟩
          · rcases hA1 with ⟨hp1, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨hp'.trans hp1, rfl⟩
            · exact Or.inl ⟨hp', rfl⟩
          · exact hA1
        exact ⟨k1, p1, sA1, doneB, hOrd', hAcomp, hProg, hReach, hPost⟩
      · exact ⟨x, pA, sA0, doneB, Or.inl rfl, Or.inr ⟨rfl, rfl⟩, hProg, hReach, hPost⟩
  exact aux k (hwf.apply k) progA sA hJ

/-- **Big-Step Lifting Theorem**: every `BigStepHybridSim` induces a small-step `IsHybridSim`
    preserving full 5-case behavioral refinement. -/
public theorem hasBehavior_refines_of_bigStep {Ev Out α : Type}
    {lt : α → α → Prop} {hwf : WellFounded lt}
    {obs : Observer Ev Out}
    {J : α → Bool → State → State → Prop}
    (hMono : TraceMonotone Program.linux)
    (hBig : BigStepHybridSim lt hwf obs J)
    {k0 : α} {s0A s0B : State} (hInit : J k0 false s0A s0B) :
    (∀ tr, ¬ HasBehavior obs s0B (.wrong tr)) ∧
    (∀ tr, ¬ HasBehavior obs s0B (.oom tr)) ∧
    (∀ beh, HasBehavior obs s0B beh → HasBehavior obs s0A beh) := by
  let lexLt := Prod.Lex (TransGen lt) (InnerLt Program.linux)
  have hLexWf : WellFounded lexLt :=
    ⟨fun ⟨a, b⟩ => Prod.lexAccessible ((wf_transGen hwf).apply a) (innerLt_wf Program.linux).apply b⟩
  let I : (α × InnerRank Program.linux) → Bool → State → State → Prop := fun ⟨k, r⟩ progA sA sB =>
    match r with
    | .idle => J k progA sA sB
    | .inBlock doneB sCur _ =>
        sCur = sB ∧ ¬ doneB sB ∧
        ∀ sB', doneB sB' →
          (∃ k' sA',
            (StepsPlus Program.linux sA sA' ∨ (progA = true ∧ Steps Program.linux sA sA')) ∧
            obs.projectTrace sA'.trace = obs.projectTrace sB'.trace ∧
            J k' false sA' sB') ∨
          (∃ k' progA' sA',
            lt k' k ∧
            ((StepsPlus Program.linux sA sA' ∧ progA' = true) ∨ (sA' = sA ∧ progA' = progA)) ∧
            J k' progA' sA' sB')
  have hSim : IsHybridSim lexLt hLexWf obs I := by
    refine ⟨fun _ _ h => h, ?_, ?_, ?_⟩
    · rintro ⟨k, r⟩ progA sA sB hI
      cases r with
      | idle => exact hBig.noWrongB k progA sA sB hI
      | inBlock doneB sCur hReach =>
          rcases hI with ⟨rfl, hNotDone, _⟩
          cases hReach with
          | here hd => exact absurd hd hNotDone
          | step hRun _ _ => exact Or.inl hRun
    · rintro ⟨k, r⟩ progA sA sB outB hI hTerm
      cases r with
      | idle => exact hBig.termMatch k progA sA sB outB hI hTerm
      | inBlock doneB sCur hReach =>
          rcases hI with ⟨rfl, hNotDone, _⟩
          cases hReach with
          | here hd => exact absurd hd hNotDone
          | step hRun _ _ => exact absurd hRun (term_status_ne_running hTerm)
    · rintro ⟨k, r⟩ progA sA sB hI hRun
      cases r with
      | idle =>
          rcases bigStep_unwind hBig hI hRun with
            ⟨k1, p1, sA1, doneB, hOrd, hA1, hProg, hReach, hPost⟩
          refine ⟨hProg, fun sB' hStep => ?_⟩
          have hR' := hReach sB' hStep
          by_cases hDone : doneB sB'
          · rcases hPost sB' hDone with ⟨k', sA', hA', hObs, hJ'⟩ | ⟨k', p', sA', hlt', hA', hJ'⟩
            · left
              refine ⟨(k', .idle), sA', ?_, hObs, hJ'⟩
              rcases hA1 with ⟨hp1, rfl⟩ | ⟨rfl, rfl⟩
              · rcases hA' with hp' | ⟨_, hs'⟩
                · exact Or.inl (hp1.trans hp')
                · exact Or.inl (StepsPlus.of_plus_steps hp1 hs')
              · exact hA'
            · right
              have hltLex : lexLt (k', .idle) (k, .idle) := by
                apply Prod.Lex.left
                rcases hOrd with rfl | ht
                · exact .single hlt'
                · exact TransGen.trans (.single hlt') ht
              have hAcomp : (StepsPlus Program.linux sA sA' ∧ p' = true) ∨ (sA' = sA ∧ p' = progA) := by
                rcases hA1 with ⟨hp1, rfl⟩ | ⟨rfl, rfl⟩
                · rcases hA' with ⟨hp', rfl⟩ | ⟨rfl, rfl⟩
                  · exact Or.inl ⟨hp1.trans hp', rfl⟩
                  · exact Or.inl ⟨hp1, rfl⟩
                · exact hA'
              exact ⟨(k', .idle), p', sA', hltLex, hAcomp, hJ'⟩
          · right
            have hltLex : lexLt (k1, .inBlock doneB sB' hR') (k, .idle) := by
              rcases hOrd with rfl | ht
              · exact Prod.Lex.right _ (.enter doneB sB' hR')
              · exact Prod.Lex.left _ _ ht
            exact ⟨(k1, .inBlock doneB sB' hR'), p1, sA1, hltLex, hA1, rfl, hDone, hPost⟩
      | inBlock doneB sCur hReach =>
          rcases hI with ⟨rfl, hNotDone, hPost⟩
          cases hReach with
          | here hd => exact absurd hd hNotDone
          | step _ hProg hNext =>
              refine ⟨hProg, fun sB' hStep => ?_⟩
              have hR' := hNext sB' hStep
              by_cases hDone : doneB sB'
              · rcases hPost sB' hDone with ⟨k', sA', hA', hObs, hJ'⟩ | ⟨k', p', sA', hlt', hA', hJ'⟩
                · left
                  exact ⟨(k', .idle), sA', hA', hObs, hJ'⟩
                · right
                  exact ⟨(k', .idle), p', sA', Prod.Lex.left _ _ (.single hlt'), hA', hJ'⟩
              · right
                refine ⟨(k, .inBlock doneB sB' hR'), progA, sA,
                  Prod.Lex.right _ (.step doneB hNotDone hStep _ hR'),
                  Or.inr ⟨rfl, rfl⟩, rfl, hDone, hPost⟩
  exact hasBehavior_refines_of_hybridSim hMono hSim (k0 := (k0, .idle)) hInit

/-! ## 6. Mode 4: Mediator Transitivity & Zero-TCB Prophecy Elimination -/

/-- Direct composition of two `IsHybridSim` relations (`C ⊑ B` and `B ⊑ A`). -/
public theorem hybridSim_trans {Ev Out α1 α2 : Type}
    {lt1 : α1 → α1 → Prop} {hwf1 : WellFounded lt1}
    {lt2 : α2 → α2 → Prop} {hwf2 : WellFounded lt2}
    {obs : Observer Ev Out}
    {I_CB : α1 → Bool → State → State → Prop}
    {I_BA : α2 → Bool → State → State → Prop}
    (hMono : TraceMonotone Program.linux)
    (hCB : IsHybridSim lt1 hwf1 obs I_CB)
    (hBA : IsHybridSim lt2 hwf2 obs I_BA)
    {k1 : α1} {k2 : α2} {s0A s0B s0C : State}
    (hInitCB : I_CB k1 false s0B s0C)
    (hInitBA : I_BA k2 false s0A s0B) :
    (∀ tr, ¬ HasBehavior obs s0C (.wrong tr)) ∧
    (∀ tr, ¬ HasBehavior obs s0C (.oom tr)) ∧
    (∀ beh, HasBehavior obs s0C beh → HasBehavior obs s0A beh) := by
  have ⟨hCNoW, hCNoO, hCSubB⟩ := hasBehavior_refines_of_hybridSim hMono hCB hInitCB
  have ⟨_, _, hBSubA⟩ := hasBehavior_refines_of_hybridSim hMono hBA hInitBA
  exact ⟨hCNoW, hCNoO, fun beh h => hBSubA beh (hCSubB beh h)⟩

/-- Mode 4 (Mediator Transitivity): compose through any abstract (possibly non-deterministic)
    behavior specification `behM : ProcessBehavior Ev Out → Prop` (`Beh(B) ⊆ behM ⊆ Beh(A)`). -/
public theorem hasBehavior_refines_via_mediator {Ev Out : Type}
    {obs : Observer Ev Out} {s0A s0B : State}
    (behM : ProcessBehavior Ev Out → Prop)
    (hBM : ∀ beh, HasBehavior obs s0B beh → behM beh)
    (hMA : ∀ beh, behM beh → HasBehavior obs s0A beh) :
    ∀ beh, HasBehavior obs s0B beh → HasBehavior obs s0A beh :=
  fun beh h => hMA beh (hBM beh h)

/-- **Zero-TCB Prophecy Elimination (`prophecy_elim`)**: handles early internal choice in `A`
    resolved late in `B`. Given a prophecy domain `P` and step predicate `valid : P → State → State → Prop`
    that covers every concrete finite and infinite execution of `B` from `s0B`, constructing a
    prophecy-conditioned `IsHybridSimOn` for every `π : P` yields unconditional 5-case refinement
    over the real unfiltered `Step Program.linux` — with zero changes to `Arm64.Step` or
    `Equivalence/Spec/`. -/
public theorem prophecy_elim {Ev Out P α : Type}
    {lt : α → α → Prop} {hwf : WellFounded lt}
    {obs : Observer Ev Out}
    (valid : P → State → State → Prop)
    (I : P → α → Bool → State → State → Prop)
    (k0 : P → α)
    {s0A s0B : State}
    (hMono : TraceMonotone Program.linux)
    (hCoverFin : ∀ sf, Steps Program.linux s0B sf →
      ∃ π : P, StepsOn (fun s s' => Step Program.linux s s' ∧ valid π s s') s0B sf)
    (hCoverInf : ∀ run : Nat → State, run 0 = s0B →
      (∀ n, Step Program.linux (run n) (run (n + 1))) →
      ∃ π : P, ∀ n, valid π (run n) (run (n + 1)))
    (hSim : ∀ π : P,
      IsHybridSimOn lt hwf (fun s s' => Step Program.linux s s' ∧ valid π s s') obs (I π))
    (hInit : ∀ π : P, I π (k0 π) false s0A s0B) :
    (∀ tr, ¬ HasBehavior obs s0B (.wrong tr)) ∧
    (∀ tr, ¬ HasBehavior obs s0B (.oom tr)) ∧
    (∀ beh, HasBehavior obs s0B beh → HasBehavior obs s0A beh) := by
  have hNotW : ∀ tr, ¬ HasBehavior obs s0B (.wrong tr) := by
    rintro tr ⟨sf, hSt, hW, _⟩
    rcases hCoverFin sf hSt with ⟨π, hOn⟩
    exact (hasBehavior_refines_of_hybridSimOn hMono (hSim π) (hInit π)).1 sf hOn hW
  have hNotO : ∀ tr, ¬ HasBehavior obs s0B (.oom tr) := by
    rintro tr ⟨sf, hSt, hO, _⟩
    rcases hCoverFin sf hSt with ⟨π, hOn⟩
    exact (hasBehavior_refines_of_hybridSimOn hMono (hSim π) (hInit π)).2.1 sf hOn hO
  refine ⟨hNotW, hNotO, ?_⟩
  intro beh hBeh
  cases beh with
  | terminates tr out =>
      rcases hBeh with ⟨sf, rawOut, hSt, hT, rfl, rfl⟩
      rcases hCoverFin sf hSt with ⟨π, hOn⟩
      exact (hasBehavior_refines_of_hybridSimOn hMono (hSim π) (hInit π)).2.2.1 sf rawOut hOn hT
  | reacts stream =>
      rcases hBeh with ⟨runB, h0, hStep, hPre, hUnb⟩
      rcases hCoverInf runB h0 hStep with ⟨π, hVal⟩
      exact (hasBehavior_refines_of_hybridSimOn hMono (hSim π) (hInit π)).2.2.2.1
        runB stream h0 (fun n => ⟨hStep n, hVal n⟩) hPre hUnb
  | diverges tr =>
      rcases hBeh with ⟨runB, h0, hStep, hStab⟩
      rcases hCoverInf runB h0 hStep with ⟨π, hVal⟩
      exact (hasBehavior_refines_of_hybridSimOn hMono (hSim π) (hInit π)).2.2.2.2
        runB tr h0 (fun n => ⟨hStep n, hVal n⟩) hStab
  | oom tr => exact absurd hBeh (hNotO tr)
  | wrong tr => exact absurd hBeh (hNotW tr)

end Equivalence.Proofs
