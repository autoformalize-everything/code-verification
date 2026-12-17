/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Equivalence.Spec.Refinement
public import Equivalence.Proofs.HybridSim
import ProofLib.Process.ElfInit

/-!
# `Equivalence.Proofs.EnvHybridSim`: Closed-Loop `EnvStrategy` Stuttering Simulation & Adequacy

- **Layer / Role**: `Equivalence` untrusted proof theory (`Role::Proof`, `0` TCB).
- **Purpose & Key Exports**:
  - Step closure and event-monotonicity lemmas for `EnvStep` / `EnvSteps` (`EnvStepsPlus`,
    `envSteps_trans`, `envStep_events_prefix`, `envSteps_events_prefix`).
  - Exact conservation law (`hasEnvBehavior_none_iff_hasBehavior`,
    `elfEnvRefines_none_iff_elfInteractiveRefines`): under `EnvStrategy.none` and
    `obs.toStepObserver`, `ElfEnvRefines` is logically equivalent to `ElfInteractiveRefines`.
  - Closed-loop stuttering simulation (`IsEnvHybridSim`) and full 5-case adequacy
    (`hasEnvBehavior_refines_of_envHybridSim`, `elfEnvRefines_of_envHybridSim`,
    `elfChunkedRefines_of_envHybridSim`), plus `elfEnvRefines_to_noLimit`, `elfEnvRefines_refl`,
    and `elfEnvRefines_trans`.
  - Channel stepping helpers for `wantsStdinChunk`, `stepStdinBytes`, and `StepObserver.channels`.
-/

set_option autoImplicit false

namespace Equivalence.Proofs

open Arm64 Arm64.Process Equivalence

/-! ## 1. `EnvStep` Closure & Event-Prefix Monotonicity -/

/-- Transitive (one-or-more step) closure of `EnvStep`. -/
public inductive EnvStepsPlus {Env Ev Out : Type} (obs : StepObserver Ev Out)
    (strat : EnvStrategy Env Ev) : EnvConfig Env Ev → EnvConfig Env Ev → Prop where
  | single {c1 c2 : EnvConfig Env Ev} (h : EnvStep obs strat c1 c2) :
      EnvStepsPlus obs strat c1 c2
  | step {c1 c2 c3 : EnvConfig Env Ev}
      (h1 : EnvStep obs strat c1 c2) (h2 : EnvStepsPlus obs strat c2 c3) :
      EnvStepsPlus obs strat c1 c3

/-- Transitivity of reflexive-transitive `EnvSteps`. -/
public theorem envSteps_trans {Env Ev Out : Type}
    {obs : StepObserver Ev Out} {strat : EnvStrategy Env Ev}
    {c1 c2 c3 : EnvConfig Env Ev}
    (h12 : EnvSteps obs strat c1 c2) (h23 : EnvSteps obs strat c2 c3) :
    EnvSteps obs strat c1 c3 := by
  induction h12 with
  | refl _ => exact h23
  | step h _ ih => exact .step h (ih h23)

/-- Any non-empty `EnvStepsPlus` embeds into `EnvSteps`. -/
public theorem EnvStepsPlus.toEnvSteps {Env Ev Out : Type}
    {obs : StepObserver Ev Out} {strat : EnvStrategy Env Ev}
    {c1 c2 : EnvConfig Env Ev} (h : EnvStepsPlus obs strat c1 c2) :
    EnvSteps obs strat c1 c2 := by
  induction h with
  | single hs => exact .step hs (.refl _)
  | step hs _ ih => exact .step hs ih

/-- Transitivity of `EnvStepsPlus`. -/
public theorem EnvStepsPlus.trans {Env Ev Out : Type}
    {obs : StepObserver Ev Out} {strat : EnvStrategy Env Ev}
    {c1 c2 c3 : EnvConfig Env Ev}
    (h12 : EnvStepsPlus obs strat c1 c2) (h23 : EnvStepsPlus obs strat c2 c3) :
    EnvStepsPlus obs strat c1 c3 := by
  induction h12 with
  | single hs => exact .step hs h23
  | step hs _ ih => exact .step hs (ih h23)

/-- Extract a finite step chain `(n, f)` (`n ≥ 1`) witnessing `EnvStepsPlus`. -/
public theorem EnvStepsPlus.toChain {Env Ev Out : Type}
    {obs : StepObserver Ev Out} {strat : EnvStrategy Env Ev}
    {c1 c2 : EnvConfig Env Ev} (h : EnvStepsPlus obs strat c1 c2) :
    ∃ (n : Nat) (f : Nat → EnvConfig Env Ev),
      0 < n ∧ f 0 = c1 ∧ f n = c2 ∧ ∀ i, i < n → EnvStep obs strat (f i) (f (i + 1)) := by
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

/-- Every `EnvStep` extends `cfg.events` monotonically by construction. -/
public theorem envStep_events_prefix {Env Ev Out : Type}
    {obs : StepObserver Ev Out} {strat : EnvStrategy Env Ev}
    {c1 c2 : EnvConfig Env Ev} (h : EnvStep obs strat c1 c2) :
    c1.events <+: c2.events := by
  cases h with
  | feed _ _ _ => exact ⟨_, rfl⟩
  | plain _ _ => exact ⟨_, rfl⟩

/-- Every `EnvSteps` sequence extends `cfg.events` monotonically. -/
public theorem envSteps_events_prefix {Env Ev Out : Type}
    {obs : StepObserver Ev Out} {strat : EnvStrategy Env Ev}
    {c1 c2 : EnvConfig Env Ev} (h : EnvSteps obs strat c1 c2) :
    c1.events <+: c2.events := by
  induction h with
  | refl _ => exact List.prefix_refl _
  | step h1 _ ih => exact (envStep_events_prefix h1).trans ih

private theorem envRun_events_prefix {Env Ev Out : Type}
    {obs : StepObserver Ev Out} {strat : EnvStrategy Env Ev}
    {run : Nat → EnvConfig Env Ev}
    (hStep : ∀ n, EnvStep obs strat (run n) (run (n + 1)))
    {i j : Nat} (hij : i ≤ j) :
    (run i).events <+: (run j).events := by
  induction hij with
  | refl => exact List.prefix_refl _
  | @step k _ ih => exact ih.trans (envStep_events_prefix (hStep k))

private theorem envStep_status_running {Env Ev Out : Type}
    {obs : StepObserver Ev Out} {strat : EnvStrategy Env Ev}
    {c1 c2 : EnvConfig Env Ev} (h : EnvStep obs strat c1 c2) :
    c1.state.status = .Running := by
  cases h with
  | feed _ _ hs => cases hs <;> assumption
  | plain _ hs => cases hs <;> assumption

private theorem envTerm_status_ne_running {s : State} {out : ProcessOutcome}
    (hT : ProcessTerminatedOutcome s out) : s.status ≠ .Running := by
  rcases hT with ⟨_, hEx, _⟩ | ⟨_, hSig, _⟩
  · intro hR; change s.status = _ at hEx; rw [hR] at hEx; cases hEx
  · intro hR; change s.status = _ at hSig; rw [hR] at hSig; cases hSig

private theorem envTerm_status_ne_oom {s : State} {out : ProcessOutcome}
    (hT : ProcessTerminatedOutcome s out) : s.status ≠ .OutOfMemory := by
  rcases hT with ⟨_, hEx, _⟩ | ⟨_, hSig, _⟩
  · intro hO; change s.status = _ at hEx; rw [hO] at hEx; cases hEx
  · intro hO; change s.status = _ at hSig; rw [hO] at hSig; cases hSig

private theorem envTerm_not_wrong {Env Ev Out : Type}
    {obs : StepObserver Ev Out} {strat : EnvStrategy Env Ev}
    {cf : EnvConfig Env Ev} {out : ProcessOutcome}
    (hT : ProcessTerminatedOutcome cf.state out) : ¬ IsEnvWrongState obs strat cf := by
  intro hW
  rcases hT with ⟨_, hEx, _⟩ | ⟨_, hSig, _⟩
  · change cf.state.status = _ at hEx
    rcases hW with h | h | ⟨_, h⟩ | ⟨h, _⟩ <;> (rw [hEx] at h; cases h)
  · change cf.state.status = _ at hSig
    rcases hW with h | h | ⟨_, h⟩ | ⟨h, _⟩ <;> (rw [hSig] at h; cases h)

private theorem env_prefix_of_prefix_range_map {Ev : Type} {stream : Nat → Ev}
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

private theorem env_prefix_antisymm {α : Type} {xs ys : List α}
    (h1 : xs <+: ys) (h2 : ys <+: xs) : xs = ys := by
  rcases h1 with ⟨a, rfl⟩
  rcases h2 with ⟨b, hb⟩
  have hlen : a.length + b.length = 0 := by
    have := congrArg List.length hb
    simp only [List.length_append] at this
    omega
  have ha : a = [] := List.eq_nil_of_length_eq_zero (by omega)
  simp [ha]

/-! ## 2. Exact Conservation Law With Open-Loop `ElfInteractiveRefines` -/

private theorem except_ite_ok_eq {α : Type} {b : Bool} {e : String} {m : Except String α} {v : α}
    (h : (if b = true then Except.error e else m) = .ok v) : m = .ok v := by
  cases b <;> simp at h; exact h

/-- Every state produced by `ElfImage.loadState` starts with an empty `trace`. -/
public theorem loadState_trace_nil {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (h : img.loadState inputs = .ok s0) : s0.trace = [] := by
  simp only [ElfImage.loadState, bind, Except.bind, pure, Except.pure] at h
  have h := except_ite_ok_eq (except_ite_ok_eq (except_ite_ok_eq h))
  cases hStack : buildInitialStack img inputs with
  | error e => simp [hStack] at h
  | ok pair =>
    simp only [hStack] at h
    have h := except_ite_ok_eq (except_ite_ok_eq h)
    injection h with hEq
    subst hEq
    rfl

private theorem projectTrace_step_append {Ev Out : Type}
    (hMono : TraceMonotone Program.linux) (obs : Observer Ev Out)
    {s s' : State} (hStep : Step Program.linux s s') :
    obs.projectTrace s.trace ++ obs.projectTrace (s'.trace.drop s.trace.length) =
      obs.projectTrace s'.trace := by
  rcases hMono s s' hStep with ⟨suf, hEq⟩
  rw [← hEq, List.drop_left, projectTrace_append]

private theorem envStep_none_iff {Ev Out : Type} {obs : Observer Ev Out}
    {c1 c2 : EnvConfig Unit Ev} :
    EnvStep obs.toStepObserver EnvStrategy.none c1 c2 ↔
      ∃ s', Step Program.linux c1.state s' ∧
        c2 = { state := s'
               env := ()
               events := c1.events ++ obs.projectTrace (s'.trace.drop c1.state.trace.length) } := by
  constructor
  · intro h
    cases h with
    | feed _ hChunk _ => simp [EnvStrategy.none] at hChunk
    | plain _ hStep =>
      refine ⟨_, hStep, ?_⟩
      cases hEnv : List.foldl EnvStrategy.none.onEvent c1.env _
      rfl
  · rintro ⟨s', hStep, rfl⟩
    have hP := EnvStep.plain (obs := obs.toStepObserver) (strat := EnvStrategy.none)
      (cfg := c1) (Or.inr rfl) hStep
    have hFold : List.foldl EnvStrategy.none.onEvent c1.env
        (obs.toStepObserver.stepEvents c1.state s') = () := by
      cases List.foldl EnvStrategy.none.onEvent c1.env (obs.toStepObserver.stepEvents c1.state s')
      rfl
    simpa [Observer.toStepObserver, hFold] using hP

private theorem envSteps_none_to_steps {Ev Out : Type}
    (hMono : TraceMonotone Program.linux) (obs : Observer Ev Out)
    {c1 c2 : EnvConfig Unit Ev}
    (h : EnvSteps obs.toStepObserver EnvStrategy.none c1 c2)
    (hEv : c1.events = obs.projectTrace c1.state.trace) :
    Steps Program.linux c1.state c2.state ∧ c2.events = obs.projectTrace c2.state.trace := by
  induction h with
  | refl c => exact ⟨.refl c.state, hEv⟩
  | @step ca _ _ h1 _ ih =>
    rcases envStep_none_iff.mp h1 with ⟨s', hStep, rfl⟩
    have hEv' : ca.events ++ obs.projectTrace (s'.trace.drop ca.state.trace.length) =
        obs.projectTrace s'.trace := by
      rw [hEv]; exact projectTrace_step_append hMono obs hStep
    obtain ⟨hRest, hEnd⟩ := ih hEv'
    exact ⟨.step hStep hRest, hEnd⟩

private theorem steps_to_envSteps_none {Ev Out : Type}
    (hMono : TraceMonotone Program.linux) (obs : Observer Ev Out)
    {s1 s2 : State} (h : Steps Program.linux s1 s2) :
    EnvSteps obs.toStepObserver EnvStrategy.none
      { state := s1, env := (), events := obs.projectTrace s1.trace }
      { state := s2, env := (), events := obs.projectTrace s2.trace } := by
  induction h with
  | refl s => exact .refl _
  | @step a b c hab _ ih =>
    have hStep : EnvStep obs.toStepObserver EnvStrategy.none
        { state := a, env := (), events := obs.projectTrace a.trace }
        { state := b, env := (), events := obs.projectTrace b.trace } := by
      rw [envStep_none_iff]
      exact ⟨b, hab, by simp [projectTrace_step_append hMono obs hab]⟩
    exact .step hStep ih

private theorem isEnvWrong_none_iff {Ev Out : Type} {obs : Observer Ev Out}
    (c : EnvConfig Unit Ev) :
    IsEnvWrongState obs.toStepObserver EnvStrategy.none c ↔ IsWrongState c.state := by
  unfold IsEnvWrongState IsWrongState
  constructor <;> intro h
  · rcases h with h | h | h | ⟨hR, hNo⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · refine Or.inr (Or.inr (Or.inr ⟨hR, fun ⟨s', hs⟩ => hNo ⟨_, envStep_none_iff.mpr ⟨s', hs, rfl⟩⟩⟩))
  · rcases h with h | h | h | ⟨hR, hNo⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · refine Or.inr (Or.inr (Or.inr ⟨hR, fun ⟨c', hc⟩ => ?_⟩))
      rcases envStep_none_iff.mp hc with ⟨s', hs, _⟩
      exact hNo ⟨s', hs⟩

/-- **Exact Conservation Law (Per-State)**: under `EnvStrategy.none` and `obs.toStepObserver`,
    `HasEnvBehavior` from an empty-trace initial state `s0` coincides identically with open-loop
    `HasBehavior` across all 5 cases. -/
public theorem hasEnvBehavior_none_iff_hasBehavior {Ev Out : Type}
    (hMono : TraceMonotone Program.linux) (obs : Observer Ev Out)
    {s0 : State} (hTrace0 : s0.trace = []) (beh : ProcessBehavior Ev Out) :
    HasEnvBehavior obs.toStepObserver EnvStrategy.none
      { state := s0, env := (), events := [] } beh ↔
    HasBehavior obs s0 beh := by
  have hEv0 : ([] : List Ev) = obs.projectTrace s0.trace := by
    simp [hTrace0, Observer.projectTrace]
  cases beh with
  | terminates tr out =>
    constructor
    · rintro ⟨cf, rawOut, hSt, hTerm, hEv, hOut⟩
      obtain ⟨hSteps, hCfEv⟩ := envSteps_none_to_steps hMono obs hSt hEv0
      exact ⟨cf.state, rawOut, hSteps, hTerm, hCfEv.symm.trans hEv, hOut⟩
    · rintro ⟨sf, rawOut, hSteps, hTerm, hTr, hOut⟩
      have hSt := steps_to_envSteps_none hMono obs hSteps
      rw [← hEv0] at hSt
      exact ⟨{ state := sf, env := (), events := obs.projectTrace sf.trace }, rawOut,
        hSt, hTerm, hTr, hOut⟩
  | reacts stream =>
    constructor
    · rintro ⟨run, h0, hStep, hPre, hUnb⟩
      have hInv : ∀ n, (run n).events = obs.projectTrace (run n).state.trace := by
        intro n
        induction n with
        | zero => rw [h0]; exact hEv0
        | succ k ih =>
          rcases envStep_none_iff.mp (hStep k) with ⟨s', hs, hEq⟩
          rw [hEq]; dsimp only
          rw [ih, projectTrace_step_append hMono obs hs]
      refine ⟨fun n => (run n).state, by dsimp only; rw [h0], fun n => ?_, fun n => ?_, fun k => ?_⟩
      · rcases envStep_none_iff.mp (hStep n) with ⟨s', hs, hEq⟩
        dsimp only; rw [hEq]; exact hs
      · rw [← hInv n]; exact hPre n
      · rcases hUnb k with ⟨n, hn⟩; exact ⟨n, by rw [← hInv n]; exact hn⟩
    · rintro ⟨run, h0, hStep, hPre, hUnb⟩
      let erun : Nat → EnvConfig Unit Ev :=
        fun n => { state := run n, env := (), events := obs.projectTrace (run n).trace }
      refine ⟨erun, ?_, fun n => ?_, hPre, hUnb⟩
      · simp [erun, h0, hTrace0, Observer.projectTrace]
      · rw [envStep_none_iff]
        exact ⟨run (n + 1), hStep n, by simp [erun, projectTrace_step_append hMono obs (hStep n)]⟩
  | diverges tr =>
    constructor
    · rintro ⟨run, h0, hStep, N, hStab⟩
      have hInv : ∀ n, (run n).events = obs.projectTrace (run n).state.trace := by
        intro n
        induction n with
        | zero => rw [h0]; exact hEv0
        | succ k ih =>
          rcases envStep_none_iff.mp (hStep k) with ⟨s', hs, hEq⟩
          rw [hEq]; dsimp only
          rw [ih, projectTrace_step_append hMono obs hs]
      refine ⟨fun n => (run n).state, by dsimp only; rw [h0], fun n => ?_, N, fun n hn => ?_⟩
      · rcases envStep_none_iff.mp (hStep n) with ⟨s', hs, hEq⟩
        dsimp only; rw [hEq]; exact hs
      · rw [← hInv n]; exact hStab n hn
    · rintro ⟨run, h0, hStep, N, hStab⟩
      let erun : Nat → EnvConfig Unit Ev :=
        fun n => { state := run n, env := (), events := obs.projectTrace (run n).trace }
      refine ⟨erun, ?_, fun n => ?_, N, hStab⟩
      · simp [erun, h0, hTrace0, Observer.projectTrace]
      · rw [envStep_none_iff]
        exact ⟨run (n + 1), hStep n, by simp [erun, projectTrace_step_append hMono obs (hStep n)]⟩
  | oom tr =>
    constructor
    · rintro ⟨cf, hSt, hOom, hEv⟩
      obtain ⟨hSteps, hCfEv⟩ := envSteps_none_to_steps hMono obs hSt hEv0
      exact ⟨cf.state, hSteps, hOom, hCfEv.symm.trans hEv⟩
    · rintro ⟨sf, hSteps, hOom, hTr⟩
      have hSt := steps_to_envSteps_none hMono obs hSteps
      rw [← hEv0] at hSt
      exact ⟨{ state := sf, env := (), events := obs.projectTrace sf.trace }, hSt, hOom, hTr⟩
  | wrong tr =>
    constructor
    · rintro ⟨cf, hSt, hW, hEv⟩
      obtain ⟨hSteps, hCfEv⟩ := envSteps_none_to_steps hMono obs hSt hEv0
      exact ⟨cf.state, hSteps, (isEnvWrong_none_iff cf).mp hW, hCfEv.symm.trans hEv⟩
    · rintro ⟨sf, hSteps, hW, hTr⟩
      have hSt := steps_to_envSteps_none hMono obs hSteps
      rw [← hEv0] at hSt
      let cf : EnvConfig Unit Ev := { state := sf, env := (), events := obs.projectTrace sf.trace }
      exact ⟨cf, hSt, (isEnvWrong_none_iff cf).mpr hW, hTr⟩

/-- **Exact Conservation Law (Whole-Binary)**: `ElfEnvRefines` with `EnvStrategy.none` and
    `obs.toStepObserver` is logically equivalent to open-loop `ElfInteractiveRefines`. -/
public theorem elfEnvRefines_none_iff_elfInteractiveRefines {Ev Out : Type}
    {elfB elfA : List (BitVec 8)} {pre : ProcessInputs → Prop}
    {obs : Observer Ev Out} {budget : Nat → MemLimit}
    (hMono : TraceMonotone Program.linux) :
    ElfEnvRefines elfB elfA (fun inputs _ => pre inputs)
      obs.toStepObserver EnvStrategy.none budget ↔
    ElfInteractiveRefines elfB elfA pre obs budget := by
  unfold ElfEnvRefines ElfInteractiveRefines
  constructor
  · rintro ⟨imgA, imgB, hPA, hPB, hAll⟩
    refine ⟨imgA, imgB, hPA, hPB, fun inputs hpre => ?_⟩
    rcases hAll inputs () hpre with ⟨s0A, hLA, minB, hMinLe, hForAll⟩
    have hTrA := loadState_trace_nil hLA
    refine ⟨s0A, hLA, minB, hMinLe, fun mB hmB => ?_⟩
    rcases hForAll mB hmB with ⟨s0B, hLB, hNoWB, hImpl⟩
    have hTrB := loadState_trace_nil hLB
    have hEquivA := hasEnvBehavior_none_iff_hasBehavior hMono obs hTrA
    have hEquivB := hasEnvBehavior_none_iff_hasBehavior hMono obs hTrB
    refine ⟨s0B, hLB, fun tr h => hNoWB tr ((hEquivB (.wrong tr)).mpr h), fun hANoW hANoO => ?_⟩
    have ⟨hBNoO, hRef⟩ := hImpl
      (fun tr h => hANoW tr ((hEquivA (.wrong tr)).mp h))
      (fun tr h => hANoO tr ((hEquivA (.oom tr)).mp h))
    exact ⟨fun tr h => hBNoO tr ((hEquivB (.oom tr)).mpr h),
      fun beh h => (hEquivA beh).mp (hRef beh ((hEquivB beh).mpr h))⟩
  · rintro ⟨imgA, imgB, hPA, hPB, hAll⟩
    refine ⟨imgA, imgB, hPA, hPB, fun inputs env0 hpre => ?_⟩
    cases env0
    rcases hAll inputs hpre with ⟨s0A, hLA, minB, hMinLe, hForAll⟩
    have hTrA := loadState_trace_nil hLA
    refine ⟨s0A, hLA, minB, hMinLe, fun mB hmB => ?_⟩
    rcases hForAll mB hmB with ⟨s0B, hLB, hNoWB, hImpl⟩
    have hTrB := loadState_trace_nil hLB
    have hEquivA := hasEnvBehavior_none_iff_hasBehavior hMono obs hTrA
    have hEquivB := hasEnvBehavior_none_iff_hasBehavior hMono obs hTrB
    refine ⟨s0B, hLB, fun tr h => hNoWB tr ((hEquivB (.wrong tr)).mp h), fun hANoW hANoO => ?_⟩
    have ⟨hBNoO, hRef⟩ := hImpl
      (fun tr h => hANoW tr ((hEquivA (.wrong tr)).mpr h))
      (fun tr h => hANoO tr ((hEquivA (.oom tr)).mpr h))
    exact ⟨fun tr h => hBNoO tr ((hEquivB (.oom tr)).mp h),
      fun beh h => (hEquivA beh).mpr (hRef beh ((hEquivB beh).mp h))⟩

/-! ## 3. Closed-Loop Stuttering Simulation (`IsEnvHybridSim`) & Full 5-Case Adequacy -/

/-- Small-step closed-loop stuttering simulation from candidate `B` to reference `A` under
    `EnvStep obs strat`, with well-founded stutter rank `(α, lt)`:
    - `noWrongB`: every related `cB` is either `.Running` or cleanly terminated;
    - `syncEq`: at every sync point (`sync = true`), `cA.events = cB.events`;
    - `termMatch`: when `cB` terminates, `cA` reaches a matching terminated state with identical
      `events` and projected outcome;
    - `stepMatch`: when `cB` is `.Running`, `cB` can take an `EnvStep`, and every `EnvStep` either
      matches a non-empty `EnvStepsPlus` of `cA` resetting to a sync point (`sync' = true`, rank
      resets freely), or stutters silently on `cB` while strictly decreasing the rank (`lt k' k`). -/
public structure IsEnvHybridSim {Env Ev Out α : Type}
    (lt : α → α → Prop) (hwf : WellFounded lt)
    (obs : StepObserver Ev Out) (strat : EnvStrategy Env Ev)
    (I : α → Bool → EnvConfig Env Ev → EnvConfig Env Ev → Prop) : Prop where
  noWrongB : ∀ k sync cA cB, I k sync cA cB →
    cB.state.status = .Running ∨ ∃ outB, ProcessTerminatedOutcome cB.state outB
  syncEq : ∀ k cA cB, I k true cA cB → cA.events = cB.events
  termMatch : ∀ k sync cA cB outB, I k sync cA cB → ProcessTerminatedOutcome cB.state outB →
    ∃ cA' outA, EnvSteps obs strat cA cA' ∧ ProcessTerminatedOutcome cA'.state outA ∧
      cA'.events = cB.events ∧ obs.outcome outA = obs.outcome outB
  stepMatch : ∀ k sync cA cB, I k sync cA cB → cB.state.status = .Running →
    (∃ cB', EnvStep obs strat cB cB') ∧
    ∀ cB', EnvStep obs strat cB cB' →
      (∃ k' cA', EnvStepsPlus obs strat cA cA' ∧ I k' true cA' cB') ∨
      (∃ k', lt k' k ∧ I k' false cA cB')

private theorem envHybridSim_preserve_steps {Env Ev Out α : Type}
    {lt : α → α → Prop} {hwf : WellFounded lt}
    {obs : StepObserver Ev Out} {strat : EnvStrategy Env Ev}
    {I : α → Bool → EnvConfig Env Ev → EnvConfig Env Ev → Prop}
    (hSim : IsEnvHybridSim lt hwf obs strat I)
    {k0 : α} {sync0 : Bool} {cA0 cB0 cBf : EnvConfig Env Ev}
    (hInit : I k0 sync0 cA0 cB0) (hSteps : EnvSteps obs strat cB0 cBf) :
    ∃ k' sync' cA', EnvSteps obs strat cA0 cA' ∧ I k' sync' cA' cBf := by
  induction hSteps generalizing k0 sync0 cA0 with
  | refl _ => exact ⟨k0, sync0, cA0, .refl _, hInit⟩
  | step h1 _ ih =>
    have hRun : _ = ExecStatus.Running := envStep_status_running h1
    rcases (hSim.stepMatch k0 sync0 cA0 _ hInit hRun).2 _ h1 with
      ⟨k1, cA1, hAPlus, hI1⟩ | ⟨k1, _, hI1⟩
    · obtain ⟨k', sync', cA', hARest, hIf⟩ := ih hI1
      exact ⟨k', sync', cA', envSteps_trans hAPlus.toEnvSteps hARest, hIf⟩
    · exact ih hI1

private theorem envHybridSim_next_sync {Env Ev Out α : Type}
    {lt : α → α → Prop} {hwf : WellFounded lt}
    {obs : StepObserver Ev Out} {strat : EnvStrategy Env Ev}
    {I : α → Bool → EnvConfig Env Ev → EnvConfig Env Ev → Prop}
    (hSim : IsEnvHybridSim lt hwf obs strat I)
    {runB : Nat → EnvConfig Env Ev}
    (hBStep : ∀ n, EnvStep obs strat (runB n) (runB (n + 1)))
    {k : α} :
    ∀ {i : Nat} {sync : Bool} {cA : EnvConfig Env Ev},
      I k sync cA (runB i) →
      ∃ j k' cA', i < j ∧ EnvStepsPlus obs strat cA cA' ∧ I k' true cA' (runB j) := by
  induction k using hwf.induction with
  | h k ih =>
    intro i sync cA hI
    have hStep := hBStep i
    have hRun := envStep_status_running hStep
    rcases (hSim.stepMatch k sync cA (runB i) hI hRun).2 (runB (i + 1)) hStep with
      ⟨k', cA', hAPlus, hI'⟩ | ⟨k', hlt, hI'⟩
    · exact ⟨i + 1, k', cA', Nat.lt_succ_self i, hAPlus, hI'⟩
    · obtain ⟨j, k'', cA'', hij, hAPlus, hI''⟩ := ih k' hlt (i := i + 1) hI'
      exact ⟨j, k'', cA'', Nat.lt_trans (Nat.lt_succ_self i) hij, hAPlus, hI''⟩

private theorem envHybridSim_build_runA {Env Ev Out α : Type}
    {lt : α → α → Prop} {hwf : WellFounded lt}
    {obs : StepObserver Ev Out} {strat : EnvStrategy Env Ev}
    {I : α → Bool → EnvConfig Env Ev → EnvConfig Env Ev → Prop}
    (hSim : IsEnvHybridSim lt hwf obs strat I)
    {runB : Nat → EnvConfig Env Ev}
    (hBStep : ∀ n, EnvStep obs strat (runB n) (runB (n + 1)))
    {k0 : α} {sync0 : Bool} {c0A : EnvConfig Env Ev}
    (hInit : I k0 sync0 c0A (runB 0)) :
    ∃ (runA : Nat → EnvConfig Env Ev) (posA syncB : Nat → Nat),
      runA 0 = c0A ∧
      (∀ n, EnvStep obs strat (runA n) (runA (n + 1))) ∧
      (∀ m, posA m < posA (m + 1)) ∧
      (∀ m, syncB m < syncB (m + 1)) ∧
      (∀ m, (runA (posA (m + 1))).events = (runB (syncB (m + 1))).events) := by
  classical
  let Seg := Σ' (k : α) (j : Nat) (cA : EnvConfig Env Ev), I k true cA (runB j)
  let nextSeg : ∀ (s : Seg),
      Σ' (s' : Seg), s.2.1 < s'.2.1 ∧ EnvStepsPlus obs strat s.2.2.1 s'.2.2.1 :=
    fun s =>
      let hEx := envHybridSim_next_sync hSim hBStep s.2.2.2
      let j' := Classical.choose hEx
      let h1 := Classical.choose_spec hEx
      let k' := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let cA' := Classical.choose h2
      let h3 := Classical.choose_spec h2
      ⟨⟨k', j', cA', h3.2.2⟩, h3.1, h3.2.1⟩
  let firstEx := envHybridSim_next_sync hSim hBStep hInit
  let j1 := Classical.choose firstEx
  let hf1 := Classical.choose_spec firstEx
  let k1 := Classical.choose hf1
  let hf2 := Classical.choose_spec hf1
  let cA1 := Classical.choose hf2
  let hf3 := Classical.choose_spec hf2
  let s1 : Seg := ⟨k1, j1, cA1, hf3.2.2⟩
  let segSeq : Nat → Seg := Nat.rec s1 (fun _ s => (nextSeg s).1)
  let segStep : ∀ m, EnvStepsPlus obs strat
      (if m = 0 then c0A else (segSeq (m - 1)).2.2.1) (segSeq m).2.2.1 := by
    intro m
    cases m with
    | zero => exact hf3.2.1
    | succ r => exact (nextSeg (segSeq r)).2.2
  let chainData : ∀ m,
      Σ' (len : Nat) (f : Nat → EnvConfig Env Ev),
        0 < len ∧
        f 0 = (if m = 0 then c0A else (segSeq (m - 1)).2.2.1) ∧
        f len = (segSeq m).2.2.1 ∧
        ∀ i, i < len → EnvStep obs strat (f i) (f (i + 1)) :=
    fun m =>
      let hC := (segStep m).toChain
      let len := Classical.choose hC
      let hc1 := Classical.choose_spec hC
      let f := Classical.choose hc1
      let hc2 := Classical.choose_spec hc1
      ⟨len, f, hc2.1, hc2.2.1, hc2.2.2.1, hc2.2.2.2⟩
  let segLen : Nat → Nat := fun m => (chainData m).1
  let segFn : Nat → Nat → EnvConfig Env Ev := fun m => (chainData m).2.1
  let posA : Nat → Nat := Nat.rec 0 (fun m acc => acc + segLen m)
  have hPosInc : ∀ m, posA m < posA (m + 1) := fun m => by
    change posA m < posA m + segLen m
    have hPos : 0 < segLen m := (chainData m).2.2.1
    omega
  have hPosMono : ∀ {a b}, a ≤ b → posA a ≤ posA b := by
    intro a b hab
    induction hab with
    | refl => exact Nat.le_refl _
    | @step k _ ih => exact Nat.le_trans ih (Nat.le_of_lt (hPosInc k))
  have hPosGe : ∀ m, m ≤ posA m := by
    intro m
    induction m with
    | zero => exact Nat.le_refl 0
    | succ k ih => have := hPosInc k; omega
  have hFindSeg : ∀ n, ∃ m, posA m ≤ n ∧ n < posA (m + 1) := by
    intro n
    induction n with
    | zero => exact ⟨0, Nat.le_refl 0, hPosInc 0⟩
    | succ n ih =>
      rcases ih with ⟨m, hlo, hhi⟩
      by_cases hlt : n + 1 < posA (m + 1)
      · exact ⟨m, Nat.le_trans hlo (Nat.le_succ n), hlt⟩
      · have heq : n + 1 = posA (m + 1) := by omega
        exact ⟨m + 1, by omega, by rw [heq]; exact hPosInc (m + 1)⟩
  let segOf : Nat → Nat := fun n => Classical.choose (hFindSeg n)
  have hSegOf_spec : ∀ n, posA (segOf n) ≤ n ∧ n < posA (segOf n + 1) :=
    fun n => Classical.choose_spec (hFindSeg n)
  have hSegOf_unique : ∀ {n m}, posA m ≤ n → n < posA (m + 1) → segOf n = m := by
    intro n m h1 h2
    have ⟨hs1, hs2⟩ := hSegOf_spec n
    exact Classical.byContradiction fun hne => by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have : posA (segOf n + 1) ≤ posA m := hPosMono hlt
        omega
      · have : posA (m + 1) ≤ posA (segOf n) := hPosMono hgt
        omega
  let runA : Nat → EnvConfig Env Ev := fun n => segFn (segOf n) (n - posA (segOf n))
  have hRunAtPos : ∀ m, runA (posA m) = if m = 0 then c0A else (segSeq (m - 1)).2.2.1 := by
    intro m
    have hsm : segOf (posA m) = m := hSegOf_unique (Nat.le_refl _) (hPosInc m)
    dsimp only [runA]
    rw [hsm, Nat.sub_self]
    exact (chainData m).2.2.2.1
  have hRunStep : ∀ n, EnvStep obs strat (runA n) (runA (n + 1)) := by
    intro n
    have ⟨hlo, hhi⟩ := hSegOf_spec n
    have hStepPos : posA (segOf n + 1) = posA (segOf n) + segLen (segOf n) := rfl
    have hLen : n - posA (segOf n) < segLen (segOf n) := by omega
    have hSt := (chainData (segOf n)).2.2.2.2.2 (n - posA (segOf n)) hLen
    by_cases hNext : n + 1 < posA (segOf n + 1)
    · have hsm1 : segOf (n + 1) = segOf n := hSegOf_unique (Nat.le_trans hlo (Nat.le_succ n)) hNext
      have hSub : n + 1 - posA (segOf n) = n - posA (segOf n) + 1 := by omega
      change EnvStep obs strat (segFn (segOf n) (n - posA (segOf n)))
        (segFn (segOf (n + 1)) (n + 1 - posA (segOf (n + 1))))
      rw [hsm1, hSub]
      exact hSt
    · have hEqPos : n + 1 = posA (segOf n + 1) := by omega
      have hEndIdx : n - posA (segOf n) + 1 = segLen (segOf n) := by omega
      have hEndEq : segFn (segOf n) (n - posA (segOf n) + 1) = (segSeq (segOf n)).2.2.1 := by
        rw [hEndIdx]; exact (chainData (segOf n)).2.2.2.2.1
      have hStartNext : runA (n + 1) = (segSeq (segOf n)).2.2.1 := by
        rw [hEqPos, hRunAtPos (segOf n + 1)]; simp
      change EnvStep obs strat (segFn (segOf n) (n - posA (segOf n))) (runA (n + 1))
      rw [hStartNext, ← hEndEq]
      exact hSt
  let syncB : Nat → Nat := fun m => match m with | 0 => 0 | r + 1 => (segSeq r).2.1
  have hSyncInc : ∀ m, syncB m < syncB (m + 1) := by
    intro m
    cases m with
    | zero => exact hf3.1
    | succ r => exact (nextSeg (segSeq r)).2.1
  have hSyncObs : ∀ m, (runA (posA (m + 1))).events = (runB (syncB (m + 1))).events := by
    intro m
    rw [hRunAtPos (m + 1)]
    simpa [syncB] using hSim.syncEq (segSeq m).1 (segSeq m).2.2.1 (runB (segSeq m).2.1) (segSeq m).2.2.2
  refine ⟨runA, posA, syncB, ?_, hRunStep, hPosInc, hSyncInc, hSyncObs⟩
  exact hRunAtPos 0

/-- **Core Closed-Loop Adequacy Theorem**: any `IsEnvHybridSim` implies unconditional fault-freedom,
    OOM-freedom, and full 5-case behavioral refinement `HasEnvBehavior B ⊆ HasEnvBehavior A`. -/
public theorem hasEnvBehavior_refines_of_envHybridSim {Env Ev Out α : Type}
    {lt : α → α → Prop} {hwf : WellFounded lt}
    {obs : StepObserver Ev Out} {strat : EnvStrategy Env Ev}
    {I : α → Bool → EnvConfig Env Ev → EnvConfig Env Ev → Prop}
    (hSim : IsEnvHybridSim lt hwf obs strat I)
    {k0 : α} {c0A c0B : EnvConfig Env Ev} (hInit : I k0 false c0A c0B) :
    (∀ tr, ¬ HasEnvBehavior obs strat c0B (.wrong tr)) ∧
    (∀ tr, ¬ HasEnvBehavior obs strat c0B (.oom tr)) ∧
    (∀ beh, HasEnvBehavior obs strat c0B beh → HasEnvBehavior obs strat c0A beh) := by
  have hNotW : ∀ tr, ¬ HasEnvBehavior obs strat c0B (.wrong tr) := by
    rintro tr ⟨cf, hSt, hW, _⟩
    obtain ⟨k', sync', cA', _, hIf⟩ := envHybridSim_preserve_steps hSim hInit hSt
    rcases hSim.noWrongB k' sync' cA' cf hIf with hRun | ⟨outB, hTerm⟩
    · rcases hW with h | h | ⟨_, h⟩ | ⟨_, hNo⟩
      · rw [hRun] at h; cases h
      · rw [hRun] at h; cases h
      · rw [hRun] at h; cases h
      · exact hNo (hSim.stepMatch k' sync' cA' cf hIf hRun).1
    · exact envTerm_not_wrong hTerm hW
  have hNotO : ∀ tr, ¬ HasEnvBehavior obs strat c0B (.oom tr) := by
    rintro tr ⟨cf, hSt, hOom, _⟩
    obtain ⟨k', sync', cA', _, hIf⟩ := envHybridSim_preserve_steps hSim hInit hSt
    rcases hSim.noWrongB k' sync' cA' cf hIf with hRun | ⟨outB, hTerm⟩
    · rw [hRun] at hOom; cases hOom
    · exact envTerm_status_ne_oom hTerm hOom
  refine ⟨hNotW, hNotO, fun beh hBeh => ?_⟩
  cases beh with
  | terminates tr out =>
    rcases hBeh with ⟨cf, rawOut, hSt, hTerm, rfl, rfl⟩
    obtain ⟨k', sync', cA', hASt, hIf⟩ := envHybridSim_preserve_steps hSim hInit hSt
    obtain ⟨cA'', outA, hARest, hATerm, hEvEq, hOutEq⟩ :=
      hSim.termMatch k' sync' cA' cf rawOut hIf hTerm
    exact ⟨cA'', outA, envSteps_trans hASt hARest, hATerm, hEvEq, hOutEq⟩
  | reacts stream =>
    rcases hBeh with ⟨runB, h0, hBStep, hBPre, hBUnb⟩
    subst h0
    obtain ⟨runA, posA, syncB, hA0, hAStep, hPosInc, hSyncInc, hSyncObs⟩ :=
      envHybridSim_build_runA hSim hBStep hInit
    have hPosGe : ∀ m, m ≤ posA m := by
      intro m; induction m with
      | zero => exact Nat.zero_le _
      | succ k ih => have := hPosInc k; omega
    have hSyncGe : ∀ m, m ≤ syncB m := by
      intro m; induction m with
      | zero => exact Nat.zero_le _
      | succ k ih => have := hSyncInc k; omega
    refine ⟨runA, hA0, hAStep, ?_, ?_⟩
    · intro n
      have hLe : n ≤ posA (n + 1) := Nat.le_trans (Nat.le_succ n) (hPosGe (n + 1))
      have hPre : (runA n).events <+: (runA (posA (n + 1))).events :=
        envRun_events_prefix hAStep hLe
      rw [hSyncObs n] at hPre
      exact env_prefix_of_prefix_range_map hPre (hBPre (syncB (n + 1)))
    · intro k
      rcases hBUnb k with ⟨nb, hnb⟩
      have hNbLe : nb ≤ syncB (nb + 1) := Nat.le_trans (Nat.le_succ nb) (hSyncGe (nb + 1))
      have hLenLe : (runB nb).events.length ≤ (runB (syncB (nb + 1))).events.length :=
        (envRun_events_prefix hBStep hNbLe).length_le
      refine ⟨posA (nb + 1), ?_⟩
      rw [hSyncObs nb]
      exact Nat.le_trans hnb hLenLe
  | diverges tr =>
    rcases hBeh with ⟨runB, h0, hBStep, N, hN⟩
    subst h0
    obtain ⟨runA, posA, syncB, hA0, hAStep, hPosInc, hSyncInc, hSyncObs⟩ :=
      envHybridSim_build_runA hSim hBStep hInit
    have hPosGe : ∀ m, m ≤ posA m := by
      intro m; induction m with
      | zero => exact Nat.zero_le _
      | succ k ih => have := hPosInc k; omega
    have hSyncGe : ∀ m, m ≤ syncB m := by
      intro m; induction m with
      | zero => exact Nat.zero_le _
      | succ k ih => have := hSyncInc k; omega
    refine ⟨runA, hA0, hAStep, posA (N + 1), ?_⟩
    intro m hm
    have hPre1 : (runA (posA (N + 1))).events <+: (runA m).events :=
      envRun_events_prefix hAStep hm
    have hMLe : m ≤ posA (N + m + 1) := by have := hPosGe (N + m + 1); omega
    have hPre2 : (runA m).events <+: (runA (posA (N + m + 1))).events :=
      envRun_events_prefix hAStep hMLe
    rw [hSyncObs N, hN (syncB (N + 1)) (Nat.le_trans (Nat.le_succ N) (hSyncGe (N + 1)))] at hPre1
    rw [hSyncObs (N + m), hN (syncB (N + m + 1)) (by have := hSyncGe (N + m + 1); omega)] at hPre2
    exact env_prefix_antisymm hPre2 hPre1
  | oom tr => exact absurd hBeh (hNotO tr)
  | wrong tr => exact absurd hBeh (hNotW tr)

/-- Lift a per-input `IsEnvHybridSim` to whole-binary closed-loop `ElfEnvRefines`. -/
public theorem elfEnvRefines_of_envHybridSim {Env Ev Out : Type}
    {elfB elfA : List (BitVec 8)} {pre : ProcessInputs → Env → Prop}
    {obs : StepObserver Ev Out} {strat : EnvStrategy Env Ev}
    {budget : Nat → MemLimit}
    (imgA imgB : ElfImage)
    (hParseA : ElfImage.parse elfA = .ok imgA)
    (hParseB : ElfImage.parse elfB = .ok imgB)
    (hInputs : ∀ inputs env0, pre inputs env0 →
      ∃ s0A, imgA.loadState inputs = .ok s0A ∧
        let cfg0A : EnvConfig Env Ev := { state := s0A, env := env0 }
        ∃ minB : Nat, MemLimit.finite minB ≤ budget inputs.init.physMemAvail ∧
          ∀ mB, minB ≤ mB →
            ∃ s0B,
              imgB.loadState (withPhysMem mB inputs) = .ok s0B ∧
              let cfg0B : EnvConfig Env Ev := { state := s0B, env := env0 }
              (∀ tr, ¬ HasEnvBehavior obs strat cfg0B (.wrong tr)) ∧
              ((∀ tr, ¬ HasEnvBehavior obs strat cfg0A (.wrong tr)) →
               (∀ tr, ¬ HasEnvBehavior obs strat cfg0A (.oom tr)) →
                ∃ (α : Type) (lt : α → α → Prop) (hwf : WellFounded lt)
                  (I : α → Bool → EnvConfig Env Ev → EnvConfig Env Ev → Prop) (k0 : α),
                  IsEnvHybridSim lt hwf obs strat I ∧ I k0 false cfg0A cfg0B)) :
    ElfEnvRefines elfB elfA pre obs strat budget := by
  refine ⟨imgA, imgB, hParseA, hParseB, fun inputs env0 hpre => ?_⟩
  rcases hInputs inputs env0 hpre with ⟨s0A, hLoadA, minB, hMinLe, hForAll⟩
  refine ⟨s0A, hLoadA, minB, hMinLe, fun mB hmB => ?_⟩
  rcases hForAll mB hmB with ⟨s0B, hLoadB, hNoW, hSimEx⟩
  refine ⟨s0B, hLoadB, hNoW, fun hANoW hANoO => ?_⟩
  rcases hSimEx hANoW hANoO with ⟨α, lt, hwf, I, k0, hSim, hInit⟩
  have ⟨_, hBNoO, hRef⟩ := hasEnvBehavior_refines_of_envHybridSim hSim hInit
  exact ⟨hBNoO, hRef⟩

/-- Lift a per-`(inputs, stdinChunks)` `IsEnvHybridSim` using `loadStateInteractive` into
    whole-binary `ElfChunkedRefines`. -/
public theorem elfChunkedRefines_of_envHybridSim {Ev Out : Type}
    {elfB elfA : List (BitVec 8)} {pre : ProcessInputs → List (List (BitVec 8)) → Prop}
    {obs : StepObserver Ev Out} {budget : Nat → MemLimit}
    (imgA imgB : ElfImage)
    (hParseA : ElfImage.parse elfA = .ok imgA)
    (hParseB : ElfImage.parse elfB = .ok imgB)
    (hInputs : ∀ inputs chunks, pre inputs chunks →
      ∃ s0A q0, loadStateInteractive imgA inputs chunks = .ok (s0A, q0) ∧
        let cfg0A : EnvConfig (List (List (BitVec 8))) Ev := { state := s0A, env := q0 }
        ∃ minB : Nat, MemLimit.finite minB ≤ budget inputs.init.physMemAvail ∧
          ∀ mB, minB ≤ mB →
            ∃ s0B q0B,
              loadStateInteractive imgB (withPhysMem mB inputs) chunks = .ok (s0B, q0B) ∧
              let cfg0B : EnvConfig (List (List (BitVec 8))) Ev := { state := s0B, env := q0B }
              (∀ tr, ¬ HasEnvBehavior obs EnvStrategy.ofChunks cfg0B (.wrong tr)) ∧
              ((∀ tr, ¬ HasEnvBehavior obs EnvStrategy.ofChunks cfg0A (.wrong tr)) →
               (∀ tr, ¬ HasEnvBehavior obs EnvStrategy.ofChunks cfg0A (.oom tr)) →
                ∃ (α : Type) (lt : α → α → Prop) (hwf : WellFounded lt)
                  (I : α → Bool → EnvConfig (List (List (BitVec 8))) Ev →
                    EnvConfig (List (List (BitVec 8))) Ev → Prop) (k0 : α),
                  IsEnvHybridSim lt hwf obs EnvStrategy.ofChunks I ∧ I k0 false cfg0A cfg0B)) :
    ElfChunkedRefines elfB elfA pre obs budget := by
  refine elfEnvRefines_of_envHybridSim imgA imgB hParseA hParseB ?_
  rintro inputs' q ⟨inputs, chunks, hpre, hInEq, hQEq⟩
  rcases hInputs inputs chunks hpre with ⟨s0A, q0, hLA, minB, hMinLe, hForAll⟩
  unfold loadStateInteractive at hLA
  dsimp only at hLA
  cases hSplit : nextNonEmptyChunk chunks with
  | none =>
    simp only [hSplit] at hInEq hQEq hLA
    subst hInEq; subst hQEq
    cases hLA' : imgA.loadState { inputs with stdin := [] } with
    | error e => rw [hLA'] at hLA; cases hLA
    | ok sA =>
      rw [hLA'] at hLA
      simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hLA
      rcases hLA with ⟨rfl, rfl⟩
      refine ⟨sA, rfl, minB, hMinLe, fun mB hmB => ?_⟩
      rcases hForAll mB hmB with ⟨s0B, q0B, hLB, hNoW, hSimEx⟩
      unfold loadStateInteractive at hLB
      simp only [hSplit] at hLB
      have hSwap : { withPhysMem mB inputs with stdin := [] } =
          withPhysMem mB { inputs with stdin := [] } := rfl
      rw [hSwap] at hLB
      cases hLB' : imgB.loadState (withPhysMem mB { inputs with stdin := [] }) with
      | error e => rw [hLB'] at hLB; cases hLB
      | ok sB =>
        rw [hLB'] at hLB
        simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hLB
        rcases hLB with ⟨rfl, rfl⟩
        exact ⟨sB, rfl, hNoW, hSimEx⟩
  | some p =>
    rcases p with ⟨firstChunk, restChunks⟩
    simp only [hSplit] at hInEq hQEq hLA
    subst hInEq; subst hQEq
    cases hLA' : imgA.loadState { inputs with stdin := firstChunk } with
    | error e => rw [hLA'] at hLA; cases hLA
    | ok sA =>
      rw [hLA'] at hLA
      simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hLA
      rcases hLA with ⟨rfl, rfl⟩
      refine ⟨sA, rfl, minB, hMinLe, fun mB hmB => ?_⟩
      rcases hForAll mB hmB with ⟨s0B, q0B, hLB, hNoW, hSimEx⟩
      unfold loadStateInteractive at hLB
      simp only [hSplit] at hLB
      have hSwap : { withPhysMem mB inputs with stdin := firstChunk } =
          withPhysMem mB { inputs with stdin := firstChunk } := rfl
      rw [hSwap] at hLB
      cases hLB' : imgB.loadState (withPhysMem mB { inputs with stdin := firstChunk }) with
      | error e => rw [hLB'] at hLB; cases hLB
      | ok sB =>
        rw [hLB'] at hLB
        simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hLB
        rcases hLB with ⟨rfl, rfl⟩
        exact ⟨sB, rfl, hNoW, hSimEx⟩

/-! ## 4. Algebraic Properties (`to_noLimit`, Reflexivity, Transitivity) -/

/-- Any finite or custom memory-limit `ElfEnvRefines` implies `MemLimit.noLimit` (`∞`). -/
public theorem elfEnvRefines_to_noLimit {Env Ev Out : Type}
    {elfB elfA : List (BitVec 8)} {pre : ProcessInputs → Env → Prop}
    {obs : StepObserver Ev Out} {strat : EnvStrategy Env Ev}
    {budget : Nat → MemLimit}
    (h : ElfEnvRefines elfB elfA pre obs strat budget) :
    ElfEnvRefines elfB elfA pre obs strat MemLimit.noLimit := by
  rcases h with ⟨imgA, imgB, hPA, hPB, hAll⟩
  refine ⟨imgA, imgB, hPA, hPB, fun inputs env0 hpre => ?_⟩
  rcases hAll inputs env0 hpre with ⟨s0A, hLA, minB, _, hForAll⟩
  exact ⟨s0A, hLA, minB, trivial, hForAll⟩

/-- Upward `physMemAvail` monotonicity for closed-loop `HasEnvBehavior` when `obs.stepEvents` is
    independent of `physMemAvail` (true by `rfl` for `StepObserver.channels` and
    `Observer.toStepObserver`). -/
public theorem hasEnvBehavior_refines_of_physMem_add {Env Ev Out : Type}
    {obs : StepObserver Ev Out} {strat : EnvStrategy Env Ev}
    (hObsPhys : ∀ s s' m m',
      obs.stepEvents (s.setPhysMemAvail m) (s'.setPhysMemAvail m') = obs.stepEvents s s')
    {c0A : EnvConfig Env Ev} (delta : Nat)
    (hANoW : ∀ tr, ¬ HasEnvBehavior obs strat c0A (.wrong tr))
    (hANoO : ∀ tr, ¬ HasEnvBehavior obs strat c0A (.oom tr)) :
    let c0B : EnvConfig Env Ev :=
      { c0A with state := c0A.state.setPhysMemAvail (c0A.state.physMemAvail + delta) }
    (∀ tr, ¬ HasEnvBehavior obs strat c0B (.wrong tr)) ∧
    (∀ tr, ¬ HasEnvBehavior obs strat c0B (.oom tr)) ∧
    (∀ beh, HasEnvBehavior obs strat c0B beh → HasEnvBehavior obs strat c0A beh) := by
  dsimp only
  let emptyLt : Unit → Unit → Prop := fun _ _ => False
  have hEmptyWf : WellFounded emptyLt := ⟨fun u => Acc.intro u fun _ h => False.elim h⟩
  let I : Unit → Bool → EnvConfig Env Ev → EnvConfig Env Ev → Prop := fun _ _ cA cB =>
    EnvSteps obs strat c0A cA ∧
    cB = { state := cA.state.setPhysMemAvail (cA.state.physMemAvail + delta)
           env := cA.env
           events := cA.events }
  have hReadIov : ∀ n vec (mem : Memory) (os1 os2 : LinuxOsState),
      (match readIovecs mem os1 vec n with | .error _ => none | .ok segs => some segs) =
      (match readIovecs mem os2 vec n with | .error _ => none | .ok segs => some segs) := by
    intro n
    induction n with
    | zero => intro _ _ _ _; rfl
    | succ k ih =>
      intro vec mem os1 os2
      simp only [readIovecs]
      by_cases h1 : (!mem.allPerm (·.r) vec 16) = true
      · simp only [h1, ↓reduceIte]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (!mem.canRead vec 16) = true
        · simp only [h2, ↓reduceIte]
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          by_cases h3 : ((mem.read64 (vec + 8#64)).slt 0#64) = true
          · simp only [h3, ↓reduceIte]
          · simp only [h3, Bool.false_eq_true, ↓reduceIte]
            have hRec := ih (vec + 16#64) mem os1 os2
            cases hr1 : readIovecs mem os1 (vec + 16#64) k <;>
            cases hr2 : readIovecs mem os2 (vec + 16#64) k <;>
            simp only [hr1, hr2, Except.map] at hRec ⊢
            · cases hRec
            · cases hRec
            · injection hRec with hEq; rw [hEq]
  have hWantsPhys : ∀ s m, wantsStdinChunk (s.setPhysMemAvail m) = wantsStdinChunk s := by
    intro s m
    have hI := hReadIov (((s.readReg64 (.gpr 2#5)).truncate 32).toNat)
      (s.readReg64 (.gpr 1#5)) s.mem (s.os.setPhysMemAvail m) s.os
    have hs1 : (s.setPhysMemAvail m).status = s.status := rfl
    have hs2 : (s.setPhysMemAvail m).mem = s.mem := rfl
    have hs3 : (s.setPhysMemAvail m).pc = s.pc := rfl
    have hs4 : ∀ r, (s.setPhysMemAvail m).readReg64 r = s.readReg64 r := fun _ => rfl
    have hs5 : (s.setPhysMemAvail m).os.fs = s.os.fs := rfl
    have hs6 : (s.setPhysMemAvail m).os = s.os.setPhysMemAvail m := rfl
    unfold wantsStdinChunk
    simp only [hs1, hs2, hs3, hs4, hs5]
    rw [hs6]
    cases hr1 : readIovecs s.mem (s.os.setPhysMemAvail m) (s.readReg64 (.gpr 1#5))
        (((s.readReg64 (.gpr 2#5)).truncate 32).toNat) <;>
    cases hr2 : readIovecs s.mem s.os (s.readReg64 (.gpr 1#5))
        (((s.readReg64 (.gpr 2#5)).truncate 32).toNat) <;>
    simp only [hr1, hr2] at hI ⊢
    · cases hI
    · cases hI
    · injection hI with hEq; rw [hEq]
  have hFeedPhys : ∀ s chunk m,
      feedStdin (s.setPhysMemAvail m) chunk = (feedStdin s chunk).setPhysMemAvail m := by
    intro s chunk m; rfl
  have hSim : IsEnvHybridSim emptyLt hEmptyWf obs strat I := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro _ _ cA cB ⟨hReachA, rfl⟩
      cases hst : cA.state.status with
      | Running => exact Or.inl hst
      | Exited code => exact Or.inr ⟨ProcessOutcome.ofOsState code cA.state.os, Or.inl ⟨code, hst, rfl⟩⟩
      | Signaled sig => exact Or.inr ⟨ProcessOutcome.ofOsSignal sig cA.state.os, Or.inr ⟨sig, hst, rfl⟩⟩
      | Halted => exact absurd ⟨cA, hReachA, Or.inl hst, rfl⟩ (hANoW _)
      | Panicked => exact absurd ⟨cA, hReachA, Or.inr (Or.inl hst), rfl⟩ (hANoW _)
      | Exception msg => exact absurd ⟨cA, hReachA, Or.inr (Or.inr (Or.inl ⟨msg, hst⟩)), rfl⟩ (hANoW _)
      | OutOfMemory => exact absurd ⟨cA, hReachA, hst, rfl⟩ (hANoO _)
    · rintro _ cA cB ⟨_, rfl⟩; rfl
    · rintro _ _ cA cB outB ⟨_, rfl⟩ hTermB
      refine ⟨cA, outB, .refl cA, ?_, rfl, rfl⟩
      rcases hTermB with ⟨c, hEx, hOut⟩ | ⟨sig, hSig, hOut⟩
      · exact Or.inl ⟨c, hEx, hOut⟩
      · exact Or.inr ⟨sig, hSig, hOut⟩
    · rintro _ _ cA cB ⟨hReachA, rfl⟩ hRunB
      have hRunA : cA.state.status = .Running := hRunB
      have hProgA : ∃ cA', EnvStep obs strat cA cA' := by
        apply Classical.byContradiction
        intro hStuck
        exact hANoW _ ⟨cA, hReachA, Or.inr (Or.inr (Or.inr ⟨hRunA, hStuck⟩)), rfl⟩
      refine ⟨?_, ?_⟩
      · rcases hProgA with ⟨cA', hEnvStepA⟩
        cases hEnvStepA with
        | @feed chunk env1 sA' hWants hChunk hStepA =>
          have hStepSim := AtomSep.Process.step_pureMem_physMem_sim
            (cA.state.physMemAvail + delta) hStepA
          rw [← hFeedPhys cA.state chunk (cA.state.physMemAvail + delta)] at hStepSim
          rcases hStepSim with ⟨hOomA', _⟩ | ⟨sB', hStepB, _⟩
          · have hStepFull := EnvStep.feed (obs := obs) hWants hChunk hStepA
            exact absurd ⟨_, envSteps_trans hReachA (.step hStepFull (.refl _)), hOomA', rfl⟩ (hANoO _)
          · exact ⟨_, EnvStep.feed (by rw [hWantsPhys]; exact hWants) hChunk hStepB⟩
        | @plain sA' hNoFeed hStepA =>
          rcases AtomSep.Process.step_pureMem_physMem_sim
              (cA.state.physMemAvail + delta) hStepA with
            ⟨hOomA', _⟩ | ⟨sB', hStepB, _⟩
          · have hStepFull := EnvStep.plain (obs := obs) hNoFeed hStepA
            exact absurd ⟨_, envSteps_trans hReachA (.step hStepFull (.refl _)), hOomA', rfl⟩ (hANoO _)
          · have hNoFeedB :
                wantsStdinChunk (cA.state.setPhysMemAvail (cA.state.physMemAvail + delta)) = false ∨
                strat.nextChunk cA.env = Option.none := by
              rw [hWantsPhys]; exact hNoFeed
            exact ⟨_, EnvStep.plain hNoFeedB hStepB⟩
      · intro cB' hEnvStepB
        cases hEnvStepB with
        | @feed chunk env1 sB' hWantsB hChunk hStepB =>
          have hWantsA : wantsStdinChunk cA.state = true := by
            rw [hWantsPhys] at hWantsB; exact hWantsB
          have hSimBack := AtomSep.Process.step_pureMem_physMem_sim cA.state.physMemAvail hStepB
          have hReset : (feedStdin (cA.state.setPhysMemAvail (cA.state.physMemAvail + delta)) chunk).setPhysMemAvail
              cA.state.physMemAvail = feedStdin cA.state chunk := rfl
          rw [hReset] at hSimBack
          rcases hSimBack with ⟨_, hBack⟩ | ⟨sA', hStepA, hOomA' | ⟨m2', hEqA', hPm⟩⟩
          · have ⟨sA', hStepA, hOomA'⟩ := hBack (Nat.le_add_right _ _)
            have hStepFull := EnvStep.feed (obs := obs) hWantsA hChunk hStepA
            exact absurd ⟨_, envSteps_trans hReachA (.step hStepFull (.refl _)), hOomA', rfl⟩ (hANoO _)
          · have hStepFull := EnvStep.feed (obs := obs) hWantsA hChunk hStepA
            exact absurd ⟨_, envSteps_trans hReachA (.step hStepFull (.refl _)), hOomA', rfl⟩ (hANoO _)
          · have hDelta : sB'.physMemAvail = m2' + delta := hPm delta rfl
            have hPhysA' : sA'.physMemAvail = m2' := by rw [hEqA']; rfl
            have hEqB' : sB' = sA'.setPhysMemAvail (sA'.physMemAvail + delta) := by
              rw [hPhysA', ← hDelta, hEqA']; rfl
            have hEvEq :
                obs.stepEvents (feedStdin (cA.state.setPhysMemAvail (cA.state.physMemAvail + delta)) chunk) sB' =
                obs.stepEvents (feedStdin cA.state chunk) sA' := by
              rw [hFeedPhys, hEqB']
              exact hObsPhys (feedStdin cA.state chunk) sA'
                (cA.state.physMemAvail + delta) (sA'.physMemAvail + delta)
            have hStepFull := EnvStep.feed (obs := obs) hWantsA hChunk hStepA
            refine Or.inl ⟨(), _, .single hStepFull,
              envSteps_trans hReachA (.step hStepFull (.refl _)), ?_⟩
            dsimp only
            rw [hEvEq, hEqB']
        | @plain sB' hNoFeedB hStepB =>
          have hNoFeedA : wantsStdinChunk cA.state = false ∨ strat.nextChunk cA.env = Option.none := by
            rw [hWantsPhys] at hNoFeedB; exact hNoFeedB
          have hSimBack := AtomSep.Process.step_pureMem_physMem_sim cA.state.physMemAvail hStepB
          have hReset : (cA.state.setPhysMemAvail (cA.state.physMemAvail + delta)).setPhysMemAvail
              cA.state.physMemAvail = cA.state := rfl
          rw [hReset] at hSimBack
          rcases hSimBack with ⟨_, hBack⟩ | ⟨sA', hStepA, hOomA' | ⟨m2', hEqA', hPm⟩⟩
          · have ⟨sA', hStepA, hOomA'⟩ := hBack (Nat.le_add_right _ _)
            have hStepFull := EnvStep.plain (obs := obs) hNoFeedA hStepA
            exact absurd ⟨_, envSteps_trans hReachA (.step hStepFull (.refl _)), hOomA', rfl⟩ (hANoO _)
          · have hStepFull := EnvStep.plain (obs := obs) hNoFeedA hStepA
            exact absurd ⟨_, envSteps_trans hReachA (.step hStepFull (.refl _)), hOomA', rfl⟩ (hANoO _)
          · have hDelta : sB'.physMemAvail = m2' + delta := hPm delta rfl
            have hPhysA' : sA'.physMemAvail = m2' := by rw [hEqA']; rfl
            have hEqB' : sB' = sA'.setPhysMemAvail (sA'.physMemAvail + delta) := by
              rw [hPhysA', ← hDelta, hEqA']; rfl
            have hEvEq :
                obs.stepEvents (cA.state.setPhysMemAvail (cA.state.physMemAvail + delta)) sB' =
                obs.stepEvents cA.state sA' := by
              rw [hEqB']
              exact hObsPhys cA.state sA'
                (cA.state.physMemAvail + delta) (sA'.physMemAvail + delta)
            have hStepFull := EnvStep.plain (obs := obs) hNoFeedA hStepA
            refine Or.inl ⟨(), _, .single hStepFull,
              envSteps_trans hReachA (.step hStepFull (.refl _)), ?_⟩
            dsimp only
            rw [hEvEq, hEqB']
  exact hasEnvBehavior_refines_of_envHybridSim hSim (k0 := ()) ⟨.refl c0A, rfl⟩

/-- Reflexivity of `ElfEnvRefines` at budget `1 * mA + 0` whenever `pre` is closed under
    increasing `physMemAvail` and `obs.stepEvents` is independent of `physMemAvail`. -/
public theorem elfEnvRefines_refl {Env Ev Out : Type}
    {elfA : List (BitVec 8)} {pre : ProcessInputs → Env → Prop}
    {obs : StepObserver Ev Out} {strat : EnvStrategy Env Ev}
    (imgA : ElfImage) (hParse : ElfImage.parse elfA = .ok imgA)
    (hPreShift : ∀ inputs env0 m, pre inputs env0 → inputs.init.physMemAvail ≤ m →
      pre (withPhysMem m inputs) env0)
    (hObsPhys : ∀ s s' m m',
      obs.stepEvents (s.setPhysMemAvail m) (s'.setPhysMemAvail m') = obs.stepEvents s s')
    (hLoad : ∀ inputs env0, pre inputs env0 →
      ∃ s0A, imgA.loadState inputs = .ok s0A ∧
        ∀ tr, ¬ HasEnvBehavior obs strat { state := s0A, env := env0 } (.wrong tr)) :
    ElfEnvRefines elfA elfA pre obs strat (MemLimit.scaled 1 0) := by
  refine ⟨imgA, imgA, hParse, hParse, fun inputs env0 hpre => ?_⟩
  rcases hLoad inputs env0 hpre with ⟨s0A, hLA, _⟩
  have hPhys0 : s0A.physMemAvail = inputs.init.physMemAvail := by
    have hMap := AtomSep.Process.loadState_with_physMemAvail imgA inputs inputs.init.physMemAvail
    have hId : ({ inputs with init := { inputs.init with physMemAvail := inputs.init.physMemAvail } } :
        ProcessInputs) = inputs := withPhysMem_self inputs
    rw [hId, hLA] at hMap
    have hEq := Except.ok.inj hMap
    rw [hEq]; rfl
  refine ⟨s0A, hLA, inputs.init.physMemAvail,
    by change inputs.init.physMemAvail ≤ 1 * inputs.init.physMemAvail + 0; omega,
    fun mB hmB => ?_⟩
  have hMap := AtomSep.Process.loadState_with_physMemAvail imgA inputs mB
  rw [hLA] at hMap
  have hLB : imgA.loadState (withPhysMem mB inputs) = .ok (s0A.setPhysMemAvail mB) := hMap
  rcases hLoad (withPhysMem mB inputs) env0 (hPreShift inputs env0 mB hpre hmB) with
    ⟨s0B', hLB', hNoWB'⟩
  have hEqB : s0B' = s0A.setPhysMemAvail mB := by rw [hLB] at hLB'; exact (Except.ok.inj hLB').symm
  subst hEqB
  refine ⟨s0A.setPhysMemAvail mB, hLB, hNoWB', fun hANoW hANoO => ?_⟩
  have hEqM : mB = s0A.physMemAvail + (mB - inputs.init.physMemAvail) := by omega
  rw [hEqM]
  have ⟨_, hBNoO, hRef⟩ :=
    hasEnvBehavior_refines_of_physMem_add hObsPhys (mB - inputs.init.physMemAvail) hANoW hANoO
  exact ⟨hBNoO, hRef⟩

/-- Transitivity of `ElfEnvRefines` across arbitrary `Nat → MemLimit` budget policies. -/
public theorem elfEnvRefines_trans {Env Ev Out : Type}
    {elfC elfB elfA : List (BitVec 8)}
    {preA preB : ProcessInputs → Env → Prop}
    {obs : StepObserver Ev Out} {strat : EnvStrategy Env Ev}
    {b1 b2 : Nat → MemLimit}
    (hPre : ∀ inputs env0 mB, preA inputs env0 → preB (withPhysMem mB inputs) env0)
    (hCB : ElfEnvRefines elfC elfB preB obs strat b2)
    (hBA : ElfEnvRefines elfB elfA preA obs strat b1) :
    ElfEnvRefines elfC elfA preA obs strat (budgetComp b2 b1) := by
  rcases hBA with ⟨imgA, imgB1, hPA, hPB1, hBA'⟩
  rcases hCB with ⟨imgB2, imgC, hPB2, hPC, hCB'⟩
  have hImgEq : imgB2 = imgB1 := by rw [hPB1] at hPB2; exact (Except.ok.inj hPB2).symm
  subst hImgEq
  refine ⟨imgA, imgC, hPA, hPC, fun inputs env0 hpreA => ?_⟩
  rcases hBA' inputs env0 hpreA with ⟨s0A, hLA, minB, hMinBLe, hForAllB⟩
  refine ⟨s0A, hLA, ?_⟩
  have hLift : ∀ mB, minB ≤ mB →
      ∃ minC : Nat, MemLimit.finite minC ≤ b2 mB ∧
        ∀ mC, minC ≤ mC →
          ∃ s0C, imgC.loadState (withPhysMem mC inputs) = .ok s0C ∧
            (∀ tr, ¬ HasEnvBehavior obs strat { state := s0C, env := env0 } (.wrong tr)) ∧
            ((∀ tr, ¬ HasEnvBehavior obs strat { state := s0A, env := env0 } (.wrong tr)) →
             (∀ tr, ¬ HasEnvBehavior obs strat { state := s0A, env := env0 } (.oom tr)) →
              (∀ tr, ¬ HasEnvBehavior obs strat { state := s0C, env := env0 } (.oom tr)) ∧
              (∀ beh, HasEnvBehavior obs strat { state := s0C, env := env0 } beh →
                HasEnvBehavior obs strat { state := s0A, env := env0 } beh)) := by
    intro mB hmB
    rcases hForAllB mB hmB with ⟨s0B1, hLB1, hNoWB, hRefBA⟩
    rcases hCB' (withPhysMem mB inputs) env0 (hPre inputs env0 mB hpreA) with
      ⟨s0B2, hLB2, minC, hMinCLe, hForAllC⟩
    have hEqB : s0B2 = s0B1 := by rw [hLB1] at hLB2; exact (Except.ok.inj hLB2).symm
    subst hEqB
    have hMemB : (withPhysMem mB inputs).init.physMemAvail = mB := rfl
    rw [hMemB] at hMinCLe
    refine ⟨minC, hMinCLe, fun mC hmC => ?_⟩
    rcases hForAllC mC hmC with ⟨s0C, hLC, hNoWC, hRefCB⟩
    rw [withPhysMem_withPhysMem] at hLC
    refine ⟨s0C, hLC, hNoWC, fun hANoW hANoO => ?_⟩
    have ⟨hBNoO, hBA_beh⟩ := hRefBA hANoW hANoO
    have ⟨hCNoO, hCB_beh⟩ := hRefCB hNoWB hBNoO
    exact ⟨hCNoO, fun beh hC => hBA_beh beh (hCB_beh beh hC)⟩
  unfold budgetComp
  cases hb1 : b1 inputs.init.physMemAvail with
  | finite k =>
    rw [hb1] at hMinBLe
    exact hLift k hMinBLe
  | unlimited =>
    rcases hLift minB (Nat.le_refl minB) with ⟨minC, _, hForAllC⟩
    exact ⟨minC, trivial, hForAllC⟩

/-! ## 5. Channel & `wantsStdinChunk` Stepping Helpers -/

/-- Any non-`SVC #0` instruction never triggers `wantsStdinChunk`. -/
public theorem wantsStdinChunk_false_of_non_svc {s : State}
    (h : Program.linux.fetchMem s.mem s.pc ≠ some (.system false 0#16)) :
    wantsStdinChunk s = false := by
  unfold wantsStdinChunk
  by_cases hR : s.status != .Running
  · simp [hR]
  · simp [hR, h]

/-- Any step that leaves `stdinOffset` unchanged consumes zero `stdin` bytes. -/
public theorem stepStdinBytes_of_offset_eq {s s' : State}
    (h : stdinOffset s'.os.fs = stdinOffset s.os.fs) :
    stepStdinBytes s s' = [] := by
  simp [stepStdinBytes, h]

/-- `StepObserver.channels.stepEvents` on a silent step (no `stdin` read, no trace change). -/
public theorem stepEvents_channels_silent {s s' : State}
    (hOff : stdinOffset s'.os.fs = stdinOffset s.os.fs)
    (hTr : s'.trace = s.trace) :
    StepObserver.channels.stepEvents s s' = [] := by
  simp [StepObserver.channels, stepStdinBytes_of_offset_eq hOff, hTr]

/-- `StepObserver.channels.stepEvents` on a `stdout` write step. -/
public theorem stepEvents_channels_stdout {s s' : State} {bs : List (BitVec 8)}
    (hOff : stdinOffset s'.os.fs = stdinOffset s.os.fs)
    (hTr : s'.trace = s.trace ++ TraceEvent.ofBytes .stdout bs) :
    StepObserver.channels.stepEvents s s' = bs.map .stdoutByte := by
  simp only [StepObserver.channels, stepStdinBytes_of_offset_eq hOff, List.map_nil, List.nil_append,
    hTr, List.drop_left, TraceEvent.ofBytes, List.filterMap_map]
  clear hOff hTr s s'
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.filterMap_cons, Function.comp, ChannelEvent.ofTraceEvent?, List.map_cons, ih]

/-- `StepObserver.channels.stepEvents` on a `stdin` read step (`s'.trace = s.trace`). -/
public theorem stepEvents_channels_stdin {s s' : State}
    (hTr : s'.trace = s.trace) :
    StepObserver.channels.stepEvents s s' = (stepStdinBytes s s').map .stdinByte := by
  simp [StepObserver.channels, hTr]

/-- `StepObserver.channels.stepEvents` on a `stdin` read step appending `TraceEvent.ofStdinBytes bs`. -/
public theorem stepEvents_channels_stdin_append {s s' : State} {bs : List (BitVec 8)}
    (hTr : s'.trace = s.trace ++ TraceEvent.ofStdinBytes bs) :
    StepObserver.channels.stepEvents s s' = (stepStdinBytes s s').map .stdinByte := by
  simp only [StepObserver.channels, hTr, List.drop_left, TraceEvent.ofStdinBytes, List.filterMap_map]
  suffices ∀ l : List (BitVec 8),
      l.filterMap (ChannelEvent.ofTraceEvent? ∘ TraceEvent.readStdinByte) = [] by
    rw [this bs, List.append_nil]
  intro l
  induction l with
  | nil => rfl
  | cons _ _ _ => simp [Function.comp, ChannelEvent.ofTraceEvent?]

end Equivalence.Proofs
