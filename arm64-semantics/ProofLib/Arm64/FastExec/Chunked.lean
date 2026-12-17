/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.FastExec.Runner

/-!
# Chunked Partial Execution, Demonic Safety Invariants, & Outcome Checkers (`ProofLib.Arm64.FastExec.Chunked`)

- **Layer / Role**: AArch64 chunked fast-execution & demonic-safety layer (`ProofLibFastExecArm64`,
  `Role::Proof`).
- **Purpose & Key Exports**:
  1. **Demonic Safety-Along-All-Runs Predicate (`StepReachesSafe`)**:
     Inductive demonic reachability enriched with a per-step safety invariant `Safe` across every
     intermediate `.Running` state on all demonic branches (`stepReachesSafe_mono`,
     `stepReachesSafe_bind`, `stepReachesSafe_implies_stepReaches`,
     `stepReachesSafe_of_stepReaches_true`, `all_running_steps_safe_of_stepReachesSafe`,
     `stepReachesSafe_of_oneStep`, `stepReachesSafe_of_stepReaches_safe_hook`,
     `stepReachesSafe_step_of_stepReaches`).
  2. **Guarded Single-Step & Binary-Doubling Chunk Runners**:
     `fastStep1PartialGuarded` (over strictly 1-step `fastStep1PartialCore`),
     `fastRunPowPartialGuardedStop`, `fastRunPowPartialGuarded`, `fastRunStepsPartialGuarded`,
     `fastRunStepsUntilPcPartialGuarded`, `fastRunUntilPcPartialGuarded`,
     `fastRunUntilExitPartialGuarded`, `guardAvoidPcs`, and `DecCache`-stripping
     `fastRunChunkPartial` / `fastRunExactPartial` (plus guarded variants and
     `guardedStatic`-preserving `fastRunChunkPartial_guarded_sound` /
     `fastRunExactPartial_guarded_sound`) proved sound for `StepReaches` and `StepReachesSafe`.
  3. **Zero-Overhead `DecCache`-Based Frozen PC Avoidance**:
     `fastFetchDecodeFrozen`, `fastStep1PartialFrozen`, `fastRunPowPartialFrozen`,
     `fastRunStepsPartialFrozen`, `fastRunUntilPcPartialFrozen`, `fastRunUntilExitPartialFrozen`,
     `checkDecCacheAvoidPcs`, and `DecCache`-stripping `fastRunChunkPartialAvoidPcs` /
     `fastRunExactPartialAvoidPcs` / `fastRunUntilPcPartialAvoidPcs` /
     `fastRunUntilExitPartialAvoidPcs`: executes chunks on frozen `.text` with zero per-step
     avoidance checks and certifies `∀ va ∈ badPcs, s.pc ≠ va` across every intermediate `.Running`
     state from a single post-chunk `DecCache` lookup before clearing the cache.
  4. **Multi-File Chunked Checkpoint Composition & Terminal Outcome Checkers**:
     `PartialReachable`, `PartialReachableGuarded` (preserving `guardedStatic`,
     `GuardedStaticMapped`, and `GuardedPreserved` across chunks), `PartialReachableSafe`
     (reflexivity, transitivity, `clearDecCache`, Hoare-hook lifting, and chunk constructors),
     kernel-reducible outcome checkers (`checkExitedWith`, `checkExited0`, `checkSignaledWith`,
     `checkAbortedNonEmptyStdout`, `checkPartialAbortedNonEmptyStdout`, `checkPartialAborted`,
     `checkExitedOutcome`, `checkPartialExited`, `checkPartialExited0`,
     `checkPartialExitedExcluding`), and whole-binary lifting theorems to
     `Arm64.Process.ProcessRunsTo`, `Arm64.Process.ElfRunsTo`, and universal safety along all
     reachable `.Running` states.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.FastExec

open ProofLib.Core.FastExec

/-! ## 1. Demonic Safety-Along-All-Runs Predicate (`StepReachesSafe`) -/

/-- Inductive demonic reachability enriched with a safety invariant `Safe` required at every
    intermediate `.Running` state before `Q` holds: from `s`, either `Q s` holds immediately, or
    `s.status = .Running`, `Safe s` holds, at least one `Arm64.Step prog s s'` transition exists,
    and every successor `s'` satisfies `StepReachesSafe prog Safe Q s'`. -/
inductive StepReachesSafe (prog : Arm64.Program) (Safe Q : Arm64.State → Prop) :
    Arm64.State → Prop
  | done {s} : Q s → StepReachesSafe prog Safe Q s
  | step {s} :
      s.status = .Running →
      Safe s →
      (∃ s', Arm64.Step prog s s') →
      (∀ s', Arm64.Step prog s s' → StepReachesSafe prog Safe Q s') →
      StepReachesSafe prog Safe Q s

/-- Every `Arm64.Step` transition requires the pre-state to have `status = .Running`. -/
theorem step_implies_running {prog : Arm64.Program} {s s' : Arm64.State}
    (h : Arm64.Step prog s s') : s.status = .Running := by
  cases h with
  | exec hrun _ _ => exact hrun
  | exec_svc hrun _ _ => exact hrun
  | halt_unmapped hrun _ => exact hrun

/-- Monotonicity of `StepReachesSafe` in both the safety predicate `Safe` and postcondition `Q`. -/
theorem stepReachesSafe_mono {prog : Arm64.Program}
    {Safe₁ Safe₂ Q₁ Q₂ : Arm64.State → Prop} {s : Arm64.State}
    (hSafe : ∀ u, Safe₁ u → Safe₂ u)
    (hQ : ∀ sf, Q₁ sf → Q₂ sf)
    (hr : StepReachesSafe prog Safe₁ Q₁ s) :
    StepReachesSafe prog Safe₂ Q₂ s := by
  induction hr with
  | done hq => exact .done (hQ _ hq)
  | step hrun hs hprog _ ih => exact .step hrun (hSafe _ hs) hprog ih

/-- Weaken only the postcondition `Q` of `StepReachesSafe`. -/
theorem stepReachesSafe_mono_post {prog : Arm64.Program}
    {Safe Q₁ Q₂ : Arm64.State → Prop} {s : Arm64.State}
    (hQ : ∀ sf, Q₁ sf → Q₂ sf)
    (hr : StepReachesSafe prog Safe Q₁ s) :
    StepReachesSafe prog Safe Q₂ s :=
  stepReachesSafe_mono (fun _ h => h) hQ hr

/-- Weaken only the safety predicate `Safe` of `StepReachesSafe`. -/
theorem stepReachesSafe_mono_safe {prog : Arm64.Program}
    {Safe₁ Safe₂ Q : Arm64.State → Prop} {s : Arm64.State}
    (hSafe : ∀ u, Safe₁ u → Safe₂ u)
    (hr : StepReachesSafe prog Safe₁ Q s) :
    StepReachesSafe prog Safe₂ Q s :=
  stepReachesSafe_mono hSafe (fun _ h => h) hr

/-- Sequential composition (`bind` / transitivity) for `StepReachesSafe`. -/
theorem stepReachesSafe_bind {prog : Arm64.Program}
    {Safe Q₁ Q₂ : Arm64.State → Prop} {s : Arm64.State}
    (h1 : StepReachesSafe prog Safe Q₁ s)
    (h2 : ∀ s1, Q₁ s1 → StepReachesSafe prog Safe Q₂ s1) :
    StepReachesSafe prog Safe Q₂ s := by
  induction h1 with
  | done hq => exact h2 _ hq
  | step hrun hs hprog _ ih => exact .step hrun hs hprog ih

/-- Forget the safety invariant `Safe`, yielding ordinary demonic `Arm64.StepReaches`. -/
theorem stepReachesSafe_implies_stepReaches {prog : Arm64.Program}
    {Safe Q : Arm64.State → Prop} {s : Arm64.State}
    (hr : StepReachesSafe prog Safe Q s) :
    Arm64.StepReaches prog Q s := by
  induction hr with
  | done hq => exact .here hq
  | step hrun _ hprog _ ih => exact .step hrun hprog ih

/-- Lift ordinary `Arm64.StepReaches` to `StepReachesSafe` with trivial invariant `fun _ => True`. -/
theorem stepReachesSafe_of_stepReaches_true {prog : Arm64.Program}
    {Q : Arm64.State → Prop} {s : Arm64.State}
    (hr : Arm64.StepReaches prog Q s) :
    StepReachesSafe prog (fun _ => True) Q s := by
  induction hr with
  | here hq => exact .done hq
  | step hrun hprog _ ih => exact .step hrun trivial hprog ih

/-- Key universal safety theorem: if `StepReachesSafe prog Safe (fun sf => sf.status ≠ .Running) s0`
    holds, then every reachable `.Running` state `u` along every `Arm64.Steps` path from `s0`
    satisfies `Safe u`. -/
theorem all_running_steps_safe_of_stepReachesSafe {prog : Arm64.Program}
    {Safe : Arm64.State → Prop} {s0 : Arm64.State}
    (hr : StepReachesSafe prog Safe (fun sf => sf.status ≠ .Running) s0) :
    ∀ u, Arm64.Steps prog s0 u → u.status = .Running → Safe u := by
  intro u hsteps
  induction hsteps with
  | refl s =>
    intro hrun
    cases hr with
    | done hne => exact absurd hrun hne
    | step _ hs _ _ => exact hs
  | step h1 _ ih =>
    intro hrun
    cases hr with
    | done hne => exact absurd (step_implies_running h1) hne
    | step _ _ _ hnext => exact ih (hnext _ h1) hrun

/-- Single-step constructor for `StepReachesSafe`. -/
theorem stepReachesSafe_of_oneStep {prog : Arm64.Program}
    {Safe Q : Arm64.State → Prop} {s : Arm64.State}
    (hrun : s.status = .Running)
    (hsafe : Safe s)
    (hprog : ∃ s', Arm64.Step prog s s')
    (hnext : ∀ s', Arm64.Step prog s s' → Q s') :
    StepReachesSafe prog Safe Q s :=
  .step hrun hsafe hprog fun s' hs' => .done (hnext s' hs')

/-- Lift any single-step or multi-step verified `Arm64.StepReaches` hook into `StepReachesSafe`
    whenever every intermediate `.Running` state before `Q` satisfies `Safe`. -/
theorem stepReachesSafe_of_stepReaches_safe_hook {prog : Arm64.Program}
    {Safe Q : Arm64.State → Prop} {s : Arm64.State}
    (hreach : Arm64.StepReaches prog Q s)
    (hsafe : ∀ u, Arm64.Steps prog s u → u.status = .Running → ¬ Q u → Safe u) :
    StepReachesSafe prog Safe Q s := by
  induction hreach with
  | here hq => exact .done hq
  | @step scur hrun hprog _ ih =>
    by_cases hq : Q scur
    · exact .done hq
    · refine .step hrun (hsafe scur (.refl scur) hrun hq) hprog fun s' hs' => ?_
      exact ih s' hs' fun u hu => hsafe u (.step hs' hu)

/-- Lift an `Arm64.StepReaches` derivation into `StepReachesSafe` when every reachable `.Running`
    state from `s` satisfies `Safe`. -/
theorem stepReachesSafe_step_of_stepReaches {prog : Arm64.Program}
    {Safe Q : Arm64.State → Prop} {s : Arm64.State}
    (hreach : Arm64.StepReaches prog Q s)
    (hsafe : ∀ u, Arm64.Steps prog s u → u.status = .Running → Safe u) :
    StepReachesSafe prog Safe Q s :=
  stepReachesSafe_of_stepReaches_safe_hook hreach fun u hu hrun _ => hsafe u hu hrun

/-! ## 2. Guarded Single-Step & Binary-Doubling Chunk Runners -/

private theorem isRunningStatus_eq_true_iff_local (st : AsmCore.ExecStatus) :
    isRunningStatus st = true ↔ st = .Running := by
  cases st <;> simp [isRunningStatus]

private theorem step_det_of_non_svc_local {prog : Arm64.Program} {s s' : Arm64.State}
    {inst : Arm64.Instr}
    (hfetch : prog.fetchMem s.mem s.pc = some inst)
    (hne : inst ≠ .system false 0#16)
    (hstep : Arm64.Step prog s s') :
    s' = Arm64.execInstPure inst s := by
  cases hstep with
  | exec _ hfetch' _ =>
    rw [hfetch] at hfetch'
    injection hfetch' with hi
    subst hi
    rfl
  | exec_svc _ hfetch' _ =>
    rw [hfetch] at hfetch'
    injection hfetch' with hi
    exact absurd hi hne
  | halt_unmapped _ hfetch' =>
    rw [hfetch] at hfetch'
    cases hfetch'

/-- Exact single-step soundness of `fastStep1PartialCore` on a `.Running` state: certifies both
    progress (`∃ s', Step`) and universal 1-step post-state agreement (`Agrees` + `KeepsFrozen`). -/
theorem fastStep1Partial_step_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun_ps : ps.fs.status = .Running)
    (hstep : fastStep1PartialCore ps = some ps') :
    s.status = .Running ∧
    (∃ s', Arm64.Step Arm64.Program.pureMem s s') ∧
    (∀ s', Arm64.Step Arm64.Program.pureMem s s' →
      ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) :=
  fastStep1PartialCore_step_sound hag hrun_ps hstep

/-- Guarded single-step partial dispatcher: short-circuits with `some ps` on non-`.Running` states
    (matching `fastStep1PartialCore`), checks `guard ps` before every `.Running` step, and fails
    closed (`none`) if `guard ps = false`. -/
@[expose] def fastStep1PartialGuarded (guard : Arm64PartialFastState → Bool)
    (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  if !isRunningStatus ps.fs.status then some ps
  else if guard ps then fastStep1PartialCore ps
  else none

/-- Balanced binary-tree guarded multi-step runner executing up to `2 ^ k` steps, short-circuiting
    when `ps.fs.status ≠ .Running` or `stopPc? == some ps.fs.pc`, and checking `guard` before every
    executed `.Running` step. -/
@[expose] def fastRunPowPartialGuardedStop (guard : Arm64PartialFastState → Bool)
    (stopPc? : Option (BitVec 64)) :
    Nat → Arm64PartialFastState → Option Arm64PartialFastState
  | 0, ps =>
    if shouldStopPartial stopPc? ps then some ps
    else fastStep1PartialGuarded guard ps
  | k + 1, ps =>
    if shouldStopPartial stopPc? ps then some ps
    else
      Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
        (fastRunPowPartialGuardedStop guard stopPc? k ps)
        none
        fun ps1 =>
          if shouldStopPartial stopPc? ps1 then some ps1
          else fastRunPowPartialGuardedStop guard stopPc? k ps1

/-- Balanced binary-tree guarded runner executing up to `2 ^ k` steps without a PC breakpoint. -/
@[expose] def fastRunPowPartialGuarded (guard : Arm64PartialFastState → Bool)
    (k : Nat) (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  fastRunPowPartialGuardedStop guard none k ps

/-- Structurally recursive binary-decomposition guarded runner helper. -/
@[expose] def fastRunStepsPowGuardedAux (guard : Arm64PartialFastState → Bool)
    (stopPc? : Option (BitVec 64)) :
    Nat → Nat → Nat → Arm64PartialFastState → Option Arm64PartialFastState
  | 0, _, _, ps => some ps
  | bits + 1, pow, rem, ps =>
    if rem == 0 || shouldStopPartial stopPc? ps then some ps
    else
      let psOpt :=
        if (rem &&& 1) == 1 then fastRunPowPartialGuardedStop guard stopPc? pow ps
        else some ps
      Option.casesOn (motive := fun _ => Option Arm64PartialFastState) psOpt
        none
        fun ps1 => fastRunStepsPowGuardedAux guard stopPc? bits (pow + 1) (rem >>> 1) ps1

/-- Execute up to `n` guarded steps (`n < 2 ^ 64`) via balanced power-of-two blocks. -/
@[expose] def fastRunStepsPartialGuarded (guard : Arm64PartialFastState → Bool)
    (n : Nat) (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  fastRunStepsPowGuardedAux guard none 64 0 n ps

/-- Execute up to `n` guarded steps (`n < 2 ^ 64`), stopping early on non-`.Running` or `targetPc`. -/
@[expose] def fastRunStepsUntilPcPartialGuarded (guard : Arm64PartialFastState → Bool)
    (targetPc : BitVec 64) (n : Nat) (ps : Arm64PartialFastState) :
    Option Arm64PartialFastState :=
  fastRunStepsPowGuardedAux guard (some targetPc) 64 0 n ps

/-- Run up to `2 ^ maxLog2` guarded steps stopping at `targetPc`, and require that the resulting
    state is still `.Running` with `pc == targetPc`. -/
@[expose] def fastRunUntilPcPartialGuarded (guard : Arm64PartialFastState → Bool)
    (targetPc : BitVec 64) (maxLog2 : Nat) (ps : Arm64PartialFastState) :
    Option Arm64PartialFastState :=
  Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
    (fastRunPowPartialGuardedStop guard (some targetPc) maxLog2 ps)
    none
    fun ps' =>
      if isRunningStatus ps'.fs.status && ps'.fs.pc == targetPc then some ps' else none

/-- Run up to `2 ^ maxLog2` guarded steps until the process stops running, and require
    `ps'.fs.status ≠ .Running`. -/
@[expose] def fastRunUntilExitPartialGuarded (guard : Arm64PartialFastState → Bool)
    (maxLog2 : Nat) (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
    (fastRunPowPartialGuardedStop guard none maxLog2 ps)
    none
    fun ps' =>
      if !isRunningStatus ps'.fs.status then some ps' else none

/-- Soundness of `fastStep1PartialGuarded` against `StepReachesSafe`. -/
theorem fastStep1PartialGuarded_sound {guard : Arm64PartialFastState → Bool}
    {Safe : Arm64.State → Prop} {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hguard : ∀ ρ' ps' s', ps'.Agrees ρ' s' → s'.status = .Running → guard ps' = true → Safe s')
    (hstep : fastStep1PartialGuarded guard ps = some ps') :
    StepReachesSafe Arm64.Program.pureMem Safe
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) s := by
  unfold fastStep1PartialGuarded at hstep
  by_cases hrun_b : isRunningStatus ps.fs.status = true
  · simp only [hrun_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
    by_cases hg : guard ps = true
    · simp only [hg, ↓reduceIte] at hstep
      have hrun_ps : ps.fs.status = .Running := (isRunningStatus_eq_true_iff_local _).mp hrun_b
      obtain ⟨hrun, hprog, hnext⟩ := fastStep1Partial_step_sound hag hrun_ps hstep
      exact stepReachesSafe_of_oneStep hrun (hguard ρ ps s hag hrun hg) hprog hnext
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hstep
      cases hstep
  · have hrun_f : isRunningStatus ps.fs.status = false := Bool.eq_false_iff.mpr hrun_b
    simp only [hrun_f, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep
    subst hstep
    exact .done ⟨ρ, hag, keepsFrozen_refl s.mem⟩

/-- Soundness of `fastRunPowPartialGuardedStop` against `StepReachesSafe`. -/
theorem fastRunPowPartialGuardedStop_sound {guard : Arm64PartialFastState → Bool}
    {Safe : Arm64.State → Prop} {stopPc? : Option (BitVec 64)}
    (hguard : ∀ ρ' ps' s', ps'.Agrees ρ' s' → s'.status = .Running → guard ps' = true → Safe s') :
    ∀ {k : Nat} {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State},
      ps.Agrees ρ s →
      fastRunPowPartialGuardedStop guard stopPc? k ps = some ps' →
      StepReachesSafe Arm64.Program.pureMem Safe
        (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) s
  | 0, _, ps, ps', s, hag, hrun => by
    unfold fastRunPowPartialGuardedStop at hrun
    by_cases hstop : shouldStopPartial stopPc? ps = true
    · simp only [hstop, ↓reduceIte, Option.some.injEq] at hrun
      subst hrun
      exact .done ⟨_, hag, keepsFrozen_refl s.mem⟩
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at hrun
      exact fastStep1PartialGuarded_sound hag hguard hrun
  | k + 1, _, ps, ps', s, hag, hrun => by
    unfold fastRunPowPartialGuardedStop at hrun
    by_cases hstop : shouldStopPartial stopPc? ps = true
    · simp only [hstop, ↓reduceIte, Option.some.injEq] at hrun
      subst hrun
      exact .done ⟨_, hag, keepsFrozen_refl s.mem⟩
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at hrun
      cases h1 : fastRunPowPartialGuardedStop guard stopPc? k ps with
      | none => rw [h1] at hrun; cases hrun
      | some ps1 =>
        rw [h1] at hrun
        dsimp only at hrun
        have hr1 := fastRunPowPartialGuardedStop_sound (stopPc? := stopPc?) hguard hag h1
        by_cases hstop1 : shouldStopPartial stopPc? ps1 = true
        · simp only [hstop1, ↓reduceIte, Option.some.injEq] at hrun
          subst hrun
          exact hr1
        · simp only [hstop1, Bool.false_eq_true, ↓reduceIte] at hrun
          exact stepReachesSafe_bind hr1 fun s1 ⟨ρ1, hag1, hkf1⟩ =>
            stepReachesSafe_mono_post
              (fun s2 ⟨ρ2, hag2, hkf2⟩ => ⟨ρ2, hag2, keepsFrozen_trans hkf1 hkf2⟩)
              (fastRunPowPartialGuardedStop_sound (stopPc? := stopPc?) hguard hag1 hrun)

/-- Soundness of `fastRunPowPartialGuarded` against `StepReachesSafe`. -/
theorem fastRunPowPartialGuarded_sound {guard : Arm64PartialFastState → Bool}
    {Safe : Arm64.State → Prop} {k : Nat} {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hguard : ∀ ρ' ps' s', ps'.Agrees ρ' s' → s'.status = .Running → guard ps' = true → Safe s')
    (hrun : fastRunPowPartialGuarded guard k ps = some ps') :
    StepReachesSafe Arm64.Program.pureMem Safe
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) s :=
  fastRunPowPartialGuardedStop_sound (stopPc? := none) hguard hag hrun

private theorem fastRunStepsPowGuardedAux_sound {guard : Arm64PartialFastState → Bool}
    {Safe : Arm64.State → Prop} {stopPc? : Option (BitVec 64)}
    (hguard : ∀ ρ' ps' s', ps'.Agrees ρ' s' → s'.status = .Running → guard ps' = true → Safe s') :
    ∀ {bits pow rem : Nat} {ρ : Nat → BitVec 64}
      {ps ps' : Arm64PartialFastState} {s : Arm64.State},
      ps.Agrees ρ s →
      fastRunStepsPowGuardedAux guard stopPc? bits pow rem ps = some ps' →
      StepReachesSafe Arm64.Program.pureMem Safe
        (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) s
  | 0, _, _, _, _, _, s, hag, hrun => by
    unfold fastRunStepsPowGuardedAux at hrun
    injection hrun with hps'; subst hps'
    exact .done ⟨_, hag, keepsFrozen_refl s.mem⟩
  | bits + 1, pow, rem, ρ, ps, ps', s, hag, hrun => by
    unfold fastRunStepsPowGuardedAux at hrun
    by_cases hstop : (rem == 0 || shouldStopPartial stopPc? ps) = true
    · simp only [hstop, ↓reduceIte, Option.some.injEq] at hrun
      subst hrun
      exact .done ⟨ρ, hag, keepsFrozen_refl s.mem⟩
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at hrun
      by_cases hbit : ((rem &&& 1) == 1) = true
      · simp only [hbit, ↓reduceIte] at hrun
        cases h1 : fastRunPowPartialGuardedStop guard stopPc? pow ps with
        | none => rw [h1] at hrun; cases hrun
        | some ps1 =>
          rw [h1] at hrun
          dsimp only at hrun
          have hr1 := fastRunPowPartialGuardedStop_sound (stopPc? := stopPc?) hguard hag h1
          exact stepReachesSafe_bind hr1 fun s1 ⟨ρ1, hag1, hkf1⟩ =>
            stepReachesSafe_mono_post
              (fun s2 ⟨ρ2, hag2, hkf2⟩ => ⟨ρ2, hag2, keepsFrozen_trans hkf1 hkf2⟩)
              (fastRunStepsPowGuardedAux_sound (stopPc? := stopPc?) hguard hag1 hrun)
      · simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hrun
        exact fastRunStepsPowGuardedAux_sound (stopPc? := stopPc?) hguard hag hrun

/-- Soundness of `fastRunStepsPartialGuarded` against `StepReachesSafe`. -/
theorem fastRunStepsPartialGuarded_sound {guard : Arm64PartialFastState → Bool}
    {Safe : Arm64.State → Prop} {n : Nat} {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hguard : ∀ ρ' ps' s', ps'.Agrees ρ' s' → s'.status = .Running → guard ps' = true → Safe s')
    (hrun : fastRunStepsPartialGuarded guard n ps = some ps') :
    StepReachesSafe Arm64.Program.pureMem Safe
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) s :=
  fastRunStepsPowGuardedAux_sound (stopPc? := none) hguard hag hrun

/-- Soundness of `fastRunStepsUntilPcPartialGuarded` against `StepReachesSafe`. -/
theorem fastRunStepsUntilPcPartialGuarded_sound {guard : Arm64PartialFastState → Bool}
    {Safe : Arm64.State → Prop} {targetPc : BitVec 64} {n : Nat} {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hguard : ∀ ρ' ps' s', ps'.Agrees ρ' s' → s'.status = .Running → guard ps' = true → Safe s')
    (hrun : fastRunStepsUntilPcPartialGuarded guard targetPc n ps = some ps') :
    StepReachesSafe Arm64.Program.pureMem Safe
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) s :=
  fastRunStepsPowGuardedAux_sound (stopPc? := some targetPc) hguard hag hrun

/-- Soundness of `fastRunUntilPcPartialGuarded` against `StepReachesSafe`. -/
theorem fastRunUntilPcPartialGuarded_sound {guard : Arm64PartialFastState → Bool}
    {Safe : Arm64.State → Prop} {targetPc : BitVec 64} {maxLog2 : Nat}
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hguard : ∀ ρ' ps' s', ps'.Agrees ρ' s' → s'.status = .Running → guard ps' = true → Safe s')
    (hrun : fastRunUntilPcPartialGuarded guard targetPc maxLog2 ps = some ps') :
    StepReachesSafe Arm64.Program.pureMem Safe
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s'.status = .Running ∧ s'.pc = targetPc ∧
        s.mem.KeepsFrozen s'.mem) s := by
  unfold fastRunUntilPcPartialGuarded at hrun
  cases hp : fastRunPowPartialGuardedStop guard (some targetPc) maxLog2 ps with
  | none => rw [hp] at hrun; cases hrun
  | some ps1 =>
    rw [hp] at hrun
    dsimp only at hrun
    by_cases hok : (isRunningStatus ps1.fs.status && ps1.fs.pc == targetPc) = true
    · simp only [hok, ↓reduceIte, Option.some.injEq] at hrun
      subst hrun
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨hrun_st, hpc_eq⟩ := hok
      have hst_eq : ps1.fs.status = .Running := (isRunningStatus_eq_true_iff_local _).mp hrun_st
      refine stepReachesSafe_mono_post ?_
        (fastRunPowPartialGuardedStop_sound (stopPc? := some targetPc) hguard hag hp)
      intro s' ⟨ρ', hag', hkf⟩
      exact ⟨ρ', hag', hag'.status.trans hst_eq, hag'.pc.trans hpc_eq, hkf⟩
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hrun; cases hrun

/-- Soundness of `fastRunUntilExitPartialGuarded` against `StepReachesSafe`. -/
theorem fastRunUntilExitPartialGuarded_sound {guard : Arm64PartialFastState → Bool}
    {Safe : Arm64.State → Prop} {maxLog2 : Nat}
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hguard : ∀ ρ' ps' s', ps'.Agrees ρ' s' → s'.status = .Running → guard ps' = true → Safe s')
    (hrun : fastRunUntilExitPartialGuarded guard maxLog2 ps = some ps') :
    StepReachesSafe Arm64.Program.pureMem Safe
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s'.status ≠ .Running ∧
        s.mem.KeepsFrozen s'.mem) s := by
  unfold fastRunUntilExitPartialGuarded at hrun
  cases hp : fastRunPowPartialGuardedStop guard none maxLog2 ps with
  | none => rw [hp] at hrun; cases hrun
  | some ps1 =>
    rw [hp] at hrun
    dsimp only at hrun
    by_cases hok : (!isRunningStatus ps1.fs.status) = true
    · simp only [hok, ↓reduceIte, Option.some.injEq] at hrun
      subst hrun
      have hne : ps1.fs.status ≠ .Running := by
        intro heq; rw [heq] at hok; cases hok
      refine stepReachesSafe_mono_post ?_
        (fastRunPowPartialGuardedStop_sound (stopPc? := none) hguard hag hp)
      intro s' ⟨ρ', hag', hkf⟩
      exact ⟨ρ', hag', by rwa [hag'.status], hkf⟩
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hrun; cases hrun

/-- Guard predicate asserting that `ps.fs.pc` is not in `badPcs`. -/
@[expose] def guardAvoidPcs (badPcs : List (BitVec 64)) (ps : Arm64PartialFastState) : Bool :=
  badPcs.all fun bad => ps.fs.pc != bad

/-- Soundness of `guardAvoidPcs`: whenever `guardAvoidPcs badPcs ps = true` and `ps.Agrees ρ s`,
    `s.pc` differs from every address in `badPcs`. -/
theorem guardAvoidPcs_sound {badPcs : List (BitVec 64)} {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State}
    (hguard : guardAvoidPcs badPcs ps = true)
    (hag : ps.Agrees ρ s) :
    ∀ bad ∈ badPcs, s.pc ≠ bad := by
  unfold guardAvoidPcs at hguard
  rw [List.all_eq_true] at hguard
  intro bad hmem
  have hne : ps.fs.pc ≠ bad := by
    have hb := hguard bad hmem
    simpa [bne_iff_ne] using hb
  rwa [hag.pc]

/-! ### `DecCache`-Stripping Chunk Runners -/

/-- Execute up to `2 ^ k` steps and clear `decCache` on the returned checkpoint so inter-module
    checkpoints never serialize cached decoded instructions. -/
@[expose] def fastRunChunkPartial (k : Nat) (ps : Arm64PartialFastState) :
    Option Arm64PartialFastState :=
  (fastRunPowPartial none k ps).map (·.setDecCache DecCache.empty)

/-- Execute up to `n` steps and clear `decCache` on the returned checkpoint. -/
@[expose] def fastRunExactPartial (n : Nat) (ps : Arm64PartialFastState) :
    Option Arm64PartialFastState :=
  (fastRunStepsPartial n ps).map (·.setDecCache DecCache.empty)

/-- Execute up to `2 ^ k` guarded steps and clear `decCache` on the returned checkpoint. -/
@[expose] def fastRunChunkPartialGuarded (guard : Arm64PartialFastState → Bool)
    (k : Nat) (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  (fastRunPowPartialGuarded guard k ps).map (·.setDecCache DecCache.empty)

/-- Execute up to `n` guarded steps and clear `decCache` on the returned checkpoint. -/
@[expose] def fastRunExactPartialGuarded (guard : Arm64PartialFastState → Bool)
    (n : Nat) (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  (fastRunStepsPartialGuarded guard n ps).map (·.setDecCache DecCache.empty)

/-- Guarded soundness of `fastRunChunkPartial`: preserves `Agrees`, `KeepsFrozen`,
    `guardedStatic`, `GuardedStaticMapped`, and `GuardedPreserved`. -/
theorem fastRunChunkPartial_guarded_sound {k : Nat} {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : fastRunChunkPartial k ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem)) s := by
  unfold fastRunChunkPartial at hrun
  cases hp : fastRunPowPartial none k ps with
  | none => rw [hp] at hrun; cases hrun
  | some ps1 =>
    rw [hp] at hrun
    simp only [Option.map_some, Option.some.injEq] at hrun
    subst hrun
    refine stepReaches_mono ?_ (fastRunPowPartial_guarded_sound hag hp)
    intro s' ⟨ρ', hag', hkf, hgs', hg'⟩
    refine ⟨ρ', Arm64PartialFastState.setDecCache_agrees hag' (DecCache.inv_empty _), hkf, hgs',
      fun hgm => ?_⟩
    obtain ⟨hgm1, hgp1⟩ := hg' hgm
    exact ⟨guardedStaticMapped_of_same_perm rfl
      (fun _ _ hm => by simpa [Arm64PartialFastState.setDecCache, Arm64FastState.withDecCache] using hm)
      hgm1, hgp1⟩

/-- Soundness of `fastRunChunkPartial`. -/
theorem fastRunChunkPartial_sound {k : Nat} {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : fastRunChunkPartial k ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) s :=
  stepReaches_mono
    (fun _ ⟨ρ', hag', hkf, _, _⟩ => ⟨ρ', hag', hkf⟩)
    (fastRunChunkPartial_guarded_sound hag hrun)

/-- Guarded soundness of `fastRunExactPartial`: preserves `Agrees`, `KeepsFrozen`,
    `guardedStatic`, `GuardedStaticMapped`, and `GuardedPreserved`. -/
theorem fastRunExactPartial_guarded_sound {n : Nat} {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : fastRunExactPartial n ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem)) s := by
  unfold fastRunExactPartial at hrun
  cases hp : fastRunStepsPartial n ps with
  | none => rw [hp] at hrun; cases hrun
  | some ps1 =>
    rw [hp] at hrun
    simp only [Option.map_some, Option.some.injEq] at hrun
    subst hrun
    refine stepReaches_mono ?_ (fastRunStepsPartial_guarded_sound hag hp)
    intro s' ⟨ρ', hag', hkf, hgs', hg'⟩
    refine ⟨ρ', Arm64PartialFastState.setDecCache_agrees hag' (DecCache.inv_empty _), hkf, hgs',
      fun hgm => ?_⟩
    obtain ⟨hgm1, hgp1⟩ := hg' hgm
    exact ⟨guardedStaticMapped_of_same_perm rfl
      (fun _ _ hm => by simpa [Arm64PartialFastState.setDecCache, Arm64FastState.withDecCache] using hm)
      hgm1, hgp1⟩

/-- Soundness of `fastRunExactPartial`. -/
theorem fastRunExactPartial_sound {n : Nat} {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : fastRunExactPartial n ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) s :=
  stepReaches_mono
    (fun _ ⟨ρ', hag', hkf, _, _⟩ => ⟨ρ', hag', hkf⟩)
    (fastRunExactPartial_guarded_sound hag hrun)

/-- Soundness of `fastRunChunkPartialGuarded`. -/
theorem fastRunChunkPartialGuarded_sound {guard : Arm64PartialFastState → Bool}
    {Safe : Arm64.State → Prop} {k : Nat} {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hguard : ∀ ρ' ps' s', ps'.Agrees ρ' s' → s'.status = .Running → guard ps' = true → Safe s')
    (hrun : fastRunChunkPartialGuarded guard k ps = some ps') :
    StepReachesSafe Arm64.Program.pureMem Safe
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) s := by
  unfold fastRunChunkPartialGuarded at hrun
  cases hp : fastRunPowPartialGuarded guard k ps with
  | none => rw [hp] at hrun; cases hrun
  | some ps1 =>
    rw [hp] at hrun
    simp only [Option.map_some, Option.some.injEq] at hrun
    subst hrun
    refine stepReachesSafe_mono_post ?_ (fastRunPowPartialGuarded_sound hag hguard hp)
    intro s' ⟨ρ', hag', hkf⟩
    exact ⟨ρ', Arm64PartialFastState.setDecCache_agrees hag' (DecCache.inv_empty _), hkf⟩

/-- Soundness of `fastRunExactPartialGuarded`. -/
theorem fastRunExactPartialGuarded_sound {guard : Arm64PartialFastState → Bool}
    {Safe : Arm64.State → Prop} {n : Nat} {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hguard : ∀ ρ' ps' s', ps'.Agrees ρ' s' → s'.status = .Running → guard ps' = true → Safe s')
    (hrun : fastRunExactPartialGuarded guard n ps = some ps') :
    StepReachesSafe Arm64.Program.pureMem Safe
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) s := by
  unfold fastRunExactPartialGuarded at hrun
  cases hp : fastRunStepsPartialGuarded guard n ps with
  | none => rw [hp] at hrun; cases hrun
  | some ps1 =>
    rw [hp] at hrun
    simp only [Option.map_some, Option.some.injEq] at hrun
    subst hrun
    refine stepReachesSafe_mono_post ?_ (fastRunStepsPartialGuarded_sound hag hguard hp)
    intro s' ⟨ρ', hag', hkf⟩
    exact ⟨ρ', Arm64PartialFastState.setDecCache_agrees hag' (DecCache.inv_empty _), hkf⟩

/-! ## 3. Zero-Overhead `DecCache`-Based Frozen PC Avoidance -/

/-- Frozen-only instruction fetch and decode: identical to `fastFetchDecode` except that it rejects
    uncached non-frozen executable memory (`fastRead32Exec? = none`), guaranteeing that every
    fetched `pc` is recorded in `ps1.fs.decCache`. -/
@[expose] def fastFetchDecodeFrozen (ps : Arm64PartialFastState) :
    Option (Arm64.Instr × Arm64PartialFastState) :=
  let pc := ps.fs.pc
  Option.casesOn (motive := fun _ => Option (Arm64.Instr × Arm64PartialFastState))
    (ps.fs.decCache.get? pc)
    (if (pc.toNat &&& 3) == 0 && decide (pc.toNat + 4 ≤ Arm64.USER_VA_LIMIT) &&
        ps.memTags.isRangeAllConc pc 4 then
      Option.casesOn (motive := fun _ => Option (Arm64.Instr × Arm64PartialFastState))
        (ps.fs.mem.fastRead32Exec? pc)
        none
        fun w =>
          Option.casesOn (motive := fun _ => Option (Arm64.Instr × Arm64PartialFastState))
            (Arm64.decode w)
            none
            fun inst => some (inst, ps.setDecCache (ps.fs.decCache.set pc inst))
    else none)
    fun inst => some (inst, ps)

private theorem bv64_and3_eq_zero_of_and3_beq_zero {pc : BitVec 64}
    (h : ((pc.toNat &&& 3) == 0) = true) : pc &&& 3#64 = 0#64 := by
  rw [beq_iff_eq, Nat.and_two_pow_sub_one_eq_mod pc.toNat 2] at h
  exact (bv64_and3_eq_zero_iff pc).mpr h

/-- Every successful `fastFetchDecodeFrozen` is also a valid `fastFetchDecode`. -/
theorem fastFetchDecodeFrozen_implies_fastFetchDecode {ps ps1 : Arm64PartialFastState}
    {inst : Arm64.Instr}
    (hfetch : fastFetchDecodeFrozen ps = some (inst, ps1)) :
    fastFetchDecode ps = some (inst, ps1) := by
  unfold fastFetchDecodeFrozen at hfetch
  unfold fastFetchDecode
  dsimp only at hfetch ⊢
  cases hget : ps.fs.decCache.get? ps.fs.pc with
  | some cached =>
    rw [hget] at hfetch
    exact hfetch
  | none =>
    rw [hget] at hfetch
    dsimp only at hfetch ⊢
    by_cases hchk : (((ps.fs.pc.toNat &&& 3) == 0 &&
        decide (ps.fs.pc.toNat + 4 ≤ Arm64.USER_VA_LIMIT) &&
        ps.memTags.isRangeAllConc ps.fs.pc 4)) = true
    · simp only [hchk, ↓reduceIte] at hfetch ⊢
      cases hfr : ps.fs.mem.fastRead32Exec? ps.fs.pc with
      | none => rw [hfr] at hfetch; cases hfetch
      | some w =>
        rw [hfr] at hfetch
        exact hfetch
    · simp only [hchk, Bool.false_eq_true, ↓reduceIte] at hfetch
      cases hfetch

/-- Cache recording and monotonicity of `fastFetchDecodeFrozen`: `ps.fs.pc` is guaranteed present
    in `ps1.fs.decCache`, and any address absent from `ps1.fs.decCache` was absent from
    `ps.fs.decCache` and differs from `ps.fs.pc`. -/
theorem fastFetchDecodeFrozen_cache {ps ps1 : Arm64PartialFastState} {inst : Arm64.Instr}
    (hfetch : fastFetchDecodeFrozen ps = some (inst, ps1)) :
    ps1.fs.decCache.get? ps.fs.pc = some inst ∧
    ∀ va, (ps1.fs.decCache.get? va).isNone = true →
      (ps.fs.decCache.get? va).isNone = true ∧ va ≠ ps.fs.pc := by
  unfold fastFetchDecodeFrozen at hfetch
  dsimp only at hfetch
  cases hget : ps.fs.decCache.get? ps.fs.pc with
  | some cached =>
    rw [hget] at hfetch
    injection hfetch with hpair
    injection hpair with hinst hps1
    subst hinst hps1
    refine ⟨hget, fun va hnone => ⟨hnone, fun heq => ?_⟩⟩
    rw [heq, hget] at hnone
    cases hnone
  | none =>
    rw [hget] at hfetch
    dsimp only at hfetch
    by_cases hchk : (((ps.fs.pc.toNat &&& 3) == 0 &&
        decide (ps.fs.pc.toNat + 4 ≤ Arm64.USER_VA_LIMIT) &&
        ps.memTags.isRangeAllConc ps.fs.pc 4)) = true
    · simp only [hchk, ↓reduceIte] at hfetch
      simp only [Bool.and_eq_true] at hchk
      have halign : ps.fs.pc &&& 3#64 = 0#64 := bv64_and3_eq_zero_of_and3_beq_zero hchk.1.1
      cases hfr : ps.fs.mem.fastRead32Exec? ps.fs.pc with
      | none => rw [hfr] at hfetch; cases hfetch
      | some w =>
        rw [hfr] at hfetch
        dsimp only at hfetch
        cases hdec : Arm64.decode w with
        | none => rw [hdec] at hfetch; cases hfetch
        | some decInst =>
          rw [hdec] at hfetch
          injection hfetch with hpair
          injection hpair with hinst hps1
          subst hinst hps1
          have hdc : (ps.setDecCache (ps.fs.decCache.set ps.fs.pc decInst)).fs.decCache =
              ps.fs.decCache.set ps.fs.pc decInst := by
            simp [Arm64PartialFastState.setDecCache, Arm64FastState.withDecCache]
          refine ⟨by rw [hdc]; exact DecCache.get?_set_eq _ halign decInst, fun va hnone => ?_⟩
          rw [hdc] at hnone
          have hne : va ≠ ps.fs.pc := by
            intro heq
            rw [heq, DecCache.get?_set_eq _ halign decInst] at hnone
            cases hnone
          rw [DecCache.get?_set_ne _ hne decInst] at hnone
          exact ⟨hnone, hne⟩
    · simp only [hchk, Bool.false_eq_true, ↓reduceIte] at hfetch
      cases hfetch

/-- Frozen single-step partial dispatcher: fetches via `fastFetchDecodeFrozen` so every executed PC
    is guaranteed present in `decCache`, executes `SVC #0` or non-`SVC` normally, and pins the
    post-step `decCache` to `ps1.fs.decCache` ($O(1)$ record update) for uniform cache monotonicity. -/
@[expose] def fastStep1PartialFrozen (ps : Arm64PartialFastState) :
    Option Arm64PartialFastState :=
  if !isRunningStatus ps.fs.status then some ps
  else
    optBind (fastFetchDecodeFrozen ps) fun pair =>
      let inst := pair.1
      let ps1 := pair.2
      forceOptHot
        (optBind
          (if instIsSvc0 inst then fastExecSyscallPartial ps1
           else evalNonSvcPartial ps1 inst)
          fun ps' => some (ps'.setDecCache ps1.fs.decCache))

/-- Balanced binary-tree frozen multi-step runner executing up to `2 ^ k` steps via
    `fastStep1PartialFrozen` (zero per-step PC-avoidance overhead). -/
@[expose] def fastRunPowPartialFrozen (stopPc? : Option (BitVec 64)) :
    Nat → Arm64PartialFastState → Option Arm64PartialFastState
  | 0, ps =>
    if shouldStopPartial stopPc? ps then some ps
    else fastStep1PartialFrozen ps
  | k + 1, ps =>
    if shouldStopPartial stopPc? ps then some ps
    else
      Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
        (fastRunPowPartialFrozen stopPc? k ps)
        none
        fun ps1 =>
          if shouldStopPartial stopPc? ps1 then some ps1
          else fastRunPowPartialFrozen stopPc? k ps1

/-- Structurally recursive binary-decomposition frozen step runner helper. -/
@[expose] def fastRunStepsPowFrozenAux (stopPc? : Option (BitVec 64)) :
    Nat → Nat → Nat → Arm64PartialFastState → Option Arm64PartialFastState
  | 0, _, _, ps => some ps
  | bits + 1, pow, rem, ps =>
    if rem == 0 || shouldStopPartial stopPc? ps then some ps
    else
      let psOpt :=
        if (rem &&& 1) == 1 then fastRunPowPartialFrozen stopPc? pow ps
        else some ps
      Option.casesOn (motive := fun _ => Option Arm64PartialFastState) psOpt
        none
        fun ps1 => fastRunStepsPowFrozenAux stopPc? bits (pow + 1) (rem >>> 1) ps1

/-- Execute up to `n` frozen steps (`n < 2 ^ 64`) via balanced power-of-two blocks. -/
@[expose] def fastRunStepsPartialFrozen (n : Nat) (ps : Arm64PartialFastState) :
    Option Arm64PartialFastState :=
  fastRunStepsPowFrozenAux none 64 0 n ps

/-- Run up to `2 ^ maxLog2` frozen steps stopping at `targetPc`. -/
@[expose] def fastRunUntilPcPartialFrozen (targetPc : BitVec 64) (maxLog2 : Nat)
    (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
    (fastRunPowPartialFrozen (some targetPc) maxLog2 ps)
    none
    fun ps' =>
      if isRunningStatus ps'.fs.status && ps'.fs.pc == targetPc then some ps' else none

/-- Run up to `2 ^ maxLog2` frozen steps until the process stops running. -/
@[expose] def fastRunUntilExitPartialFrozen (maxLog2 : Nat)
    (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
    (fastRunPowPartialFrozen none maxLog2 ps)
    none
    fun ps' =>
      if !isRunningStatus ps'.fs.status then some ps' else none

/-- Post-chunk `DecCache` check verifying that none of `badPcs` were fetched/decoded during the
    frozen chunk. -/
@[expose] def checkDecCacheAvoidPcs (badPcs : List (BitVec 64))
    (ps : Arm64PartialFastState) : Bool :=
  badPcs.all fun va => (ps.fs.decCache.get? va).isNone

/-- Backwards monotonicity of `DecCache` absence across `fastStep1PartialFrozen`. -/
theorem fastStep1PartialFrozen_decCache_mono {ps ps' : Arm64PartialFastState}
    (hstep : fastStep1PartialFrozen ps = some ps') :
    ∀ va, (ps'.fs.decCache.get? va).isNone = true → (ps.fs.decCache.get? va).isNone = true := by
  unfold fastStep1PartialFrozen at hstep
  by_cases hrun_b : isRunningStatus ps.fs.status = true
  · simp only [hrun_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
    cases hfd : fastFetchDecodeFrozen ps with
    | none => rw [hfd] at hstep; cases hstep
    | some pair =>
      rcases pair with ⟨inst, ps1⟩
      rw [hfd] at hstep
      simp only [optBind, forceOptHot_eq] at hstep
      cases hinner : (if instIsSvc0 inst then fastExecSyscallPartial ps1 else evalNonSvcPartial ps1 inst) with
      | none => rw [hinner] at hstep; cases hstep
      | some ps2 =>
        rw [hinner] at hstep
        simp only [Option.some.injEq] at hstep
        subst hstep
        have hdc : (ps2.setDecCache ps1.fs.decCache).fs.decCache = ps1.fs.decCache := by
          simp [Arm64PartialFastState.setDecCache, Arm64FastState.withDecCache]
        intro va hnone
        rw [hdc] at hnone
        exact ((fastFetchDecodeFrozen_cache hfd).2 va hnone).1
  · have hrun_f : isRunningStatus ps.fs.status = false := Bool.eq_false_iff.mpr hrun_b
    simp only [hrun_f, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep
    subst hstep
    intro _ hnone; exact hnone

/-- Backwards monotonicity of `DecCache` absence across `fastRunPowPartialFrozen`. -/
theorem fastRunPowPartialFrozen_decCache_mono {stopPc? : Option (BitVec 64)} :
    ∀ {k : Nat} {ps ps' : Arm64PartialFastState},
      fastRunPowPartialFrozen stopPc? k ps = some ps' →
      ∀ va, (ps'.fs.decCache.get? va).isNone = true → (ps.fs.decCache.get? va).isNone = true
  | 0, ps, ps', hrun => by
    unfold fastRunPowPartialFrozen at hrun
    by_cases hstop : shouldStopPartial stopPc? ps = true
    · simp only [hstop, ↓reduceIte, Option.some.injEq] at hrun
      subst hrun; exact fun _ h => h
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at hrun
      exact fastStep1PartialFrozen_decCache_mono hrun
  | k + 1, ps, ps', hrun => by
    unfold fastRunPowPartialFrozen at hrun
    by_cases hstop : shouldStopPartial stopPc? ps = true
    · simp only [hstop, ↓reduceIte, Option.some.injEq] at hrun
      subst hrun; exact fun _ h => h
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at hrun
      cases h1 : fastRunPowPartialFrozen stopPc? k ps with
      | none => rw [h1] at hrun; cases hrun
      | some ps1 =>
        rw [h1] at hrun
        dsimp only at hrun
        by_cases hstop1 : shouldStopPartial stopPc? ps1 = true
        · simp only [hstop1, ↓reduceIte, Option.some.injEq] at hrun
          subst hrun
          exact fastRunPowPartialFrozen_decCache_mono (stopPc? := stopPc?) h1
        · simp only [hstop1, Bool.false_eq_true, ↓reduceIte] at hrun
          intro va hnone
          exact fastRunPowPartialFrozen_decCache_mono (stopPc? := stopPc?) h1 va
            (fastRunPowPartialFrozen_decCache_mono (stopPc? := stopPc?) hrun va hnone)

private theorem fastRunStepsPowFrozenAux_decCache_mono {stopPc? : Option (BitVec 64)} :
    ∀ {bits pow rem : Nat} {ps ps' : Arm64PartialFastState},
      fastRunStepsPowFrozenAux stopPc? bits pow rem ps = some ps' →
      ∀ va, (ps'.fs.decCache.get? va).isNone = true → (ps.fs.decCache.get? va).isNone = true
  | 0, _, _, _, _, hrun => by
    unfold fastRunStepsPowFrozenAux at hrun
    injection hrun with h; subst h
    exact fun _ hnone => hnone
  | bits + 1, pow, rem, ps, ps', hrun => by
    unfold fastRunStepsPowFrozenAux at hrun
    by_cases hstop : (rem == 0 || shouldStopPartial stopPc? ps) = true
    · simp only [hstop, ↓reduceIte, Option.some.injEq] at hrun
      subst hrun; exact fun _ h => h
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at hrun
      by_cases hbit : ((rem &&& 1) == 1) = true
      · simp only [hbit, ↓reduceIte] at hrun
        cases h1 : fastRunPowPartialFrozen stopPc? pow ps with
        | none => rw [h1] at hrun; cases hrun
        | some ps1 =>
          rw [h1] at hrun
          dsimp only at hrun
          intro va hnone
          exact fastRunPowPartialFrozen_decCache_mono (stopPc? := stopPc?) h1 va
            (fastRunStepsPowFrozenAux_decCache_mono (stopPc? := stopPc?) hrun va hnone)
      · simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hrun
        exact fastRunStepsPowFrozenAux_decCache_mono (stopPc? := stopPc?) hrun

/-- Soundness of `fastStep1PartialFrozen`: any address `va` absent from `ps'.fs.decCache` was
    never executed at `s.pc`, yielding `StepReachesSafe` with zero per-step checks. -/
theorem fastStep1PartialFrozen_sound {Avoid : BitVec 64 → Prop}
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hstep : fastStep1PartialFrozen ps = some ps')
    (hcache : ∀ va, Avoid va → (ps'.fs.decCache.get? va).isNone = true) :
    StepReachesSafe Arm64.Program.pureMem (fun u => ∀ va, Avoid va → u.pc ≠ va)
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) s := by
  unfold fastStep1PartialFrozen at hstep
  by_cases hrun_b : isRunningStatus ps.fs.status = true
  · simp only [hrun_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
    cases hfd : fastFetchDecodeFrozen ps with
    | none => rw [hfd] at hstep; cases hstep
    | some pair =>
      rcases pair with ⟨inst, ps1⟩
      rw [hfd] at hstep
      simp only [optBind, forceOptHot_eq] at hstep
      obtain ⟨hfetch, hag1⟩ := fastFetchDecode_sound hag (fastFetchDecodeFrozen_implies_fastFetchDecode hfd)
      have hcache1 := fastFetchDecodeFrozen_cache hfd
      cases hinner : (if instIsSvc0 inst then fastExecSyscallPartial ps1 else evalNonSvcPartial ps1 inst) with
      | none => rw [hinner] at hstep; cases hstep
      | some ps2 =>
        rw [hinner] at hstep
        simp only [Option.some.injEq] at hstep
        subst hstep
        have hdc : (ps2.setDecCache ps1.fs.decCache).fs.decCache = ps1.fs.decCache := by
          simp [Arm64PartialFastState.setDecCache, Arm64FastState.withDecCache]
        have hsafe : ∀ va, Avoid va → s.pc ≠ va := by
          intro va hva
          have hnone : (ps1.fs.decCache.get? va).isNone = true := by
            have := hcache va hva
            rwa [hdc] at this
          have hne := (hcache1.2 va hnone).2
          rw [hag.pc]
          exact fun heq => hne heq.symm
        by_cases hsvc : instIsSvc0 inst = true
        · simp only [hsvc, ↓reduceIte] at hinner
          have hinst_svc : inst = .system false 0#16 := (instIsSvc0_eq_true_iff inst).mp hsvc
          subst hinst_svc
          obtain ⟨hrun, hprog, hnext⟩ := fastExecSyscallPartial_step_sound hag1 hfetch hinner
          refine stepReachesSafe_of_oneStep hrun hsafe hprog fun s' hs' => ?_
          obtain ⟨ρ', hag2, hkf⟩ := hnext s' hs'
          exact ⟨ρ', Arm64PartialFastState.setDecCache_agrees hag2
            (DecCache.inv_of_keepsFrozen hkf hag1.decCacheInv), hkf⟩
        · simp only [hsvc, Bool.false_eq_true, ↓reduceIte] at hinner
          obtain ⟨hag2, hkf, hne⟩ := evalNonSvcPartial_sound hag1 hinner
          have hrun : s.status = .Running :=
            hag.status.trans ((isRunningStatus_eq_true_iff_local _).mp hrun_b)
          refine stepReachesSafe_of_oneStep hrun hsafe
            ⟨Arm64.execInstPure inst s, Arm64.Step.exec hrun hfetch hne⟩ fun s' hs' => ?_
          rw [step_det_of_non_svc_local hfetch hne hs']
          exact ⟨ρ, Arm64PartialFastState.setDecCache_agrees hag2
            (DecCache.inv_of_keepsFrozen hkf hag1.decCacheInv), hkf⟩
  · have hrun_f : isRunningStatus ps.fs.status = false := Bool.eq_false_iff.mpr hrun_b
    simp only [hrun_f, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep
    subst hstep
    exact .done ⟨ρ, hag, keepsFrozen_refl s.mem⟩

/-- Soundness of `fastRunPowPartialFrozen`: checking absence from the final `decCache` once
    certifies `StepReachesSafe` PC avoidance across every step of the `2 ^ k`-step tree. -/
theorem fastRunPowPartialFrozen_sound {Avoid : BitVec 64 → Prop} {stopPc? : Option (BitVec 64)} :
    ∀ {k : Nat} {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State},
      ps.Agrees ρ s →
      fastRunPowPartialFrozen stopPc? k ps = some ps' →
      (∀ va, Avoid va → (ps'.fs.decCache.get? va).isNone = true) →
      StepReachesSafe Arm64.Program.pureMem (fun u => ∀ va, Avoid va → u.pc ≠ va)
        (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) s
  | 0, _, ps, ps', s, hag, hrun, hcache => by
    unfold fastRunPowPartialFrozen at hrun
    by_cases hstop : shouldStopPartial stopPc? ps = true
    · simp only [hstop, ↓reduceIte, Option.some.injEq] at hrun
      subst hrun
      exact .done ⟨_, hag, keepsFrozen_refl s.mem⟩
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at hrun
      exact fastStep1PartialFrozen_sound hag hrun hcache
  | k + 1, _, ps, ps', s, hag, hrun, hcache => by
    unfold fastRunPowPartialFrozen at hrun
    by_cases hstop : shouldStopPartial stopPc? ps = true
    · simp only [hstop, ↓reduceIte, Option.some.injEq] at hrun
      subst hrun
      exact .done ⟨_, hag, keepsFrozen_refl s.mem⟩
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at hrun
      cases h1 : fastRunPowPartialFrozen stopPc? k ps with
      | none => rw [h1] at hrun; cases hrun
      | some ps1 =>
        rw [h1] at hrun
        dsimp only at hrun
        by_cases hstop1 : shouldStopPartial stopPc? ps1 = true
        · simp only [hstop1, ↓reduceIte, Option.some.injEq] at hrun
          subst hrun
          exact fastRunPowPartialFrozen_sound (stopPc? := stopPc?) hag h1 hcache
        · simp only [hstop1, Bool.false_eq_true, ↓reduceIte] at hrun
          have hcache1 : ∀ va, Avoid va → (ps1.fs.decCache.get? va).isNone = true :=
            fun va hva => fastRunPowPartialFrozen_decCache_mono (stopPc? := stopPc?) hrun va
              (hcache va hva)
          have hr1 := fastRunPowPartialFrozen_sound (stopPc? := stopPc?) hag h1 hcache1
          exact stepReachesSafe_bind hr1 fun s1 ⟨ρ1, hag1, hkf1⟩ =>
            stepReachesSafe_mono_post
              (fun s2 ⟨ρ2, hag2, hkf2⟩ => ⟨ρ2, hag2, keepsFrozen_trans hkf1 hkf2⟩)
              (fastRunPowPartialFrozen_sound (stopPc? := stopPc?) hag1 hrun hcache)

private theorem fastRunStepsPowFrozenAux_sound {Avoid : BitVec 64 → Prop}
    {stopPc? : Option (BitVec 64)} :
    ∀ {bits pow rem : Nat} {ρ : Nat → BitVec 64}
      {ps ps' : Arm64PartialFastState} {s : Arm64.State},
      ps.Agrees ρ s →
      fastRunStepsPowFrozenAux stopPc? bits pow rem ps = some ps' →
      (∀ va, Avoid va → (ps'.fs.decCache.get? va).isNone = true) →
      StepReachesSafe Arm64.Program.pureMem (fun u => ∀ va, Avoid va → u.pc ≠ va)
        (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) s
  | 0, _, _, _, _, _, s, hag, hrun, _ => by
    unfold fastRunStepsPowFrozenAux at hrun
    injection hrun with hps'; subst hps'
    exact .done ⟨_, hag, keepsFrozen_refl s.mem⟩
  | bits + 1, pow, rem, ρ, ps, ps', s, hag, hrun, hcache => by
    unfold fastRunStepsPowFrozenAux at hrun
    by_cases hstop : (rem == 0 || shouldStopPartial stopPc? ps) = true
    · simp only [hstop, ↓reduceIte, Option.some.injEq] at hrun
      subst hrun
      exact .done ⟨ρ, hag, keepsFrozen_refl s.mem⟩
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at hrun
      by_cases hbit : ((rem &&& 1) == 1) = true
      · simp only [hbit, ↓reduceIte] at hrun
        cases h1 : fastRunPowPartialFrozen stopPc? pow ps with
        | none => rw [h1] at hrun; cases hrun
        | some ps1 =>
          rw [h1] at hrun
          dsimp only at hrun
          have hcache1 : ∀ va, Avoid va → (ps1.fs.decCache.get? va).isNone = true :=
            fun va hva => fastRunStepsPowFrozenAux_decCache_mono (stopPc? := stopPc?) hrun va
              (hcache va hva)
          have hr1 := fastRunPowPartialFrozen_sound (stopPc? := stopPc?) hag h1 hcache1
          exact stepReachesSafe_bind hr1 fun s1 ⟨ρ1, hag1, hkf1⟩ =>
            stepReachesSafe_mono_post
              (fun s2 ⟨ρ2, hag2, hkf2⟩ => ⟨ρ2, hag2, keepsFrozen_trans hkf1 hkf2⟩)
              (fastRunStepsPowFrozenAux_sound (stopPc? := stopPc?) hag1 hrun hcache)
      · simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hrun
        exact fastRunStepsPowFrozenAux_sound (stopPc? := stopPc?) hag hrun hcache

/-- Soundness of `fastRunStepsPartialFrozen` against `StepReachesSafe` PC avoidance. -/
theorem fastRunStepsPartialFrozen_sound {Avoid : BitVec 64 → Prop} {n : Nat}
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : fastRunStepsPartialFrozen n ps = some ps')
    (hcache : ∀ va, Avoid va → (ps'.fs.decCache.get? va).isNone = true) :
    StepReachesSafe Arm64.Program.pureMem (fun u => ∀ va, Avoid va → u.pc ≠ va)
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) s :=
  fastRunStepsPowFrozenAux_sound (stopPc? := none) hag hrun hcache

/-- Soundness of `fastRunPowPartialFrozen` with `checkDecCacheAvoidPcs` on a list `badPcs`. -/
theorem fastRunPowPartialFrozen_avoidPcs_sound {badPcs : List (BitVec 64)}
    {stopPc? : Option (BitVec 64)} {k : Nat} {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : fastRunPowPartialFrozen stopPc? k (ps.setDecCache DecCache.empty) = some ps')
    (hchk : checkDecCacheAvoidPcs badPcs ps' = true) :
    StepReachesSafe Arm64.Program.pureMem (fun u => ∀ va ∈ badPcs, u.pc ≠ va)
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) s := by
  have hag0 := Arm64PartialFastState.setDecCache_agrees hag (DecCache.inv_empty _)
  have hcache : ∀ va, va ∈ badPcs → (ps'.fs.decCache.get? va).isNone = true := by
    unfold checkDecCacheAvoidPcs at hchk
    exact List.all_eq_true.mp hchk
  exact fastRunPowPartialFrozen_sound (Avoid := (· ∈ badPcs)) hag0 hrun hcache

/-- Soundness of `fastRunStepsPartialFrozen` with `checkDecCacheAvoidPcs` on a list `badPcs`. -/
theorem fastRunStepsPartialFrozen_avoidPcs_sound {badPcs : List (BitVec 64)}
    {n : Nat} {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : fastRunStepsPartialFrozen n (ps.setDecCache DecCache.empty) = some ps')
    (hchk : checkDecCacheAvoidPcs badPcs ps' = true) :
    StepReachesSafe Arm64.Program.pureMem (fun u => ∀ va ∈ badPcs, u.pc ≠ va)
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) s := by
  have hag0 := Arm64PartialFastState.setDecCache_agrees hag (DecCache.inv_empty _)
  have hcache : ∀ va, va ∈ badPcs → (ps'.fs.decCache.get? va).isNone = true := by
    unfold checkDecCacheAvoidPcs at hchk
    exact List.all_eq_true.mp hchk
  exact fastRunStepsPartialFrozen_sound (Avoid := (· ∈ badPcs)) hag0 hrun hcache

/-- Zero-overhead `2 ^ k`-step frozen chunk runner: resets `decCache`, runs
    `fastRunPowPartialFrozen`, verifies `checkDecCacheAvoidPcs badPcs` once at chunk end, and
    clears `decCache` on the returned checkpoint. -/
@[expose] def fastRunChunkPartialAvoidPcs (badPcs : List (BitVec 64)) (k : Nat)
    (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  optBind (fastRunPowPartialFrozen none k (ps.setDecCache DecCache.empty)) fun ps' =>
    if checkDecCacheAvoidPcs badPcs ps' then some (ps'.setDecCache DecCache.empty)
    else none

/-- Zero-overhead exact-count (`n`-step) frozen chunk runner verifying `badPcs` avoidance once at
    chunk end and clearing `decCache` on the returned checkpoint. -/
@[expose] def fastRunExactPartialAvoidPcs (badPcs : List (BitVec 64)) (n : Nat)
    (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  optBind (fastRunStepsPartialFrozen n (ps.setDecCache DecCache.empty)) fun ps' =>
    if checkDecCacheAvoidPcs badPcs ps' then some (ps'.setDecCache DecCache.empty)
    else none

/-- Zero-overhead frozen breakpoint runner verifying `badPcs` avoidance once upon reaching
    `targetPc` and clearing `decCache` on the returned checkpoint. -/
@[expose] def fastRunUntilPcPartialAvoidPcs (badPcs : List (BitVec 64))
    (targetPc : BitVec 64) (maxLog2 : Nat) (ps : Arm64PartialFastState) :
    Option Arm64PartialFastState :=
  optBind (fastRunUntilPcPartialFrozen targetPc maxLog2 (ps.setDecCache DecCache.empty)) fun ps' =>
    if checkDecCacheAvoidPcs badPcs ps' then some (ps'.setDecCache DecCache.empty)
    else none

/-- Zero-overhead frozen run-to-exit runner verifying `badPcs` avoidance once upon termination and
    clearing `decCache` on the returned checkpoint. -/
@[expose] def fastRunUntilExitPartialAvoidPcs (badPcs : List (BitVec 64))
    (maxLog2 : Nat) (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  optBind (fastRunUntilExitPartialFrozen maxLog2 (ps.setDecCache DecCache.empty)) fun ps' =>
    if checkDecCacheAvoidPcs badPcs ps' then some (ps'.setDecCache DecCache.empty)
    else none

/-- Soundness of `fastRunChunkPartialAvoidPcs`. -/
theorem fastRunChunkPartialAvoidPcs_sound {badPcs : List (BitVec 64)} {k : Nat}
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : fastRunChunkPartialAvoidPcs badPcs k ps = some ps') :
    StepReachesSafe Arm64.Program.pureMem (fun u => ∀ va ∈ badPcs, u.pc ≠ va)
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) s := by
  unfold fastRunChunkPartialAvoidPcs at hrun
  cases hp : fastRunPowPartialFrozen none k (ps.setDecCache DecCache.empty) with
  | none => rw [hp] at hrun; cases hrun
  | some ps1 =>
    rw [hp] at hrun
    dsimp only [optBind] at hrun
    by_cases hchk : checkDecCacheAvoidPcs badPcs ps1 = true
    · simp only [hchk, ↓reduceIte, Option.some.injEq] at hrun
      subst hrun
      refine stepReachesSafe_mono_post ?_ (fastRunPowPartialFrozen_avoidPcs_sound hag hp hchk)
      intro s' ⟨ρ', hag', hkf⟩
      exact ⟨ρ', Arm64PartialFastState.setDecCache_agrees hag' (DecCache.inv_empty _), hkf⟩
    · simp only [hchk, Bool.false_eq_true, ↓reduceIte] at hrun; cases hrun

/-- Soundness of `fastRunExactPartialAvoidPcs`. -/
theorem fastRunExactPartialAvoidPcs_sound {badPcs : List (BitVec 64)} {n : Nat}
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : fastRunExactPartialAvoidPcs badPcs n ps = some ps') :
    StepReachesSafe Arm64.Program.pureMem (fun u => ∀ va ∈ badPcs, u.pc ≠ va)
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) s := by
  unfold fastRunExactPartialAvoidPcs at hrun
  cases hp : fastRunStepsPartialFrozen n (ps.setDecCache DecCache.empty) with
  | none => rw [hp] at hrun; cases hrun
  | some ps1 =>
    rw [hp] at hrun
    dsimp only [optBind] at hrun
    by_cases hchk : checkDecCacheAvoidPcs badPcs ps1 = true
    · simp only [hchk, ↓reduceIte, Option.some.injEq] at hrun
      subst hrun
      refine stepReachesSafe_mono_post ?_ (fastRunStepsPartialFrozen_avoidPcs_sound hag hp hchk)
      intro s' ⟨ρ', hag', hkf⟩
      exact ⟨ρ', Arm64PartialFastState.setDecCache_agrees hag' (DecCache.inv_empty _), hkf⟩
    · simp only [hchk, Bool.false_eq_true, ↓reduceIte] at hrun; cases hrun

/-- Soundness of `fastRunUntilPcPartialAvoidPcs`. -/
theorem fastRunUntilPcPartialAvoidPcs_sound {badPcs : List (BitVec 64)}
    {targetPc : BitVec 64} {maxLog2 : Nat}
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : fastRunUntilPcPartialAvoidPcs badPcs targetPc maxLog2 ps = some ps') :
    StepReachesSafe Arm64.Program.pureMem (fun u => ∀ va ∈ badPcs, u.pc ≠ va)
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s'.status = .Running ∧ s'.pc = targetPc ∧
        s.mem.KeepsFrozen s'.mem) s := by
  unfold fastRunUntilPcPartialAvoidPcs fastRunUntilPcPartialFrozen at hrun
  cases hp : fastRunPowPartialFrozen (some targetPc) maxLog2 (ps.setDecCache DecCache.empty) with
  | none => rw [hp] at hrun; cases hrun
  | some ps1 =>
    rw [hp] at hrun
    dsimp only [optBind] at hrun
    by_cases hok : (isRunningStatus ps1.fs.status && ps1.fs.pc == targetPc) = true
    · simp only [hok, ↓reduceIte] at hrun
      by_cases hchk : checkDecCacheAvoidPcs badPcs ps1 = true
      · simp only [hchk, ↓reduceIte, Option.some.injEq] at hrun
        subst hrun
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        obtain ⟨hrun_st, hpc_eq⟩ := hok
        have hst_eq : ps1.fs.status = .Running := (isRunningStatus_eq_true_iff_local _).mp hrun_st
        refine stepReachesSafe_mono_post ?_ (fastRunPowPartialFrozen_avoidPcs_sound hag hp hchk)
        intro s' ⟨ρ', hag', hkf⟩
        exact ⟨ρ', Arm64PartialFastState.setDecCache_agrees hag' (DecCache.inv_empty _),
          hag'.status.trans hst_eq, hag'.pc.trans hpc_eq, hkf⟩
      · simp only [hchk, Bool.false_eq_true, ↓reduceIte] at hrun; cases hrun
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hrun; cases hrun

/-- Soundness of `fastRunUntilExitPartialAvoidPcs`. -/
theorem fastRunUntilExitPartialAvoidPcs_sound {badPcs : List (BitVec 64)} {maxLog2 : Nat}
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : fastRunUntilExitPartialAvoidPcs badPcs maxLog2 ps = some ps') :
    StepReachesSafe Arm64.Program.pureMem (fun u => ∀ va ∈ badPcs, u.pc ≠ va)
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s'.status ≠ .Running ∧
        s.mem.KeepsFrozen s'.mem) s := by
  unfold fastRunUntilExitPartialAvoidPcs fastRunUntilExitPartialFrozen at hrun
  cases hp : fastRunPowPartialFrozen none maxLog2 (ps.setDecCache DecCache.empty) with
  | none => rw [hp] at hrun; cases hrun
  | some ps1 =>
    rw [hp] at hrun
    dsimp only [optBind] at hrun
    by_cases hok : (!isRunningStatus ps1.fs.status) = true
    · simp only [hok, ↓reduceIte] at hrun
      by_cases hchk : checkDecCacheAvoidPcs badPcs ps1 = true
      · simp only [hchk, ↓reduceIte, Option.some.injEq] at hrun
        subst hrun
        have hne : ps1.fs.status ≠ .Running := by
          intro heq; rw [heq] at hok; cases hok
        refine stepReachesSafe_mono_post ?_ (fastRunPowPartialFrozen_avoidPcs_sound hag hp hchk)
        intro s' ⟨ρ', hag', hkf⟩
        exact ⟨ρ', Arm64PartialFastState.setDecCache_agrees hag' (DecCache.inv_empty _),
          by rwa [hag'.status], hkf⟩
      · simp only [hchk, Bool.false_eq_true, ↓reduceIte] at hrun; cases hrun
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hrun; cases hrun

/-! ## 4. Multi-File Chunked Checkpoint Composition (`PartialReachable`, `PartialReachableSafe`) -/

/-- Composable chunk reachability contract between two partial-execution checkpoints `ps0` and
    `ps1` under `Arm64.Program.pureMem`, preserving `Agrees` (under an updated placement map `ρ1`)
    and `KeepsFrozen`. -/
@[expose] def PartialReachable (ps0 ps1 : Arm64PartialFastState) : Prop :=
  ∀ ρ0 s0, ps0.Agrees ρ0 s0 →
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s1 => ∃ ρ1, ps1.Agrees ρ1 s1 ∧ s0.mem.KeepsFrozen s1.mem) s0

/-- Guarded composable chunk reachability contract between two partial-execution checkpoints `ps0`
    and `ps1` under `Arm64.Program.pureMem`: preserves `Agrees`, `KeepsFrozen`,
    `ps1.guardedStatic = ps0.guardedStatic`, and—whenever `GuardedStaticMapped ps0` holds—
    certifies `GuardedStaticMapped ps1` and `GuardedPreserved ps0.guardedStatic s0.mem s1.mem`. -/
@[expose] def PartialReachableGuarded (ps0 ps1 : Arm64PartialFastState) : Prop :=
  ∀ ρ0 s0, ps0.Agrees ρ0 s0 →
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s1 => ∃ ρ1, ps1.Agrees ρ1 s1 ∧ s0.mem.KeepsFrozen s1.mem ∧
        ps1.guardedStatic = ps0.guardedStatic ∧
        (GuardedStaticMapped ps0 →
          GuardedStaticMapped ps1 ∧ GuardedPreserved ps0.guardedStatic s0.mem s1.mem)) s0

/-- Safety-enriched composable chunk reachability contract between checkpoints `ps0` and `ps1`,
    additionally certifying `Safe` at every intermediate `.Running` state along all demonic paths. -/
@[expose] def PartialReachableSafe (Safe : Arm64.State → Prop)
    (ps0 ps1 : Arm64PartialFastState) : Prop :=
  ∀ ρ0 s0, ps0.Agrees ρ0 s0 →
    StepReachesSafe Arm64.Program.pureMem Safe
      (fun s1 => ∃ ρ1, ps1.Agrees ρ1 s1 ∧ s0.mem.KeepsFrozen s1.mem) s0

namespace PartialReachable

theorem refl (ps : Arm64PartialFastState) : PartialReachable ps ps :=
  fun ρ0 s0 hag => .here ⟨ρ0, hag, keepsFrozen_refl s0.mem⟩

theorem trans {ps0 ps1 ps2 : Arm64PartialFastState}
    (h01 : PartialReachable ps0 ps1)
    (h12 : PartialReachable ps1 ps2) :
    PartialReachable ps0 ps2 :=
  fun ρ0 s0 hag0 =>
    stepReaches_bind (h01 ρ0 s0 hag0) fun _ ⟨ρ1, hag1, hkf01⟩ =>
      stepReaches_mono
        (fun _ ⟨ρ2, hag2, hkf12⟩ => ⟨ρ2, hag2, keepsFrozen_trans hkf01 hkf12⟩)
        (h12 ρ1 _ hag1)

/-- Zero-step checkpoint transition clearing `decCache` so checkpoints never serialize cached
    instruction decodes. -/
theorem clearDecCache (ps : Arm64PartialFastState) :
    PartialReachable ps (ps.setDecCache DecCache.empty) :=
  fun ρ0 s0 hag =>
    .here ⟨ρ0, Arm64PartialFastState.setDecCache_agrees hag (DecCache.inv_empty _),
      keepsFrozen_refl s0.mem⟩

theorem of_fastRunPowPartial {stopPc? : Option (BitVec 64)} {k : Nat}
    {ps0 ps1 : Arm64PartialFastState}
    (h : fastRunPowPartial stopPc? k ps0 = some ps1) :
    PartialReachable ps0 ps1 :=
  fun _ _ hag => fastRunPowPartial_sound hag h

theorem of_fastRunStepsPartial {n : Nat} {ps0 ps1 : Arm64PartialFastState}
    (h : fastRunStepsPartial n ps0 = some ps1) :
    PartialReachable ps0 ps1 :=
  fun _ _ hag => fastRunStepsPartial_sound hag h

theorem of_fastRunUntilPcPartial {targetPc : BitVec 64} {maxLog2 : Nat}
    {ps0 ps1 : Arm64PartialFastState}
    (h : fastRunUntilPcPartial targetPc maxLog2 ps0 = some ps1) :
    PartialReachable ps0 ps1 :=
  fun _ _ hag =>
    stepReaches_mono (fun _ ⟨ρ1, hag1, _, _, hkf⟩ => ⟨ρ1, hag1, hkf⟩)
      (fastRunUntilPcPartial_sound hag h)

theorem of_fastRunUntilExitPartial {maxLog2 : Nat} {ps0 ps1 : Arm64PartialFastState}
    (h : fastRunUntilExitPartial maxLog2 ps0 = some ps1) :
    PartialReachable ps0 ps1 :=
  fun _ _ hag =>
    stepReaches_mono (fun _ ⟨ρ1, hag1, _, hkf⟩ => ⟨ρ1, hag1, hkf⟩)
      (fastRunUntilExitPartial_sound hag h)

theorem of_fastRunChunkPartial {k : Nat} {ps0 ps1 : Arm64PartialFastState}
    (h : fastRunChunkPartial k ps0 = some ps1) :
    PartialReachable ps0 ps1 :=
  fun _ _ hag => fastRunChunkPartial_sound hag h

theorem of_fastRunExactPartial {n : Nat} {ps0 ps1 : Arm64PartialFastState}
    (h : fastRunExactPartial n ps0 = some ps1) :
    PartialReachable ps0 ps1 :=
  fun _ _ hag => fastRunExactPartial_sound hag h

/-- Construct a `PartialReachable` transition from a verified Hoare-hook `StepReaches` derivation
    and post-hook agreement bridge. -/
theorem of_hook {ps0 ps1 : Arm64PartialFastState} {Q_hook : Arm64.State → Prop}
    (hhook : ∀ ρ0 s0, ps0.Agrees ρ0 s0 → Arm64.StepReaches Arm64.Program.pureMem Q_hook s0)
    (hbridge : ∀ ρ0 s0 sf, ps0.Agrees ρ0 s0 → Q_hook sf →
      ∃ ρ1, ps1.Agrees ρ1 sf ∧ s0.mem.KeepsFrozen sf.mem) :
    PartialReachable ps0 ps1 :=
  fun ρ0 s0 hag0 =>
    stepReaches_mono (fun sf hq => hbridge ρ0 s0 sf hag0 hq) (hhook ρ0 s0 hag0)

end PartialReachable

namespace PartialReachableGuarded

theorem refl (ps : Arm64PartialFastState) : PartialReachableGuarded ps ps :=
  fun ρ0 s0 hag =>
    .here ⟨ρ0, hag, keepsFrozen_refl s0.mem, rfl, fun hgm => ⟨hgm, GuardedPreserved.refl _ _⟩⟩

theorem trans {ps0 ps1 ps2 : Arm64PartialFastState}
    (h01 : PartialReachableGuarded ps0 ps1)
    (h12 : PartialReachableGuarded ps1 ps2) :
    PartialReachableGuarded ps0 ps2 :=
  fun ρ0 s0 hag0 =>
    stepReaches_bind (h01 ρ0 s0 hag0) fun _ ⟨ρ1, hag1, hkf01, hgs01, hg01⟩ =>
      stepReaches_mono
        (fun _ ⟨ρ2, hag2, hkf12, hgs12, hg12⟩ =>
          ⟨ρ2, hag2, keepsFrozen_trans hkf01 hkf12, hgs12.trans hgs01, fun hgm0 =>
            let ⟨hgm1, hgp01⟩ := hg01 hgm0
            let ⟨hgm2, hgp12⟩ := hg12 hgm1
            ⟨hgm2, GuardedPreserved.trans hgp01 (by rw [← hgs01]; exact hgp12)⟩⟩)
        (h12 ρ1 _ hag1)

theorem toPartialReachable {ps0 ps1 : Arm64PartialFastState}
    (h : PartialReachableGuarded ps0 ps1) :
    PartialReachable ps0 ps1 :=
  fun ρ0 s0 hag0 =>
    stepReaches_mono (fun _ ⟨ρ1, hag1, hkf, _, _⟩ => ⟨ρ1, hag1, hkf⟩) (h ρ0 s0 hag0)

/-- Specialize `PartialReachableGuarded` when `GuardedStaticMapped ps0` is already known,
    directly exposing `GuardedStaticMapped ps1` and `GuardedPreserved ps0.guardedStatic`. -/
theorem run_mapped {ps0 ps1 : Arm64PartialFastState} {ρ0 : Nat → BitVec 64} {s0 : Arm64.State}
    (h : PartialReachableGuarded ps0 ps1) (hag0 : ps0.Agrees ρ0 s0)
    (hgm0 : GuardedStaticMapped ps0) :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s1 => ∃ ρ1, ps1.Agrees ρ1 s1 ∧ s0.mem.KeepsFrozen s1.mem ∧
        ps1.guardedStatic = ps0.guardedStatic ∧
        GuardedStaticMapped ps1 ∧ GuardedPreserved ps0.guardedStatic s0.mem s1.mem) s0 :=
  stepReaches_mono
    (fun _ ⟨ρ1, hag1, hkf, hgs, hg⟩ =>
      let ⟨hgm1, hgp⟩ := hg hgm0
      ⟨ρ1, hag1, hkf, hgs, hgm1, hgp⟩)
    (h ρ0 s0 hag0)

/-- Zero-step checkpoint transition clearing `decCache` while preserving `PartialReachableGuarded`. -/
theorem clearDecCache (ps : Arm64PartialFastState) :
    PartialReachableGuarded ps (ps.setDecCache DecCache.empty) :=
  fun ρ0 s0 hag =>
    .here ⟨ρ0, Arm64PartialFastState.setDecCache_agrees hag (DecCache.inv_empty _),
      keepsFrozen_refl s0.mem, rfl, fun hgm =>
        ⟨guardedStaticMapped_of_same_perm rfl
          (fun _ _ hm => by simpa [Arm64PartialFastState.setDecCache, Arm64FastState.withDecCache] using hm)
          hgm, GuardedPreserved.refl _ _⟩⟩

theorem of_fastRunPowPartial {stopPc? : Option (BitVec 64)} {k : Nat}
    {ps0 ps1 : Arm64PartialFastState}
    (h : fastRunPowPartial stopPc? k ps0 = some ps1) :
    PartialReachableGuarded ps0 ps1 :=
  fun _ _ hag => fastRunPowPartial_guarded_sound hag h

theorem of_fastRunStepsPartial {n : Nat} {ps0 ps1 : Arm64PartialFastState}
    (h : fastRunStepsPartial n ps0 = some ps1) :
    PartialReachableGuarded ps0 ps1 :=
  fun _ _ hag => fastRunStepsPartial_guarded_sound hag h

theorem of_fastRunStepsUntilPcPartial {targetPc : BitVec 64} {n : Nat}
    {ps0 ps1 : Arm64PartialFastState}
    (h : fastRunStepsUntilPcPartial targetPc n ps0 = some ps1) :
    PartialReachableGuarded ps0 ps1 :=
  fun _ _ hag => fastRunStepsUntilPcPartial_guarded_sound hag h

theorem of_fastRunUntilPcPartial {targetPc : BitVec 64} {maxLog2 : Nat}
    {ps0 ps1 : Arm64PartialFastState}
    (h : fastRunUntilPcPartial targetPc maxLog2 ps0 = some ps1) :
    PartialReachableGuarded ps0 ps1 :=
  fun _ _ hag =>
    stepReaches_mono (fun _ ⟨ρ1, hag1, _, _, hkf, hgs, hg⟩ => ⟨ρ1, hag1, hkf, hgs, hg⟩)
      (fastRunUntilPcPartial_guarded_sound hag h)

theorem of_fastRunUntilExitPartial {maxLog2 : Nat} {ps0 ps1 : Arm64PartialFastState}
    (h : fastRunUntilExitPartial maxLog2 ps0 = some ps1) :
    PartialReachableGuarded ps0 ps1 :=
  fun _ _ hag =>
    stepReaches_mono (fun _ ⟨ρ1, hag1, _, hkf, hgs, hg⟩ => ⟨ρ1, hag1, hkf, hgs, hg⟩)
      (fastRunUntilExitPartial_guarded_sound hag h)

theorem of_fastRunChunkPartial {k : Nat} {ps0 ps1 : Arm64PartialFastState}
    (h : fastRunChunkPartial k ps0 = some ps1) :
    PartialReachableGuarded ps0 ps1 :=
  fun _ _ hag => fastRunChunkPartial_guarded_sound hag h

theorem of_fastRunExactPartial {n : Nat} {ps0 ps1 : Arm64PartialFastState}
    (h : fastRunExactPartial n ps0 = some ps1) :
    PartialReachableGuarded ps0 ps1 :=
  fun _ _ hag => fastRunExactPartial_guarded_sound hag h

/-- Construct a `PartialReachableGuarded` transition from a verified Hoare-hook `StepReaches`
    derivation and post-hook agreement + guarded-preservation bridge. -/
theorem of_hook {ps0 ps1 : Arm64PartialFastState} {Q_hook : Arm64.State → Prop}
    (hhook : ∀ ρ0 s0, ps0.Agrees ρ0 s0 → Arm64.StepReaches Arm64.Program.pureMem Q_hook s0)
    (hbridge : ∀ ρ0 s0 sf, ps0.Agrees ρ0 s0 → Q_hook sf →
      ∃ ρ1, ps1.Agrees ρ1 sf ∧ s0.mem.KeepsFrozen sf.mem ∧
        ps1.guardedStatic = ps0.guardedStatic ∧
        (GuardedStaticMapped ps0 →
          GuardedStaticMapped ps1 ∧ GuardedPreserved ps0.guardedStatic s0.mem sf.mem)) :
    PartialReachableGuarded ps0 ps1 :=
  fun ρ0 s0 hag0 =>
    stepReaches_mono (fun sf hq => hbridge ρ0 s0 sf hag0 hq) (hhook ρ0 s0 hag0)

end PartialReachableGuarded

namespace PartialReachableSafe

theorem refl (Safe : Arm64.State → Prop) (ps : Arm64PartialFastState) :
    PartialReachableSafe Safe ps ps :=
  fun ρ0 s0 hag => .done ⟨ρ0, hag, keepsFrozen_refl s0.mem⟩

theorem trans {Safe : Arm64.State → Prop} {ps0 ps1 ps2 : Arm64PartialFastState}
    (h01 : PartialReachableSafe Safe ps0 ps1)
    (h12 : PartialReachableSafe Safe ps1 ps2) :
    PartialReachableSafe Safe ps0 ps2 :=
  fun ρ0 s0 hag0 =>
    stepReachesSafe_bind (h01 ρ0 s0 hag0) fun _ ⟨ρ1, hag1, hkf01⟩ =>
      stepReachesSafe_mono_post
        (fun _ ⟨ρ2, hag2, hkf12⟩ => ⟨ρ2, hag2, keepsFrozen_trans hkf01 hkf12⟩)
        (h12 ρ1 _ hag1)

theorem mono {Safe₁ Safe₂ : Arm64.State → Prop} {ps0 ps1 : Arm64PartialFastState}
    (hSafe : ∀ u, Safe₁ u → Safe₂ u)
    (h : PartialReachableSafe Safe₁ ps0 ps1) :
    PartialReachableSafe Safe₂ ps0 ps1 :=
  fun ρ0 s0 hag => stepReachesSafe_mono_safe hSafe (h ρ0 s0 hag)

theorem toPartialReachable {Safe : Arm64.State → Prop} {ps0 ps1 : Arm64PartialFastState}
    (h : PartialReachableSafe Safe ps0 ps1) :
    PartialReachable ps0 ps1 :=
  fun ρ0 s0 hag => stepReachesSafe_implies_stepReaches (h ρ0 s0 hag)

theorem of_partialReachable_true {ps0 ps1 : Arm64PartialFastState}
    (h : PartialReachable ps0 ps1) :
    PartialReachableSafe (fun _ => True) ps0 ps1 :=
  fun ρ0 s0 hag => stepReachesSafe_of_stepReaches_true (h ρ0 s0 hag)

/-- Zero-step checkpoint transition clearing `decCache` while preserving `PartialReachableSafe`. -/
theorem clearDecCache (Safe : Arm64.State → Prop) (ps : Arm64PartialFastState) :
    PartialReachableSafe Safe ps (ps.setDecCache DecCache.empty) :=
  fun ρ0 s0 hag =>
    .done ⟨ρ0, Arm64PartialFastState.setDecCache_agrees hag (DecCache.inv_empty _),
      keepsFrozen_refl s0.mem⟩

theorem of_fastRunPowPartialGuarded {guard : Arm64PartialFastState → Bool}
    {Safe : Arm64.State → Prop} {k : Nat} {ps0 ps1 : Arm64PartialFastState}
    (hguard : ∀ ρ' ps' s', ps'.Agrees ρ' s' → s'.status = .Running → guard ps' = true → Safe s')
    (h : fastRunPowPartialGuarded guard k ps0 = some ps1) :
    PartialReachableSafe Safe ps0 ps1 :=
  fun _ _ hag => fastRunPowPartialGuarded_sound hag hguard h

theorem of_fastRunStepsPartialGuarded {guard : Arm64PartialFastState → Bool}
    {Safe : Arm64.State → Prop} {n : Nat} {ps0 ps1 : Arm64PartialFastState}
    (hguard : ∀ ρ' ps' s', ps'.Agrees ρ' s' → s'.status = .Running → guard ps' = true → Safe s')
    (h : fastRunStepsPartialGuarded guard n ps0 = some ps1) :
    PartialReachableSafe Safe ps0 ps1 :=
  fun _ _ hag => fastRunStepsPartialGuarded_sound hag hguard h

theorem of_fastRunUntilPcPartialGuarded {guard : Arm64PartialFastState → Bool}
    {Safe : Arm64.State → Prop} {targetPc : BitVec 64} {maxLog2 : Nat}
    {ps0 ps1 : Arm64PartialFastState}
    (hguard : ∀ ρ' ps' s', ps'.Agrees ρ' s' → s'.status = .Running → guard ps' = true → Safe s')
    (h : fastRunUntilPcPartialGuarded guard targetPc maxLog2 ps0 = some ps1) :
    PartialReachableSafe Safe ps0 ps1 :=
  fun _ _ hag =>
    stepReachesSafe_mono_post (fun _ ⟨ρ1, hag1, _, _, hkf⟩ => ⟨ρ1, hag1, hkf⟩)
      (fastRunUntilPcPartialGuarded_sound hag hguard h)

theorem of_fastRunUntilExitPartialGuarded {guard : Arm64PartialFastState → Bool}
    {Safe : Arm64.State → Prop} {maxLog2 : Nat} {ps0 ps1 : Arm64PartialFastState}
    (hguard : ∀ ρ' ps' s', ps'.Agrees ρ' s' → s'.status = .Running → guard ps' = true → Safe s')
    (h : fastRunUntilExitPartialGuarded guard maxLog2 ps0 = some ps1) :
    PartialReachableSafe Safe ps0 ps1 :=
  fun _ _ hag =>
    stepReachesSafe_mono_post (fun _ ⟨ρ1, hag1, _, hkf⟩ => ⟨ρ1, hag1, hkf⟩)
      (fastRunUntilExitPartialGuarded_sound hag hguard h)

theorem of_fastRunChunkPartialGuarded {guard : Arm64PartialFastState → Bool}
    {Safe : Arm64.State → Prop} {k : Nat} {ps0 ps1 : Arm64PartialFastState}
    (hguard : ∀ ρ' ps' s', ps'.Agrees ρ' s' → s'.status = .Running → guard ps' = true → Safe s')
    (h : fastRunChunkPartialGuarded guard k ps0 = some ps1) :
    PartialReachableSafe Safe ps0 ps1 :=
  fun _ _ hag => fastRunChunkPartialGuarded_sound hag hguard h

theorem of_fastRunExactPartialGuarded {guard : Arm64PartialFastState → Bool}
    {Safe : Arm64.State → Prop} {n : Nat} {ps0 ps1 : Arm64PartialFastState}
    (hguard : ∀ ρ' ps' s', ps'.Agrees ρ' s' → s'.status = .Running → guard ps' = true → Safe s')
    (h : fastRunExactPartialGuarded guard n ps0 = some ps1) :
    PartialReachableSafe Safe ps0 ps1 :=
  fun _ _ hag => fastRunExactPartialGuarded_sound hag hguard h

theorem of_fastRunPowPartialFrozen {badPcs : List (BitVec 64)}
    {stopPc? : Option (BitVec 64)} {k : Nat} {ps0 ps1 : Arm64PartialFastState}
    (h : fastRunPowPartialFrozen stopPc? k (ps0.setDecCache DecCache.empty) = some ps1)
    (hchk : checkDecCacheAvoidPcs badPcs ps1 = true) :
    PartialReachableSafe (fun u => ∀ va ∈ badPcs, u.pc ≠ va) ps0 ps1 :=
  fun _ _ hag => fastRunPowPartialFrozen_avoidPcs_sound hag h hchk

theorem of_fastRunStepsPartialFrozen {badPcs : List (BitVec 64)}
    {n : Nat} {ps0 ps1 : Arm64PartialFastState}
    (h : fastRunStepsPartialFrozen n (ps0.setDecCache DecCache.empty) = some ps1)
    (hchk : checkDecCacheAvoidPcs badPcs ps1 = true) :
    PartialReachableSafe (fun u => ∀ va ∈ badPcs, u.pc ≠ va) ps0 ps1 :=
  fun _ _ hag => fastRunStepsPartialFrozen_avoidPcs_sound hag h hchk

theorem of_fastRunChunkPartialAvoidPcs {badPcs : List (BitVec 64)} {k : Nat}
    {ps0 ps1 : Arm64PartialFastState}
    (h : fastRunChunkPartialAvoidPcs badPcs k ps0 = some ps1) :
    PartialReachableSafe (fun u => ∀ va ∈ badPcs, u.pc ≠ va) ps0 ps1 :=
  fun _ _ hag => fastRunChunkPartialAvoidPcs_sound hag h

theorem of_fastRunExactPartialAvoidPcs {badPcs : List (BitVec 64)} {n : Nat}
    {ps0 ps1 : Arm64PartialFastState}
    (h : fastRunExactPartialAvoidPcs badPcs n ps0 = some ps1) :
    PartialReachableSafe (fun u => ∀ va ∈ badPcs, u.pc ≠ va) ps0 ps1 :=
  fun _ _ hag => fastRunExactPartialAvoidPcs_sound hag h

theorem of_fastRunUntilPcPartialAvoidPcs {badPcs : List (BitVec 64)}
    {targetPc : BitVec 64} {maxLog2 : Nat} {ps0 ps1 : Arm64PartialFastState}
    (h : fastRunUntilPcPartialAvoidPcs badPcs targetPc maxLog2 ps0 = some ps1) :
    PartialReachableSafe (fun u => ∀ va ∈ badPcs, u.pc ≠ va) ps0 ps1 :=
  fun _ _ hag =>
    stepReachesSafe_mono_post (fun _ ⟨ρ1, hag1, _, _, hkf⟩ => ⟨ρ1, hag1, hkf⟩)
      (fastRunUntilPcPartialAvoidPcs_sound hag h)

theorem of_fastRunUntilExitPartialAvoidPcs {badPcs : List (BitVec 64)} {maxLog2 : Nat}
    {ps0 ps1 : Arm64PartialFastState}
    (h : fastRunUntilExitPartialAvoidPcs badPcs maxLog2 ps0 = some ps1) :
    PartialReachableSafe (fun u => ∀ va ∈ badPcs, u.pc ≠ va) ps0 ps1 :=
  fun _ _ hag =>
    stepReachesSafe_mono_post (fun _ ⟨ρ1, hag1, _, hkf⟩ => ⟨ρ1, hag1, hkf⟩)
      (fastRunUntilExitPartialAvoidPcs_sound hag h)

/-- Construct a `PartialReachableSafe` transition from a verified `StepReachesSafe` Hoare hook and
    post-hook agreement bridge. -/
theorem of_hook {Safe : Arm64.State → Prop} {ps0 ps1 : Arm64PartialFastState}
    {Q_hook : Arm64.State → Prop}
    (hhook : ∀ ρ0 s0, ps0.Agrees ρ0 s0 → StepReachesSafe Arm64.Program.pureMem Safe Q_hook s0)
    (hbridge : ∀ ρ0 s0 sf, ps0.Agrees ρ0 s0 → Q_hook sf →
      ∃ ρ1, ps1.Agrees ρ1 sf ∧ s0.mem.KeepsFrozen sf.mem) :
    PartialReachableSafe Safe ps0 ps1 :=
  fun ρ0 s0 hag0 =>
    stepReachesSafe_mono_post (fun sf hq => hbridge ρ0 s0 sf hag0 hq) (hhook ρ0 s0 hag0)

/-- Construct a `PartialReachableSafe` transition from a standard `StepReaches` Hoare hook together
    with safety of every intermediate `.Running` state before `Q_hook`. -/
theorem of_stepReaches_hook {Safe : Arm64.State → Prop} {ps0 ps1 : Arm64PartialFastState}
    {Q_hook : Arm64.State → Prop}
    (hhook : ∀ ρ0 s0, ps0.Agrees ρ0 s0 → Arm64.StepReaches Arm64.Program.pureMem Q_hook s0)
    (hsafe : ∀ ρ0 s0 u, ps0.Agrees ρ0 s0 → Arm64.Steps Arm64.Program.pureMem s0 u →
      u.status = .Running → ¬ Q_hook u → Safe u)
    (hbridge : ∀ ρ0 s0 sf, ps0.Agrees ρ0 s0 → Q_hook sf →
      ∃ ρ1, ps1.Agrees ρ1 sf ∧ s0.mem.KeepsFrozen sf.mem) :
    PartialReachableSafe Safe ps0 ps1 :=
  of_hook
    (fun ρ0 s0 hag0 =>
      stepReachesSafe_of_stepReaches_safe_hook (hhook ρ0 s0 hag0) (fun u => hsafe ρ0 s0 u hag0))
    hbridge

end PartialReachableSafe

/-! ## 5. Terminal Outcome Checkers & Whole-Binary Lifting -/

/-- Decidable check that `ps` exited normally with exit code `code`. -/
@[expose] def checkExitedWith (ps : Arm64PartialFastState) (code : BitVec 64) : Bool :=
  match ps.fs.status with
  | .Exited c => c == code
  | _ => false

/-- Decidable check that `ps` exited normally with exit code `0`. -/
@[expose] def checkExited0 (ps : Arm64PartialFastState) : Bool :=
  checkExitedWith ps 0#64

/-- Decidable check that `ps` terminated by fatal signal `sig`. -/
@[expose] def checkSignaledWith (ps : Arm64PartialFastState) (sig : BitVec 7) : Bool :=
  match ps.fs.status with
  | .Signaled s => s == sig
  | _ => false

/-- Decidable check that `ps` aborted via `SIGABRT` (signal 6) with non-empty `stdout`. -/
@[expose] def checkAbortedNonEmptyStdout (ps : Arm64PartialFastState) : Bool :=
  checkSignaledWith ps 6#7 && !(FastFs.stdoutBytes ps.fs.trace).isEmpty

/-- Alias for `checkAbortedNonEmptyStdout`. -/
@[expose] def checkPartialAbortedNonEmptyStdout (ps : Arm64PartialFastState) : Bool :=
  checkAbortedNonEmptyStdout ps

/-- Decidable check that `ps` aborted via `SIGABRT` (signal 6) with `stderr` matching one of
    `allowedStderrBanners`. -/
@[expose] def checkPartialAborted (ps : Arm64PartialFastState)
    (allowedStderrBanners : List (List (BitVec 8))) : Bool :=
  checkSignaledWith ps 6#7 && FastFs.checkStderrIn ps.fs.trace allowedStderrBanners

/-- Decidable check that `ps` exited with `code`, wrote exact `expStdout` and `expStderr`, and
    left regular files matching `expFiles`. -/
@[expose] def checkExitedOutcome (ps : Arm64PartialFastState) (code : BitVec 64)
    (expStdout expStderr : List (BitVec 8))
    (expFiles : List (String × List (BitVec 8))) : Bool :=
  checkExitedWith ps code &&
  FastFs.checkStdout ps.fs.trace expStdout &&
  FastFs.checkStderr ps.fs.trace expStderr &&
  ps.fs.fs.matchesFiles expFiles

/-- Decidable check that `ps` exited with `code`, wrote exact `expStdout`, and left regular files
    matching `expFiles` (without constraining `stderr`). -/
@[expose] def checkPartialExited (ps : Arm64PartialFastState) (code : BitVec 64)
    (expStdout : List (BitVec 8))
    (expFiles : List (String × List (BitVec 8))) : Bool :=
  checkExitedWith ps code &&
  FastFs.checkStdout ps.fs.trace expStdout &&
  ps.fs.fs.matchesFiles expFiles

/-- Decidable check that `ps` exited with code `0`, wrote exact `expStdout`, and left regular
    files matching `expFiles`. -/
@[expose] def checkPartialExited0 (ps : Arm64PartialFastState)
    (expStdout : List (BitVec 8))
    (expFiles : List (String × List (BitVec 8))) : Bool :=
  checkPartialExited ps 0#64 expStdout expFiles

/-- Decidable check that `ps` exited with `code`, wrote exact `expStdout`, and left all regular
    files outside `excluded` matching `expFiles`. -/
@[expose] def checkPartialExitedExcluding (ps : Arm64PartialFastState) (code : BitVec 64)
    (expStdout : List (BitVec 8)) (excluded : List String)
    (expFiles : List (String × List (BitVec 8))) : Bool :=
  checkExitedWith ps code &&
  FastFs.checkStdout ps.fs.trace expStdout &&
  ps.fs.fs.matchesFilesExcluding excluded expFiles

theorem checkExitedWith_sound {ps : Arm64PartialFastState} {code : BitVec 64}
    (h : checkExitedWith ps code = true) :
    ps.fs.status = .Exited code ∧ isTerminatedStatus ps.fs.status = true := by
  unfold checkExitedWith at h
  cases hst : ps.fs.status with
  | Exited c =>
    rw [hst] at h
    have hc : c = code := eq_of_beq h
    subst hc
    exact ⟨rfl, rfl⟩
  | _ => rw [hst] at h; cases h

theorem checkExited0_sound {ps : Arm64PartialFastState} (h : checkExited0 ps = true) :
    ps.fs.status = .Exited 0#64 ∧ isTerminatedStatus ps.fs.status = true :=
  checkExitedWith_sound h

theorem checkSignaledWith_sound {ps : Arm64PartialFastState} {sig : BitVec 7}
    (h : checkSignaledWith ps sig = true) :
    ps.fs.status = .Signaled sig ∧ isTerminatedStatus ps.fs.status = true := by
  unfold checkSignaledWith at h
  cases hst : ps.fs.status with
  | Signaled s =>
    rw [hst] at h
    have hs : s = sig := eq_of_beq h
    subst hs
    exact ⟨rfl, rfl⟩
  | _ => rw [hst] at h; cases h

theorem checkAbortedNonEmptyStdout_sound {ps : Arm64PartialFastState}
    (h : checkAbortedNonEmptyStdout ps = true) :
    ps.fs.status = .Signaled 6#7 ∧
    isTerminatedStatus ps.fs.status = true ∧
    ∀ out, FastOutcomeAgrees ps out →
      out.exitCode = 134#64 ∧ out.signal = some 6 ∧ out.stdout ≠ [] := by
  unfold checkAbortedNonEmptyStdout at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨hsig, hne⟩ := h
  obtain ⟨hst, hterm⟩ := checkSignaledWith_sound hsig
  refine ⟨hst, hterm, fun out hoag => ?_⟩
  obtain ⟨hcode, hsignal⟩ := hoag.exitCode_of_signaled hst
  refine ⟨hcode, hsignal, fun hemp => ?_⟩
  rw [hoag.stdout_eq] at hemp
  rw [hemp] at hne
  cases hne

theorem checkPartialAbortedNonEmptyStdout_sound {ps : Arm64PartialFastState}
    (h : checkPartialAbortedNonEmptyStdout ps = true) :
    ps.fs.status = .Signaled 6#7 ∧
    isTerminatedStatus ps.fs.status = true ∧
    ∀ out, FastOutcomeAgrees ps out →
      out.exitCode = 134#64 ∧ out.signal = some 6 ∧ out.stdout ≠ [] :=
  checkAbortedNonEmptyStdout_sound h

theorem checkPartialAborted_sound {ps : Arm64PartialFastState}
    {allowedStderrBanners : List (List (BitVec 8))}
    (h : checkPartialAborted ps allowedStderrBanners = true) :
    ps.fs.status = .Signaled 6#7 ∧
    isTerminatedStatus ps.fs.status = true ∧
    ∀ out, FastOutcomeAgrees ps out →
      out.exitCode = 134#64 ∧ out.signal = some 6 ∧ out.stderr ∈ allowedStderrBanners := by
  unfold checkPartialAborted at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hsig, herr⟩ := h
  obtain ⟨hst, hterm⟩ := checkSignaledWith_sound hsig
  refine ⟨hst, hterm, fun out hoag => ?_⟩
  obtain ⟨hcode, hsignal⟩ := hoag.exitCode_of_signaled hst
  have hmem : FastFs.stderrBytes ps.fs.trace ∈ allowedStderrBanners := by
    unfold FastFs.checkStderrIn at herr
    exact List.contains_iff_mem.mp herr
  exact ⟨hcode, hsignal, by rwa [hoag.stderr_eq]⟩

theorem checkExitedOutcome_sound {ps : Arm64PartialFastState} {code : BitVec 64}
    {expStdout expStderr : List (BitVec 8)}
    {expFiles : List (String × List (BitVec 8))}
    (h : checkExitedOutcome ps code expStdout expStderr expFiles = true) :
    ps.fs.status = .Exited code ∧
    isTerminatedStatus ps.fs.status = true ∧
    ∀ out, FastOutcomeAgrees ps out →
      out.exitCode = code ∧
      out.signal = none ∧
      out.stdout = expStdout ∧
      out.stderr = expStderr ∧
      ∀ path, out.fileBytes? path =
        FastFs.optEntryBytes? ((AsmCore.Process.initFsState { files := expFiles }).files path) := by
  unfold checkExitedOutcome at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hex, hout⟩, herr⟩, hfiles⟩ := h
  obtain ⟨hst, hterm⟩ := checkExitedWith_sound hex
  refine ⟨hst, hterm, fun out hoag => ?_⟩
  obtain ⟨hcode, hsig⟩ := hoag.exitCode_of_exited hst
  exact ⟨hcode, hsig, hoag.checkStdout_sound hout, hoag.checkStderr_sound herr,
    hoag.matchesFiles_sound hfiles⟩

theorem checkPartialExited_sound {ps : Arm64PartialFastState} {code : BitVec 64}
    {expStdout : List (BitVec 8)}
    {expFiles : List (String × List (BitVec 8))}
    (h : checkPartialExited ps code expStdout expFiles = true) :
    ps.fs.status = .Exited code ∧
    isTerminatedStatus ps.fs.status = true ∧
    ∀ out, FastOutcomeAgrees ps out →
      out.exitCode = code ∧
      out.signal = none ∧
      out.stdout = expStdout ∧
      ∀ path, out.fileBytes? path =
        FastFs.optEntryBytes? ((AsmCore.Process.initFsState { files := expFiles }).files path) := by
  unfold checkPartialExited at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hex, hout⟩, hfiles⟩ := h
  obtain ⟨hst, hterm⟩ := checkExitedWith_sound hex
  refine ⟨hst, hterm, fun out hoag => ?_⟩
  obtain ⟨hcode, hsig⟩ := hoag.exitCode_of_exited hst
  exact ⟨hcode, hsig, hoag.checkStdout_sound hout, hoag.matchesFiles_sound hfiles⟩

theorem checkPartialExited0_sound {ps : Arm64PartialFastState}
    {expStdout : List (BitVec 8)}
    {expFiles : List (String × List (BitVec 8))}
    (h : checkPartialExited0 ps expStdout expFiles = true) :
    ps.fs.status = .Exited 0#64 ∧
    isTerminatedStatus ps.fs.status = true ∧
    ∀ out, FastOutcomeAgrees ps out →
      out.exitCode = 0#64 ∧
      out.signal = none ∧
      out.stdout = expStdout ∧
      ∀ path, out.fileBytes? path =
        FastFs.optEntryBytes? ((AsmCore.Process.initFsState { files := expFiles }).files path) :=
  checkPartialExited_sound h

theorem checkPartialExitedExcluding_sound {ps : Arm64PartialFastState} {code : BitVec 64}
    {expStdout : List (BitVec 8)} {excluded : List String}
    {expFiles : List (String × List (BitVec 8))}
    (h : checkPartialExitedExcluding ps code expStdout excluded expFiles = true) :
    ps.fs.status = .Exited code ∧
    isTerminatedStatus ps.fs.status = true ∧
    ∀ out, FastOutcomeAgrees ps out →
      out.exitCode = code ∧
      out.signal = none ∧
      out.stdout = expStdout ∧
      ∀ path,
        (if (excluded.map AsmCore.normalizePath).contains (AsmCore.normalizePath path) then none
         else out.fileBytes? path) =
        (if (excluded.map AsmCore.normalizePath).contains (AsmCore.normalizePath path) then none
         else FastFs.optEntryBytes?
           ((AsmCore.Process.initFsState { files := expFiles }).files path)) := by
  unfold checkPartialExitedExcluding at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hex, hout⟩, hfiles⟩ := h
  obtain ⟨hst, hterm⟩ := checkExitedWith_sound hex
  refine ⟨hst, hterm, fun out hoag => ?_⟩
  obtain ⟨hcode, hsig⟩ := hoag.exitCode_of_exited hst
  refine ⟨hcode, hsig, hoag.checkStdout_sound hout, fun path => ?_⟩
  have hm := FastFs.matchesFilesExcluding_sound hoag.fs_agrees hfiles path
  have hfb : out.fileBytes? path = FastFs.optEntryBytes? (out.fs.files path) := by
    rw [← FastFs.readFile?_eq_outcome hoag.fs_agrees path,
      FastFs.readFile?_agrees hoag.fs_agrees path]
  rwa [hfb]

private theorem exists_terminatedOutcome_of_agrees_local {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {sf : Arm64.State}
    (hag : ps.Agrees ρ sf)
    (hterm : isTerminatedStatus ps.fs.status = true) :
    ∃ out : AsmCore.Process.ProcessOutcome,
      Arm64.Process.ProcessTerminatedOutcome sf out ∧ FastOutcomeAgrees ps out := by
  cases hst : ps.fs.status with
  | Exited code =>
    refine ⟨AsmCore.Process.ProcessOutcome.ofOsState code sf.os,
      Or.inl ⟨code, hag.status.trans hst, rfl⟩, ?_⟩
    refine ⟨?_, ?_, hag.fs, ?_, ?_⟩
    · simp [AsmCore.Process.ProcessOutcome.ofOsState, hag.trace, FastFs.stdoutBytes_eq_traceStreamBytes]
    · simp [AsmCore.Process.ProcessOutcome.ofOsState, hag.trace, FastFs.stderrBytes_eq_traceStreamBytes]
    · intro c hc
      rw [hst] at hc; injection hc with hc; subst hc
      exact ⟨rfl, rfl⟩
    · intro sig hs; rw [hst] at hs; cases hs
  | Signaled sig =>
    refine ⟨AsmCore.Process.ProcessOutcome.ofOsSignal sig sf.os,
      Or.inr ⟨sig, hag.status.trans hst, rfl⟩, ?_⟩
    refine ⟨?_, ?_, hag.fs, ?_, ?_⟩
    · simp [AsmCore.Process.ProcessOutcome.ofOsSignal, hag.trace, FastFs.stdoutBytes_eq_traceStreamBytes]
    · simp [AsmCore.Process.ProcessOutcome.ofOsSignal, hag.trace, FastFs.stderrBytes_eq_traceStreamBytes]
    · intro c hc; rw [hst] at hc; cases hc
    · intro s' hs
      rw [hst] at hs; injection hs with hs; subst hs
      exact ⟨rfl, rfl⟩
  | _ => rw [hst] at hterm; cases hterm

private theorem status_ne_running_of_isTerminated {st : AsmCore.ExecStatus}
    (h : isTerminatedStatus st = true) : st ≠ .Running := by
  intro heq; rw [heq] at h; cases h

/-- Lift a composed `PartialReachable ps0 psFinal` chain to `Arm64.Process.ProcessRunsTo`. -/
theorem processRunsTo_of_partialReachable
    {ρ : Nat → BitVec 64} {ps0 psFinal : Arm64PartialFastState} {s0 : Arm64.State}
    {post : AsmCore.Process.ProcessOutcome → Prop}
    {oom : Arm64.State → Prop}
    (hag0 : ps0.Agrees ρ s0)
    (hreach : PartialReachable ps0 psFinal)
    (hdone :
      (isTerminatedStatus psFinal.fs.status = true ∧
        ∀ out, FastOutcomeAgrees psFinal out → post out) ∨
      (psFinal.fs.status = .OutOfMemory ∧
        ∀ ρ' sf, psFinal.Agrees ρ' sf → s0.mem.KeepsFrozen sf.mem → oom sf)) :
    Arm64.Process.ProcessRunsTo Arm64.Program.pureMem s0 post oom := by
  refine processRunsTo_of_stepReaches_terminated ?_
  refine stepReaches_mono ?_ (hreach ρ s0 hag0)
  intro sf ⟨ρ', hag', hkf⟩
  rcases hdone with ⟨hterm, hpost⟩ | ⟨hoom_st, hoom⟩
  · obtain ⟨out, hto, hoag⟩ := exists_terminatedOutcome_of_agrees_local hag' hterm
    exact Or.inl ⟨out, hto, hpost out hoag⟩
  · exact Or.inr ⟨hag'.status.trans hoom_st, hoom ρ' sf hag' hkf⟩

/-- Convenience specialization of `processRunsTo_of_partialReachable` for cleanly terminated
    (`.Exited` or `.Signaled`) chains. -/
theorem processRunsTo_of_partialReachable_terminated
    {ρ : Nat → BitVec 64} {ps0 psFinal : Arm64PartialFastState} {s0 : Arm64.State}
    {post : AsmCore.Process.ProcessOutcome → Prop}
    {oom : Arm64.State → Prop}
    (hag0 : ps0.Agrees ρ s0)
    (hreach : PartialReachable ps0 psFinal)
    (hterm : isTerminatedStatus psFinal.fs.status = true)
    (hpost : ∀ out, FastOutcomeAgrees psFinal out → post out) :
    Arm64.Process.ProcessRunsTo Arm64.Program.pureMem s0 post oom :=
  processRunsTo_of_partialReachable hag0 hreach (Or.inl ⟨hterm, hpost⟩)

/-- Lift a composed `PartialReachableSafe Safe ps0 psFinal` chain to BOTH
    `Arm64.Process.ProcessRunsTo` and universal safety (`∀ u, Steps s0 u → u.status = .Running → Safe u`). -/
theorem processRunsTo_and_safe_of_partialReachableSafe
    {Safe : Arm64.State → Prop} {ρ : Nat → BitVec 64}
    {ps0 psFinal : Arm64PartialFastState} {s0 : Arm64.State}
    {post : AsmCore.Process.ProcessOutcome → Prop}
    {oom : Arm64.State → Prop}
    (hag0 : ps0.Agrees ρ s0)
    (hreach : PartialReachableSafe Safe ps0 psFinal)
    (hdone :
      (isTerminatedStatus psFinal.fs.status = true ∧
        ∀ out, FastOutcomeAgrees psFinal out → post out) ∨
      (psFinal.fs.status = .OutOfMemory ∧
        ∀ ρ' sf, psFinal.Agrees ρ' sf → s0.mem.KeepsFrozen sf.mem → oom sf)) :
    Arm64.Process.ProcessRunsTo Arm64.Program.pureMem s0 post oom ∧
    (∀ u, Arm64.Steps Arm64.Program.pureMem s0 u → u.status = .Running → Safe u) := by
  refine ⟨processRunsTo_of_partialReachable hag0 hreach.toPartialReachable hdone, ?_⟩
  refine all_running_steps_safe_of_stepReachesSafe ?_
  refine stepReachesSafe_mono_post ?_ (hreach ρ s0 hag0)
  intro sf ⟨ρ', hag', _⟩
  rw [hag'.status]
  rcases hdone with ⟨hterm, _⟩ | ⟨hoom_st, _⟩
  · exact status_ne_running_of_isTerminated hterm
  · rw [hoom_st]; intro h; cases h

/-- Convenience specialization of `processRunsTo_and_safe_of_partialReachableSafe` for cleanly
    terminated (`.Exited` or `.Signaled`) chains. -/
theorem processRunsTo_and_safe_of_partialReachableSafe_terminated
    {Safe : Arm64.State → Prop} {ρ : Nat → BitVec 64}
    {ps0 psFinal : Arm64PartialFastState} {s0 : Arm64.State}
    {post : AsmCore.Process.ProcessOutcome → Prop}
    {oom : Arm64.State → Prop}
    (hag0 : ps0.Agrees ρ s0)
    (hreach : PartialReachableSafe Safe ps0 psFinal)
    (hterm : isTerminatedStatus psFinal.fs.status = true)
    (hpost : ∀ out, FastOutcomeAgrees psFinal out → post out) :
    Arm64.Process.ProcessRunsTo Arm64.Program.pureMem s0 post oom ∧
    (∀ u, Arm64.Steps Arm64.Program.pureMem s0 u → u.status = .Running → Safe u) :=
  processRunsTo_and_safe_of_partialReachableSafe hag0 hreach (Or.inl ⟨hterm, hpost⟩)

/-- Whole-binary `Arm64.Process.ElfRunsTo` theorem assembled from `fastCheckElfDescFor`,
    `initElfPartialState`, a multi-chunk `PartialReachable ps0 psFinal` proof, and terminal
    outcome validation. -/
theorem elfRunsTo_of_partialReachable
    {desc : FastElfCore.FastElfDesc} {elfBytes : List (BitVec 8)}
    {inputs : AsmCore.Process.ProcessInputs} {staticLoEnd : Nat}
    {ps0 psFinal : Arm64PartialFastState}
    {post : AsmCore.Process.ProcessOutcome → Prop}
    {oom : AsmCore.Process.ProcessInputs → Arm64.State → Prop}
    (hc : FastElfCore.fastCheckElfDescFor Arm64.Process.arm64ElfCfg elfBytes desc = true)
    (hinit : initElfPartialState desc elfBytes inputs staticLoEnd = some ps0)
    (hreach : PartialReachable ps0 psFinal)
    (hdone :
      (isTerminatedStatus psFinal.fs.status = true ∧
        ∀ out, FastOutcomeAgrees psFinal out → post out) ∨
      (psFinal.fs.status = .OutOfMemory ∧
        ∀ ρ' sf, psFinal.Agrees ρ' sf → oom inputs sf)) :
    Arm64.Process.ElfRunsTo elfBytes (· = inputs) (fun _ out => post out) oom
      Arm64.Program.pureMem := by
  obtain ⟨img, hparse, _, _, _, _, _, _, _⟩ :=
    FastElfDesc.parseFor_and_lookup_of_fastCheckElfDescFor hc
  refine ⟨img, hparse, fun inp hinp => ?_⟩
  subst hinp
  obtain ⟨s0, hload, hag0⟩ := initElfPartialState_exists_loadState hc hparse hinit
  refine ⟨s0, hload, processRunsTo_of_partialReachable hag0 hreach ?_⟩
  rcases hdone with h1 | ⟨hoom_st, hoom_fn⟩
  · exact Or.inl h1
  · exact Or.inr ⟨hoom_st, fun ρ' sf hag' _ => hoom_fn ρ' sf hag'⟩

/-- Whole-binary `ElfRunsTo` plus universal safety along every reachable `.Running` state from
    `fastCheckElfDescFor`, `initElfPartialState`, and `PartialReachableSafe Safe ps0 psFinal`. -/
theorem elfRunsTo_and_safe_of_partialReachableSafe
    {Safe : Arm64.State → Prop}
    {desc : FastElfCore.FastElfDesc} {elfBytes : List (BitVec 8)}
    {inputs : AsmCore.Process.ProcessInputs} {staticLoEnd : Nat}
    {ps0 psFinal : Arm64PartialFastState}
    {post : AsmCore.Process.ProcessOutcome → Prop}
    {oom : Arm64.State → Prop}
    (hc : FastElfCore.fastCheckElfDescFor Arm64.Process.arm64ElfCfg elfBytes desc = true)
    (hinit : initElfPartialState desc elfBytes inputs staticLoEnd = some ps0)
    (hreach : PartialReachableSafe Safe ps0 psFinal)
    (hdone :
      (isTerminatedStatus psFinal.fs.status = true ∧
        ∀ out, FastOutcomeAgrees psFinal out → post out) ∨
      (psFinal.fs.status = .OutOfMemory ∧
        ∀ ρ' sf, psFinal.Agrees ρ' sf → oom sf)) :
    ∃ img,
      Arm64.Process.ElfImage.parse elfBytes = .ok img ∧
      ∃ s0, img.loadState inputs = .ok s0 ∧
        Arm64.Process.ProcessRunsTo Arm64.Program.pureMem s0 post oom ∧
        (∀ u, Arm64.Steps Arm64.Program.pureMem s0 u → u.status = .Running → Safe u) := by
  obtain ⟨img, hparse, _, _, _, _, _, _, _⟩ :=
    FastElfDesc.parseFor_and_lookup_of_fastCheckElfDescFor hc
  obtain ⟨s0, hload, hag0⟩ := initElfPartialState_exists_loadState hc hparse hinit
  refine ⟨img, hparse, s0, hload, processRunsTo_and_safe_of_partialReachableSafe hag0 hreach ?_⟩
  rcases hdone with h1 | ⟨hoom_st, hoom_fn⟩
  · exact Or.inl h1
  · exact Or.inr ⟨hoom_st, fun ρ' sf hag' _ => hoom_fn ρ' sf hag'⟩

/-- Convenience specialization of `elfRunsTo_and_safe_of_partialReachableSafe` yielding standard
    `Arm64.Process.ElfRunsTo` together with universal safety for every loaded initial state `s0`. -/
theorem elfRunsTo_of_partialReachableSafe_terminated
    {Safe : Arm64.State → Prop}
    {desc : FastElfCore.FastElfDesc} {elfBytes : List (BitVec 8)}
    {inputs : AsmCore.Process.ProcessInputs} {staticLoEnd : Nat}
    {ps0 psFinal : Arm64PartialFastState}
    {post : AsmCore.Process.ProcessOutcome → Prop}
    {oom : AsmCore.Process.ProcessInputs → Arm64.State → Prop}
    (hc : FastElfCore.fastCheckElfDescFor Arm64.Process.arm64ElfCfg elfBytes desc = true)
    (hinit : initElfPartialState desc elfBytes inputs staticLoEnd = some ps0)
    (hreach : PartialReachableSafe Safe ps0 psFinal)
    (hterm : isTerminatedStatus psFinal.fs.status = true)
    (hpost : ∀ out, FastOutcomeAgrees psFinal out → post out) :
    Arm64.Process.ElfRunsTo elfBytes (· = inputs) (fun _ out => post out) oom
      Arm64.Program.pureMem ∧
    (∀ img s0,
      Arm64.Process.ElfImage.parse elfBytes = .ok img →
      img.loadState inputs = .ok s0 →
      ∀ u, Arm64.Steps Arm64.Program.pureMem s0 u → u.status = .Running → Safe u) := by
  refine ⟨elfRunsTo_of_partialReachable hc hinit hreach.toPartialReachable (Or.inl ⟨hterm, hpost⟩),
    fun img s0 hparse hload => ?_⟩
  have hag0 := initElfPartialState_agrees hc hparse hload hinit
  exact (processRunsTo_and_safe_of_partialReachableSafe_terminated
    (oom := oom inputs) hag0 hreach hterm hpost).2

end ProofLib.Arm64.FastExec

end
