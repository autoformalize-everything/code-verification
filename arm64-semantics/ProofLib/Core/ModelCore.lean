/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Process.Semantics
public import ProofLib.Core.WorldCore
public import ProofLib.Core.VaSlotsCore
public import Iris.BI.DerivedLaws

/-!
# ISA-Neutral Operational Execution Model, Memory Pool, & Adequacy (`ProofLib.Core.ModelCore`)

- **Layer / Role**: Internal engine model (`ProofLib:Core`, zero ISA-specific imports).
- **Purpose**: Factors the architecture-independent step-indexed execution model over
  `AsmCore.Process.Machine` and `WorldURCore V DivW` so concrete ISA backends supply only their
  `LinuxModelArch` witness plus ISA-specific instruction/syscall rules:
  1. Generic `UPred` / `bupd` pure-extraction and separation-logic combinators.
  2. Small-step operational laws (`StepsNCore`, `MachineOpLaws`, `LinuxModelArch`) and inductive
     demonic safety witnesses (`SafeRunCore`, `SafeRunOrCore`, `SafeRunTraceCore`, `addHorizonCore`)
     bridging to `AsmCore.Process.ProcessRunsTo` and `ProcessPartialRunsTo`.
  3. Continuation-passing execution anchor `ExecAtRawCore`, `bupd_execAtRawCore`,
     `execAtRawCore_mono`, and generic single-step / materialization rules.
  4. Byte-level `AsmCore.Memory` & `MachineRelPropCore` correspondence, `writeBytes` update rules,
     frozen-cell preservation, and `fragCodeAtCore → fragPtsToCore .discard` conversion.
  5. Initial-world memory pool (`memPoolFragCore`, `rangeDomCore`), base/full/`brk` world
     initialization (`stateBaseFragAtCore`, `fullStateFragAtCore`, `fullStateFragBrkCore`),
     ELF stack-bound helpers, and process adequacy (`adequacy_safeRunOr_raw_core`,
     `adequacy_processRunsTo_raw_core`, `adequacy_processPartialRunsTo_or_stop_raw_core`).
  6. Excused-stop rules, non-terminating loop divergence (`diverge_loop_step_raw_core`), and
     horizon-unrolled partial-correctness loop rules (`reachesRawCore_partial_loop_multi`,
     `reachesRawCore_partial_loop_here`).
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep

open AsmCore AsmCore.Process

/-! ## 1. Pure `bupd` & Separation-Logic Combinators in `UPred` -/

/-- Soundness of the basic update modality on pure propositions in `UPred M`. -/
theorem bupd_pure_elim_core {M : Type} [Iris.UCMRA M] {φ : Prop} :
    (|==> (⌜φ⌝ : Iris.UPred M)) ⊢ ⌜φ⌝ := by
  intro n x h
  have hv : ✓{0} (x.val • (Iris.UORA.unit : M)) := by
    rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
    exact Iris.ORA.validN_of_le (Nat.zero_le n) x.property
  rcases h 0 Iris.UORA.unit (Nat.zero_le n) hv with ⟨_, _, hφ⟩
  exact hφ

theorem pure_sep_intro_l_core {M : Type} [Iris.UCMRA M] {φ : Prop} {P Q : Iris.UPred M}
    (hφ : φ) (h : P ⊢ Q) :
    P ⊢ iprop(⌜φ⌝ ∗ Q) :=
  Iris.BI.sep_intro_emp_valid_left (Iris.BI.pure_intro hφ) h

theorem pure_sep_elim_l_core {M : Type} [Iris.UCMRA M] {φ : Prop} {Q R : Iris.UPred M}
    (h : φ → (Q ⊢ R)) :
    iprop(⌜φ⌝ ∗ Q) ⊢ R :=
  (Iris.BI.sep_mono_left Iris.BI.persistently_pure.2).trans <|
    Iris.BI.persistently_and_iff_sep.2.trans <|
      (Iris.BI.and_mono_left Iris.BI.persistently_elim).trans (Iris.BI.pure_elim_left h)

theorem assert_pure_l_core {M : Type} [Iris.UCMRA M] {φ : Prop} {P : Iris.UPred M}
    (h : P ⊢ ⌜φ⌝) :
    P ⊢ iprop(⌜φ⌝ ∗ P) :=
  (Iris.BI.and_intro (h.trans Iris.BI.persistently_pure.2) .rfl).trans <|
    Iris.BI.persistently_and_imp_sep.trans (Iris.BI.sep_mono_left Iris.BI.persistently_elim)

theorem sep_elim_l_core {M : Type} [Iris.UCMRA M] {P Q : Iris.UPred M} :
    iprop(P ∗ Q) ⊢ P := by
  intro n x ⟨x1, x2, hx, hp, _⟩
  exact Iris.UPred.mono P hp ((Iris.IncOrd.incN_ordN (Iris.ORA.incN_op_left n x1 x2)).trans hx) (Nat.le_refl n)

theorem sep_elim_r_core {M : Type} [Iris.UCMRA M] {P Q : Iris.UPred M} :
    iprop(P ∗ Q) ⊢ Q :=
  Iris.BI.sep_symm.trans sep_elim_l_core

theorem sep4_rot_core {M : Type} [Iris.UCMRA M] {A B C D : Iris.UPred M} :
    iprop((A ∗ B) ∗ (C ∗ D)) ⊢ iprop((B ∗ C) ∗ (D ∗ A)) := by
  refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans ?_
  refine Iris.BI.sep_assoc.mp.trans ?_
  refine (Iris.BI.sep_mono .rfl ?_).trans Iris.BI.sep_assoc.mpr
  refine Iris.BI.sep_assoc.mpr.trans ?_
  refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans ?_
  exact Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_symm)

/-! ## 2. Operational Machine Laws & Inductive Demonic Safety Witnesses -/

/-- `k`-step transition relation over `M.Step prog`. -/
inductive StepsNCore (M : Machine) (prog : M.Program) : Nat → M.State → M.State → Prop where
  | zero (s : M.State) : StepsNCore M prog 0 s s
  | succ {k : Nat} {s1 s2 s3 : M.State}
      (h1 : M.Step prog s1 s2) (h2 : StepsNCore M prog k s2 s3) :
      StepsNCore M prog (k + 1) s1 s3

/-- Minimal small-step / multi-step operational laws connecting `M.Step`, `M.Steps`, `M.StepsTrace`,
    and `M.StepReachesTrace` for an `AsmCore.Process.Machine`. -/
structure MachineOpLaws (M : Machine) where
  stepEffects : M.Program → M.State → M.State → List M.Effect
  step_status_running : ∀ {prog : M.Program} {s s' : M.State},
    M.Step prog s s' → M.statusOf s = .Running
  steps_refl : ∀ {prog : M.Program} (s : M.State), M.Steps prog s s
  steps_step : ∀ {prog : M.Program} {s1 s2 s3 : M.State},
    M.Step prog s1 s2 → M.Steps prog s2 s3 → M.Steps prog s1 s3
  steps_to_stepsN : ∀ {prog : M.Program} {s1 s2 : M.State},
    M.Steps prog s1 s2 → ∃ k : Nat, StepsNCore M prog k s1 s2
  stepsTrace_refl : ∀ {prog : M.Program} (s : M.State), M.StepsTrace prog s s []
  stepsTrace_step : ∀ {prog : M.Program} {s1 s2 s3 : M.State} {tr : List M.Effect},
    M.Step prog s1 s2 → M.StepsTrace prog s2 s3 tr →
    M.StepsTrace prog s1 s3 (stepEffects prog s1 s2 ++ tr)
  stepsTrace_ind : ∀ {prog : M.Program} {P : M.State → M.State → List M.Effect → Prop},
    (∀ s, P s s []) →
    (∀ s1 s2 s3 tr, M.Step prog s1 s2 → M.StepsTrace prog s2 s3 tr →
      P s2 s3 tr → P s1 s3 (stepEffects prog s1 s2 ++ tr)) →
    ∀ {s1 s2 tr}, M.StepsTrace prog s1 s2 tr → P s1 s2 tr
  stepReachesTrace_here : ∀ {prog : M.Program} {done : M.State → List M.Effect → Prop}
    {s : M.State} {tr : List M.Effect},
    done s tr → M.StepReachesTrace prog done s tr
  stepReachesTrace_step : ∀ {prog : M.Program} {done : M.State → List M.Effect → Prop}
    {s : M.State} {tr : List M.Effect},
    M.statusOf s = .Running →
    (∃ s', M.Step prog s s') →
    (∀ s', M.Step prog s s' → M.StepReachesTrace prog done s' (tr ++ stepEffects prog s s')) →
    M.StepReachesTrace prog done s tr
  stepReachesTrace_ind : ∀ {prog : M.Program} {done : M.State → List M.Effect → Prop}
    {P : M.State → List M.Effect → Prop},
    (∀ s tr, done s tr → P s tr) →
    (∀ s tr, M.statusOf s = .Running →
      (∃ s', M.Step prog s s') →
      (∀ s', M.Step prog s s' → M.StepReachesTrace prog done s' (tr ++ stepEffects prog s s')) →
      (∀ s', M.Step prog s s' → P s' (tr ++ stepEffects prog s s')) →
      P s tr) →
    ∀ {s tr}, M.StepReachesTrace prog done s tr → P s tr

/-- ISA-agnostic operational + resource-view architecture bundle pairing a Linux user-space
    `AsmCore.Process.Machine` (`M`) with its `LinuxCpuView M.State Regs`, PC projection, and
    operational laws. -/
structure LinuxModelArch (M : Machine) (Regs DivW : Type) where
  view : LinuxCpuView M.State Regs
  statePc : M.State → BitVec 64
  stateDit : M.State → Bool := fun _ => false
  opLaws : MachineOpLaws M
  step_exists_of_running : ∀ {s : M.State}, M.statusOf s = .Running →
    ∃ s', M.Step M.defaultProg s s'

/-- Inductive demonic total-correctness witness over `stepRel`: every execution branch from `s`
    terminates in finitely many valid machine steps without faulting, halting on unmapped code, or
    exhausting memory, and its terminated `ProcessOutcome` satisfies `onExit`. -/
inductive SafeRunCore {State : Type} (statusOf : State → ExecStatus)
    (osOf : State → LinuxOsState) (stepRel : State → State → Prop)
    (onExit : ProcessOutcome → Prop) : State → Prop where
  | exited {s : State} {code : BitVec 64}
      (hst : statusOf s = .Exited code)
      (hout : onExit (ProcessOutcome.ofOsState code (osOf s))) :
      SafeRunCore statusOf osOf stepRel onExit s
  | signaled {s : State} {sig : BitVec 7}
      (hst : statusOf s = .Signaled sig)
      (hout : onExit (ProcessOutcome.ofOsSignal sig (osOf s))) :
      SafeRunCore statusOf osOf stepRel onExit s
  | step {s : State}
      (hrun : statusOf s = .Running)
      (hprog : ∃ s', stepRel s s')
      (hnext : ∀ s', stepRel s s' → SafeRunCore statusOf osOf stepRel onExit s') :
      SafeRunCore statusOf osOf stepRel onExit s

namespace SafeRunCore

theorem mono {State : Type} {statusOf : State → ExecStatus}
    {osOf : State → LinuxOsState} {stepRel : State → State → Prop}
    {onExit1 onExit2 : ProcessOutcome → Prop}
    (himp : ∀ out, onExit1 out → onExit2 out) {s : State}
    (h : SafeRunCore statusOf osOf stepRel onExit1 s) :
    SafeRunCore statusOf osOf stepRel onExit2 s := by
  induction h with
  | exited hst hout => exact .exited hst (himp _ hout)
  | signaled hst hout => exact .signaled hst (himp _ hout)
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem steps_inv {M : Machine} (L : MachineOpLaws M) {onExit : ProcessOutcome → Prop}
    {s0 s' : M.State} {tr : List M.Effect}
    (h : SafeRunCore M.statusOf M.osOf (M.Step M.defaultProg) onExit s0)
    (hsteps : M.StepsTrace M.defaultProg s0 s' tr) :
    SafeRunCore M.statusOf M.osOf (M.Step M.defaultProg) onExit s' := by
  refine L.stepsTrace_ind
    (P := fun a b _ => SafeRunCore M.statusOf M.osOf (M.Step M.defaultProg) onExit a →
      SafeRunCore M.statusOf M.osOf (M.Step M.defaultProg) onExit b)
    (fun _ ha => ha)
    (fun s1 s2 _ _ h1 _ ih ha => by
      cases ha with
      | exited hst _ =>
        have hr := L.step_status_running h1
        rw [hst] at hr; cases hr
      | signaled hst _ =>
        have hr := L.step_status_running h1
        rw [hst] at hr; cases hr
      | step _ _ hnext => exact ih (hnext _ h1))
    hsteps h

theorem to_processPartialRunsTo {M : Machine} (L : MachineOpLaws M)
    {onExit : ProcessOutcome → Prop} {s0 : M.State}
    (h : SafeRunCore M.statusOf M.osOf (M.Step M.defaultProg) onExit s0) :
    ProcessPartialRunsTo M M.defaultProg s0 onExit (fun _ => False) := by
  intro s' tr hsteps
  refine ⟨trivial, ?_⟩
  cases steps_inv L h hsteps with
  | exited hst hout =>
    exact Or.inl ⟨_, Or.inl ⟨_, hst, rfl⟩, hout, trivial⟩
  | signaled hst hout =>
    exact Or.inl ⟨_, Or.inr ⟨_, hst, rfl⟩, hout, trivial⟩
  | step hrun hprog _ =>
    exact Or.inr (Or.inr ⟨hrun, hprog⟩)

/-- `SafeRunCore` implies trusted `ProcessRunsTo M M.defaultProg` with zero OOM allowance. -/
theorem to_processRunsTo {M : Machine} (L : MachineOpLaws M)
    {onExit : ProcessOutcome → Prop} {s0 : M.State}
    (h : SafeRunCore M.statusOf M.osOf (M.Step M.defaultProg) onExit s0) :
    ProcessRunsTo M M.defaultProg s0 onExit (fun _ => False) := by
  suffices ∀ tr, M.StepReachesTrace M.defaultProg (fun sf _ =>
      (∃ out, ProcessTerminatedOutcome M sf out ∧ onExit out ∧ True) ∨
      (M.statusOf sf = .OutOfMemory ∧ False)) s0 tr from this []
  induction h with
  | exited hst hout =>
    intro tr; exact L.stepReachesTrace_here (Or.inl ⟨_, Or.inl ⟨_, hst, rfl⟩, hout, trivial⟩)
  | signaled hst hout =>
    intro tr; exact L.stepReachesTrace_here (Or.inl ⟨_, Or.inr ⟨_, hst, rfl⟩, hout, trivial⟩)
  | step hrun hprog _ ih =>
    intro tr; exact L.stepReachesTrace_step hrun hprog (fun s' hstep => ih s' hstep _)

end SafeRunCore

/-- Inductive demonic safety witness for `stepRel` execution from `s` allowing termination
    satisfying `onExit` or `ExecStatus.OutOfMemory`. -/
inductive SafeRunOomCore {State : Type} (statusOf : State → ExecStatus)
    (osOf : State → LinuxOsState) (stepRel : State → State → Prop)
    (onExit : ProcessOutcome → Prop) : State → Prop where
  | exited {s : State} {code : BitVec 64}
      (hst : statusOf s = .Exited code)
      (hout : onExit (ProcessOutcome.ofOsState code (osOf s))) :
      SafeRunOomCore statusOf osOf stepRel onExit s
  | signaled {s : State} {sig : BitVec 7}
      (hst : statusOf s = .Signaled sig)
      (hout : onExit (ProcessOutcome.ofOsSignal sig (osOf s))) :
      SafeRunOomCore statusOf osOf stepRel onExit s
  | oom {s : State}
      (hst : statusOf s = .OutOfMemory) :
      SafeRunOomCore statusOf osOf stepRel onExit s
  | step {s : State}
      (hrun : statusOf s = .Running)
      (hprog : ∃ s', stepRel s s')
      (hnext : ∀ s', stepRel s s' → SafeRunOomCore statusOf osOf stepRel onExit s') :
      SafeRunOomCore statusOf osOf stepRel onExit s

namespace SafeRunOomCore

theorem mono {State : Type} {statusOf : State → ExecStatus}
    {osOf : State → LinuxOsState} {stepRel : State → State → Prop}
    {onExit1 onExit2 : ProcessOutcome → Prop}
    (himp : ∀ out, onExit1 out → onExit2 out) {s : State}
    (h : SafeRunOomCore statusOf osOf stepRel onExit1 s) :
    SafeRunOomCore statusOf osOf stepRel onExit2 s := by
  induction h with
  | exited hst hout => exact .exited hst (himp _ hout)
  | signaled hst hout => exact .signaled hst (himp _ hout)
  | oom hst => exact .oom hst
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem steps_inv {M : Machine} (L : MachineOpLaws M) {onExit : ProcessOutcome → Prop}
    {s0 s' : M.State} {tr : List M.Effect}
    (h : SafeRunOomCore M.statusOf M.osOf (M.Step M.defaultProg) onExit s0)
    (hsteps : M.StepsTrace M.defaultProg s0 s' tr) :
    SafeRunOomCore M.statusOf M.osOf (M.Step M.defaultProg) onExit s' := by
  refine L.stepsTrace_ind
    (P := fun a b _ => SafeRunOomCore M.statusOf M.osOf (M.Step M.defaultProg) onExit a →
      SafeRunOomCore M.statusOf M.osOf (M.Step M.defaultProg) onExit b)
    (fun _ ha => ha)
    (fun s1 s2 _ _ h1 _ ih ha => by
      cases ha with
      | exited hst _ =>
        have hr := L.step_status_running h1
        rw [hst] at hr; cases hr
      | signaled hst _ =>
        have hr := L.step_status_running h1
        rw [hst] at hr; cases hr
      | oom hst =>
        have hr := L.step_status_running h1
        rw [hst] at hr; cases hr
      | step _ _ hnext => exact ih (hnext _ h1))
    hsteps h

theorem to_processPartialRunsTo {M : Machine} (L : MachineOpLaws M)
    {onExit : ProcessOutcome → Prop} {s0 : M.State}
    (h : SafeRunOomCore M.statusOf M.osOf (M.Step M.defaultProg) onExit s0) :
    ProcessPartialRunsTo M M.defaultProg s0 onExit (fun _ => True) := by
  intro s' tr hsteps
  refine ⟨trivial, ?_⟩
  cases steps_inv L h hsteps with
  | exited hst hout =>
    exact Or.inl ⟨_, Or.inl ⟨_, hst, rfl⟩, hout, trivial⟩
  | signaled hst hout =>
    exact Or.inl ⟨_, Or.inr ⟨_, hst, rfl⟩, hout, trivial⟩
  | oom hst =>
    exact Or.inr (Or.inl ⟨hst, trivial⟩)
  | step hrun hprog _ =>
    exact Or.inr (Or.inr ⟨hrun, hprog⟩)

/-- `SafeRunOomCore` implies trusted `ProcessRunsTo M M.defaultProg` with unconditional OOM allowance. -/
theorem to_processRunsTo {M : Machine} (L : MachineOpLaws M)
    {onExit : ProcessOutcome → Prop} {s0 : M.State}
    (h : SafeRunOomCore M.statusOf M.osOf (M.Step M.defaultProg) onExit s0) :
    ProcessRunsTo M M.defaultProg s0 onExit (fun _ => True) := by
  suffices ∀ tr, M.StepReachesTrace M.defaultProg (fun sf _ =>
      (∃ out, ProcessTerminatedOutcome M sf out ∧ onExit out ∧ True) ∨
      (M.statusOf sf = .OutOfMemory ∧ True)) s0 tr from this []
  induction h with
  | exited hst hout =>
    intro tr; exact L.stepReachesTrace_here (Or.inl ⟨_, Or.inl ⟨_, hst, rfl⟩, hout, trivial⟩)
  | signaled hst hout =>
    intro tr; exact L.stepReachesTrace_here (Or.inl ⟨_, Or.inr ⟨_, hst, rfl⟩, hout, trivial⟩)
  | oom hst =>
    intro tr; exact L.stepReachesTrace_here (Or.inr ⟨hst, trivial⟩)
  | step hrun hprog _ ih =>
    intro tr; exact L.stepReachesTrace_step hrun hprog (fun s' hstep => ih s' hstep _)

end SafeRunOomCore

/-- Inductive demonic safety witness for `stepRel` execution from `s` allowing termination
    satisfying `onExit`, `ExecStatus.OutOfMemory`, or an OOM-mode stop predicate `onOomStop`
    (used by `reachesRaw_prog_lift` to intercept continuation points). -/
inductive SafeRunOomOrCore {State : Type} (statusOf : State → ExecStatus)
    (osOf : State → LinuxOsState) (stepRel : State → State → Prop)
    (onExit : ProcessOutcome → Prop) (onOomStop : State → Prop) : State → Prop where
  | exited {s : State} {code : BitVec 64}
      (hst : statusOf s = .Exited code)
      (hout : onExit (ProcessOutcome.ofOsState code (osOf s))) :
      SafeRunOomOrCore statusOf osOf stepRel onExit onOomStop s
  | signaled {s : State} {sig : BitVec 7}
      (hst : statusOf s = .Signaled sig)
      (hout : onExit (ProcessOutcome.ofOsSignal sig (osOf s))) :
      SafeRunOomOrCore statusOf osOf stepRel onExit onOomStop s
  | oom {s : State}
      (hst : statusOf s = .OutOfMemory) :
      SafeRunOomOrCore statusOf osOf stepRel onExit onOomStop s
  | stop {s : State}
      (hrun : statusOf s = .Running)
      (hstop : onOomStop s) :
      SafeRunOomOrCore statusOf osOf stepRel onExit onOomStop s
  | step {s : State}
      (hrun : statusOf s = .Running)
      (hprog : ∃ s', stepRel s s')
      (hnext : ∀ s', stepRel s s' → SafeRunOomOrCore statusOf osOf stepRel onExit onOomStop s') :
      SafeRunOomOrCore statusOf osOf stepRel onExit onOomStop s

namespace SafeRunOomOrCore

theorem mono_exit {State : Type} {statusOf : State → ExecStatus}
    {osOf : State → LinuxOsState} {stepRel : State → State → Prop}
    {onExit1 onExit2 : ProcessOutcome → Prop} {onOomStop : State → Prop}
    (himp : ∀ out, onExit1 out → onExit2 out) {s : State}
    (h : SafeRunOomOrCore statusOf osOf stepRel onExit1 onOomStop s) :
    SafeRunOomOrCore statusOf osOf stepRel onExit2 onOomStop s := by
  induction h with
  | exited hst hout => exact .exited hst (himp _ hout)
  | signaled hst hout => exact .signaled hst (himp _ hout)
  | oom hst => exact .oom hst
  | stop hrun hstop => exact .stop hrun hstop
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem to_safeRunOom {State : Type} {statusOf : State → ExecStatus}
    {osOf : State → LinuxOsState} {stepRel : State → State → Prop}
    {onExit : ProcessOutcome → Prop} {s : State}
    (h : SafeRunOomOrCore statusOf osOf stepRel onExit (fun _ => False) s) :
    SafeRunOomCore statusOf osOf stepRel onExit s := by
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | oom hst => exact .oom hst
  | stop _ hstop => exact False.elim hstop
  | step hrun hprog _ ih => exact .step hrun hprog ih

end SafeRunOomOrCore

theorem SafeRunOomCore.to_safeRunOomOr {State : Type} {statusOf : State → ExecStatus}
    {osOf : State → LinuxOsState} {stepRel : State → State → Prop}
    {onExit : ProcessOutcome → Prop} {onOomStop : State → Prop} {s : State}
    (h : SafeRunOomCore statusOf osOf stepRel onExit s) :
    SafeRunOomOrCore statusOf osOf stepRel onExit onOomStop s := by
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | oom hst => exact .oom hst
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem SafeRunCore.to_safeRunOom {State : Type} {statusOf : State → ExecStatus}
    {osOf : State → LinuxOsState} {stepRel : State → State → Prop}
    {onExit : ProcessOutcome → Prop} {s : State}
    (h : SafeRunCore statusOf osOf stepRel onExit s) :
    SafeRunOomCore statusOf osOf stepRel onExit s := by
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | step hrun hprog _ ih => exact .step hrun hprog ih

/-- Inductive demonic safety witness for `stepRel` execution from `s` up to either normal
    process termination (`onExit`) or reaching a running excused-stop state (`onStop`). -/
inductive SafeRunOrCore {State : Type} (statusOf : State → ExecStatus)
    (osOf : State → LinuxOsState) (stepRel : State → State → Prop)
    (onExit : ProcessOutcome → Prop) (onStop : State → Prop) :
    State → Prop where
  | exited {s : State} {code : BitVec 64}
      (hst : statusOf s = .Exited code)
      (hout : onExit (ProcessOutcome.ofOsState code (osOf s))) :
      SafeRunOrCore statusOf osOf stepRel onExit onStop s
  | signaled {s : State} {sig : BitVec 7}
      (hst : statusOf s = .Signaled sig)
      (hout : onExit (ProcessOutcome.ofOsSignal sig (osOf s))) :
      SafeRunOrCore statusOf osOf stepRel onExit onStop s
  | stop {s : State}
      (hrun : statusOf s = .Running)
      (hstop : onStop s) :
      SafeRunOrCore statusOf osOf stepRel onExit onStop s
  | step {s : State}
      (hrun : statusOf s = .Running)
      (hprog : ∃ s', stepRel s s')
      (hnext : ∀ s', stepRel s s' → SafeRunOrCore statusOf osOf stepRel onExit onStop s') :
      SafeRunOrCore statusOf osOf stepRel onExit onStop s

namespace SafeRunOrCore

theorem mono {State : Type} {statusOf : State → ExecStatus}
    {osOf : State → LinuxOsState} {stepRel : State → State → Prop}
    {onExit1 onExit2 : ProcessOutcome → Prop} {onStop1 onStop2 : State → Prop}
    (hexit : ∀ out, onExit1 out → onExit2 out)
    (hstop : ∀ s, onStop1 s → onStop2 s)
    {s : State} (h : SafeRunOrCore statusOf osOf stepRel onExit1 onStop1 s) :
    SafeRunOrCore statusOf osOf stepRel onExit2 onStop2 s := by
  induction h with
  | exited hst hout => exact .exited hst (hexit _ hout)
  | signaled hst hout => exact .signaled hst (hexit _ hout)
  | stop hrun hs => exact .stop hrun (hstop _ hs)
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem mono_exit {State : Type} {statusOf : State → ExecStatus}
    {osOf : State → LinuxOsState} {stepRel : State → State → Prop}
    {onExit1 onExit2 : ProcessOutcome → Prop} {onStop : State → Prop}
    (himp : ∀ out, onExit1 out → onExit2 out) {s : State}
    (h : SafeRunOrCore statusOf osOf stepRel onExit1 onStop s) :
    SafeRunOrCore statusOf osOf stepRel onExit2 onStop s :=
  h.mono himp (fun _ hs => hs)

theorem of_safeRun {State : Type} {statusOf : State → ExecStatus}
    {osOf : State → LinuxOsState} {stepRel : State → State → Prop}
    {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {s : State} (h : SafeRunCore statusOf osOf stepRel onExit s) :
    SafeRunOrCore statusOf osOf stepRel onExit onStop s := by
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem to_safeRun_or_stop {M : Machine} (L : MachineOpLaws M)
    {onExit : ProcessOutcome → Prop} {onStop : M.State → Prop} {s0 : M.State}
    (h : SafeRunOrCore M.statusOf M.osOf (M.Step M.defaultProg) onExit onStop s0) :
    SafeRunCore M.statusOf M.osOf (M.Step M.defaultProg) onExit s0 ∨
      (∃ u, M.Steps M.defaultProg s0 u ∧ M.statusOf u = .Running ∧ onStop u) := by
  induction h with
  | exited hst hout => exact .inl (.exited hst hout)
  | signaled hst hout => exact .inl (.signaled hst hout)
  | stop hrun hstop => exact .inr ⟨_, L.steps_refl _, hrun, hstop⟩
  | @step s hrun hprog _ ih =>
    by_cases hreach : ∃ s', M.Step M.defaultProg s s' ∧
        ∃ u, M.Steps M.defaultProg s' u ∧ M.statusOf u = .Running ∧ onStop u
    · obtain ⟨s', hstep, u, hsteps, hurun, hustop⟩ := hreach
      exact .inr ⟨u, L.steps_step hstep hsteps, hurun, hustop⟩
    · refine .inl (.step hrun hprog fun s' hstep => ?_)
      rcases ih s' hstep with hsafe | hstop
      · exact hsafe
      · exact False.elim (hreach ⟨s', hstep, hstop⟩)

theorem iff_safeRun {M : Machine} (L : MachineOpLaws M)
    {onExit : ProcessOutcome → Prop} {s : M.State} :
    SafeRunOrCore M.statusOf M.osOf (M.Step M.defaultProg) onExit (fun _ => False) s ↔
      SafeRunCore M.statusOf M.osOf (M.Step M.defaultProg) onExit s := by
  refine ⟨fun h => ?_, of_safeRun⟩
  rcases h.to_safeRun_or_stop L with hsafe | ⟨_, _, _, hf⟩
  · exact hsafe
  · exact False.elim hf

theorem to_processRunsTo_or_stop {M : Machine} (L : MachineOpLaws M)
    {onExit : ProcessOutcome → Prop} {onStop : M.State → Prop} {s0 : M.State}
    (h : SafeRunOrCore M.statusOf M.osOf (M.Step M.defaultProg) onExit onStop s0) :
    ProcessRunsTo M M.defaultProg s0 onExit (fun _ => False) ∨
      (∃ u, M.Steps M.defaultProg s0 u ∧ M.statusOf u = .Running ∧ onStop u) := by
  rcases h.to_safeRun_or_stop L with hsafe | hstop
  · exact .inl (hsafe.to_processRunsTo L)
  · exact .inr hstop

/-- Convert a `SafeRunOrCore` witness with `onExit := fun _ => False` into both safe termination
    (`ProcessRunsTo M M.defaultProg s0 (fun _ => True) (fun _ => False)`) and an arbitrary
    whole-state postcondition `P sf out` over every reachable terminated state, given that every
    running `onStop` state steps in one transition to a terminated state satisfying `P`. -/
theorem to_processRunsTo_and_terminated {M : Machine} (L : MachineOpLaws M)
    {onStop : M.State → Prop} {P : M.State → ProcessOutcome → Prop} {s0 : M.State}
    (h : SafeRunOrCore M.statusOf M.osOf (M.Step M.defaultProg) (fun _ => False) onStop s0)
    (hstop_step : ∀ u, M.statusOf u = .Running → onStop u →
      (∃ s', M.Step M.defaultProg u s') ∧
      (∀ s', M.Step M.defaultProg u s' → ∃ out, ProcessTerminatedOutcome M s' out ∧ P s' out)) :
    ProcessRunsTo M M.defaultProg s0 (fun _ => True) (fun _ => False) ∧
      (∀ sf out, M.Steps M.defaultProg s0 sf → ProcessTerminatedOutcome M sf out → P sf out) := by
  have hsafe : SafeRunCore M.statusOf M.osOf (M.Step M.defaultProg) (fun _ => True) s0 := by
    induction h with
    | exited _ hout => exact False.elim hout
    | signaled _ hout => exact False.elim hout
    | stop hrun hstop =>
      obtain ⟨hprog, hterm⟩ := hstop_step _ hrun hstop
      refine .step hrun hprog fun s' hs' => ?_
      obtain ⟨_, hpo, _⟩ := hterm s' hs'
      rcases hpo with ⟨code, hst, _⟩ | ⟨sig, hst, _⟩
      · exact .exited hst trivial
      · exact .signaled hst trivial
    | step hrun hprog _ ih => exact .step hrun hprog ih
  have htermAll : ∀ k sf out, StepsNCore M M.defaultProg k s0 sf →
      ProcessTerminatedOutcome M sf out → P sf out := by
    clear hsafe
    induction h with
    | exited _ hout => exact False.elim hout
    | signaled _ hout => exact False.elim hout
    | stop hrun hstop =>
      intro k sf out hstepsN hout
      cases hstepsN with
      | zero =>
        rcases hout with ⟨_, hst, _⟩ | ⟨_, hst, _⟩ <;> (rw [hrun] at hst; nomatch hst)
      | succ h1 h2 =>
        obtain ⟨_, hterm⟩ := hstop_step _ hrun hstop
        obtain ⟨out', hpo', hp'⟩ := hterm _ h1
        cases h2 with
        | zero =>
          have houtEq : out = out' := by
            rcases hout with ⟨c1, h1', rfl⟩ | ⟨g1, h1', rfl⟩ <;>
              rcases hpo' with ⟨c2, h2', rfl⟩ | ⟨g2, h2', rfl⟩
            · rw [h1'] at h2'; cases h2'; rfl
            · rw [h1'] at h2'; nomatch h2'
            · rw [h1'] at h2'; nomatch h2'
            · rw [h1'] at h2'; cases h2'; rfl
          rwa [houtEq]
        | succ h3 _ =>
          have hr := L.step_status_running h3
          rcases hpo' with ⟨_, hst, _⟩ | ⟨_, hst, _⟩ <;> (rw [hr] at hst; nomatch hst)
    | step hrun _ _ ih =>
      intro k sf out hstepsN hout
      cases hstepsN with
      | zero =>
        rcases hout with ⟨_, hst, _⟩ | ⟨_, hst, _⟩ <;> (rw [hrun] at hst; nomatch hst)
      | succ h1 h2 => exact ih _ h1 _ sf out h2 hout
  refine ⟨hsafe.to_processRunsTo L, fun sf out hsteps hout => ?_⟩
  obtain ⟨k, hk⟩ := L.steps_to_stepsN hsteps
  exact htermAll k sf out hk hout

theorem to_processPartialRunsTo {M : Machine} (L : MachineOpLaws M)
    {onExit : ProcessOutcome → Prop} {onStop : M.State → Prop}
    {oom : M.State → Prop} {s0 : M.State}
    (h : SafeRunOrCore M.statusOf M.osOf (M.Step M.defaultProg) onExit onStop s0)
    (hstop_part : ∀ u, M.statusOf u = .Running → onStop u →
      ProcessPartialRunsTo M M.defaultProg u onExit oom) :
    ProcessPartialRunsTo M M.defaultProg s0 onExit oom := by
  induction h with
  | exited hst hout =>
    intro s' tr hsteps
    refine ⟨trivial, ?_⟩
    refine L.stepsTrace_ind
      (P := fun a b _ => M.statusOf a = .Exited _ →
        onExit (ProcessOutcome.ofOsState _ (M.osOf a)) →
        (∃ out, ProcessTerminatedOutcome M b out ∧ onExit out ∧ True) ∨
        (M.statusOf b = .OutOfMemory ∧ oom b) ∨
        (M.statusOf b = .Running ∧ ∃ s'', M.Step M.defaultProg b s''))
      (fun _ hst0 hout0 => Or.inl ⟨_, Or.inl ⟨_, hst0, rfl⟩, hout0, trivial⟩)
      (fun _ _ _ _ h1 _ _ hst0 _ => by
        have hr := L.step_status_running h1; rw [hst0] at hr; nomatch hr)
      hsteps hst hout
  | signaled hst hout =>
    intro s' tr hsteps
    refine ⟨trivial, ?_⟩
    refine L.stepsTrace_ind
      (P := fun a b _ => M.statusOf a = .Signaled _ →
        onExit (ProcessOutcome.ofOsSignal _ (M.osOf a)) →
        (∃ out, ProcessTerminatedOutcome M b out ∧ onExit out ∧ True) ∨
        (M.statusOf b = .OutOfMemory ∧ oom b) ∨
        (M.statusOf b = .Running ∧ ∃ s'', M.Step M.defaultProg b s''))
      (fun _ hst0 hout0 => Or.inl ⟨_, Or.inr ⟨_, hst0, rfl⟩, hout0, trivial⟩)
      (fun _ _ _ _ h1 _ _ hst0 _ => by
        have hr := L.step_status_running h1; rw [hst0] at hr; nomatch hr)
      hsteps hst hout
  | stop hrun hs => exact hstop_part _ hrun hs
  | @step s hrun hprog _ ih =>
    intro s' tr hsteps
    refine ⟨trivial, ?_⟩
    refine L.stepsTrace_ind
      (P := fun a b _ => a = s →
        (∃ out, ProcessTerminatedOutcome M b out ∧ onExit out ∧ True) ∨
        (M.statusOf b = .OutOfMemory ∧ oom b) ∨
        (M.statusOf b = .Running ∧ ∃ s'', M.Step M.defaultProg b s''))
      (fun _ heq => by subst heq; exact Or.inr (Or.inr ⟨hrun, hprog⟩))
      (fun _ s2 b _ h1 hrest _ heq => by subst heq; exact (ih s2 h1 b _ hrest).2)
      hsteps rfl

end SafeRunOrCore

private theorem processRunsTo_not_running_of_done_core {M : Machine}
    {onExit : ProcessOutcome → Prop} {oom : M.State → Prop}
    {tracePost : ProcessOutcome → List M.Effect → Prop}
    {s : M.State} {tr : List M.Effect}
    (hdone : (∃ out, ProcessTerminatedOutcome M s out ∧ onExit out ∧ tracePost out tr) ∨
      (M.statusOf s = .OutOfMemory ∧ oom s)) :
    M.statusOf s ≠ .Running := by
  rcases hdone with ⟨_, hterm, _, _⟩ | ⟨hoom, _⟩
  · rcases hterm with ⟨_, hst, _⟩ | ⟨_, hst, _⟩ <;>
      (rw [hst]; intro h; nomatch h)
  · rw [hoom]; intro h; nomatch h

private theorem stepReachesTrace_stepsN_inv_core {M : Machine} (L : MachineOpLaws M)
    {prog : M.Program} {k : Nat} {s0 u : M.State}
    {onExit : ProcessOutcome → Prop} {oom : M.State → Prop}
    {tracePost : ProcessOutcome → List M.Effect → Prop} {tr : List M.Effect}
    (hruns : M.StepReachesTrace prog (fun sf tr =>
      (∃ out, ProcessTerminatedOutcome M sf out ∧ onExit out ∧ tracePost out tr) ∨
      (M.statusOf sf = .OutOfMemory ∧ oom sf)) s0 tr)
    (hsteps : StepsNCore M prog k s0 u) :
    ∃ tr', M.StepReachesTrace prog (fun sf tr =>
      (∃ out, ProcessTerminatedOutcome M sf out ∧ onExit out ∧ tracePost out tr) ∨
      (M.statusOf sf = .OutOfMemory ∧ oom sf)) u tr' := by
  induction hsteps generalizing tr with
  | zero _ => exact ⟨tr, hruns⟩
  | @succ k' s1 s2 s3 h1 _ ih =>
    have hnext : M.StepReachesTrace prog (fun sf tr =>
        (∃ out, ProcessTerminatedOutcome M sf out ∧ onExit out ∧ tracePost out tr) ∨
        (M.statusOf sf = .OutOfMemory ∧ oom sf)) s2 (tr ++ L.stepEffects prog s1 s2) := by
      refine L.stepReachesTrace_ind
        (P := fun a ta => a = s1 → M.StepReachesTrace prog (fun sf tr =>
          (∃ out, ProcessTerminatedOutcome M sf out ∧ onExit out ∧ tracePost out tr) ∨
          (M.statusOf sf = .OutOfMemory ∧ oom sf)) s2 (ta ++ L.stepEffects prog s1 s2))
        (fun a ta hdone heq => by
          subst heq
          exact False.elim (processRunsTo_not_running_of_done_core hdone (L.step_status_running h1)))
        (fun a ta _ _ hrec _ heq => by subst heq; exact hrec s2 h1)
        hruns rfl
    exact ih hnext

theorem stepsTrace_to_steps_core {M : Machine} (L : MachineOpLaws M)
    {prog : M.Program} {s1 s2 : M.State} {tr : List M.Effect}
    (h : M.StepsTrace prog s1 s2 tr) : M.Steps prog s1 s2 :=
  L.stepsTrace_ind (P := fun a b _ => M.Steps prog a b)
    (fun s => L.steps_refl (prog := prog) s) (fun _ _ _ _ h1 _ ih => L.steps_step h1 ih) h

/-- If `M.defaultProg` reaches `u` from `s0` and every state reachable from `u` remains `.Running`,
    then `s0` cannot satisfy `ProcessRunsTo M M.defaultProg s0 onExit oom`. -/
theorem not_processRunsTo_of_steps_diverges_core {M : Machine} (L : MachineOpLaws M)
    {s0 u : M.State} {onExit : ProcessOutcome → Prop} {oom : M.State → Prop}
    {tracePost : ProcessOutcome → List M.Effect → Prop}
    (hsteps : M.Steps M.defaultProg s0 u)
    (hdiv : ∀ sf, M.Steps M.defaultProg u sf → M.statusOf sf = .Running) :
    ¬ ProcessRunsTo M M.defaultProg s0 onExit oom tracePost := by
  intro hruns
  obtain ⟨k, hk⟩ := L.steps_to_stepsN hsteps
  obtain ⟨tr, hruns_u⟩ := stepReachesTrace_stepsN_inv_core L hruns hk
  refine L.stepReachesTrace_ind
    (P := fun a _ => (∀ sf, M.Steps M.defaultProg a sf → M.statusOf sf = .Running) → False)
    (fun a _ hdone hdivA =>
      processRunsTo_not_running_of_done_core hdone (hdivA a (L.steps_refl a)))
    (fun _ _ _ hprog _ ih hdivA => by
      obtain ⟨s', hstep⟩ := hprog
      exact ih s' hstep (fun sf hst => hdivA sf (L.steps_step hstep hst)))
    hruns_u hdiv

/-- Trace-indexed demonic safety witness for `ExecAtRawCore`, recording the sequence of visited
    states `tr`. -/
inductive SafeRunTraceCore {State : Type} (statusOf : State → ExecStatus)
    (osOf : State → LinuxOsState) (stepRel : State → State → Prop)
    (onExit : ProcessOutcome → Prop) (onStop : StopPredCore State) :
    List State → State → Prop where
  | exited {tr : List State} {s : State} {code : BitVec 64}
      (hst : statusOf s = .Exited code)
      (hout : onExit (ProcessOutcome.ofOsState code (osOf s))) :
      SafeRunTraceCore statusOf osOf stepRel onExit onStop tr s
  | signaled {tr : List State} {s : State} {sig : BitVec 7}
      (hst : statusOf s = .Signaled sig)
      (hout : onExit (ProcessOutcome.ofOsSignal sig (osOf s))) :
      SafeRunTraceCore statusOf osOf stepRel onExit onStop tr s
  | stop {tr : List State} {s : State}
      (hrun : statusOf s = .Running)
      (hstop : onStop tr s) :
      SafeRunTraceCore statusOf osOf stepRel onExit onStop tr s
  | step {tr : List State} {s : State}
      (hrun : statusOf s = .Running)
      (hprog : ∃ s', stepRel s s')
      (hnext : ∀ s', stepRel s s' →
        SafeRunTraceCore statusOf osOf stepRel onExit onStop (tr ++ [s']) s') :
      SafeRunTraceCore statusOf osOf stepRel onExit onStop tr s

theorem SafeRunCore.to_safeRunTrace {State : Type} {statusOf : State → ExecStatus}
    {osOf : State → LinuxOsState} {stepRel : State → State → Prop}
    {onExit : ProcessOutcome → Prop} {onStop : StopPredCore State} {tr : List State} {s : State}
    (h : SafeRunCore statusOf osOf stepRel onExit s) :
    SafeRunTraceCore statusOf osOf stepRel onExit onStop tr s := by
  induction h generalizing tr with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | step hrun hprog _ ih => exact .step hrun hprog (fun s' hs' => ih s' hs' (tr := tr ++ [s']))

theorem SafeRunTraceCore.mono_exit {State : Type} {statusOf : State → ExecStatus}
    {osOf : State → LinuxOsState} {stepRel : State → State → Prop}
    {onExit1 onExit2 : ProcessOutcome → Prop} {onStop : StopPredCore State}
    (himp : ∀ out, onExit1 out → onExit2 out) {tr : List State} {s : State}
    (h : SafeRunTraceCore statusOf osOf stepRel onExit1 onStop tr s) :
    SafeRunTraceCore statusOf osOf stepRel onExit2 onStop tr s := by
  induction h with
  | exited hst hout => exact .exited hst (himp _ hout)
  | signaled hst hout => exact .signaled hst (himp _ hout)
  | stop hrun hstop => exact .stop hrun hstop
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem SafeRunTraceCore.mono_stop {State : Type} {statusOf : State → ExecStatus}
    {osOf : State → LinuxOsState} {stepRel : State → State → Prop}
    {onExit : ProcessOutcome → Prop} {onStop1 onStop2 : StopPredCore State}
    (himp : ∀ tr s, onStop1 tr s → onStop2 tr s) {tr : List State} {s : State}
    (h : SafeRunTraceCore statusOf osOf stepRel onExit onStop1 tr s) :
    SafeRunTraceCore statusOf osOf stepRel onExit onStop2 tr s := by
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | stop hrun hstop => exact .stop hrun (himp _ _ hstop)
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem stepsN_to_stepsTrace_core {M : Machine} (L : MachineOpLaws M)
    {prog : M.Program} {k : Nat} {s1 s2 : M.State}
    (h : StepsNCore M prog k s1 s2) : ∃ tr : List M.Effect, M.StepsTrace prog s1 s2 tr := by
  induction h with
  | zero s => exact ⟨[], L.stepsTrace_refl s⟩
  | succ h1 _ ih =>
    obtain ⟨tr, htr⟩ := ih
    exact ⟨L.stepEffects prog _ _ ++ tr, L.stepsTrace_step h1 htr⟩

/-- Combine a stop predicate `onStop` with an optional trace-length cutoff `horizon`. -/
@[expose] def addHorizonCore {State : Type} (onStop : StopPredCore State)
    (horizon : Option Nat) : StopPredCore State :=
  fun tr s => onStop tr s ∨ ∃ M : Nat, horizon = some M ∧ M ≤ tr.length

theorem safeRunTraceCore_stepsN_partial {M : Machine} (L : MachineOpLaws M)
    {onExit : ProcessOutcome → Prop} {onStop : M.State → Prop}
    {tr : List M.State} {u sf : M.State} {H k : Nat}
    (hsafe : SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg) onExit
      (addHorizonCore (fun _ st => onStop st) (some H)) tr u)
    (hstop_elim : ∀ st, M.statusOf st = .Running → onStop st →
      ProcessPartialRunsTo M M.defaultProg st onExit (fun _ => False))
    (hsteps : StepsNCore M M.defaultProg k u sf)
    (hlen : tr.length + k < H) :
    (∃ out, ProcessTerminatedOutcome M sf out ∧ onExit out ∧ True) ∨
    (M.statusOf sf = .OutOfMemory ∧ False) ∨
    (M.statusOf sf = .Running ∧ ∃ sf', M.Step M.defaultProg sf sf') := by
  generalize hpred : addHorizonCore (fun _ st => onStop st) (some H) = pred at hsafe
  induction hsafe generalizing k with
  | @exited _ s0 code hst hout =>
    cases hsteps with
    | zero _ => exact Or.inl ⟨ProcessOutcome.ofOsState code (M.osOf sf), Or.inl ⟨code, hst, rfl⟩, hout, trivial⟩
    | succ h1 _ =>
      have hr := L.step_status_running h1
      rw [hst] at hr; cases hr
  | @signaled _ s0 sig hst hout =>
    cases hsteps with
    | zero _ => exact Or.inl ⟨ProcessOutcome.ofOsSignal sig (M.osOf sf), Or.inr ⟨sig, hst, rfl⟩, hout, trivial⟩
    | succ h1 _ =>
      have hr := L.step_status_running h1
      rw [hst] at hr; cases hr
  | @stop tr0 s0 hrun hstop =>
    subst hpred
    rcases hstop with hst_on | ⟨H', hHeq, hHle⟩
    · obtain ⟨tr_eff, htr_eff⟩ := stepsN_to_stepsTrace_core L hsteps
      exact (hstop_elim s0 hrun hst_on sf tr_eff htr_eff).2
    · injection hHeq with hH'
      subst hH'
      omega
  | @step tr0 s0 hrun hprog _ ih =>
    cases hsteps with
    | zero _ => exact Or.inr (Or.inr ⟨hrun, hprog⟩)
    | @succ k' _ s1' _ h1 hrest =>
      apply ih s1' h1 hrest
      rw [List.length_append]
      show (tr0.length + 1) + k' < H
      omega

theorem SafeRunTraceCore.to_safeRunOr {State : Type} {statusOf : State → ExecStatus}
    {osOf : State → LinuxOsState} {stepRel : State → State → Prop}
    {onExit : ProcessOutcome → Prop} {onStop : State → Prop} {tr : List State} {s : State}
    (h : SafeRunTraceCore statusOf osOf stepRel onExit (fun _ st => onStop st) tr s) :
    SafeRunOrCore statusOf osOf stepRel onExit onStop s := by
  generalize hpred : (fun (_ : List State) (st : State) => onStop st) = pred at h
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | stop hrun hstop =>
    subst hpred
    exact .stop hrun hstop
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem safeRunTraceCore_stepsN_running {M : Machine} {tr : List M.State} {u sf : M.State}
    {H k : Nat}
    (hsafe : SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg)
      (fun _ => False) (fun tr' _ => H ≤ tr'.length) tr u)
    (hsteps : StepsNCore M M.defaultProg k u sf)
    (hlen : tr.length + k ≤ H) :
    M.statusOf sf = .Running := by
  generalize hexit : (fun (_ : ProcessOutcome) => False) = onExit at hsafe
  generalize hpred : (fun (tr' : List M.State) (_ : M.State) => H ≤ tr'.length) = pred at hsafe
  induction hsafe generalizing k with
  | exited _ hout => subst hexit; exact False.elim hout
  | signaled _ hout => subst hexit; exact False.elim hout
  | @stop tr0 s0 hrun hstop =>
    subst hpred
    have hk0 : k = 0 := by omega
    subst hk0
    cases hsteps with
    | zero _ => exact hrun
  | @step tr0 s0 hrun _ _ ih =>
    cases hsteps with
    | zero _ => exact hrun
    | @succ k' _ s1' _ h1 hrest =>
      apply ih s1' h1 hrest
      rw [List.length_append]
      show (tr0.length + 1) + k' ≤ H
      omega

theorem safeRunTraceCore_stepsN_running_step {M : Machine} {tr : List M.State} {u sf : M.State}
    {H k : Nat}
    (hsafe : SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg)
      (fun _ => False) (fun tr' _ => H ≤ tr'.length) tr u)
    (hsteps : StepsNCore M M.defaultProg k u sf)
    (hlen : tr.length + k < H) :
    M.statusOf sf = .Running ∧ ∃ sf', M.Step M.defaultProg sf sf' := by
  generalize hexit : (fun (_ : ProcessOutcome) => False) = onExit at hsafe
  generalize hpred : (fun (tr' : List M.State) (_ : M.State) => H ≤ tr'.length) = pred at hsafe
  induction hsafe generalizing k with
  | exited _ hout => subst hexit; exact False.elim hout
  | signaled _ hout => subst hexit; exact False.elim hout
  | @stop tr0 s0 _ hstop => subst hpred; omega
  | @step tr0 s0 hrun hprog _ ih =>
    cases hsteps with
    | zero _ => exact ⟨hrun, hprog⟩
    | @succ k' _ s1' _ h1 hrest =>
      apply ih s1' h1 hrest
      rw [List.length_append]
      show (tr0.length + 1) + k' < H
      omega

/-- Reflexive-transitive closure of a step relation `stepRel`. -/
inductive StepsRelCore {State : Type} (stepRel : State → State → Prop) : State → State → Prop where
  | refl (s : State) : StepsRelCore stepRel s s
  | step {s1 s2 s3 : State} (h1 : stepRel s1 s2) (hrest : StepsRelCore stepRel s2 s3) :
      StepsRelCore stepRel s1 s3

theorem StepsRelCore.trans {State : Type} {stepRel : State → State → Prop}
    {a b c : State} (h1 : StepsRelCore stepRel a b) (h2 : StepsRelCore stepRel b c) :
    StepsRelCore stepRel a c := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact .step hs (ih h2)

theorem stepsRelCore_of_stepsN {M : Machine} {prog : M.Program} {k : Nat} {s1 s2 : M.State}
    (h : StepsNCore M prog k s1 s2) : StepsRelCore (M.Step prog) s1 s2 := by
  induction h with
  | zero s => exact .refl s
  | succ h1 _ ih => exact .step h1 ih

theorem stepsRelCore_to_stepsN {M : Machine} {prog : M.Program} {s1 s2 : M.State}
    (h : StepsRelCore (M.Step prog) s1 s2) : ∃ k, StepsNCore M prog k s1 s2 := by
  induction h with
  | refl s => exact ⟨0, .zero s⟩
  | step h1 _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, .succ h1 hk⟩

theorem stepsRelCore_of_stepsTrace {M : Machine} (L : MachineOpLaws M)
    {prog : M.Program} {s1 s2 : M.State} {tr : List M.Effect}
    (h : M.StepsTrace prog s1 s2 tr) : StepsRelCore (M.Step prog) s1 s2 :=
  stepsRelCore_of_stepsN (L.steps_to_stepsN (stepsTrace_to_steps_core L h)).choose_spec

/-- Partial-correctness + OOM-tolerant safety predicate over `stepRel`: every reachable state
    either terminates satisfying `onExit`, hits `.OutOfMemory`, or is `.Running` with a next step. -/
@[expose] def PartialOomRunCore {State : Type} (statusOf : State → ExecStatus)
    (osOf : State → LinuxOsState) (stepRel : State → State → Prop)
    (onExit : ProcessOutcome → Prop) (s : State) : Prop :=
  ∀ sf, StepsRelCore stepRel s sf →
    (∃ code, statusOf sf = .Exited code ∧ onExit (ProcessOutcome.ofOsState code (osOf sf))) ∨
    (∃ sig, statusOf sf = .Signaled sig ∧ onExit (ProcessOutcome.ofOsSignal sig (osOf sf))) ∨
    statusOf sf = .OutOfMemory ∨
    (statusOf sf = .Running ∧ ∃ sf', stepRel sf sf')

theorem PartialOomRunCore.mono_exit {State : Type} {statusOf : State → ExecStatus}
    {osOf : State → LinuxOsState} {stepRel : State → State → Prop}
    {onExit1 onExit2 : ProcessOutcome → Prop}
    (himp : ∀ out, onExit1 out → onExit2 out) {s : State}
    (h : PartialOomRunCore statusOf osOf stepRel onExit1 s) :
    PartialOomRunCore statusOf osOf stepRel onExit2 s := by
  intro sf hst
  rcases h sf hst with ⟨code, hc, ho⟩ | ⟨sig, hs, ho⟩ | hoom | hrun
  · exact Or.inl ⟨code, hc, himp _ ho⟩
  · exact Or.inr (Or.inl ⟨sig, hs, himp _ ho⟩)
  · exact Or.inr (Or.inr (Or.inl hoom))
  · exact Or.inr (Or.inr (Or.inr hrun))

theorem PartialOomRunCore.to_processPartialRunsTo {M : Machine} (L : MachineOpLaws M)
    {onExit : ProcessOutcome → Prop} {s : M.State}
    (h : PartialOomRunCore M.statusOf M.osOf (M.Step M.defaultProg) onExit s) :
    ProcessPartialRunsTo M M.defaultProg s onExit (fun _ => True) := by
  intro sf tr hsteps
  refine ⟨trivial, ?_⟩
  rcases h sf (stepsRelCore_of_stepsTrace L hsteps) with ⟨code, hc, ho⟩ | ⟨sig, hs, ho⟩ | hoom | hrun
  · exact Or.inl ⟨_, Or.inl ⟨code, hc, rfl⟩, ho, trivial⟩
  · exact Or.inl ⟨_, Or.inr ⟨sig, hs, rfl⟩, ho, trivial⟩
  · exact Or.inr (Or.inl ⟨hoom, trivial⟩)
  · exact Or.inr (Or.inr hrun)

theorem PartialOomRunCore.of_processPartialRunsTo {M : Machine} (L : MachineOpLaws M)
    {onExit : ProcessOutcome → Prop} {oom : M.State → Prop} {s : M.State}
    (h : ProcessPartialRunsTo M M.defaultProg s onExit oom) :
    PartialOomRunCore M.statusOf M.osOf (M.Step M.defaultProg) onExit s := by
  intro sf hsteps
  obtain ⟨k, hk⟩ := stepsRelCore_to_stepsN hsteps
  obtain ⟨tr, htr⟩ := stepsN_to_stepsTrace_core L hk
  rcases (h sf tr htr).2 with ⟨out, hterm, hout, _⟩ | ⟨hoom, _⟩ | hrun
  · rcases hterm with ⟨code, hc, rfl⟩ | ⟨sig, hs, rfl⟩
    · exact Or.inl ⟨code, hc, hout⟩
    · exact Or.inr (Or.inl ⟨sig, hs, hout⟩)
  · exact Or.inr (Or.inr (Or.inl hoom))
  · exact Or.inr (Or.inr (Or.inr hrun))

/-- OOM-partial relaxation of a stop predicate `onStop`: either `onStop tr u` holds or `u`
    already satisfies `PartialOomRunCore` (allowing `.OutOfMemory` and non-termination). -/
@[expose] def oomRelaxStopCore {State : Type} (statusOf : State → ExecStatus)
    (osOf : State → LinuxOsState) (stepRel : State → State → Prop)
    (onExit : ProcessOutcome → Prop) (onStop : StopPredCore State) : StopPredCore State :=
  fun tr u => onStop tr u ∨ PartialOomRunCore statusOf osOf stepRel onExit u

theorem oomRelaxStopCore_mono_exit {State : Type} {statusOf : State → ExecStatus}
    {osOf : State → LinuxOsState} {stepRel : State → State → Prop}
    {onExit1 onExit2 : ProcessOutcome → Prop} {onStop : StopPredCore State}
    (himp : ∀ out, onExit1 out → onExit2 out) {tr : List State} {u : State}
    (h : oomRelaxStopCore statusOf osOf stepRel onExit1 onStop tr u) :
    oomRelaxStopCore statusOf osOf stepRel onExit2 onStop tr u :=
  h.elim Or.inl fun hp => Or.inr (hp.mono_exit himp)

/-- Trace-indexed OOM-tolerant demonic safety witness for `ExecAtOomPartialRawCore`:
    allows termination satisfying `onExit`, `.OutOfMemory`, an excused stop `onStop tr s`,
    or stepping while appending `s'` to the ghost state trace `tr`. -/
inductive SafeRunTraceOomCore {State : Type} (statusOf : State → ExecStatus)
    (osOf : State → LinuxOsState) (stepRel : State → State → Prop)
    (onExit : ProcessOutcome → Prop) (onStop : StopPredCore State) :
    List State → State → Prop where
  | exited {tr : List State} {s : State} {code : BitVec 64}
      (hst : statusOf s = .Exited code)
      (hout : onExit (ProcessOutcome.ofOsState code (osOf s))) :
      SafeRunTraceOomCore statusOf osOf stepRel onExit onStop tr s
  | signaled {tr : List State} {s : State} {sig : BitVec 7}
      (hst : statusOf s = .Signaled sig)
      (hout : onExit (ProcessOutcome.ofOsSignal sig (osOf s))) :
      SafeRunTraceOomCore statusOf osOf stepRel onExit onStop tr s
  | oom {tr : List State} {s : State}
      (hst : statusOf s = .OutOfMemory) :
      SafeRunTraceOomCore statusOf osOf stepRel onExit onStop tr s
  | stop {tr : List State} {s : State}
      (hrun : statusOf s = .Running)
      (hstop : onStop tr s) :
      SafeRunTraceOomCore statusOf osOf stepRel onExit onStop tr s
  | step {tr : List State} {s : State}
      (hrun : statusOf s = .Running)
      (hprog : ∃ s', stepRel s s')
      (hnext : ∀ s', stepRel s s' →
        SafeRunTraceOomCore statusOf osOf stepRel onExit onStop (tr ++ [s']) s') :
      SafeRunTraceOomCore statusOf osOf stepRel onExit onStop tr s

theorem SafeRunCore.to_safeRunTraceOom {State : Type} {statusOf : State → ExecStatus}
    {osOf : State → LinuxOsState} {stepRel : State → State → Prop}
    {onExit : ProcessOutcome → Prop} {onStop : StopPredCore State} {tr : List State} {s : State}
    (h : SafeRunCore statusOf osOf stepRel onExit s) :
    SafeRunTraceOomCore statusOf osOf stepRel onExit onStop tr s := by
  induction h generalizing tr with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | step hrun hprog _ ih => exact .step hrun hprog (fun s' hs' => ih s' hs' (tr := tr ++ [s']))

theorem SafeRunTraceOomCore.mono_exit {State : Type} {statusOf : State → ExecStatus}
    {osOf : State → LinuxOsState} {stepRel : State → State → Prop}
    {onExit1 onExit2 : ProcessOutcome → Prop} {onStop : StopPredCore State}
    (himp : ∀ out, onExit1 out → onExit2 out) {tr : List State} {s : State}
    (h : SafeRunTraceOomCore statusOf osOf stepRel onExit1 onStop tr s) :
    SafeRunTraceOomCore statusOf osOf stepRel onExit2 onStop tr s := by
  induction h with
  | exited hst hout => exact .exited hst (himp _ hout)
  | signaled hst hout => exact .signaled hst (himp _ hout)
  | oom hst => exact .oom hst
  | stop hrun hstop => exact .stop hrun hstop
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem SafeRunTraceOomCore.mono_stop {State : Type} {statusOf : State → ExecStatus}
    {osOf : State → LinuxOsState} {stepRel : State → State → Prop}
    {onExit : ProcessOutcome → Prop} {onStop1 onStop2 : StopPredCore State}
    (himp : ∀ tr s, onStop1 tr s → onStop2 tr s) {tr : List State} {s : State}
    (h : SafeRunTraceOomCore statusOf osOf stepRel onExit onStop1 tr s) :
    SafeRunTraceOomCore statusOf osOf stepRel onExit onStop2 tr s := by
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | oom hst => exact .oom hst
  | stop hrun hstop => exact .stop hrun (himp _ _ hstop)
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem safeRunTraceOomCore_stepsN_partial {M : Machine} (L : MachineOpLaws M)
    {onExit : ProcessOutcome → Prop} {onStop : StopPredCore M.State}
    {tr : List M.State} {u sf : M.State} {H k : Nat}
    (hsafe : SafeRunTraceOomCore M.statusOf M.osOf (M.Step M.defaultProg) onExit
      (addHorizonCore (oomRelaxStopCore M.statusOf M.osOf (M.Step M.defaultProg) onExit onStop) (some H)) tr u)
    (hstop_elim : ∀ tr' st, M.statusOf st = .Running → onStop tr' st →
      PartialOomRunCore M.statusOf M.osOf (M.Step M.defaultProg) onExit st)
    (hsteps : StepsNCore M M.defaultProg k u sf)
    (hlen : tr.length + k < H) :
    (∃ code, M.statusOf sf = .Exited code ∧ onExit (ProcessOutcome.ofOsState code (M.osOf sf))) ∨
    (∃ sig, M.statusOf sf = .Signaled sig ∧ onExit (ProcessOutcome.ofOsSignal sig (M.osOf sf))) ∨
    M.statusOf sf = .OutOfMemory ∨
    (M.statusOf sf = .Running ∧ ∃ sf', M.Step M.defaultProg sf sf') := by
  generalize hpred :
      addHorizonCore (oomRelaxStopCore M.statusOf M.osOf (M.Step M.defaultProg) onExit onStop) (some H) = pred
      at hsafe
  induction hsafe generalizing k with
  | @exited _ s0 code hst hout =>
    cases hsteps with
    | zero _ => exact Or.inl ⟨code, hst, hout⟩
    | succ h1 _ =>
      have hr := L.step_status_running h1
      rw [hst] at hr; cases hr
  | @signaled _ s0 sig hst hout =>
    cases hsteps with
    | zero _ => exact Or.inr (Or.inl ⟨sig, hst, hout⟩)
    | succ h1 _ =>
      have hr := L.step_status_running h1
      rw [hst] at hr; cases hr
  | @oom _ s0 hst =>
    cases hsteps with
    | zero _ => exact Or.inr (Or.inr (Or.inl hst))
    | succ h1 _ =>
      have hr := L.step_status_running h1
      rw [hst] at hr; cases hr
  | @stop tr0 s0 hrun hstop =>
    subst hpred
    rcases hstop with hrel | ⟨H', hHeq, hHle⟩
    · rcases hrel with hst_on | hpart
      · exact hstop_elim tr0 s0 hrun hst_on sf (stepsRelCore_of_stepsN hsteps)
      · exact hpart sf (stepsRelCore_of_stepsN hsteps)
    · injection hHeq with hH'
      subst hH'
      omega
  | @step tr0 s0 hrun hprog _ ih =>
    cases hsteps with
    | zero _ => exact Or.inr (Or.inr (Or.inr ⟨hrun, hprog⟩))
    | @succ k' _ s1' _ h1 hrest =>
      apply ih s1' h1 hrest
      rw [List.length_append]
      show (tr0.length + 1) + k' < H
      omega

theorem safeRunTraceOomCore_to_partialOomRun {M : Machine} (L : MachineOpLaws M)
    {onExit : ProcessOutcome → Prop} {onStop : M.State → Prop}
    {tr : List M.State} {s0 : M.State}
    (hsafe : SafeRunTraceOomCore M.statusOf M.osOf (M.Step M.defaultProg) onExit
      (oomRelaxStopCore M.statusOf M.osOf (M.Step M.defaultProg) onExit (fun _ st => onStop st)) tr s0)
    (hstop_elim : ∀ u, M.statusOf u = .Running → onStop u →
      PartialOomRunCore M.statusOf M.osOf (M.Step M.defaultProg) onExit u) :
    PartialOomRunCore M.statusOf M.osOf (M.Step M.defaultProg) onExit s0 := by
  intro sf hsteps
  obtain ⟨k, hk⟩ := stepsRelCore_to_stepsN hsteps
  have hsafe' := hsafe.mono_stop (onStop2 :=
      addHorizonCore (oomRelaxStopCore M.statusOf M.osOf (M.Step M.defaultProg) onExit (fun _ st => onStop st))
        (some (tr.length + k + 1))) (fun _ _ h => Or.inl h)
  exact safeRunTraceOomCore_stepsN_partial L hsafe' (fun _ u hrun h => hstop_elim u hrun h) hk (by omega)

theorem SafeRunTraceOomCore.to_processPartialRunsTo {M : Machine} (L : MachineOpLaws M)
    {onExit : ProcessOutcome → Prop} {onStop : M.State → Prop}
    {tr : List M.State} {s0 : M.State}
    (hsafe : SafeRunTraceOomCore M.statusOf M.osOf (M.Step M.defaultProg) onExit
      (oomRelaxStopCore M.statusOf M.osOf (M.Step M.defaultProg) onExit (fun _ st => onStop st)) tr s0)
    (hstop_part : ∀ u, M.statusOf u = .Running → onStop u →
      ProcessPartialRunsTo M M.defaultProg u onExit (fun _ => True)) :
    ProcessPartialRunsTo M M.defaultProg s0 onExit (fun _ => True) :=
  (safeRunTraceOomCore_to_partialOomRun L hsafe
    (fun u hrun h => PartialOomRunCore.of_processPartialRunsTo L (hstop_part u hrun h))).to_processPartialRunsTo L

theorem processRunsTo_mono_oom_core {M : Machine} (L : MachineOpLaws M)
    {prog : M.Program} {s0 : M.State} {post : ProcessOutcome → Prop}
    {oom : M.State → Prop} {tracePost : ProcessOutcome → List M.Effect → Prop}
    (h : ProcessRunsTo M prog s0 post (fun _ => False) tracePost) :
    ProcessRunsTo M prog s0 post oom tracePost := by
  unfold ProcessRunsTo at h ⊢
  refine L.stepReachesTrace_ind
    (P := fun s tr => M.StepReachesTrace prog (fun sf tr =>
      (∃ out, ProcessTerminatedOutcome M sf out ∧ post out ∧ tracePost out tr) ∨
      (M.statusOf sf = .OutOfMemory ∧ oom sf)) s tr)
    (fun _ _ hdone => by
      rcases hdone with hterm | ⟨_, hf⟩
      · exact L.stepReachesTrace_here (.inl hterm)
      · exact False.elim hf)
    (fun _ _ hrun hprog _ ih => L.stepReachesTrace_step hrun hprog ih)
    h

theorem getLast?_concat_core {α : Type} (tr : List α) (s' : α) :
    (tr ++ [s']).getLast? = some s' := by
  induction tr with
  | nil => rfl
  | cons _ tl ih =>
    cases tl with
    | nil => rfl
    | cons _ _ => exact ih

theorem getLast?_to_getElem?_core {α : Type} {tr : List α} {s : α}
    (h : tr.getLast? = some s) : tr[tr.length - 1]? = some s := by
  induction tr with
  | nil => nomatch h
  | cons a tl ih =>
    cases tl with
    | nil =>
      injection h with heq
      subst heq
      rfl
    | cons b rest =>
      have htl : (b :: rest).getLast? = some s := h
      have hsub : (a :: b :: rest).length - 1 = (b :: rest).length - 1 + 1 := rfl
      rw [hsub]
      exact ih htl

/-! ## 3. Execution Anchor `ExecAtRawCore` & Modality Absorption -/

/-- Combined authoritative machine + stop/horizon/trace interpretation in `UPred (WorldURCore V DivW)`. -/
@[expose] def StateInterpTraceHCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (onStop : StopPredCore State) (horizon : Option Nat) (tr : List State) (s : State) :
    Iris.UPred (WorldURCore V DivW) :=
  iprop(StateInterpCore V DivW s ∗ StopTraceInterpHCore V DivW onStop horizon tr)

/-- Combined authoritative machine + stop/trace interpretation (no horizon). -/
@[expose] def StateInterpTraceCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (onStop : StopPredCore State) (tr : List State) (s : State) :
    Iris.UPred (WorldURCore V DivW) :=
  StateInterpTraceHCore V DivW onStop none tr s

/-- Strict (zero-OOM) continuation-passing execution anchor at `pc`. -/
@[expose] def ExecAtStrictRawCore {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) (onExit : ProcessOutcome → Prop) (pc : BitVec 64) :
    Iris.UPred (WorldURCore A.view DivW) :=
  iprop(∀ (box : DiscreteVal (StopPredCore M.State)) (horizon : Option Nat)
      (tr : List M.State) (s : M.State),
    ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ -∗
    StateInterpTraceHCore A.view DivW box.val horizon tr s -∗
    |==> ⌜SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg) onExit (addHorizonCore box.val horizon) tr s⌝)

/-- OOM-tolerant continuation-passing execution anchor at `pc`: under `StateInterpOomCore true s`
    and `StopTraceInterpOomCore`, every execution terminates satisfying `onExit` or hits OOM. -/
@[expose] def ExecAtOomRawCore {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) (onExit : ProcessOutcome → Prop) (pc : BitVec 64) :
    Iris.UPred (WorldURCore A.view DivW) :=
  iprop(∀ oomBox : DiscreteVal (M.State → Prop), ∀ s : M.State,
    ⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝ -∗
    StateInterpOomCore A.view DivW true s -∗
    StopTraceInterpOomCore A.view DivW oomBox.val -∗
    |==> ⌜SafeRunOomOrCore M.statusOf M.osOf (M.Step M.defaultProg) onExit oomBox.val s⌝)

/-- Combined authoritative OOM-tolerant machine + stop/horizon/trace interpretation in
    `UPred (WorldURCore V DivW)`. -/
@[expose] def StateInterpTraceHOomCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (onStop : StopPredCore State) (horizon : Option Nat) (tr : List State) (s : State) :
    Iris.UPred (WorldURCore V DivW) :=
  iprop(StateInterpOomCore V DivW true s ∗ StopTraceInterpHCore V DivW onStop horizon tr)

/-- OOM-tolerant partial-correctness continuation-passing execution anchor at `pc`: combines
    `StateInterpOomCore true s` (permitting `oomAllowed`) with `StopTraceInterpHCore` (permitting
    `stopAllowed`, `ownHorizonCore`, and `ownTraceAtCore`). -/
@[expose] def ExecAtOomPartialRawCore {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) (onExit : ProcessOutcome → Prop) (pc : BitVec 64) :
    Iris.UPred (WorldURCore A.view DivW) :=
  iprop(∀ (box : DiscreteVal (StopPredCore M.State)) (horizon : Option Nat)
      (tr : List M.State) (s : M.State),
    ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ -∗
    StateInterpTraceHOomCore A.view DivW box.val horizon tr s -∗
    |==> ⌜SafeRunTraceOomCore M.statusOf M.osOf (M.Step M.defaultProg) onExit
      (addHorizonCore (oomRelaxStopCore M.statusOf M.osOf (M.Step M.defaultProg) onExit box.val) horizon) tr s⌝)

/-- Continuation-passing execution anchor at `pc` in `UPred (WorldURCore A.view DivW)`,
    simultaneously witnessing strict execution (`ExecAtStrictRawCore`), OOM-tolerant total execution
    (`ExecAtOomRawCore`), and OOM-tolerant partial execution (`ExecAtOomPartialRawCore`). -/
@[expose] def ExecAtRawCore {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) (onExit : ProcessOutcome → Prop) (pc : BitVec 64) :
    Iris.UPred (WorldURCore A.view DivW) :=
  iprop(ExecAtStrictRawCore A onExit pc ∧
    (ExecAtOomRawCore A onExit pc ∧ ExecAtOomPartialRawCore A onExit pc))

/-- `ExecAtRawCore` absorbs leading basic updates. -/
theorem bupd_execAtRawCore {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop} {pc : BitVec 64} :
    (|==> ExecAtRawCore A onExit pc) ⊢ ExecAtRawCore A onExit pc := by
  let Body := ExecAtRawCore A onExit pc
  change (|==> Body) ⊢ iprop(ExecAtStrictRawCore A onExit pc ∧
    (ExecAtOomRawCore A onExit pc ∧ ExecAtOomPartialRawCore A onExit pc))
  refine Iris.BI.and_intro ?_ (Iris.BI.and_intro ?_ ?_)
  · unfold ExecAtStrictRawCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    have h1 :
        iprop(((|==> Body) ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          StateInterpTraceHCore A.view DivW box.val horizon tr s) ⊢
        iprop(|==> ((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          StateInterpTraceHCore A.view DivW box.val horizon tr s)) :=
      (Iris.BI.sep_mono Iris.BIUpdate.frame_right .rfl).trans Iris.BIUpdate.frame_right
    refine h1.trans ?_
    refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
    have hb : Body ⊢ iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ -∗
        StateInterpTraceHCore A.view DivW box.val horizon tr s -∗
        |==> ⌜SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg) onExit (addHorizonCore box.val horizon) tr s⌝) := by
      dsimp only [Body]
      refine Iris.BI.and_elim_l.trans ?_
      unfold ExecAtStrictRawCore
      exact (((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
        (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim s)
    refine (Iris.BI.sep_mono (Iris.BI.sep_mono hb .rfl) .rfl).trans ?_
    exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)
  · unfold ExecAtOomRawCore
    refine Iris.BI.forall_intro fun oomBox => Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    have h1 :
        iprop((((|==> Body) ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝) ∗
          StateInterpOomCore A.view DivW true s) ∗ StopTraceInterpOomCore A.view DivW oomBox.val) ⊢
        iprop(|==> (((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝) ∗
          StateInterpOomCore A.view DivW true s) ∗ StopTraceInterpOomCore A.view DivW oomBox.val)) :=
      ((Iris.BI.sep_mono (Iris.BI.sep_mono Iris.BIUpdate.frame_right .rfl) .rfl).trans
        (Iris.BI.sep_mono Iris.BIUpdate.frame_right .rfl)).trans Iris.BIUpdate.frame_right
    refine h1.trans ?_
    refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
    have hb : Body ⊢ iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝ -∗
        StateInterpOomCore A.view DivW true s -∗ StopTraceInterpOomCore A.view DivW oomBox.val -∗
        |==> ⌜SafeRunOomOrCore M.statusOf M.osOf (M.Step M.defaultProg) onExit oomBox.val s⌝) := by
      dsimp only [Body]
      refine (Iris.BI.and_elim_r.trans Iris.BI.and_elim_l).trans ?_
      unfold ExecAtOomRawCore
      exact (Iris.BI.forall_elim oomBox).trans (Iris.BI.forall_elim s)
    refine (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono hb .rfl) .rfl) .rfl).trans ?_
    exact (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl) .rfl).trans
      ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl))
  · unfold ExecAtOomPartialRawCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    have h1 :
        iprop(((|==> Body) ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          StateInterpTraceHOomCore A.view DivW box.val horizon tr s) ⊢
        iprop(|==> ((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          StateInterpTraceHOomCore A.view DivW box.val horizon tr s)) :=
      (Iris.BI.sep_mono Iris.BIUpdate.frame_right .rfl).trans Iris.BIUpdate.frame_right
    refine h1.trans ?_
    refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
    have hb : Body ⊢ iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ -∗
        StateInterpTraceHOomCore A.view DivW box.val horizon tr s -∗
        |==> ⌜SafeRunTraceOomCore M.statusOf M.osOf (M.Step M.defaultProg) onExit
          (addHorizonCore (oomRelaxStopCore M.statusOf M.osOf (M.Step M.defaultProg) onExit box.val) horizon) tr s⌝) := by
      dsimp only [Body]
      refine (Iris.BI.and_elim_r.trans Iris.BI.and_elim_r).trans ?_
      unfold ExecAtOomPartialRawCore
      exact (((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
        (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim s)
    refine (Iris.BI.sep_mono (Iris.BI.sep_mono hb .rfl) .rfl).trans ?_
    exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)

theorem execAtRawCore_mono {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit1 onExit2 : ProcessOutcome → Prop}
    (himp : ∀ out, onExit1 out → onExit2 out) (pc : BitVec 64) :
    ExecAtRawCore A onExit1 pc ⊢ ExecAtRawCore A onExit2 pc := by
  let Body1 := ExecAtRawCore A onExit1 pc
  change Body1 ⊢ iprop(ExecAtStrictRawCore A onExit2 pc ∧
    (ExecAtOomRawCore A onExit2 pc ∧ ExecAtOomPartialRawCore A onExit2 pc))
  refine Iris.BI.and_intro ?_ (Iris.BI.and_intro ?_ ?_)
  · unfold ExecAtStrictRawCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    have hb1 : Body1 ⊢ iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ -∗
        StateInterpTraceHCore A.view DivW box.val horizon tr s -∗
        |==> ⌜SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg) onExit1 (addHorizonCore box.val horizon) tr s⌝) := by
      dsimp only [Body1]
      refine Iris.BI.and_elim_l.trans ?_
      unfold ExecAtStrictRawCore
      exact (((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
        (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim s)
    have h1 :
        iprop((Body1 ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          StateInterpTraceHCore A.view DivW box.val horizon tr s) ⊢
        iprop(|==> ⌜SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg) onExit1 (addHorizonCore box.val horizon) tr s⌝) := by
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono hb1 .rfl) .rfl).trans ?_
      exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)
    refine h1.trans (Iris.BIUpdate.mono ?_)
    exact Iris.BI.pure_mono (SafeRunTraceCore.mono_exit himp)
  · unfold ExecAtOomRawCore
    refine Iris.BI.forall_intro fun oomBox => Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    have hb1 : Body1 ⊢ iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝ -∗
        StateInterpOomCore A.view DivW true s -∗ StopTraceInterpOomCore A.view DivW oomBox.val -∗
        |==> ⌜SafeRunOomOrCore M.statusOf M.osOf (M.Step M.defaultProg) onExit1 oomBox.val s⌝) := by
      dsimp only [Body1]
      refine (Iris.BI.and_elim_r.trans Iris.BI.and_elim_l).trans ?_
      unfold ExecAtOomRawCore
      exact (Iris.BI.forall_elim oomBox).trans (Iris.BI.forall_elim s)
    have h1 :
        iprop(((Body1 ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝) ∗
          StateInterpOomCore A.view DivW true s) ∗ StopTraceInterpOomCore A.view DivW oomBox.val) ⊢
        iprop(|==> ⌜SafeRunOomOrCore M.statusOf M.osOf (M.Step M.defaultProg) onExit1 oomBox.val s⌝) := by
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono hb1 .rfl) .rfl) .rfl).trans ?_
      exact (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl) .rfl).trans
        ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl))
    refine h1.trans (Iris.BIUpdate.mono ?_)
    exact Iris.BI.pure_mono (SafeRunOomOrCore.mono_exit himp)
  · unfold ExecAtOomPartialRawCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    have hb1 : Body1 ⊢ iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ -∗
        StateInterpTraceHOomCore A.view DivW box.val horizon tr s -∗
        |==> ⌜SafeRunTraceOomCore M.statusOf M.osOf (M.Step M.defaultProg) onExit1
          (addHorizonCore (oomRelaxStopCore M.statusOf M.osOf (M.Step M.defaultProg) onExit1 box.val) horizon) tr s⌝) := by
      dsimp only [Body1]
      refine (Iris.BI.and_elim_r.trans Iris.BI.and_elim_r).trans ?_
      unfold ExecAtOomPartialRawCore
      exact (((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
        (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim s)
    have h1 :
        iprop((Body1 ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          StateInterpTraceHOomCore A.view DivW box.val horizon tr s) ⊢
        iprop(|==> ⌜SafeRunTraceOomCore M.statusOf M.osOf (M.Step M.defaultProg) onExit1
          (addHorizonCore (oomRelaxStopCore M.statusOf M.osOf (M.Step M.defaultProg) onExit1 box.val) horizon) tr s⌝) := by
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono hb1 .rfl) .rfl).trans ?_
      exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)
    refine h1.trans (Iris.BIUpdate.mono (Iris.BI.pure_mono fun h => ?_))
    exact (h.mono_exit himp).mono_stop fun _ _ hs =>
      hs.elim (fun hr => Or.inl (oomRelaxStopCore_mono_exit himp hr)) Or.inr

/-! ## 4. Byte-Level `Memory` Lemmas & `MachineRelPropCore` Correspondence -/

theorem add_one_add_ofNat64_core (addr : BitVec 64) (j : Nat) :
    (addr + 1#64) + BitVec.ofNat 64 j = addr + BitVec.ofNat 64 (j + 1) := by
  have h1 : BitVec.ofNat 64 (j + 1) = 1#64 + BitVec.ofNat 64 j := by
    rw [Nat.add_comm j 1, BitVec.ofNat_add]
  rw [h1, ← BitVec.add_assoc]

theorem concat_leBytes32_core (w : BitVec 32) :
    ((w.extractLsb' 24 8 ++ w.extractLsb' 16 8) ++ w.extractLsb' 8 8) ++ w.extractLsb' 0 8 = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h8 : i < 8
  · simp [h8]
  · by_cases h16 : i - 8 < 8
    · have hadd : 8 + (i - 8) = i := by omega
      simp [h8, h16, hadd]
    · by_cases h24 : i - 8 - 8 < 8
      · have hadd : 16 + (i - 8 - 8) = i := by omega
        simp [h8, h16, h24, hadd]
      · have h32 : i - 8 - 8 - 8 < 8 := by omega
        have hadd : 24 + (i - 8 - 8 - 8) = i := by omega
        simp [h8, h16, h24, h32, hadd]

/-- Executable 32-bit word read from `fragCodeAtCore pc (leBytes32 word)`. -/
theorem canExec_and_read32_of_fragCodeAt_word_core {State Regs : Type}
    (V : LinuxCpuView State Regs) {s : State} {pc : BitVec 64} {word : BitVec 32}
    {bf : MachineFragCore Regs LinuxUR}
    (hrel : MachineRelPropCore V s (fragCodeAtCore pc (leBytes32 word) • bf)) :
    (V.stateMem s).canExec pc 4 = true ∧ (V.stateMem s).read32 pc = word := by
  have hcode : MachineRelPropCore V s (fragCodeAtCore pc (leBytes32 word)) :=
    machineRelPropCore_mono V hrel ⟨bf, rfl⟩
  have hlen : (leBytes32 word).length ≤ 2 ^ 64 := by
    show 4 ≤ 2 ^ 64; decide
  have hbyte : ∀ (i : Nat) (hi : i < 4),
      (V.stateMem s).perm (pc + BitVec.ofNat 64 i) = some Perm.rx ∧
      (V.stateMem s).read8 (pc + BitVec.ofNat 64 i) = (leBytes32 word)[i]'hi := by
    intro i hi
    let a := pc + BitVec.ofNat 64 i
    have hi_lt : i < 2 ^ 64 := by omega
    have hsub : (a - pc).toNat = i := by
      have ha : a - pc = BitVec.ofNat 64 i := by
        dsimp only [a]; rw [BitVec.add_comm pc, BitVec.add_sub_cancel]
      rw [ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi_lt]
    have hidx : (a - pc).toNat < (leBytes32 word).length := by rw [hsub]; exact hi
    have hfrag : (fragCodeAtCore (Regs := Regs) pc (leBytes32 word)).codeMem a =
        some (Iris.toAgree (DiscreteVal.mk ((leBytes32 word)[(a - pc).toNat]'hidx))) := by
      simp only [fragCodeAtCore, hlen, hidx, ↓reduceIte, ↓reduceDIte]
    obtain ⟨b, hb, hperm, _, hr8⟩ := hcode.2.2.2.1 a _ hfrag
    have heq : (⟨(leBytes32 word)[(a - pc).toNat]'hidx⟩ : DiscreteVal (BitVec 8)) = ⟨b⟩ :=
      Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hb)
    cases heq
    refine ⟨hperm, ?_⟩
    rw [hr8]; congr 1
  obtain ⟨hp0, hr0⟩ := hbyte 0 (by omega)
  obtain ⟨hp1, hr1⟩ := hbyte 1 (by omega)
  obtain ⟨hp2, hr2⟩ := hbyte 2 (by omega)
  obtain ⟨hp3, hr3⟩ := hbyte 3 (by omega)
  have ha0 : pc + BitVec.ofNat 64 0 = pc := BitVec.add_zero pc
  have ha1 : pc + BitVec.ofNat 64 1 = pc + 1#64 := rfl
  have ha2 : pc + BitVec.ofNat 64 2 = (pc + 1#64) + 1#64 := by
    rw [add_one_add_ofNat64_core pc 1]
  have ha3 : pc + BitVec.ofNat 64 3 = ((pc + 1#64) + 1#64) + 1#64 := by
    calc
      pc + BitVec.ofNat 64 3 = (pc + 1#64) + BitVec.ofNat 64 2 := (add_one_add_ofNat64_core pc 2).symm
      _ = ((pc + 1#64) + 1#64) + 1#64 := (add_one_add_ofNat64_core (pc + 1#64) 1).symm
  refine ⟨?_, ?_⟩
  · simp only [Mem.canExec, Mem.allPerm]
    rw [ha0] at hp0; rw [ha1] at hp1; rw [ha2] at hp2; rw [ha3] at hp3
    simp [hp0, hp1, hp2, hp3, Perm.rx]
  · simp only [Mem.read32]
    have hpc0 : pc + 0#64 = pc + BitVec.ofNat 64 0 := rfl
    have hpc1 : pc + 1#64 = pc + BitVec.ofNat 64 1 := rfl
    have hpc2 : pc + 2#64 = pc + BitVec.ofNat 64 2 := rfl
    have hpc3 : pc + 3#64 = pc + BitVec.ofNat 64 3 := rfl
    rw [hpc0, hr0, hpc1, hr1, hpc2, hr2, hpc3, hr3]
    exact concat_leBytes32_core word

theorem allPerm_of_pointwise_core {m : Memory} {p : Option Perm → Bool} {addr : BitVec 64} {n : Nat}
    (h : ∀ i, i < n → p (m.perm (addr + BitVec.ofNat 64 i)) = true) :
    m.allPerm p addr n = true := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih =>
    simp only [Mem.allPerm, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · have h0 := h 0 (Nat.zero_lt_succ n)
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using h0
    · apply ih
      intro j hj
      rw [add_one_add_ofNat64_core]
      exact h (j + 1) (Nat.succ_lt_succ hj)

theorem metaReadable_eq_not_isLazyFree_core (m : Memory) (addr : BitVec 64) :
    m.metaReadable addr = !m.isLazyFree addr := by
  unfold Mem.metaReadable Mem.isLazyFree
  rcases m.cells addr with _ | ⟨_ | ⟨_, _⟩, _⟩ <;> rfl

theorem allNoLazyFree_of_pointwise_core {m : Memory} {addr : BitVec 64} {n : Nat}
    (h : ∀ i, i < n → m.isLazyFree (addr + BitVec.ofNat 64 i) = false) :
    m.allNoLazyFree addr n = true := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih =>
    simp only [Mem.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨?_, ?_⟩
    · have h0 := h 0 (Nat.zero_lt_succ n)
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using h0
    · apply ih
      intro j hj
      rw [add_one_add_ofNat64_core]
      exact h (j + 1) (Nat.succ_lt_succ hj)

theorem allMetaReadable_of_pointwise_core {m : Memory} {addr : BitVec 64} {n : Nat}
    (h : ∀ i, i < n → m.isLazyFree (addr + BitVec.ofNat 64 i) = false) :
    m.allMetaReadable addr n = true := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih =>
    simp only [Mem.allMetaReadable, metaReadable_eq_not_isLazyFree_core, Bool.and_eq_true,
      Bool.not_eq_true']
    refine ⟨?_, ?_⟩
    · have h0 := h 0 (Nat.zero_lt_succ n)
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using h0
    · apply ih
      intro j hj
      rw [add_one_add_ofNat64_core]
      exact h (j + 1) (Nat.succ_lt_succ hj)

theorem readBytes_of_pointwise_core {m : Memory} {addr : BitVec 64} {bs : List (BitVec 8)}
    (h : ∀ (i : Nat) (hi : i < bs.length), m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    m.readBytes addr bs.length = bs := by
  induction bs generalizing addr with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.length_cons, Mem.readBytes]
    congr 1
    · have h0 := h 0 (Nat.zero_lt_succ rest.length)
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, List.getElem_cons_zero] using h0
    · apply ih
      intro j hj
      rw [add_one_add_ofNat64_core]
      exact h (j + 1) (Nat.succ_lt_succ hj)

/-- `fragPtsToCore addr dq bs` (for any `dq : Iris.DFrac`) guarantees `canRead` and `readBytes = bs`. -/
theorem canRead_and_readBytes_of_fragPtsToCore {State Regs : Type}
    (V : LinuxCpuView State Regs) {s : State} {addr : BitVec 64} {dq : Iris.DFrac}
    {bs : List (BitVec 8)} {bf : MachineFragCore Regs LinuxUR}
    (hrel : MachineRelPropCore V s (fragPtsToCore addr dq bs • bf)) :
    bs.length ≤ 2 ^ 64 ∧
    (V.stateMem s).canRead addr bs.length = true ∧
    (V.stateMem s).readBytes addr bs.length = bs ∧
    (∀ (i : Nat) (hi : i < bs.length), (V.stateMem s).read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) := by
  have hpts : MachineRelPropCore V s (fragPtsToCore addr dq bs) :=
    machineRelPropCore_mono V hrel ⟨bf, rfl⟩
  obtain ⟨hlen, hr8⟩ := machineRelPropCore_fragPtsTo_read8 V hpts
  have hcell : ∀ (i : Nat), i < bs.length →
      ((V.stateMem s).perm (addr + BitVec.ofNat 64 i)).r = true ∧
      (V.stateMem s).isLazyFree (addr + BitVec.ofNat 64 i) = false := by
    intro i hi
    have hi_lt : i < 2 ^ 64 := Nat.lt_of_lt_of_le hi hlen
    let a := addr + BitVec.ofNat 64 i
    have hsub : (a - addr).toNat = i := by
      have ha : a - addr = BitVec.ofNat 64 i := by
        dsimp only [a]; rw [BitVec.add_comm addr, BitVec.add_sub_cancel]
      rw [ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi_lt]
    have hidx : (a - addr).toNat < bs.length := by rw [hsub]; exact hi
    have hfrag : (fragPtsToCore (Regs := Regs) addr dq bs).dataMem a =
        some (.inr (dq, Iris.toAgree (DiscreteVal.mk (bs[(a - addr).toNat]'hidx)))) := by
      simp only [fragPtsToCore, hlen, hidx, ↓reduceIte, ↓reduceDIte]
    obtain ⟨_, _, _, hnlf, _, hperm⟩ := hpts.2.2.1 a _ hfrag
    refine ⟨?_, hnlf⟩
    cases dq with
    | discard => exact hperm
    | own _ | ownDiscard _ =>
      change (V.stateMem s).perm a = some Perm.rw at hperm
      rw [hperm]; rfl
  have hcan : (V.stateMem s).canRead addr bs.length = true := by
    simp only [Mem.canRead, Bool.and_eq_true]
    exact ⟨allPerm_of_pointwise_core (fun i hi => (hcell i hi).1),
           allMetaReadable_of_pointwise_core (fun i hi => (hcell i hi).2)⟩
  exact ⟨hlen, hcan, readBytes_of_pointwise_core hr8, hr8⟩

/-! ### Pointwise `Mem.write8` & `Mem.writeBytes` Characterization -/

@[simp]
theorem perm_write8_core (m : Memory) (addr : BitVec 64) (val : BitVec 8) (a : BitVec 64) :
    (m.write8 addr val).perm a = m.perm a := by
  by_cases ha : a = addr
  · subst ha
    simp only [Mem.write8, ↓reduceIte, Mem.perm]
    cases hcell : m.cells a with
    | none => rfl
    | some p =>
      rcases p with ⟨mp, _⟩
      cases mp with
      | none => rfl
      | some pv => rcases pv with ⟨_, _⟩; rfl
  · simp [Mem.write8, ha, Mem.perm]

@[simp]
theorem read8_write8_self_core (m : Memory) (addr : BitVec 64) (val : BitVec 8) :
    (m.write8 addr val).read8 addr = val := by
  simp [Mem.write8, Mem.read8]

theorem read8_write8_ne_core (m : Memory) {addr a : BitVec 64} (val : BitVec 8) (hne : a ≠ addr) :
    (m.write8 addr val).read8 a = m.read8 a := by
  simp [Mem.write8, Mem.read8, hne]

@[simp]
theorem isLazyFree_write8_self_core (m : Memory) (addr : BitVec 64) (val : BitVec 8) :
    (m.write8 addr val).isLazyFree addr = false := by
  simp only [Mem.write8, ↓reduceIte, Mem.isLazyFree]
  cases hcell : m.cells addr with
  | none => rfl
  | some p =>
    rcases p with ⟨mp, _⟩
    cases mp with
    | none => rfl
    | some pv => rcases pv with ⟨_, _⟩; rfl

theorem cells_write8_ne_core (m : Memory) {addr a : BitVec 64} (val : BitVec 8) (hne : a ≠ addr) :
    (m.write8 addr val).cells a = m.cells a := by
  simp [Mem.write8, hne]

@[simp]
theorem perm_writeBytes_core (m : Memory) (base : BitVec 64) (bs : List (BitVec 8)) (a : BitVec 64) :
    (m.writeBytes base bs).perm a = m.perm a := by
  induction bs generalizing m base with
  | nil => rfl
  | cons b rest ih =>
    simp only [Mem.writeBytes]
    rw [ih, perm_write8_core]

theorem writeBytes_pointwise_core (m : Memory) (base : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64) (a : BitVec 64) :
    (if hIdx : (a - base).toNat < bs.length then
      (m.writeBytes base bs).read8 a = bs[(a - base).toNat]'hIdx ∧
      (m.writeBytes base bs).isLazyFree a = false
    else
      (m.writeBytes base bs).cells a = m.cells a) := by
  induction bs generalizing m base with
  | nil => simp [Mem.writeBytes]
  | cons b rest ih =>
    simp only [List.length_cons] at hlen ⊢
    simp only [Mem.writeBytes]
    have hlen_rest : rest.length ≤ 2 ^ 64 := by omega
    have hshift := sub_add_ofNat_toNat_lt_iff (a := a) (addr := base) (m := 1) (n := rest.length)
      (by omega)
    have hih := ih (m.write8 base b) (base + 1#64) hlen_rest
    have h1 : base + BitVec.ofNat 64 1 = base + 1#64 := rfl
    rw [h1] at hshift
    by_cases hlt_rest : (a - (base + 1#64)).toNat < rest.length
    · simp only [hlt_rest, ↓reduceDIte] at hih
      obtain ⟨hge1, hlt_total⟩ := hshift.1.mp hlt_rest
      have hlt_cons : (a - base).toNat < rest.length + 1 := by omega
      simp only [hlt_cons, ↓reduceDIte]
      have hidx_eq : (a - (base + 1#64)).toNat = (a - base).toNat - 1 :=
        hshift.2 hge1 hlt_total
      refine ⟨?_, hih.2⟩
      rw [hih.1]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (a - base).toNat ≠ 0)
      have hk_eq : (a - (base + 1#64)).toNat = k := by omega
      simp only [hk, List.getElem_cons_succ, hk_eq]
    · simp only [hlt_rest, ↓reduceDIte] at hih
      by_cases ha : a = base
      · subst ha
        have hzero : (a - a).toNat = 0 := by simp [BitVec.sub_self]
        have hlt_cons : (a - a).toNat < rest.length + 1 := by omega
        simp only [hlt_cons, ↓reduceDIte]
        have hr8 : ((m.write8 a b).writeBytes (a + 1#64) rest).read8 a =
            (m.write8 a b).read8 a := by simp only [Mem.read8, hih]
        have hnlf : ((m.write8 a b).writeBytes (a + 1#64) rest).isLazyFree a =
            (m.write8 a b).isLazyFree a := by simp only [Mem.isLazyFree, hih]
        rw [hr8, read8_write8_self_core, hnlf, isLazyFree_write8_self_core]
        exact ⟨by simp, rfl⟩
      · have hpos : 1 ≤ (a - base).toNat := by
          by_cases hz : (a - base).toNat = 0
          · exfalso
            have hsub0 : a - base = 0#64 := BitVec.eq_of_toNat_eq hz
            have heq : a = base := by
              have h2 := congrArg (· + base) hsub0
              simpa only [BitVec.sub_add_cancel, BitVec.zero_add] using h2
            exact ha heq
          · omega
        have hnlt_cons : ¬ (a - base).toNat < rest.length + 1 := by
          intro hlt_c
          exact hlt_rest (hshift.1.mpr ⟨hpos, by omega⟩)
        simp only [hnlt_cons, ↓reduceDIte]
        rw [hih, cells_write8_ne_core m b ha]

theorem write16_eq_writeBytes_core (m : Memory) (addr : BitVec 64) (v : BitVec 16) :
    m.write16 addr v = m.writeBytes addr (leBytes16 v) := by
  simp [Mem.write16, Mem.writeBytes, leBytes16]

theorem write32_eq_writeBytes_core (m : Memory) (addr : BitVec 64) (v : BitVec 32) :
    m.write32 addr v = m.writeBytes addr (leBytes32 v) := by
  have h1 : (addr + 1#64) + 1#64 = addr + 2#64 := by
    simpa using add_one_add_ofNat64_core addr 1
  have h2 : (addr + 2#64) + 1#64 = addr + 3#64 := by
    calc
      (addr + 2#64) + 1#64 = ((addr + 1#64) + 1#64) + 1#64 := by rw [h1]
      _ = (addr + 1#64) + 2#64 := add_one_add_ofNat64_core (addr + 1#64) 1
      _ = addr + 3#64 := add_one_add_ofNat64_core addr 2
  simp only [Mem.write32, Mem.writeBytes, leBytes32, BitVec.add_zero]
  rw [h1, h2]

theorem writeBytes_append_core (m : Memory) (addr : BitVec 64) (bs1 bs2 : List (BitVec 8)) :
    (m.writeBytes addr bs1).writeBytes (addr + BitVec.ofNat 64 bs1.length) bs2 =
      m.writeBytes addr (bs1 ++ bs2) := by
  induction bs1 generalizing m addr with
  | nil => simp [Mem.writeBytes]
  | cons b rest ih =>
    simp only [List.length_cons, List.cons_append, Mem.writeBytes]
    rw [← add_one_add_ofNat64_core addr rest.length]
    exact ih (m.write8 addr b) (addr + 1#64)

theorem write64_eq_writeBytes_core (m : Memory) (addr : BitVec 64) (v : BitVec 64) :
    m.write64 addr v = m.writeBytes addr (leBytes64 v) := by
  have hb0 : (v.extractLsb' 0 32).extractLsb' 0 8 = v.extractLsb' 0 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_extractLsb']
  have hb1 : (v.extractLsb' 0 32).extractLsb' 8 8 = v.extractLsb' 8 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_extractLsb']
  have hb2 : (v.extractLsb' 0 32).extractLsb' 16 8 = v.extractLsb' 16 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_extractLsb']
  have hb3 : (v.extractLsb' 0 32).extractLsb' 24 8 = v.extractLsb' 24 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_extractLsb']
  have hb4 : (v.extractLsb' 32 32).extractLsb' 0 8 = v.extractLsb' 32 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hlt : i < 32 := by omega
    simp [BitVec.getLsbD_extractLsb', hlt]
  have hb5 : (v.extractLsb' 32 32).extractLsb' 8 8 = v.extractLsb' 40 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hlt : 8 + i < 32 := by omega
    have hadd : 32 + (8 + i) = 40 + i := by omega
    simp [BitVec.getLsbD_extractLsb', hlt, hadd]
  have hb6 : (v.extractLsb' 32 32).extractLsb' 16 8 = v.extractLsb' 48 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hlt : 16 + i < 32 := by omega
    have hadd : 32 + (16 + i) = 48 + i := by omega
    simp [BitVec.getLsbD_extractLsb', hlt, hadd]
  have hb7 : (v.extractLsb' 32 32).extractLsb' 24 8 = v.extractLsb' 56 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hlt : 24 + i < 32 := by omega
    have hadd : 32 + (24 + i) = 56 + i := by omega
    simp [BitVec.getLsbD_extractLsb', hlt, hadd]
  have hsplit : leBytes64 v = leBytes32 (v.extractLsb' 0 32) ++ leBytes32 (v.extractLsb' 32 32) := by
    simp only [leBytes64, leBytes32, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]; rfl
  rw [hsplit, ← writeBytes_append_core]
  have hlen : BitVec.ofNat 64 (leBytes32 (v.extractLsb' 0 32)).length = 4#64 := rfl
  rw [hlen, ← write32_eq_writeBytes_core, ← write32_eq_writeBytes_core]
  simp only [Mem.write64, Mem.write32, BitVec.add_zero]
  have ha4_1 : (addr + 4#64) + 1#64 = addr + 5#64 := by rw [BitVec.add_assoc]; rfl
  have ha4_2 : (addr + 4#64) + 2#64 = addr + 6#64 := by rw [BitVec.add_assoc]; rfl
  have ha4_3 : (addr + 4#64) + 3#64 = addr + 7#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha4_1, ha4_2, ha4_3, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]

theorem write128_eq_writeBytes_core (m : Memory) (addr : BitVec 64) (v : BitVec 128) :
    m.write128 addr v = m.writeBytes addr (leBytes128 v) := by
  simp only [Mem.write128, leBytes128]
  rw [write64_eq_writeBytes_core, write64_eq_writeBytes_core]
  have hlen : (8#64 : BitVec 64) = BitVec.ofNat 64 (leBytes64 (v.extractLsb' 0 64)).length := rfl
  rw [hlen, writeBytes_append_core]

theorem isAnon_write8_core (m : Memory) (addr : BitVec 64) (val : BitVec 8) (a : BitVec 64) :
    (m.write8 addr val).isAnon a = m.isAnon a := by
  simp only [Mem.isAnon, Mem.write8]
  by_cases ha : a = addr
  · subst ha; simp only [↓reduceIte]; rcases m.cells a with _ | ⟨_ | ⟨_, _⟩, _⟩ <;> rfl
  · simp [ha]

theorem isAnon_writeBytes_core (m : Memory) (ea : BitVec 64) (bs : List (BitVec 8)) (a : BitVec 64) :
    (m.writeBytes ea bs).isAnon a = m.isAnon a := by
  induction bs generalizing m ea with
  | nil => rfl
  | cons b rest ih => simp only [Mem.writeBytes, ih, isAnon_write8_core]

/-- `fragPtsToUninitCore ea len` guarantees `canWrite ea len = true` and `len ≤ 2 ^ 64`. -/
theorem canWrite_of_fragPtsToUninitCore {State Regs : Type}
    (V : LinuxCpuView State Regs) {s : State} {ea : BitVec 64} {len : Nat}
    {bf : MachineFragCore Regs LinuxUR}
    (hrel : MachineRelPropCore V s (fragPtsToUninitCore ea len • bf)) :
    len ≤ 2 ^ 64 ∧ (V.stateMem s).canWrite ea len = true := by
  have huninit : MachineRelPropCore V s (fragPtsToUninitCore ea len) :=
    machineRelPropCore_mono V hrel ⟨bf, rfl⟩
  by_cases hlen : len ≤ 2 ^ 64
  · refine ⟨hlen, ?_⟩
    simp only [Mem.canWrite]
    apply allPerm_of_pointwise_core
    intro i hi
    have hi_lt : i < 2 ^ 64 := Nat.lt_of_lt_of_le hi hlen
    let a := ea + BitVec.ofNat 64 i
    have hsub : (a - ea).toNat = i := by
      have ha : a - ea = BitVec.ofNat 64 i := by
        dsimp only [a]; rw [BitVec.add_comm ea, BitVec.add_sub_cancel]
      rw [ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi_lt]
    have hidx : (a - ea).toNat < len := by rw [hsub]; exact hi
    have hfrag : (fragPtsToUninitCore (Regs := Regs) ea len).dataMem a = some (.inl (.excl ⟨.uninit⟩)) := by
      simp only [fragPtsToUninitCore, hlen, hidx, ↓reduceIte]
    have hperm : (V.stateMem s).perm a = some Perm.rw := (huninit.2.2.1 a _ hfrag).1
    rw [hperm]; rfl
  · exfalso
    have hv1 : ✓ (fragPtsToUninitCore (Regs := Regs) ea len) :=
      machineRelPropCore_valid V huninit
    have hv0 : ✓ ((fragPtsToUninitCore (Regs := Regs) ea len).dataMem 0#64) := hv1.2.2.1 0#64
    have hfrag0 : (fragPtsToUninitCore (Regs := Regs) ea len).dataMem 0#64 = some .invalid := by
      simp [fragPtsToUninitCore, hlen]
    rw [hfrag0] at hv0
    exact hv0

/-- Frame-preserving memory write on `fragPtsToUninitCore ea newBs.length`, turning it into
    `fragPtsToCore ea (.own 1) newBs` whenever `s'` updates only `stateMem` to
    `(V.stateMem s).writeBytes ea newBs` (preserving `regs`, `tpidr`, `os`, `exclFails`). -/
theorem machineRelPropCore_setMem_writeBytes_uninit {State Regs : Type}
    (V : LinuxCpuView State Regs) {s s' : State} {ea : BitVec 64}
    {newBs : List (BitVec 8)} {bf : MachineFragCore Regs LinuxUR}
    (hmem : V.stateMem s' = (V.stateMem s).writeBytes ea newBs)
    (hregs : V.stateRegs s' = V.stateRegs s)
    (htpidr : V.stateTpidr s' = V.stateTpidr s)
    (hos : V.stateOs s' = V.stateOs s)
    (hexcl : V.stateExclFails s' = V.stateExclFails s)
    (hrel : MachineRelPropCore V s (fragPtsToUninitCore ea newBs.length • bf)) :
    MachineRelPropCore V s' (fragPtsToCore ea (.own 1) newBs • bf) := by
  obtain ⟨hlen, _⟩ := canWrite_of_fragPtsToUninitCore V hrel
  rcases hrel with ⟨hr_regs, hr_tpidr, hr_data, hr_code, hr_anon, hr_brk, hr_phys,
                    hr_fds, hr_fdc, hr_stdin, hr_stdout, hr_stderr, hr_fs,
                    hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
  let m' := (V.stateMem s).writeBytes ea newBs
  refine ⟨by show ExclOptRel (fun rb => V.stateRegs s' = rb) (none • bf.regs)
             rw [hregs]; exact hr_regs,
          htpidr ▸ hr_tpidr,
          ?_, ?_, ?_,
          hos ▸ hr_brk, hos ▸ hr_phys,
          hos ▸ hr_fds, hos ▸ hr_fdc,
          hos ▸ hr_stdin, hos ▸ hr_stdout, hos ▸ hr_stderr, hos ▸ hr_fs,
          ?_, hos ▸ hr_sa, hos ▸ hr_sas, hexcl ▸ hr_excl, hos ▸ hr_sm, hos ▸ hr_sp⟩
  · intro a c hc
    rw [hmem]
    have hpw := writeBytes_pointwise_core (V.stateMem s) ea newBs hlen a
    by_cases hidx : (a - ea).toNat < newBs.length
    · simp only [hidx, ↓reduceDIte] at hpw
      have hfu : (fragPtsToUninitCore (Regs := Regs) ea newBs.length).dataMem a =
          some (.inl (.excl ⟨.uninit⟩)) := by
        simp only [fragPtsToUninitCore, hlen, hidx, ↓reduceIte]
      have hframe := dataCellRel_op_uninit_frame_none (m := V.stateMem s) (a := a) (fc := bf.dataMem a)
        fun c0 hc0 => hr_data a c0 (by
          change (fragPtsToUninitCore ea newBs.length).dataMem a • bf.dataMem a = some c0
          rw [hfu]; exact hc0)
      obtain ⟨hbf_none, hperm_rw, _⟩ := hframe
      have hfp : (fragPtsToCore (Regs := Regs) ea (.own 1) newBs).dataMem a =
          some (.inr (.own 1, Iris.toAgree (DiscreteVal.mk (newBs[(a - ea).toNat]'hidx)))) := by
        simp only [fragPtsToCore, hlen, hidx, ↓reduceIte, ↓reduceDIte]
      change (fragPtsToCore ea (.own 1) newBs).dataMem a • bf.dataMem a = some c at hc
      rw [hfp, hbf_none] at hc
      injection hc with hc_eq; subst hc_eq
      refine ⟨Iris.DFrac.valid_own_one, newBs[(a - ea).toNat]'hidx, rfl, hpw.2, hpw.1, ?_⟩
      show m'.perm a = some Perm.rw
      rw [perm_writeBytes_core]; exact hperm_rw
    · simp only [hidx, ↓reduceDIte] at hpw
      have hfu : (fragPtsToUninitCore (Regs := Regs) ea newBs.length).dataMem a = none := by
        simp only [fragPtsToUninitCore, hlen, hidx, ↓reduceIte]
      have hfp : (fragPtsToCore (Regs := Regs) ea (.own 1) newBs).dataMem a = none := by
        simp only [fragPtsToCore, hlen, hidx, ↓reduceIte, ↓reduceDIte]
      change (fragPtsToCore ea (.own 1) newBs).dataMem a • bf.dataMem a = some c at hc
      rw [hfp] at hc
      have hprev : (fragPtsToUninitCore ea newBs.length • bf).dataMem a = some c := by
        change (fragPtsToUninitCore ea newBs.length).dataMem a • bf.dataMem a = some c
        rw [hfu]; exact hc
      have hdc := hr_data a c hprev
      have hperm_eq : m'.perm a = (V.stateMem s).perm a := perm_writeBytes_core (V.stateMem s) ea newBs a
      have hr8_eq : m'.read8 a = (V.stateMem s).read8 a := by simp only [Mem.read8, m', hpw]
      have hnlf_eq : m'.isLazyFree a = (V.stateMem s).isLazyFree a := by simp only [Mem.isLazyFree, m', hpw]
      rcases c with (⟨⟨_ | _ | _⟩⟩ | _) | ⟨dq, ag⟩ | _
      · exact ⟨hperm_eq.trans hdc.1, hnlf_eq.trans hdc.2⟩
      · exact ⟨hperm_eq.trans hdc.1, hnlf_eq.trans hdc.2⟩
      · exact hperm_eq.trans hdc
      · exact hdc
      · obtain ⟨hdq, b, hag, hnlf, hr8, hp⟩ := hdc
        refine ⟨hdq, b, hag, hnlf_eq.trans hnlf, hr8_eq.trans hr8, ?_⟩
        cases dq <;> (dsimp only at hp ⊢; rw [hperm_eq]; exact hp)
      · exact hdc
  · intro a ag hc
    rw [hmem]
    obtain ⟨b, hag, hperm_rx, hnlf, hr8⟩ := hr_code a ag hc
    have hpw := writeBytes_pointwise_core (V.stateMem s) ea newBs hlen a
    by_cases hidx : (a - ea).toNat < newBs.length
    · exfalso
      have hfu : (fragPtsToUninitCore (Regs := Regs) ea newBs.length).dataMem a =
          some (.inl (.excl ⟨.uninit⟩)) := by
        simp only [fragPtsToUninitCore, hlen, hidx, ↓reduceIte]
      have hframe := dataCellRel_op_uninit_frame_none (m := V.stateMem s) (a := a) (fc := bf.dataMem a)
        fun c0 hc0 => hr_data a c0 (by
          change (fragPtsToUninitCore ea newBs.length).dataMem a • bf.dataMem a = some c0
          rw [hfu]; exact hc0)
      rw [hframe.2.1] at hperm_rx; cases hperm_rx
    · simp only [hidx, ↓reduceDIte] at hpw
      refine ⟨b, hag, ?_, ?_, ?_⟩
      · show m'.perm a = some Perm.rx; rw [perm_writeBytes_core]; exact hperm_rx
      · show m'.isLazyFree a = false; simp only [Mem.isLazyFree, m', hpw]; exact hnlf
      · show m'.read8 a = b; simp only [Mem.read8, m', hpw]; exact hr8
  · intro a ag hc
    rw [hmem]
    obtain ⟨hag, hanon⟩ := hr_anon a ag hc
    refine ⟨hag, fun hmap' => ?_⟩
    have hmap : ((V.stateMem s).perm a).mapped = true := by
      change (m'.perm a).mapped = true at hmap'
      rwa [perm_writeBytes_core] at hmap'
    show m'.isAnon a = true
    rw [isAnon_writeBytes_core]
    exact hanon hmap
  · rw [hmem]
    exact vaSlotsRelCore_mono_mem hr_vas fun a hp => by
      show m'.perm a = none
      rw [perm_writeBytes_core]
      exact hp

theorem exclOptRel_mono_core {α : Type} {P Q : α → Prop} (h : ∀ x, P x → Q x)
    {o : Option (Iris.Excl (DiscreteVal α))} (hr : ExclOptRel P o) :
    ExclOptRel Q o := by
  cases o with
  | none => trivial
  | some z =>
    cases z with
    | invalid => exact False.elim hr
    | excl v => exact h v.val hr

private theorem exclOptRel_stdinViewRel_of_fs {os os' : LinuxOsState} {oOut oIn}
    (hfs : os'.fs = os.fs) (h : ExclOptRel (StdinViewRel os oOut) oIn) :
    ExclOptRel (StdinViewRel os' oOut) oIn := by
  cases oIn with
  | none => trivial
  | some e => cases e with
    | invalid => exact False.elim h
    | excl v => rcases v with ⟨v⟩; cases v <;> simpa [ExclOptRel, StdinViewRel, hfs] using h

private theorem exclOptRel_stdoutViewRel_of_fs_trace {os os' : LinuxOsState} {oErr oOut}
    (hfs : os'.fs = os.fs) (htrace : os'.trace = os.trace)
    (h : ExclOptRel (StdoutViewRel os oErr) oOut) :
    ExclOptRel (StdoutViewRel os' oErr) oOut := by
  cases oOut with
  | none => trivial
  | some e => cases e with
    | invalid => exact False.elim h
    | excl v => rcases v with ⟨v⟩; cases v <;> simpa [ExclOptRel, StdoutViewRel, hfs, htrace] using h

private theorem exclOptRel_stderrViewRel_of_fs_trace {os os' : LinuxOsState} {oErr}
    (hfs : os'.fs = os.fs) (htrace : os'.trace = os.trace)
    (h : ExclOptRel (StderrViewRel os) oErr) :
    ExclOptRel (StderrViewRel os') oErr := by
  cases oErr with
  | none => trivial
  | some e => cases e with
    | invalid => exact False.elim h
    | excl v => rcases v with ⟨v⟩; cases v with
      | batch _ => simpa [ExclOptRel, StderrViewRel, hfs, htrace] using h
      | inChannel => trivial

/-- Helper updating `fragRegsCore rb` to `fragRegsCore rb'` when all non-register state components
    are preserved. -/
theorem machineRelPropCore_update_regs {State Regs : Type} (V : LinuxCpuView State Regs)
    {s s' : State} {rb rb' : Regs} {bf : MachineFragCore Regs LinuxUR}
    (hrb' : V.stateRegs s' = rb')
    (hmem : V.stateMem s' = V.stateMem s)
    (htpidr : V.stateTpidr s' = V.stateTpidr s)
    (hbrk : (V.stateOs s').brkStart = (V.stateOs s).brkStart ∧ (V.stateOs s').brk = (V.stateOs s).brk)
    (hphys : (V.stateOs s').physMemAvail = (V.stateOs s).physMemAvail)
    (hfs : (V.stateOs s').fs = (V.stateOs s).fs)
    (htrace : (V.stateOs s').trace = (V.stateOs s).trace)
    (hsa : (V.stateOs s').sigActions = (V.stateOs s).sigActions)
    (hsas : (V.stateOs s').sigAltStack = (V.stateOs s).sigAltStack)
    (hexcl : V.stateExclFails s' = V.stateExclFails s)
    (hrel : MachineRelPropCore V s (fragRegsCore rb • bf))
    (hsm : (V.stateOs s').sigMask = (V.stateOs s).sigMask := by rfl)
    (hsp : (V.stateOs s').sigPending = (V.stateOs s).sigPending := by rfl) :
    MachineRelPropCore V s' (fragRegsCore rb' • bf) := by
  rcases hrel with ⟨hr_regs, hr_tpidr, hr_data, hr_code, hr_anon, hr_brk, hr_phys,
                    hr_fds, hr_fdc, hr_stdin, hr_stdout, hr_stderr, hr_fs,
                    hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
  obtain ⟨hbf_regs, _⟩ := exclOptRel_op_some_frame_none hr_regs
  refine ⟨?_, htpidr ▸ hr_tpidr, hmem ▸ hr_data, hmem ▸ hr_code, hmem ▸ hr_anon,
          ?_, hphys ▸ hr_phys, hfs ▸ hr_fds, hfs ▸ hr_fdc, exclOptRel_stdinViewRel_of_fs hfs hr_stdin,
          exclOptRel_stdoutViewRel_of_fs_trace hfs htrace hr_stdout,
          exclOptRel_stderrViewRel_of_fs_trace hfs htrace hr_stderr, hfs ▸ hr_fs,
          hmem ▸ hr_vas, hsa ▸ hr_sa, hsas ▸ hr_sas, hexcl ▸ hr_excl,
          hsm ▸ hr_sm, hsp ▸ hr_sp⟩
  · show ExclOptRel (fun r => V.stateRegs s' = r) ((fragRegsCore rb').regs • bf.regs)
    rw [hbf_regs]; exact hrb'
  · show ExclOptRel (fun p : BitVec 64 × BitVec 64 =>
        (V.stateOs s').brkStart = p.1 ∧ (V.stateOs s').brk = p.2)
      ((fragRegsCore rb').brk • bf.brk)
    rw [hbrk.1, hbrk.2]; exact hr_brk

/-- Update `fragRegsCore rb` + `fragPtsToUninitCore ea newBs.length` to
    `fragRegsCore rb'` + `fragPtsToCore ea (.own 1) newBs` in a single step where
    `V.stateMem s' = (V.stateMem s).writeBytes ea newBs` and non-register/non-memory state is
    preserved. -/
theorem machineRelPropCore_update_regs_writeBytes_uninit {State Regs : Type}
    (V : LinuxCpuView State Regs) {s s' : State} {ea : BitVec 64}
    {rb rb' : Regs} {newBs : List (BitVec 8)} {bf : MachineFragCore Regs LinuxUR}
    (hrb' : V.stateRegs s' = rb')
    (hmem : V.stateMem s' = (V.stateMem s).writeBytes ea newBs)
    (htpidr : V.stateTpidr s' = V.stateTpidr s)
    (hbrk : (V.stateOs s').brkStart = (V.stateOs s).brkStart ∧ (V.stateOs s').brk = (V.stateOs s).brk)
    (hphys : (V.stateOs s').physMemAvail = (V.stateOs s).physMemAvail)
    (hfs : (V.stateOs s').fs = (V.stateOs s).fs)
    (htrace : (V.stateOs s').trace = (V.stateOs s).trace)
    (hsa : (V.stateOs s').sigActions = (V.stateOs s).sigActions)
    (hsas : (V.stateOs s').sigAltStack = (V.stateOs s).sigAltStack)
    (hexcl : V.stateExclFails s' = V.stateExclFails s)
    (hrel : MachineRelPropCore V s ((fragRegsCore rb • fragPtsToUninitCore ea newBs.length) • bf))
    (hsm : (V.stateOs s').sigMask = (V.stateOs s).sigMask := by rfl)
    (hsp : (V.stateOs s').sigPending = (V.stateOs s).sigPending := by rfl) :
    MachineRelPropCore V s' ((fragRegsCore rb' • fragPtsToCore ea (.own 1) newBs) • bf) := by
  have hrel_comm : MachineRelPropCore V s (fragPtsToUninitCore ea newBs.length • (fragRegsCore rb • bf)) := by
    have heq : (fragRegsCore rb • fragPtsToUninitCore ea newBs.length) • bf =
        fragPtsToUninitCore ea newBs.length • (fragRegsCore rb • bf) := by
      rw [Iris.ORA.comm (x := fragRegsCore rb) (y := fragPtsToUninitCore ea newBs.length),
          ← Iris.ORA.assoc]
    rw [← heq]; exact hrel
  obtain ⟨hlen, _⟩ := canWrite_of_fragPtsToUninitCore V hrel_comm
  rcases hrel with ⟨hr_regs, hr_tpidr, hr_data, hr_code, hr_anon, hr_brk, hr_phys,
                    hr_fds, hr_fdc, hr_stdin, hr_stdout, hr_stderr, hr_fs,
                    hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
  have hregs_op : ExclOptRel (fun r => V.stateRegs s = r) ((fragRegsCore rb).regs • bf.regs) := hr_regs
  obtain ⟨hbf_regs, _⟩ := exclOptRel_op_some_frame_none hregs_op
  let m' := (V.stateMem s).writeBytes ea newBs
  have hdata_comm : ∀ a c, (fragPtsToUninitCore (Regs := Regs) ea newBs.length • bf).dataMem a = some c →
      DataCellRel (V.stateMem s) a c := fun a c hc => hr_data a c hc
  refine ⟨?_, htpidr ▸ hr_tpidr, ?_, ?_, ?_,
          ?_, hphys ▸ hr_phys, hfs ▸ hr_fds, hfs ▸ hr_fdc, exclOptRel_stdinViewRel_of_fs hfs hr_stdin,
          exclOptRel_stdoutViewRel_of_fs_trace hfs htrace hr_stdout,
          exclOptRel_stderrViewRel_of_fs_trace hfs htrace hr_stderr, hfs ▸ hr_fs,
          ?_, hsa ▸ hr_sa, hsas ▸ hr_sas, hexcl ▸ hr_excl, hsm ▸ hr_sm, hsp ▸ hr_sp⟩
  · show ExclOptRel (fun r => V.stateRegs s' = r)
      (((fragRegsCore (Regs := Regs) rb' • fragPtsToCore (Regs := Regs) ea (.own 1) newBs) • bf).regs)
    change ExclOptRel (fun r => V.stateRegs s' = r) ((fragRegsCore rb').regs • bf.regs)
    rw [hbf_regs]; exact hrb'
  · intro a c hc
    rw [hmem]
    have hpw := writeBytes_pointwise_core (V.stateMem s) ea newBs hlen a
    change (fragPtsToCore (Regs := Regs) ea (.own 1) newBs).dataMem a • bf.dataMem a = some c at hc
    by_cases hidx : (a - ea).toNat < newBs.length
    · simp only [hidx, ↓reduceDIte] at hpw
      have hfu : (fragPtsToUninitCore (Regs := Regs) ea newBs.length).dataMem a =
          some (.inl (.excl ⟨.uninit⟩)) := by
        simp only [fragPtsToUninitCore, hlen, hidx, ↓reduceIte]
      have hframe := dataCellRel_op_uninit_frame_none (m := V.stateMem s) (a := a) (fc := bf.dataMem a)
        fun c0 hc0 => hdata_comm a c0 (by
          change (fragPtsToUninitCore ea newBs.length).dataMem a • bf.dataMem a = some c0
          rw [hfu]; exact hc0)
      obtain ⟨hbf_none, hperm_rw, _⟩ := hframe
      have hfp : (fragPtsToCore (Regs := Regs) ea (.own 1) newBs).dataMem a =
          some (.inr (.own 1, Iris.toAgree (DiscreteVal.mk (newBs[(a - ea).toNat]'hidx)))) := by
        simp only [fragPtsToCore, hlen, hidx, ↓reduceIte, ↓reduceDIte]
      rw [hfp, hbf_none] at hc
      injection hc with hc_eq; subst hc_eq
      refine ⟨Iris.DFrac.valid_own_one, newBs[(a - ea).toNat]'hidx, rfl, hpw.2, hpw.1, ?_⟩
      show m'.perm a = some Perm.rw; rw [perm_writeBytes_core]; exact hperm_rw
    · simp only [hidx, ↓reduceDIte] at hpw
      have hfu : (fragPtsToUninitCore (Regs := Regs) ea newBs.length).dataMem a = none := by
        simp only [fragPtsToUninitCore, hlen, hidx, ↓reduceIte]
      have hfp : (fragPtsToCore (Regs := Regs) ea (.own 1) newBs).dataMem a = none := by
        simp only [fragPtsToCore, hlen, hidx, ↓reduceIte, ↓reduceDIte]
      rw [hfp] at hc
      have hdc := hdata_comm a c (by
        change (fragPtsToUninitCore ea newBs.length).dataMem a • bf.dataMem a = some c
        rw [hfu]; exact hc)
      have hperm_eq : m'.perm a = (V.stateMem s).perm a := perm_writeBytes_core (V.stateMem s) ea newBs a
      have hr8_eq : m'.read8 a = (V.stateMem s).read8 a := by simp only [Mem.read8, m', hpw]
      have hnlf_eq : m'.isLazyFree a = (V.stateMem s).isLazyFree a := by simp only [Mem.isLazyFree, m', hpw]
      rcases c with (⟨⟨_ | _ | _⟩⟩ | _) | ⟨dq, ag⟩ | _
      · exact ⟨hperm_eq.trans hdc.1, hnlf_eq.trans hdc.2⟩
      · exact ⟨hperm_eq.trans hdc.1, hnlf_eq.trans hdc.2⟩
      · exact hperm_eq.trans hdc
      · exact hdc
      · obtain ⟨hdq, b, hag, hnlf, hr8, hp⟩ := hdc
        refine ⟨hdq, b, hag, hnlf_eq.trans hnlf, hr8_eq.trans hr8, ?_⟩
        cases dq <;> (dsimp only at hp ⊢; rw [hperm_eq]; exact hp)
      · exact hdc
  · intro a ag hc
    rw [hmem]
    obtain ⟨b, hag, hperm_rx, hnlf, hr8⟩ := hr_code a ag hc
    have hpw := writeBytes_pointwise_core (V.stateMem s) ea newBs hlen a
    by_cases hidx : (a - ea).toNat < newBs.length
    · exfalso
      have hfu : (fragPtsToUninitCore (Regs := Regs) ea newBs.length).dataMem a =
          some (.inl (.excl ⟨.uninit⟩)) := by
        simp only [fragPtsToUninitCore, hlen, hidx, ↓reduceIte]
      have hframe := dataCellRel_op_uninit_frame_none (m := V.stateMem s) (a := a) (fc := bf.dataMem a)
        fun c0 hc0 => hdata_comm a c0 (by
          change (fragPtsToUninitCore ea newBs.length).dataMem a • bf.dataMem a = some c0
          rw [hfu]; exact hc0)
      rw [hframe.2.1] at hperm_rx; cases hperm_rx
    · simp only [hidx, ↓reduceDIte] at hpw
      refine ⟨b, hag, ?_, ?_, ?_⟩
      · show m'.perm a = some Perm.rx; rw [perm_writeBytes_core]; exact hperm_rx
      · show m'.isLazyFree a = false; simp only [Mem.isLazyFree, m', hpw]; exact hnlf
      · show m'.read8 a = b; simp only [Mem.read8, m', hpw]; exact hr8
  · intro a ag hc
    rw [hmem]
    obtain ⟨hag, hanon⟩ := hr_anon a ag hc
    refine ⟨hag, fun hmap' => ?_⟩
    have hmap : ((V.stateMem s).perm a).mapped = true := by
      change (m'.perm a).mapped = true at hmap'
      rwa [perm_writeBytes_core] at hmap'
    show m'.isAnon a = true
    rw [isAnon_writeBytes_core]; exact hanon hmap
  · show ExclOptRel (fun p : BitVec 64 × BitVec 64 =>
        (V.stateOs s').brkStart = p.1 ∧ (V.stateOs s').brk = p.2)
      (((fragRegsCore (Regs := Regs) rb' • fragPtsToCore (Regs := Regs) ea (.own 1) newBs) • bf).brk)
    rw [hbrk.1, hbrk.2]; exact hr_brk
  · rw [hmem]
    exact vaSlotsRelCore_mono_mem hr_vas fun a hp => by
      show m'.perm a = none; rw [perm_writeBytes_core]; exact hp

/-! ### Frozen-Cell Preservation & Trace-Stream Helpers -/

theorem writeBytes_preserves_frozen_core {m : Memory} {ea : BitVec 64} {bs : List (BitVec 8)}
    (hcw : m.canWrite ea bs.length = true) :
    ∀ a, (m.perm a).frozen = true → (m.writeBytes ea bs).cells a = m.cells a := by
  induction bs generalizing m ea with
  | nil => intro _ _; rfl
  | cons b rest ih =>
    simp only [List.length_cons, Mem.canWrite, Mem.allPerm, Bool.and_eq_true] at hcw
    obtain ⟨hea_w, hrest_w⟩ := hcw
    have hrest_cw : (m.write8 ea b).canWrite (ea + 1#64) rest.length = true := by
      simp only [Mem.canWrite]
      have hrec : ∀ n addr, (m.write8 ea b).allPerm (fun p => p.w && !p.x) addr n =
          m.allPerm (fun p => p.w && !p.x) addr n := by
        intro n
        induction n with
        | zero => intro _; rfl
        | succ k ihk =>
          intro addr
          simp only [Mem.allPerm, perm_write8_core, ihk (addr + 1#64)]
      rw [hrec]; exact hrest_w
    intro a hfrozen
    simp only [Mem.writeBytes]
    have hfrozen' : ((m.write8 ea b).perm a).frozen = true := by
      rw [perm_write8_core]; exact hfrozen
    rw [ih hrest_cw a hfrozen']
    by_cases ha : a = ea
    · subst ha; exfalso
      cases hp : m.perm a with
      | none => rw [hp] at hfrozen; cases hfrozen
      | some p =>
        rw [hp] at hea_w hfrozen
        simp only [Option.w, Option.x] at hea_w
        simp only [Option.frozen, Perm.frozen, hea_w.1, Bool.not_true, Bool.and_false] at hfrozen
        cases hfrozen
    · exact cells_write8_ne_core m b ha

theorem mapZero_preserves_frozen_core (m : Memory) (base : BitVec 64) (len : Nat) :
    ∀ a, (m.perm a).frozen = true → (m.mapZero base len).cells a = m.cells a := by
  intro a hfrozen
  simp only [Mem.mapZero]
  have hmapped : (m.perm a).mapped = true := by
    cases hp : m.perm a with
    | none => rw [hp] at hfrozen; cases hfrozen
    | some _ => rfl
  simp [hmapped]

theorem unmapNonFrozen_preserves_frozen_core (m : Memory) (base : BitVec 64) (len : Nat) :
    ∀ a, (m.perm a).frozen = true → (m.unmapNonFrozen base len).cells a = m.cells a := by
  intro a hfrozen; simp [Mem.unmapNonFrozen, hfrozen]

theorem setPermNonFrozen_preserves_frozen_core (m : Memory) (base : BitVec 64) (len : Nat)
    (newPerm : Perm) :
    ∀ a, (m.perm a).frozen = true → (m.setPermNonFrozen base len newPerm).cells a = m.cells a := by
  intro a hfrozen
  simp only [Mem.setPermNonFrozen, hfrozen, Bool.not_true, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte]

theorem isAnon_setPermNonFrozen_core (m : Memory) (base : BitVec 64) (len : Nat)
    (newPerm : Perm) (a : BitVec 64) :
    (m.setPermNonFrozen base len newPerm).isAnon a = m.isAnon a := by
  unfold Mem.isAnon
  dsimp only [Mem.setPermNonFrozen]
  cases (decide ((a - base).toNat < len) && (m.perm a).mapped && !(m.perm a).frozen) <;> rfl

private theorem outputStream_beq_self_core (st : OutputStream) : (st == st) = true := by
  cases st with
  | stdout => rfl
  | stderr => rfl
  | fd k => change (k == k) = true; simp

theorem traceStreamBytes_append_core (st : OutputStream) (t1 t2 : List TraceEvent) :
    ProcessOutcome.traceStreamBytes st (t1 ++ t2) =
      ProcessOutcome.traceStreamBytes st t1 ++ ProcessOutcome.traceStreamBytes st t2 := by
  simp [ProcessOutcome.traceStreamBytes, List.filterMap_append]

theorem traceStreamBytes_ofBytes_self_core (st : OutputStream) (bs : List (BitVec 8)) :
    ProcessOutcome.traceStreamBytes st (TraceEvent.ofBytes st bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [TraceEvent.ofBytes, List.map_cons, ProcessOutcome.traceStreamBytes,
      List.filterMap_cons, outputStream_beq_self_core]
    exact congrArg (b :: ·) ih

theorem traceStreamBytes_ofBytes_ne_core {st1 st2 : OutputStream} (hne : (st2 == st1) = false)
    (bs : List (BitVec 8)) :
    ProcessOutcome.traceStreamBytes st1 (TraceEvent.ofBytes st2 bs) = [] := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [TraceEvent.ofBytes, List.map_cons, ProcessOutcome.traceStreamBytes,
      List.filterMap_cons, hne]
    exact ih

/-- Executable code `fragCodeAtCore addr bs` (`Perm.rx`, which is also readable with `!isLazyFree`)
    entails persistent read-only data `fragPtsToCore addr .discard bs` via a basic update. -/
theorem ownFragCore_fragCodeAt_to_fragPtsTo_discard {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (addr : BitVec 64) (bs : List (BitVec 8)) :
    ownFragCore V DivW (fragCodeAtCore addr bs) ⊢
      |==> ownFragCore V DivW (fragPtsToCore addr .discard bs) := by
  have hupd :
      ownFragCore V DivW (fragCodeAtCore addr bs) ⊢
        |==> ownFragCore V DivW (fragCodeAtCore addr bs • fragPtsToCore addr .discard bs) := by
    apply ownFragCore_bupd_update
    intro s bf hrel
    have hr_code0 : MachineRelPropCore V s (fragCodeAtCore addr bs) :=
      machineRelPropCore_mono V hrel ⟨bf, rfl⟩
    by_cases hlen : bs.length ≤ 2 ^ 64
    · rcases hrel with ⟨hr_regs, hr_tpidr, hr_data, hr_code, hr_anon, hr_brk, hr_phys,
                        hr_fds, hr_fdc, hr_stdin, hr_stdout, hr_stderr, hr_fs,
                        hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp, hr_oom⟩
      have hcomm : (fragCodeAtCore addr bs • fragPtsToCore addr .discard bs) • bf =
          fragPtsToCore addr .discard bs • (fragCodeAtCore addr bs • bf) := by
        rw [Iris.ORA.comm (x := fragCodeAtCore addr bs), ← Iris.ORA.assoc]
      rw [hcomm]
      have hr_phys' : (fragCodeAtCore (Regs := Regs) addr bs • bf).physBudget.val ≤ (V.stateOs s).physMemAvail := hr_phys
      refine ⟨hr_regs, hr_tpidr, ?_, hr_code, hr_anon, hr_brk,
              by show 0 + (fragCodeAtCore (Regs := Regs) addr bs • bf).physBudget.val ≤ (V.stateOs s).physMemAvail; omega,
              hr_fds,
              by show 0 + (fragCodeAtCore (Regs := Regs) addr bs • bf).fdCredit.val ≤ freeDynamicFds (V.stateOs s).fs; omega,
              hr_stdin, hr_stdout, hr_stderr, hr_fs,
              by simpa [fragPtsToCore, vaAccount_zero_op] using hr_vas,
              hr_sa, hr_sas, hr_excl, hr_sm, hr_sp, hr_oom⟩
      intro a c hc
      change (fragPtsToCore (Regs := Regs) addr .discard bs).dataMem a •
        (fragCodeAtCore (Regs := Regs) addr bs • bf).dataMem a = some c at hc
      have hcode_data_none : (fragCodeAtCore (Regs := Regs) addr bs • bf).dataMem a = bf.dataMem a := rfl
      rw [hcode_data_none] at hc
      by_cases hidx : (a - addr).toNat < bs.length
      · let b_at : BitVec 8 := bs[(a - addr).toNat]'hidx
        have hfp : (fragPtsToCore (Regs := Regs) addr .discard bs).dataMem a =
            some (.inr (.discard, Iris.toAgree (DiscreteVal.mk b_at))) := by
          simp only [fragPtsToCore, hlen, hidx, ↓reduceIte, ↓reduceDIte, b_at]
        have hfc : (fragCodeAtCore (Regs := Regs) addr bs).codeMem a =
            some (Iris.toAgree (DiscreteVal.mk b_at)) := by
          simp only [fragCodeAtCore, hlen, hidx, ↓reduceIte, ↓reduceDIte, b_at]
        obtain ⟨b0, hb0, hperm_rx, hnlf, hr8⟩ := hr_code0.2.2.2.1 a _ hfc
        have hbeq : b_at = b0 := by
          have h := Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hb0)
          injection h
        subst hbeq
        rw [hfp] at hc
        cases hbfa : bf.dataMem a with
        | none =>
          rw [hbfa] at hc
          injection hc with hc_eq; subst hc_eq
          refine ⟨Iris.DFrac.valid_discard, b_at, rfl, hnlf, hr8, ?_⟩
          rw [hperm_rx]; rfl
        | some c2 =>
          rw [hbfa] at hc
          have hdc2 : DataCellRel (V.stateMem s) a c2 := hr_data a c2 (by rw [hcode_data_none]; exact hbfa)
          rcases c2 with (⟨⟨_ | _ | _⟩⟩ | _) | ⟨dq2, ag2⟩ | _
          · have hp2 : (V.stateMem s).perm a = some Perm.rw := hdc2.1
            rw [hperm_rx] at hp2; cases hp2
          · have hp2 : (V.stateMem s).perm a = some Perm.protNone := hdc2.1
            rw [hperm_rx] at hp2; cases hp2
          · have hp2 : (V.stateMem s).perm a = some Perm.rw := hdc2
            rw [hperm_rx] at hp2; cases hp2
          · exact False.elim hdc2
          · obtain ⟨_, b2, hag2, _, hr8_2, hp2⟩ := hdc2
            cases dq2 with
            | own _ | ownDiscard _ =>
              change (V.stateMem s).perm a = some Perm.rw at hp2
              rw [hperm_rx] at hp2; cases hp2
            | discard =>
              subst hag2
              have hb2 : b2 = b_at := hr8_2.symm.trans hr8
              subst hb2
              change some (Iris.Csum.inr
                (Iris.DFrac.discard • Iris.DFrac.discard,
                 Iris.ORA.op (Iris.toAgree (DiscreteVal.mk b_at)) (Iris.toAgree (DiscreteVal.mk b_at))) : DataCellUR) =
                some c at hc
              injection hc with hc_eq; subst hc_eq
              have hidem : Iris.ORA.op (Iris.toAgree (DiscreteVal.mk b_at)) (Iris.toAgree (DiscreteVal.mk b_at)) =
                  Iris.toAgree (DiscreteVal.mk b_at) := Iris.Agree.idemp
              refine ⟨Iris.DFrac.valid_discard, b_at, hidem, hnlf, hr8, ?_⟩
              rw [hperm_rx]; rfl
          · exact False.elim hdc2
      · have hfp : (fragPtsToCore (Regs := Regs) addr .discard bs).dataMem a = none := by
          simp only [fragPtsToCore, hlen, hidx, ↓reduceIte, ↓reduceDIte]
        rw [hfp] at hc
        exact hr_data a c (by rw [hcode_data_none]; exact hc)
    · exfalso
      have hc0 : (fragCodeAtCore (Regs := Regs) addr bs).codeMem 0#64 = some badAgreeByte := by
        simp [fragCodeAtCore, hlen]
      obtain ⟨b0, hb0, _⟩ := hr_code0.2.2.2.1 0#64 badAgreeByte hc0
      have hv : ✓ badAgreeByte := by rw [hb0]; exact Iris.Agree.toAgree_valid
      exact badAgreeByte_not_valid hv
  refine hupd.trans (Iris.BIUpdate.mono ?_)
  rw [ownFragCore_op]
  exact Iris.BI.sep_elim_right

/-! ## 5. Generic `ExecAtRawCore` Step & Structural Rules -/

/-- Lift a pure `SafeRunCore M.statusOf M.osOf (M.Step M.defaultProg) onExit` obligation (needing no `StopTraceInterp`) into
    `ExecAtRawCore`, automatically lifting to OOM mode when `P` is OOM-neutral. -/
theorem execAtRawCore_of_safeRun {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred (WorldURCore A.view DivW)} [NoOomUPredCore A.view DivW P]
    (h : P ⊢ iprop(∀ s : M.State, ⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝ -∗
      StateInterpCore A.view DivW s -∗ |==> ⌜SafeRunCore M.statusOf M.osOf (M.Step M.defaultProg) onExit s⌝)) :
    P ⊢ ExecAtRawCore A onExit pc := by
  refine Iris.BI.and_intro ?_ (Iris.BI.and_intro ?_ ?_)
  · unfold ExecAtStrictRawCore StateInterpTraceHCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    have hdrop :
        iprop((P ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW box.val horizon tr)) ⊢
        iprop((P ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝) ∗ StateInterpCore A.view DivW s) :=
      Iris.BI.sep_mono
        (Iris.BI.sep_mono .rfl (Iris.BI.pure_mono fun hp => ⟨hp.1, hp.2.1⟩))
        sep_elim_l_core
    refine hdrop.trans ?_
    have hs1 := h.trans (Iris.BI.forall_elim s)
    have hs2 : iprop((P ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝) ∗ StateInterpCore A.view DivW s) ⊢
        iprop(|==> ⌜SafeRunCore M.statusOf M.osOf (M.Step M.defaultProg) onExit s⌝) :=
      (Iris.BI.sep_mono (Iris.BI.wand_elim hs1) .rfl).trans (Iris.BI.wand_elim .rfl)
    exact hs2.trans (Iris.BIUpdate.mono (Iris.BI.pure_mono SafeRunCore.to_safeRunTrace))
  · unfold ExecAtOomRawCore
    refine Iris.BI.forall_intro fun oomBox => Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    refine sep_elim_l_core.trans ?_
    have hre :
        iprop((P ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝) ∗ StateInterpOomCore A.view DivW true s) ⊢
        iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝ ∗ (StateInterpOomCore A.view DivW true s ∗ P)) :=
      (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans
        (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_symm))
    refine hre.trans (pure_sep_elim_l_core fun ⟨hrun, hpc⟩ => ?_)
    have hstrict : iprop(StateInterpCore A.view DivW s ∗ P) ⊢
        |==> ⌜SafeRunCore M.statusOf M.osOf (M.Step M.defaultProg) onExit s⌝ := by
      have hs1 := (pure_sep_intro_l_core ⟨hrun, hpc⟩ (h.trans (Iris.BI.forall_elim s))).trans
        (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
      exact Iris.BI.sep_symm.trans ((Iris.BI.sep_mono hs1 .rfl).trans (Iris.BI.wand_elim .rfl))
    exact (stateInterpOomCore_pure_of_strict A.view DivW hstrict).trans
      (Iris.BIUpdate.mono (Iris.BI.pure_mono fun hs => (SafeRunCore.to_safeRunOom hs).to_safeRunOomOr))
  · unfold ExecAtOomPartialRawCore StateInterpTraceHOomCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    have hdrop :
        iprop((P ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpOomCore A.view DivW true s ∗ StopTraceInterpHCore A.view DivW box.val horizon tr)) ⊢
        iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝ ∗
          (StateInterpOomCore A.view DivW true s ∗ P)) := by
      refine (Iris.BI.sep_mono
        (Iris.BI.sep_mono .rfl (Iris.BI.pure_mono (PROP := Iris.UPred (WorldURCore A.view DivW)) fun hp => And.intro hp.1 hp.2.1))
        sep_elim_l_core).trans ?_
      exact (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans
        (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_symm))
    refine hdrop.trans (pure_sep_elim_l_core fun ⟨hrun, hpc⟩ => ?_)
    have hstrict : iprop(StateInterpCore A.view DivW s ∗ P) ⊢
        |==> ⌜SafeRunCore M.statusOf M.osOf (M.Step M.defaultProg) onExit s⌝ := by
      have hs1 := (pure_sep_intro_l_core ⟨hrun, hpc⟩ (h.trans (Iris.BI.forall_elim s))).trans
        (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
      exact Iris.BI.sep_symm.trans ((Iris.BI.sep_mono hs1 .rfl).trans (Iris.BI.wand_elim .rfl))
    exact (stateInterpOomCore_pure_of_strict A.view DivW hstrict).trans
      (Iris.BIUpdate.mono (Iris.BI.pure_mono SafeRunCore.to_safeRunTraceOom))

private theorem stateInterpOomCore_intro_exclFuel {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (allowOom : Bool) (s : State) :
    StateInterpOomCore V DivW allowOom s ⊢
      iprop(|==> (StateInterpOomCore V DivW allowOom s ∗
        ownFragCore V DivW (fragExclFuelCore (V.stateExclFails s).length))) := by
  have h0 : StateInterpOomCore V DivW allowOom s ⊢
      iprop(StateInterpOomCore V DivW allowOom s ∗ ownFragCore V DivW (Iris.UORA.unit : MachineFragCore Regs LinuxUR)) := by
    have hu : ownFragCore V DivW (Iris.UORA.unit : MachineFragCore Regs LinuxUR) = iprop(emp) :=
      ownFragCore_unit V DivW
    rw [hu]; exact Iris.BI.sep_emp.mpr
  refine h0.trans (stateInterpOomCore_ownFragCore_bupd_update V DivW fun bf hrel => ?_)
  have hrel_bf : MachineRelPropOomCore V allowOom s bf := by
    rw [Iris.UORA.unit_left_id] at hrel; exact hrel
  rw [machineRelPropOomCore_iff_linux] at hrel_bf ⊢
  rcases hrel_bf with ⟨hr_r, hr_tp, hr_excl, hlin⟩
  refine ⟨hr_r, hr_tp, ?_, ?_⟩
  · intro k hk
    change ExclBound.opOpt (some (V.stateExclFails s).length) bf.exclBound.bound = some k at hk
    cases hbf : bf.exclBound.bound with
    | none => rw [hbf] at hk; injection hk with hk_eq; omega
    | some k2 =>
      have hk2 : (V.stateExclFails s).length ≤ k2 := hr_excl k2 hbf
      rw [hbf] at hk; injection hk with hk_eq; subst hk_eq
      exact Nat.le_min.mpr ⟨Nat.le_refl _, hk2⟩
  · have hlin_eq : toLinuxCore (fragExclFuelCore (Regs := Regs) (V.stateExclFails s).length • bf) = toLinuxCore bf := by
      rw [toLinuxCore_op]
      change Iris.ORA.op (Iris.UORA.unit : LinuxMemFrag) (toLinuxCore bf) = toLinuxCore bf
      exact Iris.UORA.unit_left_id
    rwa [hlin_eq]

/-- Introduce persistent exclusive-monitor failure fuel `ownFragCore (fragExclFuelCore k)` on demand
    from `StateInterpOomCore`. -/
theorem execAtRawCore_intro_exclFuel {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred (WorldURCore A.view DivW)}
    (h : ∀ k : Nat, iprop(ownFragCore A.view DivW (fragExclFuelCore k) ∗ P) ⊢ ExecAtRawCore A onExit pc) :
    P ⊢ ExecAtRawCore A onExit pc := by
  refine Iris.BI.and_intro ?_ (Iris.BI.and_intro ?_ ?_)
  · unfold ExecAtStrictRawCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    let onStop := box.val
    have hunit :
        StateInterpTraceHCore A.view DivW onStop horizon tr s ⊢
          iprop(|==> (StateInterpTraceHCore A.view DivW onStop horizon tr s ∗
            ownFragCore A.view DivW (fragExclFuelCore (A.view.stateExclFails s).length))) := by
      unfold StateInterpTraceHCore
      refine (Iris.BI.sep_mono (stateInterpOomCore_intro_exclFuel A.view DivW false s) .rfl).trans ?_
      refine Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono ?_)
      exact Iris.BI.sep_assoc.mp.trans
        ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
    refine (Iris.BI.sep_mono .rfl hunit).trans ?_
    refine (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm))).trans ?_
    refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
    have hrearr :
        iprop((P ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpTraceHCore A.view DivW onStop horizon tr s ∗
            ownFragCore A.view DivW (fragExclFuelCore (A.view.stateExclFails s).length))) ⊢
        iprop(((ownFragCore A.view DivW (fragExclFuelCore (A.view.stateExclFails s).length) ∗ P) ∗
          ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          StateInterpTraceHCore A.view DivW onStop horizon tr s) := by
      have h1 :
          iprop((P ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
            (StateInterpTraceHCore A.view DivW onStop horizon tr s ∗
              ownFragCore A.view DivW (fragExclFuelCore (A.view.stateExclFails s).length))) ⊢
          iprop((P ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
            (ownFragCore A.view DivW (fragExclFuelCore (A.view.stateExclFails s).length) ∗
              StateInterpTraceHCore A.view DivW onStop horizon tr s)) :=
        Iris.BI.sep_mono .rfl Iris.BI.sep_symm
      refine h1.trans ?_
      refine Iris.BI.sep_assoc.mpr.trans ?_
      refine (Iris.BI.sep_mono ?_ .rfl).trans .rfl
      exact Iris.BI.sep_symm.trans Iris.BI.sep_assoc.mpr
    refine hrearr.trans ?_
    have hs := (h (A.view.stateExclFails s).length).trans Iris.BI.and_elim_l
    unfold ExecAtStrictRawCore at hs
    have hs1 := (((hs.trans (Iris.BI.forall_elim box)).trans
      (Iris.BI.forall_elim horizon)).trans (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim s)
    exact (Iris.BI.sep_mono (Iris.BI.wand_elim hs1) .rfl).trans (Iris.BI.wand_elim .rfl)
  · unfold ExecAtOomRawCore
    refine Iris.BI.forall_intro fun oomBox => Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    refine (Iris.BI.sep_mono (Iris.BI.sep_mono .rfl (stateInterpOomCore_intro_exclFuel A.view DivW true s)) .rfl).trans ?_
    refine (Iris.BI.sep_mono (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm))) .rfl).trans ?_
    refine Iris.BIUpdate.frame_right.trans ?_
    refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
    have hrearr :
        iprop(((P ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝) ∗
          (StateInterpOomCore A.view DivW true s ∗
            ownFragCore A.view DivW (fragExclFuelCore (A.view.stateExclFails s).length))) ∗
          StopTraceInterpOomCore A.view DivW oomBox.val) ⊢
        iprop((((ownFragCore A.view DivW (fragExclFuelCore (A.view.stateExclFails s).length) ∗ P) ∗
          ⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝) ∗
          StateInterpOomCore A.view DivW true s) ∗
          StopTraceInterpOomCore A.view DivW oomBox.val) := by
      refine Iris.BI.sep_mono ?_ .rfl
      refine (Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans ?_
      exact Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono (Iris.BI.sep_symm.trans Iris.BI.sep_assoc.mpr) .rfl)
    refine hrearr.trans ?_
    have hs := (h (A.view.stateExclFails s).length).trans (Iris.BI.and_elim_r.trans Iris.BI.and_elim_l)
    unfold ExecAtOomRawCore at hs
    have hs1 := (hs.trans (Iris.BI.forall_elim oomBox)).trans (Iris.BI.forall_elim s)
    exact (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.wand_elim hs1) .rfl) .rfl).trans
      ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl))
  · unfold ExecAtOomPartialRawCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    let onStop := box.val
    have hunit :
        StateInterpTraceHOomCore A.view DivW onStop horizon tr s ⊢
          iprop(|==> (StateInterpTraceHOomCore A.view DivW onStop horizon tr s ∗
            ownFragCore A.view DivW (fragExclFuelCore (A.view.stateExclFails s).length))) := by
      unfold StateInterpTraceHOomCore
      refine (Iris.BI.sep_mono (stateInterpOomCore_intro_exclFuel A.view DivW true s) .rfl).trans ?_
      refine Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono ?_)
      exact Iris.BI.sep_assoc.mp.trans
        ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
    refine (Iris.BI.sep_mono .rfl hunit).trans ?_
    refine (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm))).trans ?_
    refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
    have hrearr :
        iprop((P ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpTraceHOomCore A.view DivW onStop horizon tr s ∗
            ownFragCore A.view DivW (fragExclFuelCore (A.view.stateExclFails s).length))) ⊢
        iprop(((ownFragCore A.view DivW (fragExclFuelCore (A.view.stateExclFails s).length) ∗ P) ∗
          ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          StateInterpTraceHOomCore A.view DivW onStop horizon tr s) := by
      refine (Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans ?_
      refine Iris.BI.sep_assoc.mpr.trans ?_
      exact Iris.BI.sep_mono (Iris.BI.sep_symm.trans Iris.BI.sep_assoc.mpr) .rfl
    refine hrearr.trans ?_
    have hs := (h (A.view.stateExclFails s).length).trans (Iris.BI.and_elim_r.trans Iris.BI.and_elim_r)
    unfold ExecAtOomPartialRawCore at hs
    have hs1 := (((hs.trans (Iris.BI.forall_elim box)).trans
      (Iris.BI.forall_elim horizon)).trans (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim s)
    exact (Iris.BI.sep_mono (Iris.BI.wand_elim hs1) .rfl).trans (Iris.BI.wand_elim .rfl)

private theorem stateInterpOomCore_materialize_uninit {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (allowOom : Bool) (s : State)
    (addr : BitVec 64) (len : Nat) :
    let bs : List (BitVec 8) :=
      List.ofFn fun i : Fin len => (V.stateMem s).read8 (addr + BitVec.ofNat 64 i.val)
    iprop(StateInterpOomCore V DivW allowOom s ∗ ownFragCore V DivW (fragPtsToUninitCore addr len)) ⊢
      |==> iprop(StateInterpOomCore V DivW allowOom s ∗ ownFragCore V DivW (fragPtsToCore addr (.own 1) bs)) := by
  intro bs
  have hbs_len : bs.length = len := List.length_ofFn
  refine stateInterpOomCore_ownFragCore_bupd_update V DivW fun bf hrel => ?_
  by_cases hlen : len ≤ 2 ^ 64
  · have hbs64 : bs.length ≤ 2 ^ 64 := by omega
    rw [machineRelPropOomCore_iff_linux] at hrel ⊢
    rcases hrel with ⟨hr_r, hr_tp, hr_excl, hr_d, hr_c, hr_a, hr_b, hr_p, hr_f, hr_fc,
                      hr_si, hr_so, hr_se, hr_fs, hr_vas, hr_sa, hr_sas, hr_sm, hr_sp, hr_oom⟩
    refine ⟨hr_r, hr_tp, hr_excl, ?_, hr_c, hr_a, hr_b, hr_p, hr_f, hr_fc,
            hr_si, hr_so, hr_se, hr_fs, hr_vas, hr_sa, hr_sas, hr_sm, hr_sp, hr_oom⟩
    intro a c hc
    change (fragPtsToCore (Regs := Regs) addr (.own 1) bs).dataMem a • bf.dataMem a = some c at hc
    by_cases hidx : (a - addr).toNat < bs.length
    · have hidx_len : (a - addr).toNat < len := by omega
      have hfu : (fragPtsToUninitCore (Regs := Regs) addr len).dataMem a = some (.inl (.excl ⟨.uninit⟩)) := by
        simp only [fragPtsToUninitCore, hlen, hidx_len, ↓reduceIte]
      have hframe := dataCellRel_op_uninit_frame_none (m := V.stateMem s) (a := a) (fc := bf.dataMem a)
        fun c0 hc0 => hr_d a c0 (by
          change (fragPtsToUninitCore addr len).dataMem a • bf.dataMem a = some c0
          rw [hfu]; exact hc0)
      obtain ⟨hbf_none, hperm_rw, hnlf⟩ := hframe
      have hfp : (fragPtsToCore (Regs := Regs) addr (.own 1) bs).dataMem a =
          some (.inr (.own 1, Iris.toAgree (DiscreteVal.mk (bs[(a - addr).toNat]'hidx)))) := by
        simp only [fragPtsToCore, hbs64, hidx, ↓reduceIte, ↓reduceDIte]
      rw [hfp, hbf_none] at hc
      injection hc with hc_eq; subst hc_eq
      have ha_eq : addr + BitVec.ofNat 64 (a - addr).toNat = a := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      have hget : bs[(a - addr).toNat]'hidx = (V.stateMem s).read8 a := by
        dsimp only [bs]; rw [List.getElem_ofFn]; dsimp only; rw [ha_eq]
      exact ⟨Iris.DFrac.valid_own_one, bs[(a - addr).toNat]'hidx, rfl, hnlf, hget.symm, hperm_rw⟩
    · have hidx_len : ¬ (a - addr).toNat < len := by omega
      have hfu : (fragPtsToUninitCore (Regs := Regs) addr len).dataMem a = none := by
        simp only [fragPtsToUninitCore, hlen, hidx_len, ↓reduceIte]
      have hfp : (fragPtsToCore (Regs := Regs) addr (.own 1) bs).dataMem a = none := by
        simp only [fragPtsToCore, hbs64, hidx, ↓reduceIte, ↓reduceDIte]
      rw [hfp] at hc
      apply hr_d a c
      change (fragPtsToUninitCore addr len).dataMem a • bf.dataMem a = some c
      rw [hfu]; exact hc
  · exfalso
    have hr1 : MachineRelPropOomCore V allowOom s (fragPtsToUninitCore addr len) :=
      machineRelPropOomCore_mono V hrel ⟨bf, rfl⟩
    have hd0 : (fragPtsToUninitCore (Regs := Regs) addr len).dataMem 0#64 = some .invalid := by
      simp [fragPtsToUninitCore, hlen]
    exact ((machineRelPropOomCore_iff_linux V allowOom s _).mp hr1).2.2.2.1 0#64 .invalid hd0

/-- Materialize `ownFragCore (fragPtsToUninitCore addr len)` into
    `ownFragCore (fragPtsToCore addr (.own 1) bs)` on demand from `StateInterpOomCore`. -/
theorem execAtRawCore_materialize_uninit {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred (WorldURCore A.view DivW)} (addr : BitVec 64) (len : Nat)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      iprop(ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs) ∗ P) ⊢ ExecAtRawCore A onExit pc) :
    iprop(ownFragCore A.view DivW (fragPtsToUninitCore addr len) ∗ P) ⊢ ExecAtRawCore A onExit pc := by
  refine Iris.BI.and_intro ?_ (Iris.BI.and_intro ?_ ?_)
  · unfold ExecAtStrictRawCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    let onStop := box.val
    let bs : List (BitVec 8) :=
      List.ofFn fun i : Fin len => (A.view.stateMem s).read8 (addr + BitVec.ofNat 64 i.val)
    have hbs_len : bs.length = len := List.length_ofFn
    have hupd0 := stateInterpOomCore_materialize_uninit A.view DivW false s addr len
    have hupd :
        iprop(StateInterpTraceHCore A.view DivW onStop horizon tr s ∗
          ownFragCore A.view DivW (fragPtsToUninitCore addr len)) ⊢
          |==> iprop(StateInterpTraceHCore A.view DivW onStop horizon tr s ∗
            ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs)) := by
      unfold StateInterpTraceHCore
      have hin :
          iprop((StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW onStop horizon tr) ∗
            ownFragCore A.view DivW (fragPtsToUninitCore addr len)) ⊢
          iprop((StateInterpCore A.view DivW s ∗ ownFragCore A.view DivW (fragPtsToUninitCore addr len)) ∗
            StopTraceInterpHCore A.view DivW onStop horizon tr) :=
        Iris.BI.sep_assoc.mp.trans
          ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
      have hout :
          iprop((StateInterpCore A.view DivW s ∗ ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs)) ∗
            StopTraceInterpHCore A.view DivW onStop horizon tr) ⊢
          iprop((StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW onStop horizon tr) ∗
            ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs)) :=
        Iris.BI.sep_assoc.mp.trans
          ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
      exact hin.trans (((Iris.BI.sep_mono hupd0 .rfl).trans Iris.BIUpdate.frame_right).trans
        (Iris.BIUpdate.mono hout))
    let R0 : Iris.UPred (WorldURCore A.view DivW) :=
      iprop(P ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝)
    have hpre :
        iprop(((ownFragCore A.view DivW (fragPtsToUninitCore addr len) ∗ P) ∗
          ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          StateInterpTraceHCore A.view DivW onStop horizon tr s) ⊢
        iprop((StateInterpTraceHCore A.view DivW onStop horizon tr s ∗
          ownFragCore A.view DivW (fragPtsToUninitCore addr len)) ∗ R0) := by
      refine (Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl).trans ?_
      exact Iris.BI.sep_symm.trans Iris.BI.sep_assoc.mpr
    have hpost :
        iprop((StateInterpTraceHCore A.view DivW onStop horizon tr s ∗
          ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs)) ∗ R0) ⊢
        iprop(((ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs) ∗ P) ∗
          ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          StateInterpTraceHCore A.view DivW onStop horizon tr s) := by
      refine (Iris.BI.sep_assoc.mp.trans Iris.BI.sep_symm).trans ?_
      exact Iris.BI.sep_mono Iris.BI.sep_assoc.mpr .rfl
    refine hpre.trans ?_
    refine ((Iris.BI.sep_mono hupd .rfl).trans Iris.BIUpdate.frame_right).trans ?_
    refine (Iris.BIUpdate.mono (hpost.trans ?_)).trans Iris.BIUpdate.trans
    have hs := (h bs hbs_len).trans Iris.BI.and_elim_l
    unfold ExecAtStrictRawCore at hs
    have hs1 := (((hs.trans (Iris.BI.forall_elim box)).trans
      (Iris.BI.forall_elim horizon)).trans (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim s)
    exact (Iris.BI.sep_mono (Iris.BI.wand_elim hs1) .rfl).trans (Iris.BI.wand_elim .rfl)
  · unfold ExecAtOomRawCore
    refine Iris.BI.forall_intro fun oomBox => Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    let bs : List (BitVec 8) :=
      List.ofFn fun i : Fin len => (A.view.stateMem s).read8 (addr + BitVec.ofNat 64 i.val)
    have hbs_len : bs.length = len := List.length_ofFn
    have hupd0 := stateInterpOomCore_materialize_uninit A.view DivW true s addr len
    let R0 : Iris.UPred (WorldURCore A.view DivW) :=
      iprop(P ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝)
    have hpre :
        iprop((((ownFragCore A.view DivW (fragPtsToUninitCore addr len) ∗ P) ∗
          ⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝) ∗
          StateInterpOomCore A.view DivW true s) ∗ StopTraceInterpOomCore A.view DivW oomBox.val) ⊢
        iprop(((StateInterpOomCore A.view DivW true s ∗
          ownFragCore A.view DivW (fragPtsToUninitCore addr len)) ∗ R0) ∗
          StopTraceInterpOomCore A.view DivW oomBox.val) :=
      Iris.BI.sep_mono ((Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl).trans
        (Iris.BI.sep_symm.trans Iris.BI.sep_assoc.mpr)) .rfl
    have hpost :
        iprop(((StateInterpOomCore A.view DivW true s ∗
          ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs)) ∗ R0) ∗
          StopTraceInterpOomCore A.view DivW oomBox.val) ⊢
        iprop((((ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs) ∗ P) ∗
          ⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝) ∗
          StateInterpOomCore A.view DivW true s) ∗ StopTraceInterpOomCore A.view DivW oomBox.val) :=
      Iris.BI.sep_mono ((Iris.BI.sep_assoc.mp.trans Iris.BI.sep_symm).trans
        (Iris.BI.sep_mono Iris.BI.sep_assoc.mpr .rfl)) .rfl
    refine hpre.trans ?_
    refine (Iris.BI.sep_mono ((Iris.BI.sep_mono hupd0 .rfl).trans Iris.BIUpdate.frame_right) .rfl).trans ?_
    refine Iris.BIUpdate.frame_right.trans ?_
    refine (Iris.BIUpdate.mono (hpost.trans ?_)).trans Iris.BIUpdate.trans
    have hs := (h bs hbs_len).trans (Iris.BI.and_elim_r.trans Iris.BI.and_elim_l)
    unfold ExecAtOomRawCore at hs
    have hs1 := (hs.trans (Iris.BI.forall_elim oomBox)).trans (Iris.BI.forall_elim s)
    exact (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.wand_elim hs1) .rfl) .rfl).trans
      ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl))
  · unfold ExecAtOomPartialRawCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    let onStop := box.val
    let bs : List (BitVec 8) :=
      List.ofFn fun i : Fin len => (A.view.stateMem s).read8 (addr + BitVec.ofNat 64 i.val)
    have hbs_len : bs.length = len := List.length_ofFn
    have hupd0 := stateInterpOomCore_materialize_uninit A.view DivW true s addr len
    have hupd :
        iprop(StateInterpTraceHOomCore A.view DivW onStop horizon tr s ∗
          ownFragCore A.view DivW (fragPtsToUninitCore addr len)) ⊢
          |==> iprop(StateInterpTraceHOomCore A.view DivW onStop horizon tr s ∗
            ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs)) := by
      unfold StateInterpTraceHOomCore
      have hin :
          iprop((StateInterpOomCore A.view DivW true s ∗ StopTraceInterpHCore A.view DivW onStop horizon tr) ∗
            ownFragCore A.view DivW (fragPtsToUninitCore addr len)) ⊢
          iprop((StateInterpOomCore A.view DivW true s ∗ ownFragCore A.view DivW (fragPtsToUninitCore addr len)) ∗
            StopTraceInterpHCore A.view DivW onStop horizon tr) :=
        Iris.BI.sep_assoc.mp.trans
          ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
      have hout :
          iprop((StateInterpOomCore A.view DivW true s ∗ ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs)) ∗
            StopTraceInterpHCore A.view DivW onStop horizon tr) ⊢
          iprop((StateInterpOomCore A.view DivW true s ∗ StopTraceInterpHCore A.view DivW onStop horizon tr) ∗
            ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs)) :=
        Iris.BI.sep_assoc.mp.trans
          ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
      exact hin.trans (((Iris.BI.sep_mono hupd0 .rfl).trans Iris.BIUpdate.frame_right).trans
        (Iris.BIUpdate.mono hout))
    let R0 : Iris.UPred (WorldURCore A.view DivW) :=
      iprop(P ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝)
    have hpre :
        iprop(((ownFragCore A.view DivW (fragPtsToUninitCore addr len) ∗ P) ∗
          ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          StateInterpTraceHOomCore A.view DivW onStop horizon tr s) ⊢
        iprop((StateInterpTraceHOomCore A.view DivW onStop horizon tr s ∗
          ownFragCore A.view DivW (fragPtsToUninitCore addr len)) ∗ R0) := by
      refine (Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl).trans ?_
      exact Iris.BI.sep_symm.trans Iris.BI.sep_assoc.mpr
    have hpost :
        iprop((StateInterpTraceHOomCore A.view DivW onStop horizon tr s ∗
          ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs)) ∗ R0) ⊢
        iprop(((ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs) ∗ P) ∗
          ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          StateInterpTraceHOomCore A.view DivW onStop horizon tr s) := by
      refine (Iris.BI.sep_assoc.mp.trans Iris.BI.sep_symm).trans ?_
      exact Iris.BI.sep_mono Iris.BI.sep_assoc.mpr .rfl
    refine hpre.trans ?_
    refine ((Iris.BI.sep_mono hupd .rfl).trans Iris.BIUpdate.frame_right).trans ?_
    refine (Iris.BIUpdate.mono (hpost.trans ?_)).trans Iris.BIUpdate.trans
    have hs := (h bs hbs_len).trans (Iris.BI.and_elim_r.trans Iris.BI.and_elim_r)
    unfold ExecAtOomPartialRawCore at hs
    have hs1 := (((hs.trans (Iris.BI.forall_elim box)).trans
      (Iris.BI.forall_elim horizon)).trans (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim s)
    exact (Iris.BI.sep_mono (Iris.BI.wand_elim hs1) .rfl).trans (Iris.BI.wand_elim .rfl)

/-- Case-split on `.gib64` VA-slot count under `ExecAtRawCore`: in strict mode (`allowOom = false`),
    `k ≤ VaGranularity.gib64.numSlots`; in OOM mode (`allowOom = true`), mints persistent
    `ownFragCore fragOomAllowedCore`. -/
theorem execAtRawCore_vaSlots_le_or_oom {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {k : Nat} {P : Iris.UPred (WorldURCore A.view DivW)}
    (hStrict : k ≤ VaGranularity.gib64.numSlots →
      iprop(ownFragCore A.view DivW (fragVaSlotsCore k) ∗ P) ⊢ ExecAtRawCore A onExit pc)
    (hOom : iprop(ownFragCore A.view DivW fragOomAllowedCore ∗
      ownFragCore A.view DivW (fragVaSlotsCore k) ∗ P) ⊢ ExecAtRawCore A onExit pc) :
    iprop(ownFragCore A.view DivW (fragVaSlotsCore k) ∗ P) ⊢ ExecAtRawCore A onExit pc := by
  refine Iris.BI.and_intro ?_ (Iris.BI.and_intro ?_ ?_)
  · unfold ExecAtStrictRawCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    have hle_ext :
        iprop(((ownFragCore A.view DivW (fragVaSlotsCore k) ∗ P) ∗
          ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          StateInterpTraceHCore A.view DivW box.val horizon tr s) ⊢
        ⌜k ≤ VaGranularity.gib64.numSlots⌝ := by
      unfold StateInterpTraceHCore
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono sep_elim_l_core .rfl) sep_elim_l_core).trans ?_
      refine (Iris.BI.sep_mono sep_elim_l_core .rfl).trans ?_
      refine Iris.BI.sep_symm.trans ?_
      refine (stateInterpCore_ownFragCore_rel A.view DivW s (fragVaSlotsCore k)).trans ?_
      refine Iris.BI.pure_mono fun hrel => ?_
      have hlin := (machineRelPropCore_iff_linux A.view s (fragVaSlotsCore k)).mp hrel
      exact vaSlotsRelCore_le_numSlots A.view.vaCfg .gib64 hlin.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    refine (assert_pure_l_core hle_ext).trans (pure_sep_elim_l_core fun hle => ?_)
    have hs := (hStrict hle).trans Iris.BI.and_elim_l
    unfold ExecAtStrictRawCore at hs
    have hs1 := (((hs.trans (Iris.BI.forall_elim box)).trans
      (Iris.BI.forall_elim horizon)).trans (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim s)
    exact (Iris.BI.sep_mono (Iris.BI.wand_elim hs1) .rfl).trans (Iris.BI.wand_elim .rfl)
  · unfold ExecAtOomRawCore
    refine Iris.BI.forall_intro fun oomBox => Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    refine (Iris.BI.sep_mono (Iris.BI.sep_mono .rfl (stateInterpOomCore_mint_oomAllowed A.view DivW s)) .rfl).trans ?_
    refine (Iris.BI.sep_mono (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm))) .rfl).trans ?_
    refine Iris.BIUpdate.frame_right.trans ?_
    refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
    have hrearr :
        iprop((((ownFragCore A.view DivW (fragVaSlotsCore k) ∗ P) ∗
          ⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝) ∗
          (StateInterpOomCore A.view DivW true s ∗ ownFragCore A.view DivW fragOomAllowedCore)) ∗
          StopTraceInterpOomCore A.view DivW oomBox.val) ⊢
        iprop((((ownFragCore A.view DivW fragOomAllowedCore ∗
            ownFragCore A.view DivW (fragVaSlotsCore k) ∗ P) ∗
          ⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝) ∗
          StateInterpOomCore A.view DivW true s) ∗
          StopTraceInterpOomCore A.view DivW oomBox.val) := by
      refine Iris.BI.sep_mono ?_ .rfl
      refine (Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans ?_
      exact Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono (Iris.BI.sep_symm.trans Iris.BI.sep_assoc.mpr) .rfl)
    refine hrearr.trans ?_
    have hs := hOom.trans (Iris.BI.and_elim_r.trans Iris.BI.and_elim_l)
    unfold ExecAtOomRawCore at hs
    have hs1 := (hs.trans (Iris.BI.forall_elim oomBox)).trans (Iris.BI.forall_elim s)
    exact (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.wand_elim hs1) .rfl) .rfl).trans
      ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl))
  · unfold ExecAtOomPartialRawCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    have hmint :
        StateInterpTraceHOomCore A.view DivW box.val horizon tr s ⊢
          iprop(|==> (StateInterpTraceHOomCore A.view DivW box.val horizon tr s ∗
            ownFragCore A.view DivW fragOomAllowedCore)) := by
      unfold StateInterpTraceHOomCore
      refine (Iris.BI.sep_mono (stateInterpOomCore_mint_oomAllowed A.view DivW s) .rfl).trans ?_
      refine Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono ?_)
      exact Iris.BI.sep_assoc.mp.trans
        ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
    refine (Iris.BI.sep_mono .rfl hmint).trans ?_
    refine (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm))).trans ?_
    refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
    have hrearr :
        iprop(((ownFragCore A.view DivW (fragVaSlotsCore k) ∗ P) ∗
          ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpTraceHOomCore A.view DivW box.val horizon tr s ∗
            ownFragCore A.view DivW fragOomAllowedCore)) ⊢
        iprop(((ownFragCore A.view DivW fragOomAllowedCore ∗
            ownFragCore A.view DivW (fragVaSlotsCore k) ∗ P) ∗
          ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          StateInterpTraceHOomCore A.view DivW box.val horizon tr s) := by
      refine (Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans ?_
      refine Iris.BI.sep_assoc.mpr.trans ?_
      exact Iris.BI.sep_mono (Iris.BI.sep_symm.trans Iris.BI.sep_assoc.mpr) .rfl
    refine hrearr.trans ?_
    have hs := hOom.trans (Iris.BI.and_elim_r.trans Iris.BI.and_elim_r)
    unfold ExecAtOomPartialRawCore at hs
    have hs1 := (((hs.trans (Iris.BI.forall_elim box)).trans
      (Iris.BI.forall_elim horizon)).trans (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim s)
    exact (Iris.BI.sep_mono (Iris.BI.wand_elim hs1) .rfl).trans (Iris.BI.wand_elim .rfl)

theorem cont_eq_elim_core {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop} {nextPc : BitVec 64}
    {R : Iris.UPred (WorldURCore A.view DivW)} :
    iprop(R -∗ ExecAtRawCore A onExit nextPc) ⊢
      iprop(∀ pc' : BitVec 64, (⌜pc' = nextPc⌝ ∗ R) -∗ ExecAtRawCore A onExit pc') := by
  refine Iris.BI.forall_intro fun pc' => ?_
  apply Iris.BI.wand_intro
  refine Iris.BI.sep_symm.trans ?_
  refine (Iris.BI.sep_assoc (PROP := Iris.UPred (WorldURCore A.view DivW))).mp.trans ?_
  refine pure_sep_elim_l_core fun hpc' => ?_
  subst hpc'
  exact Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl)

/-- OOM-aware generic relational single-step transition rule for `ExecAtRawCore`, parameterized by
    `allowOom : Bool`: when `allowOom = true`, a step may either transition to `.OutOfMemory` or
    continue running at `nextPc` under `StateInterpOomCore true s'`. -/
theorem step_exec_rel_oom_raw_core {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pcode P : Iris.UPred (WorldURCore A.view DivW)}
    {Q : BitVec 64 → Iris.UPred (WorldURCore A.view DivW)}
    (hstep : ∀ (allowOom : Bool) (s : M.State), M.statusOf s = .Running → A.statePc s = pc →
      ∀ s' : M.State, M.Step M.defaultProg s s' →
        iprop(StateInterpOomCore A.view DivW allowOom s ∗ Pcode ∗ P) ⊢
          |==> (iprop(⌜allowOom = true ∧ M.statusOf s' = .OutOfMemory⌝) ∨
            ∃ nextPc : BitVec 64,
              iprop(⌜M.statusOf s' = .Running ∧ A.statePc s' = nextPc⌝ ∗
                    StateInterpOomCore A.view DivW allowOom s' ∗ Q nextPc))) :
    iprop(Pcode ∗ P ∗ (∀ nextPc : BitVec 64, Q nextPc -∗ ExecAtRawCore A onExit nextPc)) ⊢
      ExecAtRawCore A onExit pc := by
  let Cont : Iris.UPred (WorldURCore A.view DivW) :=
    iprop(∀ nextPc : BitVec 64, Q nextPc -∗ ExecAtRawCore A onExit nextPc)
  change iprop(Pcode ∗ P ∗ Cont) ⊢ ExecAtRawCore A onExit pc
  refine Iris.BI.and_intro ?_ (Iris.BI.and_intro ?_ ?_)
  · unfold ExecAtStrictRawCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    let onStop := box.val
    have hpure :
        iprop(((Pcode ∗ P ∗ Cont) ∗
          ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          StateInterpTraceHCore A.view DivW onStop horizon tr s) ⊢
        iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ ∗
          (((StateInterpCore A.view DivW s ∗ Pcode ∗ P) ∗
            StopTraceInterpHCore A.view DivW onStop horizon tr) ∗ Cont)) := by
      unfold StateInterpTraceHCore
      have h_in1 :
          iprop(((Pcode ∗ P ∗ Cont) ∗
            ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
            (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW onStop horizon tr)) ⊢
          iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ ∗
            ((Pcode ∗ P ∗ Cont) ∗
              (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW onStop horizon tr))) :=
        (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp
      refine h_in1.trans (Iris.BI.sep_mono .rfl ?_)
      have h_assoc : iprop(Pcode ∗ P ∗ Cont) ⊢ iprop((Pcode ∗ P) ∗ Cont) := Iris.BI.sep_assoc.mpr
      refine (Iris.BI.sep_mono h_assoc .rfl).trans ?_
      refine Iris.BI.sep_symm.trans ?_
      refine Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono ?_ .rfl)
      refine Iris.BI.sep_assoc.mp.trans ?_
      refine (Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans ?_
      exact Iris.BI.sep_assoc.mpr
    refine hpure.trans ?_
    refine pure_sep_elim_l_core fun ⟨hrun, hpc, _⟩ => ?_
    refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
    intro n x hA
    refine SafeRunTraceCore.step hrun (A.step_exists_of_running hrun) fun s' hmstep => ?_
    have hlast' : (tr ++ [s']).getLast? = some s' := getLast?_concat_core tr s'
    have hstepF :
        iprop(StateInterpCore A.view DivW s ∗ Pcode ∗ P) ⊢
          |==> ∃ nextPc : BitVec 64,
            iprop(⌜M.statusOf s' = .Running ∧ A.statePc s' = nextPc⌝ ∗
                  StateInterpCore A.view DivW s' ∗ Q nextPc) :=
      (hstep false s hrun hpc s' hmstep).trans (Iris.BIUpdate.mono
        (Iris.BI.or_elim (Iris.BI.pure_elim' fun ⟨hf, _⟩ => nomatch hf) .rfl))
    have hbranch :
        iprop(((StateInterpCore A.view DivW s ∗ Pcode ∗ P) ∗
          StopTraceInterpHCore A.view DivW onStop horizon tr) ∗ Cont) ⊢
        iprop(|==> ⌜SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg) onExit (addHorizonCore onStop horizon) (tr ++ [s']) s'⌝) := by
      have hboth :
          iprop((StateInterpCore A.view DivW s ∗ Pcode ∗ P) ∗
            StopTraceInterpHCore A.view DivW onStop horizon tr) ⊢
          iprop(|==> ((∃ nextPc : BitVec 64,
              ⌜M.statusOf s' = .Running ∧ A.statePc s' = nextPc⌝ ∗
                StateInterpCore A.view DivW s' ∗ Q nextPc) ∗
            StopTraceInterpHCore A.view DivW onStop horizon (tr ++ [s']))) := by
        have h1 := Iris.BI.sep_mono hstepF
          (stopTraceInterpHCore_step_update A.view DivW onStop horizon tr s')
        refine h1.trans ?_
        refine Iris.BIUpdate.frame_right.trans ?_
        refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
        exact Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm))
      refine (Iris.BI.sep_mono hboth .rfl).trans ?_
      refine Iris.BIUpdate.frame_right.trans ?_
      refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
      refine (Iris.BI.sep_mono Iris.BI.sep_exists_right.mp .rfl).trans ?_
      refine Iris.BI.sep_exists_right.mp.trans ?_
      refine Iris.BI.exists_elim fun nextPc => ?_
      have hc1 : Cont ⊢ iprop(Q nextPc -∗ ExecAtRawCore A onExit nextPc) :=
        Iris.BI.forall_elim nextPc
      refine (Iris.BI.sep_mono .rfl hc1).trans ?_
      have hp_ext :
          iprop(⌜M.statusOf s' = .Running ∧ A.statePc s' = nextPc⌝) ⊢
          (iprop(⌜M.statusOf s' = .Running ∧ A.statePc s' = nextPc ∧ (tr ++ [s']).getLast? = some s'⌝) :
            Iris.UPred (WorldURCore A.view DivW)) :=
        Iris.BI.pure_mono fun hp => ⟨hp.1, hp.2, hlast'⟩
      refine (Iris.BI.sep_mono
        (Iris.BI.sep_mono (Iris.BI.sep_mono hp_ext .rfl) .rfl)
        .rfl).trans ?_
      let ExecNext := ExecAtRawCore A onExit nextPc
      change iprop(((⌜M.statusOf s' = .Running ∧ A.statePc s' = nextPc ∧ (tr ++ [s']).getLast? = some s'⌝ ∗
          (StateInterpCore A.view DivW s' ∗ Q nextPc)) ∗
        StopTraceInterpHCore A.view DivW onStop horizon (tr ++ [s'])) ∗
        (Q nextPc -∗ ExecNext)) ⊢ _
      have hre :
          iprop(((⌜M.statusOf s' = .Running ∧ A.statePc s' = nextPc ∧ (tr ++ [s']).getLast? = some s'⌝ ∗
              (StateInterpCore A.view DivW s' ∗ Q nextPc)) ∗
            StopTraceInterpHCore A.view DivW onStop horizon (tr ++ [s'])) ∗
            (Q nextPc -∗ ExecNext)) ⊢
          iprop((((Q nextPc ∗ (Q nextPc -∗ ExecNext)) ∗
            ⌜M.statusOf s' = .Running ∧ A.statePc s' = nextPc ∧ (tr ++ [s']).getLast? = some s'⌝) ∗
            (StateInterpCore A.view DivW s' ∗ StopTraceInterpHCore A.view DivW onStop horizon (tr ++ [s'])))) := by
        have ha1 :
            iprop((⌜M.statusOf s' = .Running ∧ A.statePc s' = nextPc ∧ (tr ++ [s']).getLast? = some s'⌝ ∗
                (StateInterpCore A.view DivW s' ∗ Q nextPc)) ∗
              StopTraceInterpHCore A.view DivW onStop horizon (tr ++ [s'])) ⊢
            iprop((⌜M.statusOf s' = .Running ∧ A.statePc s' = nextPc ∧ (tr ++ [s']).getLast? = some s'⌝ ∗
                (StateInterpCore A.view DivW s' ∗ StopTraceInterpHCore A.view DivW onStop horizon (tr ++ [s']))) ∗
              Q nextPc) := by
          refine Iris.BI.sep_assoc.mp.trans ?_
          refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mp.trans
            ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr))).trans ?_
          exact Iris.BI.sep_assoc.mpr
        exact (Iris.BI.sep_mono ha1 .rfl).trans
          (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_symm.trans Iris.BI.sep_assoc.mpr))
      refine hre.trans ?_
      have hq_elim :
          iprop(Q nextPc ∗ (Q nextPc -∗ ExecNext)) ⊢
          iprop(⌜M.statusOf s' = .Running ∧ A.statePc s' = nextPc ∧ (tr ++ [s']).getLast? = some s'⌝ -∗
            (StateInterpCore A.view DivW s' ∗ StopTraceInterpHCore A.view DivW onStop horizon (tr ++ [s'])) -∗
            |==> ⌜SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg) onExit (addHorizonCore onStop horizon) (tr ++ [s']) s'⌝) := by
        dsimp only [ExecNext]
        refine Iris.BI.sep_symm.trans ((Iris.BI.wand_elim .rfl).trans (Iris.BI.and_elim_l.trans ?_))
        unfold ExecAtStrictRawCore StateInterpTraceHCore
        exact (((Iris.BI.forall_elim box).trans
          (Iris.BI.forall_elim horizon)).trans
          (Iris.BI.forall_elim (tr ++ [s']))).trans
          (Iris.BI.forall_elim s')
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono hq_elim .rfl) .rfl).trans ?_
      exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)
    exact (hbranch.trans bupd_pure_elim_core) n x hA
  · unfold ExecAtOomRawCore
    refine Iris.BI.forall_intro fun oomBox => Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    have hpure :
        iprop((((Pcode ∗ P ∗ Cont) ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝) ∗
          StateInterpOomCore A.view DivW true s) ∗ StopTraceInterpOomCore A.view DivW oomBox.val) ⊢
        iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝ ∗
          (((StateInterpOomCore A.view DivW true s ∗ Pcode ∗ P) ∗
            StopTraceInterpOomCore A.view DivW oomBox.val) ∗ Cont)) := by
      have h1 :
          iprop(((Pcode ∗ P ∗ Cont) ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝) ∗
            StateInterpOomCore A.view DivW true s) ⊢
          iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝ ∗
            ((StateInterpOomCore A.view DivW true s ∗ Pcode ∗ P) ∗ Cont)) := by
        refine ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp).trans
          (Iris.BI.sep_mono .rfl ?_)
        refine (Iris.BI.sep_mono Iris.BI.sep_assoc.mpr .rfl).trans ?_
        exact Iris.BI.sep_symm.trans Iris.BI.sep_assoc.mpr
      refine (Iris.BI.sep_mono h1 .rfl).trans (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_))
      exact Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
    refine hpure.trans (pure_sep_elim_l_core fun ⟨hrun, hpc⟩ => ?_)
    refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
    intro n x hA
    refine SafeRunOomOrCore.step hrun (A.step_exists_of_running hrun) fun s' hmstep => ?_
    have hbranch :
        iprop(((StateInterpOomCore A.view DivW true s ∗ Pcode ∗ P) ∗
          StopTraceInterpOomCore A.view DivW oomBox.val) ∗ Cont) ⊢
        iprop(|==> ⌜SafeRunOomOrCore M.statusOf M.osOf (M.Step M.defaultProg) onExit oomBox.val s'⌝) := by
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono (hstep true s hrun hpc s' hmstep) .rfl) .rfl).trans ?_
      refine (Iris.BI.sep_mono Iris.BIUpdate.frame_right .rfl).trans ?_
      refine Iris.BIUpdate.frame_right.trans ?_
      refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
      refine (Iris.BI.sep_mono Iris.BI.sep_or_right.mp .rfl).trans ?_
      refine Iris.BI.sep_or_right.mp.trans ?_
      refine Iris.BI.or_elim ?_ ?_
      · refine (Iris.BI.sep_mono sep_elim_l_core .rfl).trans (sep_elim_l_core.trans ?_)
        exact (Iris.BI.pure_mono fun ⟨_, hst⟩ => SafeRunOomOrCore.oom hst).trans Iris.BIUpdate.intro
      · refine (Iris.BI.sep_mono Iris.BI.sep_exists_right.mp .rfl).trans ?_
        refine Iris.BI.sep_exists_right.mp.trans ?_
        refine Iris.BI.exists_elim fun nextPc => ?_
        have hc1 : Cont ⊢ iprop(Q nextPc -∗ ExecAtRawCore A onExit nextPc) :=
          Iris.BI.forall_elim nextPc
        refine (Iris.BI.sep_mono .rfl hc1).trans ?_
        let ExecNext := ExecAtRawCore A onExit nextPc
        have hre :
            iprop(((⌜M.statusOf s' = .Running ∧ A.statePc s' = nextPc⌝ ∗
                (StateInterpOomCore A.view DivW true s' ∗ Q nextPc)) ∗
              StopTraceInterpOomCore A.view DivW oomBox.val) ∗ (Q nextPc -∗ ExecNext)) ⊢
            iprop((((Q nextPc ∗ (Q nextPc -∗ ExecNext)) ∗
              ⌜M.statusOf s' = .Running ∧ A.statePc s' = nextPc⌝) ∗
              StateInterpOomCore A.view DivW true s') ∗ StopTraceInterpOomCore A.view DivW oomBox.val) := by
          have ha1 :
              iprop((⌜M.statusOf s' = .Running ∧ A.statePc s' = nextPc⌝ ∗
                  (StateInterpOomCore A.view DivW true s' ∗ Q nextPc)) ∗
                StopTraceInterpOomCore A.view DivW oomBox.val) ⊢
              iprop(((⌜M.statusOf s' = .Running ∧ A.statePc s' = nextPc⌝ ∗
                  StateInterpOomCore A.view DivW true s') ∗
                StopTraceInterpOomCore A.view DivW oomBox.val) ∗ Q nextPc) := by
            refine (Iris.BI.sep_mono (Iris.BI.sep_assoc.mpr) .rfl).trans ?_
            exact Iris.BI.sep_assoc.mp.trans
              ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
          refine (Iris.BI.sep_mono ha1 .rfl).trans ?_
          refine Iris.BI.sep_assoc.mp.trans ?_
          refine Iris.BI.sep_symm.trans ?_
          refine Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono ?_ .rfl)
          exact Iris.BI.sep_assoc.mpr
        refine hre.trans ?_
        have hq_elim :
            iprop(Q nextPc ∗ (Q nextPc -∗ ExecNext)) ⊢
            iprop(⌜M.statusOf s' = .Running ∧ A.statePc s' = nextPc⌝ -∗
              StateInterpOomCore A.view DivW true s' -∗
              StopTraceInterpOomCore A.view DivW oomBox.val -∗
              |==> ⌜SafeRunOomOrCore M.statusOf M.osOf (M.Step M.defaultProg) onExit oomBox.val s'⌝) := by
          dsimp only [ExecNext]
          refine Iris.BI.sep_symm.trans ((Iris.BI.wand_elim .rfl).trans ((Iris.BI.and_elim_r.trans Iris.BI.and_elim_l).trans ?_))
          unfold ExecAtOomRawCore
          exact (Iris.BI.forall_elim oomBox).trans (Iris.BI.forall_elim s')
        refine (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono hq_elim .rfl) .rfl) .rfl).trans ?_
        exact (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl) .rfl).trans
          ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl))
    exact (hbranch.trans bupd_pure_elim_core) n x hA
  · unfold ExecAtOomPartialRawCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    let onStop := box.val
    have hpure :
        iprop(((Pcode ∗ P ∗ Cont) ∗
          ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          StateInterpTraceHOomCore A.view DivW onStop horizon tr s) ⊢
        iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ ∗
          (((StateInterpOomCore A.view DivW true s ∗ Pcode ∗ P) ∗
            StopTraceInterpHCore A.view DivW onStop horizon tr) ∗ Cont)) := by
      unfold StateInterpTraceHOomCore
      have h_in1 :
          iprop(((Pcode ∗ P ∗ Cont) ∗
            ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
            (StateInterpOomCore A.view DivW true s ∗ StopTraceInterpHCore A.view DivW onStop horizon tr)) ⊢
          iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ ∗
            ((Pcode ∗ P ∗ Cont) ∗
              (StateInterpOomCore A.view DivW true s ∗ StopTraceInterpHCore A.view DivW onStop horizon tr))) :=
        (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp
      refine h_in1.trans (Iris.BI.sep_mono .rfl ?_)
      have h_in2 :
          iprop((Pcode ∗ P ∗ Cont) ∗
            (StateInterpOomCore A.view DivW true s ∗ StopTraceInterpHCore A.view DivW onStop horizon tr)) ⊢
          iprop((StateInterpOomCore A.view DivW true s ∗ (Pcode ∗ P ∗ Cont)) ∗
            StopTraceInterpHCore A.view DivW onStop horizon tr) :=
        Iris.BI.sep_symm.trans (Iris.BI.sep_assoc.mp.trans
          ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr))
      refine h_in2.trans ?_
      have h_in3 :
          iprop(StateInterpOomCore A.view DivW true s ∗ (Pcode ∗ P ∗ Cont)) ⊢
          iprop((StateInterpOomCore A.view DivW true s ∗ Pcode ∗ P) ∗ Cont) :=
        (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr).trans Iris.BI.sep_assoc.mpr
      refine (Iris.BI.sep_mono h_in3 .rfl).trans ?_
      exact Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
    refine hpure.trans ?_
    refine pure_sep_elim_l_core fun ⟨hrun, hpc, _⟩ => ?_
    refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
    intro n x hA
    refine SafeRunTraceOomCore.step hrun (A.step_exists_of_running hrun) fun s' hmstep => ?_
    have hlast' : (tr ++ [s']).getLast? = some s' := getLast?_concat_core tr s'
    have hbranch :
        iprop(((StateInterpOomCore A.view DivW true s ∗ Pcode ∗ P) ∗
          StopTraceInterpHCore A.view DivW onStop horizon tr) ∗ Cont) ⊢
        iprop(|==> ⌜SafeRunTraceOomCore M.statusOf M.osOf (M.Step M.defaultProg) onExit
          (addHorizonCore (oomRelaxStopCore M.statusOf M.osOf (M.Step M.defaultProg) onExit onStop) horizon)
          (tr ++ [s']) s'⌝) := by
      have hboth :
          iprop((StateInterpOomCore A.view DivW true s ∗ Pcode ∗ P) ∗
            StopTraceInterpHCore A.view DivW onStop horizon tr) ⊢
          iprop(|==> ((⌜true = true ∧ M.statusOf s' = .OutOfMemory⌝ ∨
              ∃ nextPc : BitVec 64,
                ⌜M.statusOf s' = .Running ∧ A.statePc s' = nextPc⌝ ∗
                  StateInterpOomCore A.view DivW true s' ∗ Q nextPc) ∗
            StopTraceInterpHCore A.view DivW onStop horizon (tr ++ [s']))) := by
        have h1 := Iris.BI.sep_mono (hstep true s hrun hpc s' hmstep)
          (stopTraceInterpHCore_step_update A.view DivW onStop horizon tr s')
        refine h1.trans ?_
        refine Iris.BIUpdate.frame_right.trans ?_
        refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
        exact Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm))
      refine (Iris.BI.sep_mono hboth .rfl).trans ?_
      refine Iris.BIUpdate.frame_right.trans ?_
      refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
      refine (Iris.BI.sep_mono Iris.BI.sep_or_right.mp .rfl).trans ?_
      refine Iris.BI.sep_or_right.mp.trans ?_
      refine Iris.BI.or_elim ?_ ?_
      · refine (Iris.BI.sep_mono sep_elim_l_core .rfl).trans (sep_elim_l_core.trans ?_)
        exact (Iris.BI.pure_mono fun ⟨_, hst⟩ => SafeRunTraceOomCore.oom hst).trans Iris.BIUpdate.intro
      · refine (Iris.BI.sep_mono Iris.BI.sep_exists_right.mp .rfl).trans ?_
        refine Iris.BI.sep_exists_right.mp.trans ?_
        refine Iris.BI.exists_elim fun nextPc => ?_
        have hc1 : Cont ⊢ iprop(Q nextPc -∗ ExecAtRawCore A onExit nextPc) :=
          Iris.BI.forall_elim nextPc
        refine (Iris.BI.sep_mono .rfl hc1).trans ?_
        have hp_ext :
            iprop(⌜M.statusOf s' = .Running ∧ A.statePc s' = nextPc⌝) ⊢
            (iprop(⌜M.statusOf s' = .Running ∧ A.statePc s' = nextPc ∧ (tr ++ [s']).getLast? = some s'⌝) :
              Iris.UPred (WorldURCore A.view DivW)) :=
          Iris.BI.pure_mono fun hp => ⟨hp.1, hp.2, hlast'⟩
        refine (Iris.BI.sep_mono
          (Iris.BI.sep_mono (Iris.BI.sep_mono hp_ext .rfl) .rfl)
          .rfl).trans ?_
        let ExecNext := ExecAtRawCore A onExit nextPc
        change iprop(((⌜M.statusOf s' = .Running ∧ A.statePc s' = nextPc ∧ (tr ++ [s']).getLast? = some s'⌝ ∗
            (StateInterpOomCore A.view DivW true s' ∗ Q nextPc)) ∗
          StopTraceInterpHCore A.view DivW onStop horizon (tr ++ [s'])) ∗
          (Q nextPc -∗ ExecNext)) ⊢ _
        have hre :
            iprop(((⌜M.statusOf s' = .Running ∧ A.statePc s' = nextPc ∧ (tr ++ [s']).getLast? = some s'⌝ ∗
                (StateInterpOomCore A.view DivW true s' ∗ Q nextPc)) ∗
              StopTraceInterpHCore A.view DivW onStop horizon (tr ++ [s'])) ∗
              (Q nextPc -∗ ExecNext)) ⊢
            iprop((((Q nextPc ∗ (Q nextPc -∗ ExecNext)) ∗
              ⌜M.statusOf s' = .Running ∧ A.statePc s' = nextPc ∧ (tr ++ [s']).getLast? = some s'⌝) ∗
              (StateInterpOomCore A.view DivW true s' ∗ StopTraceInterpHCore A.view DivW onStop horizon (tr ++ [s'])))) := by
          have ha1 :
              iprop((⌜M.statusOf s' = .Running ∧ A.statePc s' = nextPc ∧ (tr ++ [s']).getLast? = some s'⌝ ∗
                  (StateInterpOomCore A.view DivW true s' ∗ Q nextPc)) ∗
                StopTraceInterpHCore A.view DivW onStop horizon (tr ++ [s'])) ⊢
              iprop((⌜M.statusOf s' = .Running ∧ A.statePc s' = nextPc ∧ (tr ++ [s']).getLast? = some s'⌝ ∗
                  (StateInterpOomCore A.view DivW true s' ∗ StopTraceInterpHCore A.view DivW onStop horizon (tr ++ [s']))) ∗
                Q nextPc) := by
            refine Iris.BI.sep_assoc.mp.trans ?_
            refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mp.trans
              ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr))).trans ?_
            exact Iris.BI.sep_assoc.mpr
          exact (Iris.BI.sep_mono ha1 .rfl).trans
            (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_symm.trans Iris.BI.sep_assoc.mpr))
        refine hre.trans ?_
        have hq_elim :
            iprop(Q nextPc ∗ (Q nextPc -∗ ExecNext)) ⊢
            iprop(⌜M.statusOf s' = .Running ∧ A.statePc s' = nextPc ∧ (tr ++ [s']).getLast? = some s'⌝ -∗
              (StateInterpOomCore A.view DivW true s' ∗ StopTraceInterpHCore A.view DivW onStop horizon (tr ++ [s'])) -∗
              |==> ⌜SafeRunTraceOomCore M.statusOf M.osOf (M.Step M.defaultProg) onExit
                (addHorizonCore (oomRelaxStopCore M.statusOf M.osOf (M.Step M.defaultProg) onExit onStop) horizon)
                (tr ++ [s']) s'⌝) := by
          dsimp only [ExecNext]
          refine Iris.BI.sep_symm.trans ((Iris.BI.wand_elim .rfl).trans ((Iris.BI.and_elim_r.trans Iris.BI.and_elim_r).trans ?_))
          unfold ExecAtOomPartialRawCore StateInterpTraceHOomCore
          exact (((Iris.BI.forall_elim box).trans
            (Iris.BI.forall_elim horizon)).trans
            (Iris.BI.forall_elim (tr ++ [s']))).trans
            (Iris.BI.forall_elim s')
        refine (Iris.BI.sep_mono (Iris.BI.sep_mono hq_elim .rfl) .rfl).trans ?_
        exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)
    exact (hbranch.trans bupd_pure_elim_core) n x hA

/-- Generic relational single-step transition rule for `ExecAtRawCore`, parameterized by an
    arbitrary OOM-neutral code-ownership assertion `Pcode` and strict state-level step `hstep`. -/
theorem step_exec_rel_raw_core {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pcode P : Iris.UPred (WorldURCore A.view DivW)}
    {Q : BitVec 64 → Iris.UPred (WorldURCore A.view DivW)}
    [NoOomUPredCore A.view DivW Pcode] [NoOomUPredCore A.view DivW P]
    [∀ pc', NoOomUPredCore A.view DivW (Q pc')]
    (hstep : ∀ s : M.State, M.statusOf s = .Running → A.statePc s = pc →
      ∀ s' : M.State, M.Step M.defaultProg s s' →
        iprop(StateInterpCore A.view DivW s ∗ Pcode ∗ P) ⊢
          |==> ∃ nextPc : BitVec 64,
            iprop(⌜M.statusOf s' = .Running ∧ A.statePc s' = nextPc⌝ ∗
                  StateInterpCore A.view DivW s' ∗ Q nextPc)) :
    iprop(Pcode ∗ P ∗ (∀ nextPc : BitVec 64, Q nextPc -∗ ExecAtRawCore A onExit nextPc)) ⊢
      ExecAtRawCore A onExit pc := by
  refine step_exec_rel_oom_raw_core A fun allowOom s hrun hpc s' hmstep => ?_
  cases allowOom with
  | false =>
    exact (hstep s hrun hpc s' hmstep).trans (Iris.BIUpdate.mono Iris.BI.or_intro_r)
  | true =>
    let Qall : Iris.UPred (WorldURCore A.view DivW) :=
      Iris.BI.BIBase.exists fun nextPc : BitVec 64 =>
        iprop(⌜M.statusOf s' = .Running ∧ A.statePc s' = nextPc⌝ ∗ Q nextPc)
    have hstrict' : iprop(StateInterpCore A.view DivW s ∗ (Pcode ∗ P)) ⊢
        |==> iprop(StateInterpCore A.view DivW s' ∗ Qall) := by
      refine (hstep s hrun hpc s' hmstep).trans (Iris.BIUpdate.mono ?_)
      refine Iris.BI.exists_elim fun nextPc => ?_
      have hre :
          iprop(⌜M.statusOf s' = .Running ∧ A.statePc s' = nextPc⌝ ∗
            StateInterpCore A.view DivW s' ∗ Q nextPc) ⊢
          iprop(StateInterpCore A.view DivW s' ∗
            (⌜M.statusOf s' = .Running ∧ A.statePc s' = nextPc⌝ ∗ Q nextPc)) :=
        Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp)
      exact hre.trans (Iris.BI.sep_mono .rfl (Iris.BI.exists_intro_trans nextPc .rfl))
    refine (stateInterpOomCore_step_of_strict A.view DivW hstrict').trans (Iris.BIUpdate.mono ?_)
    refine Iris.BI.Entails.trans ?_ Iris.BI.or_intro_r
    refine Iris.BI.sep_exists_left.mp.trans ?_
    refine Iris.BI.exists_elim fun nextPc => ?_
    have hback :
        iprop(StateInterpOomCore A.view DivW true s' ∗
          (⌜M.statusOf s' = .Running ∧ A.statePc s' = nextPc⌝ ∗ Q nextPc)) ⊢
        iprop(⌜M.statusOf s' = .Running ∧ A.statePc s' = nextPc⌝ ∗
          StateInterpOomCore A.view DivW true s' ∗ Q nextPc) :=
      Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp)
    exact hback.trans (Iris.BI.exists_intro_trans nextPc .rfl)

/-! ## 6. Initial-World Memory Pool, `MachineViewRelCore` Initialization, & Adequacy -/

/-- Domain-filtered initial memory fragment over `m : Memory`, populating:
    - `codeMem` at executable non-`lazyFree` bytes (`some Perm.rx`),
    - `dataMem` with `.own 1` at non-`lazyFree` `Perm.rw` bytes and persistent `.discard` at
      frozen readable non-`lazyFree` bytes (`Perm.ro` / `Perm.rx`). -/
@[expose] def memPoolFragCore {Regs : Type} (m : Memory) (dom : BitVec 64 → Bool) :
    MachineFragCore Regs LinuxUR where
  dataMem := fun a =>
    if dom a then
      if m.perm a == some Perm.rw then
        if !m.isLazyFree a then
          some (.inr (.own 1, Iris.toAgree ⟨m.read8 a⟩))
        else
          none
      else if (m.perm a == some Perm.ro || m.perm a == some Perm.rx) && !m.isLazyFree a then
        some (.inr (.discard, Iris.toAgree ⟨m.read8 a⟩))
      else
        none
    else
      none
  codeMem := fun a =>
    if dom a && m.perm a == some Perm.rx && !m.isLazyFree a then
      some (Iris.toAgree ⟨m.read8 a⟩)
    else
      none
  os := {}

/-- Half-open virtual-address range predicate `[addr, addr + len)` modulo `2 ^ 64`. -/
@[expose] def rangeDomCore (addr : BitVec 64) (len : Nat) : BitVec 64 → Bool :=
  fun a => decide ((a - addr).toNat < len)

theorem memPoolFragCore_false {Regs : Type} (m : Memory) :
    memPoolFragCore (Regs := Regs) m (fun _ => false) = Iris.UORA.unit :=
  MachineFragCore.ext rfl rfl (funext fun _ => rfl) (funext fun _ => rfl) rfl
    (LinuxUR.ext (funext fun _ => rfl) rfl rfl (funext fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private theorem opt_none_op_core {α : Type} [Iris.CMRA α] (x : Option α) :
    (none : Option α) • x = x := by cases x <;> rfl

private theorem opt_op_none_core {α : Type} [Iris.CMRA α] (x : Option α) :
    x • (none : Option α) = x := by cases x <;> rfl

private theorem dfun_none_op_core {γ : Type} [Iris.CMRA γ] (g : BitVec 64 → Option γ) :
    (fun _ : BitVec 64 => (none : Option γ)) • g = g :=
  funext fun a => opt_none_op_core (g a)

private theorem dfun_op_none_core {γ : Type} [Iris.CMRA γ] (f : BitVec 64 → Option γ) :
    f • (fun _ : BitVec 64 => (none : Option γ)) = f :=
  funext fun a => opt_op_none_core (f a)

theorem memPoolFragCore_disjoint {Regs : Type} (m : Memory) {dom1 dom2 : BitVec 64 → Bool}
    (hdisj : ∀ a, !(dom1 a && dom2 a) = true) :
    memPoolFragCore (Regs := Regs) m (fun a => dom1 a || dom2 a) =
      memPoolFragCore m dom1 • memPoolFragCore m dom2 := by
  refine MachineFragCore.ext rfl rfl (funext fun a => ?_) (funext fun a => ?_) rfl
    (LinuxUR.ext (funext fun _ => rfl) rfl rfl (funext fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  · have hd := hdisj a
    change (memPoolFragCore (Regs := Regs) m (fun x => dom1 x || dom2 x)).dataMem a =
      (memPoolFragCore (Regs := Regs) m dom1).dataMem a • (memPoolFragCore (Regs := Regs) m dom2).dataMem a
    cases hd1 : dom1 a <;> cases hd2 : dom2 a
    · simp only [memPoolFragCore, hd1, hd2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [memPoolFragCore, hd1, hd2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; rfl
    · have hr : (memPoolFragCore (Regs := Regs) m dom2).dataMem a = none := by
        simp only [memPoolFragCore, hd2, Bool.false_eq_true, ↓reduceIte]
      rw [hr, opt_op_none_core]
      simp only [memPoolFragCore, hd1, hd2, Bool.true_or, ↓reduceIte]
    · rw [hd1, hd2] at hd; cases hd
  · have hd := hdisj a
    change (memPoolFragCore (Regs := Regs) m (fun x => dom1 x || dom2 x)).codeMem a =
      (memPoolFragCore (Regs := Regs) m dom1).codeMem a • (memPoolFragCore (Regs := Regs) m dom2).codeMem a
    cases hd1 : dom1 a <;> cases hd2 : dom2 a
    · simp only [memPoolFragCore, hd1, hd2, Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [memPoolFragCore, hd1, hd2, Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
    · have hr : (memPoolFragCore (Regs := Regs) m dom2).codeMem a = none := by
        simp only [memPoolFragCore, hd2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [hr, opt_op_none_core]
      simp only [memPoolFragCore, hd1, hd2, Bool.true_or]
    · rw [hd1, hd2] at hd; cases hd

theorem memPoolFragCore_carve {Regs : Type} (m : Memory) {dom sub : BitVec 64 → Bool}
    (hsub : ∀ a, sub a = true → dom a = true) :
    memPoolFragCore (Regs := Regs) m dom =
      memPoolFragCore m sub • memPoolFragCore m (fun a => dom a && !sub a) := by
  have hdom : dom = fun a => sub a || (dom a && !sub a) := by
    funext a; cases hs : sub a <;> simp [hsub, hs]
  conv => lhs; rw [hdom]
  exact memPoolFragCore_disjoint m fun a => by cases sub a <;> simp

private theorem perm_rx_ne_rw_core : (some Perm.rx == some Perm.rw) = false := rfl
private theorem perm_ro_ne_rw_core : (some Perm.ro == some Perm.rw) = false := rfl
private theorem perm_ro_ne_rx_core : (some Perm.ro == some Perm.rx) = false := rfl
private theorem perm_rw_ne_rx_core : (some Perm.rw == some Perm.rx) = false := rfl

theorem memPoolFragCore_range_rx {Regs : Type} (m : Memory) (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64)
    (hrx : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.rx ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    memPoolFragCore (Regs := Regs) m (rangeDomCore addr bs.length) =
      fragCodeAtCore addr bs • fragPtsToCore addr .discard bs := by
  refine MachineFragCore.ext rfl rfl (funext fun a => ?_) (funext fun a => ?_) rfl
    (LinuxUR.ext (funext fun _ => rfl) rfl rfl (funext fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  · change (memPoolFragCore (Regs := Regs) m (rangeDomCore addr bs.length)).dataMem a =
      (none : Option DataCellUR) • (fragPtsToCore (Regs := Regs) addr .discard bs).dataMem a
    by_cases hidx : (a - addr).toNat < bs.length
    · have ha : addr + BitVec.ofNat 64 (a - addr).toNat = a := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      obtain ⟨hp, hlf, hr8⟩ := hrx (a - addr).toNat hidx
      rw [ha] at hp hlf hr8
      simp only [memPoolFragCore, rangeDomCore, fragPtsToCore, hlen, hidx,
        decide_true, hp, hlf, hr8, perm_rx_ne_rw_core, beq_self_eq_true, Bool.or_true,
        Bool.not_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      rfl
    · simp only [memPoolFragCore, rangeDomCore, fragPtsToCore, hlen, hidx,
        decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      rfl
  · change (memPoolFragCore (Regs := Regs) m (rangeDomCore addr bs.length)).codeMem a =
      (fragCodeAtCore (Regs := Regs) addr bs).codeMem a • (none : Option CodeCellUR)
    rw [opt_op_none_core]
    by_cases hidx : (a - addr).toNat < bs.length
    · have ha : addr + BitVec.ofNat 64 (a - addr).toNat = a := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      obtain ⟨hp, hlf, hr8⟩ := hrx (a - addr).toNat hidx
      rw [ha] at hp hlf hr8
      simp only [memPoolFragCore, rangeDomCore, fragCodeAtCore, hlen, hidx,
        decide_true, hp, hlf, hr8, beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte,
        ↓reduceDIte]
    · simp only [memPoolFragCore, rangeDomCore, fragCodeAtCore, hlen, hidx,
        decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]

theorem memPoolFragCore_range_ro {Regs : Type} (m : Memory) (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64)
    (hro : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.ro ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    memPoolFragCore (Regs := Regs) m (rangeDomCore addr bs.length) =
      fragPtsToCore addr .discard bs := by
  refine MachineFragCore.ext rfl rfl (funext fun a => ?_) (funext fun a => ?_) rfl
    (LinuxUR.ext (funext fun _ => rfl) rfl rfl (funext fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  · by_cases hidx : (a - addr).toNat < bs.length
    · have ha : addr + BitVec.ofNat 64 (a - addr).toNat = a := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      obtain ⟨hp, hlf, hr8⟩ := hro (a - addr).toNat hidx
      rw [ha] at hp hlf hr8
      simp only [memPoolFragCore, rangeDomCore, fragPtsToCore, hlen, hidx,
        decide_true, hp, hlf, hr8, perm_ro_ne_rw_core, beq_self_eq_true, Bool.true_or,
        Bool.not_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
    · simp only [memPoolFragCore, rangeDomCore, fragPtsToCore, hlen, hidx,
        decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
  · change (memPoolFragCore (Regs := Regs) m (rangeDomCore addr bs.length)).codeMem a = none
    by_cases hidx : (a - addr).toNat < bs.length
    · have ha : addr + BitVec.ofNat 64 (a - addr).toNat = a := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      obtain ⟨hp, _, _⟩ := hro (a - addr).toNat hidx
      rw [ha] at hp
      simp only [memPoolFragCore, rangeDomCore, hidx, decide_true, hp, perm_ro_ne_rx_core,
        Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · simp only [memPoolFragCore, rangeDomCore, hidx, decide_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]

theorem memPoolFragCore_range_rw {Regs : Type} (m : Memory) (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64)
    (hrw : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.rw ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    memPoolFragCore (Regs := Regs) m (rangeDomCore addr bs.length) =
      fragPtsToCore addr (.own 1) bs := by
  refine MachineFragCore.ext rfl rfl (funext fun a => ?_) (funext fun a => ?_) rfl
    (LinuxUR.ext (funext fun _ => rfl) rfl rfl (funext fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  · by_cases hidx : (a - addr).toNat < bs.length
    · have ha : addr + BitVec.ofNat 64 (a - addr).toNat = a := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      obtain ⟨hp, hlf, hr8⟩ := hrw (a - addr).toNat hidx
      rw [ha] at hp hlf hr8
      simp only [memPoolFragCore, rangeDomCore, fragPtsToCore, hlen, hidx,
        decide_true, hp, hlf, hr8, beq_self_eq_true, Bool.not_false, ↓reduceIte, ↓reduceDIte]
    · simp only [memPoolFragCore, rangeDomCore, fragPtsToCore, hlen, hidx,
        decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
  · change (memPoolFragCore (Regs := Regs) m (rangeDomCore addr bs.length)).codeMem a = none
    by_cases hidx : (a - addr).toNat < bs.length
    · have ha : addr + BitVec.ofNat 64 (a - addr).toNat = a := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      obtain ⟨hp, _, _⟩ := hrw (a - addr).toNat hidx
      rw [ha] at hp
      simp only [memPoolFragCore, rangeDomCore, hidx, decide_true, hp, perm_rw_ne_rx_core,
        Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · simp only [memPoolFragCore, rangeDomCore, hidx, decide_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]

theorem memPoolFragCore_dataCellRel {Regs : Type} (m : Memory) (a : BitVec 64) (c : DataCellUR)
    (hc : (memPoolFragCore (Regs := Regs) m (fun _ => true)).dataMem a = some c) :
    DataCellRel m a c := by
  simp only [memPoolFragCore, ↓reduceIte] at hc
  by_cases hrw : m.perm a = some Perm.rw
  · simp only [hrw, beq_self_eq_true, ↓reduceIte] at hc
    cases hlf : m.isLazyFree a
    · simp only [hlf, Bool.not_false, ↓reduceIte] at hc
      injection hc with hceq; subst hceq
      exact ⟨Iris.DFrac.valid_own_one, m.read8 a, rfl, hlf, rfl, hrw⟩
    · simp [hlf] at hc
  · have hrw_f : (m.perm a == some Perm.rw) = false :=
      Bool.eq_false_iff.mpr fun h => hrw (eq_of_beq h)
    simp only [hrw_f, Bool.false_eq_true, ↓reduceIte] at hc
    cases hlf : m.isLazyFree a
    · by_cases hro : m.perm a = some Perm.ro
      · simp only [hro, hlf, beq_self_eq_true, Bool.true_or, Bool.not_false, Bool.and_self,
          ↓reduceIte] at hc
        injection hc with hceq; subst hceq
        refine ⟨trivial, m.read8 a, rfl, hlf, rfl, ?_⟩
        rw [hro]; rfl
      · have hro_f : (m.perm a == some Perm.ro) = false :=
          Bool.eq_false_iff.mpr fun h => hro (eq_of_beq h)
        by_cases hrx : m.perm a = some Perm.rx
        · simp only [hrx, hlf, beq_self_eq_true, Bool.or_true, Bool.not_false, ↓reduceIte] at hc
          injection hc with hceq; subst hceq
          refine ⟨trivial, m.read8 a, rfl, hlf, rfl, ?_⟩
          rw [hrx]; rfl
        · have hrx_f : (m.perm a == some Perm.rx) = false :=
            Bool.eq_false_iff.mpr fun h => hrx (eq_of_beq h)
          simp [hro_f, hrx_f] at hc
    · simp [hlf] at hc

theorem memPoolFragCore_codeMem_rel {Regs : Type} (m : Memory) (a : BitVec 64) (ag : CodeCellUR)
    (hc : (memPoolFragCore (Regs := Regs) m (fun _ => true)).codeMem a = some ag) :
    ∃ b : BitVec 8, ag = Iris.toAgree ⟨b⟩ ∧ m.perm a = some Perm.rx ∧
      m.isLazyFree a = false ∧ m.read8 a = b := by
  simp only [memPoolFragCore, Bool.true_and] at hc
  by_cases hlf : m.isLazyFree a = false
  · by_cases hrx : m.perm a = some Perm.rx
    · simp only [hrx, hlf, beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte] at hc
      injection hc with heq; subst heq
      exact ⟨m.read8 a, rfl, hrx, hlf, rfl⟩
    · have hrx_f : (m.perm a == some Perm.rx) = false :=
        Bool.eq_false_iff.mpr fun h => hrx (eq_of_beq h)
      simp [hrx_f] at hc
  · have hlf_t : m.isLazyFree a = true := by cases h : m.isLazyFree a <;> simp_all
    simp [hlf_t] at hc

/-- Core adequacy theorem with excused stop (`SafeRunOrCore M.statusOf M.osOf (M.Step M.defaultProg) onExit onStop s0`). -/
theorem adequacy_safeRunOr_raw_core {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop} {onStop : M.State → Prop}
    {s0 : M.State} {entryPc : BitVec 64} {f0 : MachineFragCore Regs LinuxUR}
    (hrun : M.statusOf s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hrel : MachineRelPropCore A.view s0 f0)
    (hexec : iprop(ownFragCore A.view DivW f0 ∗ ownStopAllowedCore A.view DivW onStop) ⊢
      ExecAtRawCore A onExit entryPc)
    (hsig : SigStateInvCore (A.view.stateOs s0)) :
    SafeRunOrCore M.statusOf M.osOf (M.Step M.defaultProg) onExit onStop s0 := by
  let onStopFull : StopPredCore M.State := fun _ st => onStop st
  have h1 : iprop(ownFragCore A.view DivW f0 ∗ ownStopAllowedCore A.view DivW onStop) ⊢
      iprop(⌜M.statusOf s0 = .Running ∧ A.statePc s0 = entryPc ∧ ([s0] : List M.State).getLast? = some s0⌝ -∗
        StateInterpTraceCore A.view DivW onStopFull [s0] s0 -∗
        |==> ⌜SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg) onExit (addHorizonCore onStopFull none) [s0] s0⌝) := by
    have hs := hexec.trans Iris.BI.and_elim_l
    unfold ExecAtStrictRawCore at hs
    exact ((((hs.trans (Iris.BI.forall_elim (DiscreteVal.mk onStopFull))).trans
      (Iris.BI.forall_elim (none : Option Nat))).trans
      (Iris.BI.forall_elim [s0])).trans (Iris.BI.forall_elim s0))
  have h2 :
      iprop(StateInterpTraceCore A.view DivW onStopFull [s0] s0 ∗
        (ownFragCore A.view DivW f0 ∗ ownStopAllowedCore A.view DivW onStop)) ⊢
        |==> (⌜SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg) onExit (addHorizonCore onStopFull none) [s0] s0⌝ :
          Iris.UPred (WorldURCore A.view DivW)) := by
    have h1' : iprop(ownFragCore A.view DivW f0 ∗ ownStopAllowedCore A.view DivW onStop) ⊢
        iprop(StateInterpTraceCore A.view DivW onStopFull [s0] s0 -∗
          |==> ⌜SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg) onExit (addHorizonCore onStopFull none) [s0] s0⌝) :=
      (pure_sep_intro_l_core ⟨hrun, hpc, rfl⟩ h1).trans
        (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
    exact Iris.BI.sep_symm.trans ((Iris.BI.sep_mono h1' .rfl).trans (Iris.BI.wand_elim .rfl))
  have h3 :
      iprop(StateInterpTraceCore A.view DivW onStopFull [s0] s0 ∗
        (ownFragCore A.view DivW f0 ∗ ownStopAllowedCore A.view DivW onStop)) ⊢
        (⌜SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg) onExit onStopFull [s0] s0⌝ : Iris.UPred (WorldURCore A.view DivW)) :=
    (h2.trans bupd_pure_elim_core).trans
      (Iris.BI.pure_mono (SafeRunTraceCore.mono_stop fun _ _ h =>
        h.elim id fun ⟨_, hsome, _⟩ => nomatch hsome))
  let x0 : WorldURCore A.view DivW :=
    (Iris.ORA.op (authStateCore A.view s0) (◯V f0),
      (Iris.ORA.op (authStopTraceCore (DivW := DivW) onStopFull [s0])
        (fragStopAllowedCore (DivW := DivW) onStop),
        (Iris.UORA.unit : GhostUR)))
  have hv0 : ✓{0} x0 := by
    refine ⟨?_, ⟨?_, Iris.UORA.unit_valid.validN⟩⟩
    · exact (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore A.view) (n := 0)).mpr ⟨hva, hsig, hrel⟩
    · refine (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore M.State DivW) (n := 0)).mpr ⟨?_, ?_, ?_, EffFragCore.isErasedOnly_unit⟩
      · intro ag hag; injection hag with heq; subst heq; exact .rfl
      · intro _ h; exact nomatch h
      · intro _ _ h; exact nomatch h
  have hop_eq :
      iprop(StateInterpTraceCore A.view DivW onStopFull [s0] s0 ∗
        (ownFragCore A.view DivW f0 ∗ ownStopAllowedCore A.view DivW onStop)) =
        UPred.ownM x0 := by
    have hsi :
        StateInterpTraceCore A.view DivW onStopFull [s0] s0 =
          UPred.ownM (authStateCore A.view s0,
            (authStopTraceCore (DivW := DivW) onStopFull [s0], (Iris.UORA.unit : GhostUR))) := by
      unfold StateInterpTraceCore StateInterpTraceHCore StateInterpCore StateInterpOomCore StopTraceInterpHCore
        stopTraceWorldCore
      rw [← (UPred.ownM_op _ _).to_eq]
      exact congrArg UPred.ownM
        (Prod.ext
          (by change Iris.ORA.op (authStateCore A.view s0) Iris.UORA.unit = authStateCore A.view s0
              rw [Iris.ORA.comm, Iris.UORA.unit_left_id])
          (Prod.ext Iris.UORA.unit_left_id Iris.UORA.unit_left_id))
    have hfr :
        iprop(ownFragCore A.view DivW f0 ∗ ownStopAllowedCore A.view DivW onStop) =
          UPred.ownM (◯V f0,
            (fragStopAllowedCore (DivW := DivW) onStop, (Iris.UORA.unit : GhostUR))) := by
      unfold ownFragCore ownStopAllowedCore ownStopTraceCore fragStopAllowedCore
        machineFragWorldCore stopTraceWorldCore
      rw [← (UPred.ownM_op _ _).to_eq]
      exact congrArg UPred.ownM
        (Prod.ext
          (by change Iris.ORA.op (◯V f0) Iris.UORA.unit = ◯V f0
              rw [Iris.ORA.comm, Iris.UORA.unit_left_id])
          (Prod.ext Iris.UORA.unit_left_id Iris.UORA.unit_left_id))
    rw [hsi, hfr, ← (UPred.ownM_op _ _).to_eq]
    exact congrArg UPred.ownM (Prod.ext rfl (Prod.ext rfl Iris.UORA.unit_left_id))
  rw [hop_eq] at h3
  have hown0 : (UPred.ownM x0) 0 ⟨x0, hv0⟩ := Iris.ORA.ordN_refl _
  exact SafeRunTraceCore.to_safeRunOr (h3 0 ⟨x0, hv0⟩ hown0)

/-- Core adequacy theorem for `ExecAtRawCore` (`SafeRunCore M.statusOf M.osOf (M.Step M.defaultProg) onExit s0`). -/
theorem adequacy_safeRun_raw_core {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop}
    {s0 : M.State} {entryPc : BitVec 64} {f0 : MachineFragCore Regs LinuxUR}
    (hrun : M.statusOf s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hrel : MachineRelPropCore A.view s0 f0)
    (hexec : ownFragCore A.view DivW f0 ⊢ ExecAtRawCore A onExit entryPc)
    (hsig : SigStateInvCore (A.view.stateOs s0)) :
    SafeRunCore M.statusOf M.osOf (M.Step M.defaultProg) onExit s0 :=
  (SafeRunOrCore.iff_safeRun A.opLaws).mp
    (adequacy_safeRunOr_raw_core A hrun hpc hva hrel (sep_elim_l_core.trans hexec) hsig)

/-- Process-level adequacy corollary with excused stop. -/
theorem adequacy_processRunsTo_or_stop_raw_core {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop}
    {onStop : M.State → Prop} {oom : M.State → Prop}
    {s0 : M.State} {entryPc : BitVec 64} {f0 : MachineFragCore Regs LinuxUR}
    (hrun : M.statusOf s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hrel : MachineRelPropCore A.view s0 f0)
    (hexec : iprop(ownFragCore A.view DivW f0 ∗ ownStopAllowedCore A.view DivW onStop) ⊢
      ExecAtRawCore A onExit entryPc)
    (hsig : SigStateInvCore (A.view.stateOs s0)) :
    ProcessRunsTo M M.defaultProg s0 onExit oom ∨
      (∃ u, M.Steps M.defaultProg s0 u ∧ M.statusOf u = .Running ∧ onStop u) := by
  rcases (adequacy_safeRunOr_raw_core A hrun hpc hva hrel hexec hsig).to_processRunsTo_or_stop A.opLaws with
    hruns | hstop
  · exact .inl (processRunsTo_mono_oom_core A.opLaws hruns)
  · exact .inr hstop

/-- Process-level partial-correctness adequacy corollary (`ProcessPartialRunsTo M M.defaultProg`). -/
theorem adequacy_processPartialRunsTo_or_stop_raw_core {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop}
    {onStop : M.State → Prop} {oom : M.State → Prop}
    {s0 : M.State} {entryPc : BitVec 64} {f0 : MachineFragCore Regs LinuxUR}
    (hrun : M.statusOf s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hrel : MachineRelPropCore A.view s0 f0)
    (hexec : iprop(ownFragCore A.view DivW f0 ∗ ownStopAllowedCore A.view DivW onStop) ⊢
      ExecAtRawCore A onExit entryPc)
    (hstop_part : ∀ u, M.statusOf u = .Running → onStop u →
      ProcessPartialRunsTo M M.defaultProg u onExit oom)
    (hsig : SigStateInvCore (A.view.stateOs s0)) :
    ProcessPartialRunsTo M M.defaultProg s0 onExit oom :=
  (adequacy_safeRunOr_raw_core A hrun hpc hva hrel hexec hsig).to_processPartialRunsTo A.opLaws hstop_part

/-- Process-level adequacy corollary (`ProcessRunsTo M M.defaultProg s0 onExit oom`). -/
theorem adequacy_processRunsTo_raw_core {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop}
    {oom : M.State → Prop} {s0 : M.State} {entryPc : BitVec 64}
    {f0 : MachineFragCore Regs LinuxUR}
    (hrun : M.statusOf s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hrel : MachineRelPropCore A.view s0 f0)
    (hexec : ownFragCore A.view DivW f0 ⊢ ExecAtRawCore A onExit entryPc)
    (hsig : SigStateInvCore (A.view.stateOs s0)) :
    ProcessRunsTo M M.defaultProg s0 onExit oom :=
  processRunsTo_mono_oom_core A.opLaws
    ((adequacy_safeRun_raw_core A hrun hpc hva hrel hexec hsig).to_processRunsTo A.opLaws)

/-- Core OOM-tolerant adequacy theorem for `ExecAtRawCore`: initializes the world with
    `allowOom = true` and persistent `ownFragCore fragOomAllowedCore`, deriving
    `SafeRunOomCore M.statusOf M.osOf (M.Step M.defaultProg) onExit s0` directly without
    shifting `physMemAvail`. -/
theorem adequacy_safeRunOom_raw_core {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop}
    {s0 : M.State} {entryPc : BitVec 64} {f0 : MachineFragCore Regs LinuxUR}
    (hrun : M.statusOf s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hrel : MachineRelPropOomCore A.view true s0 f0)
    (hexec : iprop(ownFragCore A.view DivW fragOomAllowedCore ∗ ownFragCore A.view DivW f0) ⊢
      ExecAtRawCore A onExit entryPc)
    (hsig : SigStateInvCore (A.view.stateOs s0)) :
    SafeRunOomCore M.statusOf M.osOf (M.Step M.defaultProg) onExit s0 := by
  let oomFalse : M.State → Prop := fun _ => False
  have h1 : iprop(ownFragCore A.view DivW fragOomAllowedCore ∗ ownFragCore A.view DivW f0) ⊢
      iprop(⌜M.statusOf s0 = .Running ∧ A.statePc s0 = entryPc⌝ -∗
        StateInterpOomCore A.view DivW true s0 -∗
        StopTraceInterpOomCore A.view DivW oomFalse -∗
        |==> ⌜SafeRunOomOrCore M.statusOf M.osOf (M.Step M.defaultProg) onExit oomFalse s0⌝) := by
    have hs := hexec.trans (Iris.BI.and_elim_r.trans Iris.BI.and_elim_l)
    unfold ExecAtOomRawCore at hs
    exact (hs.trans (Iris.BI.forall_elim (DiscreteVal.mk oomFalse))).trans (Iris.BI.forall_elim s0)
  have h2 :
      iprop((StateInterpOomCore A.view DivW true s0 ∗ StopTraceInterpOomCore A.view DivW oomFalse) ∗
        (ownFragCore A.view DivW fragOomAllowedCore ∗ ownFragCore A.view DivW f0)) ⊢
        |==> (⌜SafeRunOomOrCore M.statusOf M.osOf (M.Step M.defaultProg) onExit oomFalse s0⌝ :
          Iris.UPred (WorldURCore A.view DivW)) := by
    have h1' : iprop(ownFragCore A.view DivW fragOomAllowedCore ∗ ownFragCore A.view DivW f0) ⊢
        iprop(StateInterpOomCore A.view DivW true s0 -∗ StopTraceInterpOomCore A.view DivW oomFalse -∗
          |==> ⌜SafeRunOomOrCore M.statusOf M.osOf (M.Step M.defaultProg) onExit oomFalse s0⌝) :=
      (pure_sep_intro_l_core ⟨hrun, hpc⟩ h1).trans
        (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
    have hre :
        iprop((StateInterpOomCore A.view DivW true s0 ∗ StopTraceInterpOomCore A.view DivW oomFalse) ∗
          (ownFragCore A.view DivW fragOomAllowedCore ∗ ownFragCore A.view DivW f0)) ⊢
        iprop(((ownFragCore A.view DivW fragOomAllowedCore ∗ ownFragCore A.view DivW f0) ∗
          StateInterpOomCore A.view DivW true s0) ∗ StopTraceInterpOomCore A.view DivW oomFalse) :=
      Iris.BI.sep_symm.trans (Iris.BI.sep_assoc.mpr)
    exact hre.trans ((Iris.BI.sep_mono (Iris.BI.sep_mono h1' .rfl) .rfl).trans
      ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)))
  have h3 :
      iprop((StateInterpOomCore A.view DivW true s0 ∗ StopTraceInterpOomCore A.view DivW oomFalse) ∗
        (ownFragCore A.view DivW fragOomAllowedCore ∗ ownFragCore A.view DivW f0)) ⊢
        (⌜SafeRunOomOrCore M.statusOf M.osOf (M.Step M.defaultProg) onExit oomFalse s0⌝ :
          Iris.UPred (WorldURCore A.view DivW)) :=
    h2.trans bupd_pure_elim_core
  have hrel_all : MachineRelPropOomCore A.view true s0 (fragOomAllowedCore • f0) := by
    rw [machineRelPropOomCore_iff_linux] at hrel ⊢
    rcases hrel with ⟨hr, htp, hex, hd, hc, han, hbrk, _, hfds, hfdc, hsi_, hso, hse, hfs, hva_, hsa, hsas, hsm, hsp, hoom⟩
    refine ⟨hr, htp, hex, hd, hc, han, hbrk, trivial, hfds,
      by show 0 + (toLinuxCore f0).os.fdCredit.val ≤ freeDynamicFds (A.view.stateOs s0).fs; omega,
      hsi_, hso, hse, hfs, ?_, hsa, hsas, hsm, hsp, ?_⟩
    · change VaSlotsRelOomCore A.view.vaCfg (A.view.stateMem s0) (Iris.ORA.op (Iris.UORA.unit : VaAccount) f0.vaSlots)
      rw [Iris.UORA.unit_left_id]; exact hva_
    · intro ag hag
      change Iris.ORA.op (some (Iris.toAgree (DiscreteVal.mk true))) f0.oomMode = some ag at hag
      cases hf0 : f0.oomMode with
      | none => rw [hf0] at hag; injection hag with h; exact h.symm
      | some ag0 =>
        have hag0 := hoom ag0 hf0
        subst hag0
        rw [hf0] at hag
        injection hag with h
        rw [← h]; exact Iris.Agree.idemp
  let x0 : WorldURCore A.view DivW :=
    (Iris.ORA.op (authStateOomCore A.view true s0) (◯V (fragOomAllowedCore (Regs := Regs) • f0)),
      (authStopTraceOomCore (State := M.State) (DivW := DivW) oomFalse, (Iris.UORA.unit : GhostUR)))
  have hv0 : ✓{0} x0 := by
    refine ⟨?_, ⟨?_, Iris.UORA.unit_valid.validN⟩⟩
    · exact (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore A.view) (n := 0)).mpr
        ⟨hva, hsig, hrel_all⟩
    · dsimp only [x0]
      have hst_eq : (authStopTraceOomCore (State := M.State) (DivW := DivW) oomFalse) =
          Iris.ORA.op (authStopTraceOomCore (State := M.State) (DivW := DivW) oomFalse)
            (◯V (Iris.UORA.unit : StopTraceFragURCore M.State DivW)) := by
        change authStopTraceOomCore oomFalse = Iris.ORA.op (authStopTraceOomCore oomFalse) Iris.UORA.unit
        rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
      rw [hst_eq]
      refine (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore M.State DivW) (n := 0)).mpr ?_
      exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ _ h => nomatch h), EffFragCore.isErasedOnly_unit⟩
  have hop_eq :
      iprop((StateInterpOomCore A.view DivW true s0 ∗ StopTraceInterpOomCore A.view DivW oomFalse) ∗
        (ownFragCore A.view DivW fragOomAllowedCore ∗ ownFragCore A.view DivW f0)) =
        UPred.ownM x0 := by
    have hsi :
        iprop(StateInterpOomCore A.view DivW true s0 ∗ StopTraceInterpOomCore A.view DivW oomFalse) =
          UPred.ownM (authStateOomCore A.view true s0,
            (authStopTraceOomCore (State := M.State) (DivW := DivW) oomFalse, (Iris.UORA.unit : GhostUR))) := by
      unfold StateInterpOomCore StopTraceInterpOomCore StopTraceEffInterpOomCore
        authStopTraceOomCore stopTraceWorldCore
      rw [← (UPred.ownM_op _ _).to_eq]
      exact congrArg UPred.ownM
        (Prod.ext
          (by change Iris.ORA.op (authStateOomCore A.view true s0) Iris.UORA.unit = authStateOomCore A.view true s0
              rw [Iris.ORA.comm, Iris.UORA.unit_left_id])
          (Prod.ext Iris.UORA.unit_left_id Iris.UORA.unit_left_id))
    rw [hsi, ← ownFragCore_op]
    unfold ownFragCore machineFragWorldCore
    rw [← (UPred.ownM_op _ _).to_eq]
    exact congrArg UPred.ownM
      (Prod.ext rfl (Prod.ext
        (by change Iris.ORA.op (authStopTraceOomCore (State := M.State) (DivW := DivW) oomFalse) Iris.UORA.unit = _
            rw [Iris.ORA.comm, Iris.UORA.unit_left_id])
        Iris.UORA.unit_left_id))
  rw [hop_eq] at h3
  exact (h3 0 ⟨x0, hv0⟩ (Iris.ORA.ordN_refl _)).to_safeRunOom

/-- Direct OOM-tolerant process-level adequacy (`ProcessRunsTo M M.defaultProg s0 onExit (fun _ => True)`)
    requiring zero `physMemAvail` shifting and supporting arbitrary initial physical memory. -/
theorem adequacy_processRunsTo_oom_raw_core {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop}
    {s0 : M.State} {entryPc : BitVec 64} {f0 : MachineFragCore Regs LinuxUR}
    (hrun : M.statusOf s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hrel : MachineRelPropOomCore A.view true s0 f0)
    (hexec : iprop(ownFragCore A.view DivW fragOomAllowedCore ∗ ownFragCore A.view DivW f0) ⊢
      ExecAtRawCore A onExit entryPc)
    (hsig : SigStateInvCore (A.view.stateOs s0)) :
    ProcessRunsTo M M.defaultProg s0 onExit (fun _ => True) :=
  (adequacy_safeRunOom_raw_core A hrun hpc hva hrel hexec hsig).to_processRunsTo A.opLaws

/-- Core OOM-tolerant + excused-stop adequacy theorem for `ExecAtRawCore`: initializes the world
    with `allowOom = true`, persistent `ownFragCore fragOomAllowedCore`, and persistent
    `ownStopAllowedCore onStop`, deriving `SafeRunTraceOomCore` under `oomRelaxStopCore`. -/
theorem adequacy_safeRunTraceOom_raw_core {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop} {onStop : M.State → Prop}
    {s0 : M.State} {entryPc : BitVec 64} {f0 : MachineFragCore Regs LinuxUR}
    (hrun : M.statusOf s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hrel : MachineRelPropOomCore A.view true s0 f0)
    (hexec : iprop(ownFragCore A.view DivW fragOomAllowedCore ∗ ownFragCore A.view DivW f0 ∗
        ownStopAllowedCore A.view DivW onStop) ⊢
      ExecAtRawCore A onExit entryPc)
    (hsig : SigStateInvCore (A.view.stateOs s0)) :
    SafeRunTraceOomCore M.statusOf M.osOf (M.Step M.defaultProg) onExit
      (oomRelaxStopCore M.statusOf M.osOf (M.Step M.defaultProg) onExit (fun _ st => onStop st)) [s0] s0 := by
  let onStopFull : StopPredCore M.State := fun _ st => onStop st
  let Pre := iprop(ownFragCore A.view DivW fragOomAllowedCore ∗ ownFragCore A.view DivW f0 ∗
    ownStopAllowedCore A.view DivW onStop)
  have h1 : Pre ⊢
      iprop(⌜M.statusOf s0 = .Running ∧ A.statePc s0 = entryPc ∧ ([s0] : List M.State).getLast? = some s0⌝ -∗
        StateInterpTraceHOomCore A.view DivW onStopFull none [s0] s0 -∗
        |==> ⌜SafeRunTraceOomCore M.statusOf M.osOf (M.Step M.defaultProg) onExit
          (addHorizonCore (oomRelaxStopCore M.statusOf M.osOf (M.Step M.defaultProg) onExit onStopFull) none) [s0] s0⌝) := by
    have hs := hexec.trans (Iris.BI.and_elim_r.trans Iris.BI.and_elim_r)
    unfold ExecAtOomPartialRawCore at hs
    exact ((((hs.trans (Iris.BI.forall_elim (DiscreteVal.mk onStopFull))).trans
      (Iris.BI.forall_elim (none : Option Nat))).trans
      (Iris.BI.forall_elim [s0])).trans (Iris.BI.forall_elim s0))
  have h2 :
      iprop(StateInterpTraceHOomCore A.view DivW onStopFull none [s0] s0 ∗ Pre) ⊢
        |==> (⌜SafeRunTraceOomCore M.statusOf M.osOf (M.Step M.defaultProg) onExit
          (addHorizonCore (oomRelaxStopCore M.statusOf M.osOf (M.Step M.defaultProg) onExit onStopFull) none) [s0] s0⌝ :
          Iris.UPred (WorldURCore A.view DivW)) := by
    have h1' : Pre ⊢
        iprop(StateInterpTraceHOomCore A.view DivW onStopFull none [s0] s0 -∗
          |==> ⌜SafeRunTraceOomCore M.statusOf M.osOf (M.Step M.defaultProg) onExit
            (addHorizonCore (oomRelaxStopCore M.statusOf M.osOf (M.Step M.defaultProg) onExit onStopFull) none) [s0] s0⌝) :=
      (pure_sep_intro_l_core ⟨hrun, hpc, rfl⟩ h1).trans
        (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
    exact Iris.BI.sep_symm.trans ((Iris.BI.sep_mono h1' .rfl).trans (Iris.BI.wand_elim .rfl))
  have h3 :
      iprop(StateInterpTraceHOomCore A.view DivW onStopFull none [s0] s0 ∗ Pre) ⊢
        (⌜SafeRunTraceOomCore M.statusOf M.osOf (M.Step M.defaultProg) onExit
          (oomRelaxStopCore M.statusOf M.osOf (M.Step M.defaultProg) onExit onStopFull) [s0] s0⌝ :
          Iris.UPred (WorldURCore A.view DivW)) :=
    (h2.trans bupd_pure_elim_core).trans
      (Iris.BI.pure_mono (SafeRunTraceOomCore.mono_stop fun _ _ h =>
        h.elim id fun ⟨_, hsome, _⟩ => nomatch hsome))
  have hrel_all : MachineRelPropOomCore A.view true s0 (fragOomAllowedCore • f0) := by
    rw [machineRelPropOomCore_iff_linux] at hrel ⊢
    rcases hrel with ⟨hr, htp, hex, hd, hc, han, hbrk, _, hfds, hfdc, hsi_, hso, hse, hfs, hva_, hsa, hsas, hsm, hsp, hoom⟩
    refine ⟨hr, htp, hex, hd, hc, han, hbrk, trivial, hfds,
      by show 0 + (toLinuxCore f0).os.fdCredit.val ≤ freeDynamicFds (A.view.stateOs s0).fs; omega,
      hsi_, hso, hse, hfs, ?_, hsa, hsas, hsm, hsp, ?_⟩
    · change VaSlotsRelOomCore A.view.vaCfg (A.view.stateMem s0) (Iris.ORA.op (Iris.UORA.unit : VaAccount) f0.vaSlots)
      rw [Iris.UORA.unit_left_id]; exact hva_
    · intro ag hag
      change Iris.ORA.op (some (Iris.toAgree (DiscreteVal.mk true))) f0.oomMode = some ag at hag
      cases hf0 : f0.oomMode with
      | none => rw [hf0] at hag; injection hag with h; exact h.symm
      | some ag0 =>
        have hag0 := hoom ag0 hf0
        subst hag0
        rw [hf0] at hag
        injection hag with h
        rw [← h]; exact Iris.Agree.idemp
  let x0 : WorldURCore A.view DivW :=
    (Iris.ORA.op (authStateOomCore A.view true s0) (◯V (fragOomAllowedCore (Regs := Regs) • f0)),
      (Iris.ORA.op (authStopTraceCore (DivW := DivW) onStopFull [s0])
        (fragStopAllowedCore (DivW := DivW) onStop),
        (Iris.UORA.unit : GhostUR)))
  have hv0 : ✓{0} x0 := by
    refine ⟨?_, ⟨?_, Iris.UORA.unit_valid.validN⟩⟩
    · exact (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore A.view) (n := 0)).mpr
        ⟨hva, hsig, hrel_all⟩
    · refine (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore M.State DivW) (n := 0)).mpr
        ⟨?_, ?_, ?_, EffFragCore.isErasedOnly_unit⟩
      · intro ag hag; injection hag with heq; subst heq; exact .rfl
      · intro _ h; exact nomatch h
      · intro _ _ h; exact nomatch h
  have hop_eq :
      iprop(StateInterpTraceHOomCore A.view DivW onStopFull none [s0] s0 ∗ Pre) =
        UPred.ownM x0 := by
    have hsi :
        StateInterpTraceHOomCore A.view DivW onStopFull none [s0] s0 =
          UPred.ownM (authStateOomCore A.view true s0,
            (authStopTraceCore (DivW := DivW) onStopFull [s0], (Iris.UORA.unit : GhostUR))) := by
      unfold StateInterpTraceHOomCore StateInterpOomCore StopTraceInterpHCore stopTraceWorldCore
      rw [← (UPred.ownM_op _ _).to_eq]
      exact congrArg UPred.ownM
        (Prod.ext
          (by change Iris.ORA.op (authStateOomCore A.view true s0) Iris.UORA.unit = authStateOomCore A.view true s0
              rw [Iris.ORA.comm, Iris.UORA.unit_left_id])
          (Prod.ext Iris.UORA.unit_left_id Iris.UORA.unit_left_id))
    have hfr :
        Pre =
          UPred.ownM (◯V (fragOomAllowedCore (Regs := Regs) • f0),
            (fragStopAllowedCore (DivW := DivW) onStop, (Iris.UORA.unit : GhostUR))) := by
      dsimp only [Pre]
      rw [← (Iris.BI.sep_assoc (PROP := Iris.UPred (WorldURCore A.view DivW))).to_eq, ← ownFragCore_op]
      unfold ownFragCore ownStopAllowedCore ownStopTraceCore fragStopAllowedCore
        machineFragWorldCore stopTraceWorldCore
      rw [← (UPred.ownM_op _ _).to_eq]
      exact congrArg UPred.ownM
        (Prod.ext
          (by change Iris.ORA.op (◯V (fragOomAllowedCore (Regs := Regs) • f0)) Iris.UORA.unit =
                ◯V (fragOomAllowedCore (Regs := Regs) • f0)
              rw [Iris.ORA.comm, Iris.UORA.unit_left_id])
          (Prod.ext Iris.UORA.unit_left_id Iris.UORA.unit_left_id))
    rw [hsi, hfr, ← (UPred.ownM_op _ _).to_eq]
    exact congrArg UPred.ownM (Prod.ext rfl (Prod.ext rfl Iris.UORA.unit_left_id))
  rw [hop_eq] at h3
  exact h3 0 ⟨x0, hv0⟩ (Iris.ORA.ordN_refl _)

/-- Process-level OOM-tolerant partial-correctness adequacy corollary
    (`ProcessPartialRunsTo M M.defaultProg s0 onExit (fun _ => True)`) combining `oomAllowed` and
    `stopAllowed onStop`. -/
theorem adequacy_processPartialRunsTo_oom_or_stop_raw_core {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop}
    {onStop : M.State → Prop}
    {s0 : M.State} {entryPc : BitVec 64} {f0 : MachineFragCore Regs LinuxUR}
    (hrun : M.statusOf s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hrel : MachineRelPropOomCore A.view true s0 f0)
    (hexec : iprop(ownFragCore A.view DivW fragOomAllowedCore ∗ ownFragCore A.view DivW f0 ∗
        ownStopAllowedCore A.view DivW onStop) ⊢
      ExecAtRawCore A onExit entryPc)
    (hstop_part : ∀ u, M.statusOf u = .Running → onStop u →
      ProcessPartialRunsTo M M.defaultProg u onExit (fun _ => True))
    (hsig : SigStateInvCore (A.view.stateOs s0)) :
    ProcessPartialRunsTo M M.defaultProg s0 onExit (fun _ => True) :=
  (adequacy_safeRunTraceOom_raw_core A hrun hpc hva hrel hexec hsig).to_processPartialRunsTo A.opLaws hstop_part

/-! ### Initial State Fragments (`stateBaseFragAtCore`, `fullStateFragAtCore`, `fullStateFragBrkCore`) -/

local infixr:65 " ⊙ " => Iris.ORA.op

/-- Direct struct representation of the unconditional base `MachineFragCore` of `s` at
    VA-slot granularity `g`. -/
@[expose] noncomputable def stateBaseFragStructAtCore {State Regs : Type}
    (V : LinuxCpuView State Regs) (g : VaGranularity) (s : State) :
    MachineFragCore Regs LinuxUR where
  regs      := some (.excl ⟨V.stateRegs s⟩)
  tpidr     := some (.own 1, Iris.toAgree ⟨V.stateTpidr s⟩)
  dataMem   := (memPoolFragCore (Regs := Regs) (V.stateMem s) (fun _ => true)).dataMem
  codeMem   := (memPoolFragCore (Regs := Regs) (V.stateMem s) (fun _ => true)).codeMem
  exclBound := ⟨none⟩
  os :=
    { anonMem     := fun _ => none
      brk         := some (.excl ⟨((V.stateOs s).brkStart, (V.stateOs s).brk)⟩)
      physBudget  := ⟨(V.stateOs s).physMemAvail⟩
      fds         := fun _ => none
      fdCredit    := ⟨freeDynamicFds (V.stateOs s).fs⟩
      stdin       := none
      stdout      := some (.excl ⟨.batch (ProcessOutcome.traceStreamBytes .stdout (V.stateOs s).trace)⟩)
      stderr      := some (.excl ⟨.batch (ProcessOutcome.traceStreamBytes .stderr (V.stateOs s).trace)⟩)
      fsEntries   := some (.own 1, Iris.toAgree ⟨(V.stateOs s).fs.entries⟩)
      vaSlots     := VaAccount.ofPool g { val := freeVaSlotsAtCore V.vaCfg g (V.stateMem s) }
      sigActions  := some (.excl ⟨(V.stateOs s).sigActions⟩)
      sigAltStack := some (.excl ⟨(V.stateOs s).sigAltStack⟩)
      sigMask     := some (.excl ⟨(V.stateOs s).sigMask⟩)
      sigPending  := some (.excl ⟨(V.stateOs s).sigPending⟩) }

/-- Unconditional initial `MachineFragCore` for any `s` (excluding `fds 0/1/2`) at VA-slot
    granularity `g`. -/
@[expose] noncomputable def stateBaseFragAtCore {State Regs : Type}
    (V : LinuxCpuView State Regs) (g : VaGranularity) (s : State) :
    MachineFragCore Regs LinuxUR :=
  fragRegsCore (V.stateRegs s) ⊙
  fragTpidrCore (.own 1) (V.stateTpidr s) ⊙
  fragBrkCore (V.stateOs s).brkStart (V.stateOs s).brk ⊙
  fragPhysMemCore (V.stateOs s).physMemAvail ⊙
  fragFdCreditCore (freeDynamicFds (V.stateOs s).fs) ⊙
  fragVaSlotsAtCore g (freeVaSlotsAtCore V.vaCfg g (V.stateMem s)) ⊙
  fragSigActionsCore (V.stateOs s).sigActions ⊙
  fragSigAltStackCore (V.stateOs s).sigAltStack ⊙
  fragSigMaskCore (V.stateOs s).sigMask ⊙
  fragSigPendingCore (V.stateOs s).sigPending ⊙
  fragStdoutCore (ProcessOutcome.traceStreamBytes .stdout (V.stateOs s).trace) ⊙
  fragStderrCore (ProcessOutcome.traceStreamBytes .stderr (V.stateOs s).trace) ⊙
  fragFsEntriesCore (.own 1) (V.stateOs s).fs.entries ⊙
  memPoolFragCore (V.stateMem s) (fun _ => true)

theorem stateBaseFragAtCore_eq_struct {State Regs : Type} (V : LinuxCpuView State Regs)
    (g : VaGranularity) (s : State) :
    stateBaseFragAtCore V g s = stateBaseFragStructAtCore V g s := by
  unfold stateBaseFragAtCore stateBaseFragStructAtCore
  generalize freeDynamicFds (V.stateOs s).fs = nfd
  refine MachineFragCore.ext rfl rfl rfl rfl rfl
    (LinuxUR.ext rfl rfl ?_ rfl ?_ rfl rfl rfl rfl ?_ rfl rfl rfl rfl rfl)
  · exact congrArg NatAdd.mk (by
      show 0 + (0 + (0 + ((V.stateOs s).physMemAvail + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + 0)))))))))))) = _
      omega)
  · exact congrArg NatAdd.mk (by
      show 0 + (0 + (0 + (0 + (nfd + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + 0)))))))))))) = _
      omega)
  · simp only [MachineFragCore.op_os, LinuxUR.op_vaSlots, fragRegsCore, fragTpidrCore, fragBrkCore,
      fragPhysMemCore, fragFdCreditCore, fragVaSlotsAtCore, fragSigActionsCore,
      fragSigAltStackCore, fragSigMaskCore, fragSigPendingCore, fragStdoutCore, fragStderrCore,
      fragFsEntriesCore, memPoolFragCore, vaAccount_zero_op, vaAccount_op_zero]

theorem machineRelPropCore_stateBaseFragAt {State Regs : Type} (V : LinuxCpuView State Regs)
    (g : VaGranularity) (s : State)
    (hstd : (V.stateOs s).fs.stdioClosed = 0#3 := by rfl)
    (hfd1 : ∃ d, (V.stateOs s).fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩)
    (hfd2 : ∃ d, (V.stateOs s).fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩) :
    MachineRelPropCore V s (stateBaseFragAtCore V g s) := by
  rw [stateBaseFragAtCore_eq_struct]
  dsimp only [MachineRelPropCore, MachineRelPropOomCore, stateBaseFragStructAtCore]
  generalize freeDynamicFds (V.stateOs s).fs = nfd
  have hopen1 : (V.stateOs s).fs.isStdioClosed 1#64 = false := by
    simp [FsState.isStdioClosed, hstd]
  have hopen2 : (V.stateOs s).fs.isStdioClosed 2#64 = false := by
    simp [FsState.isStdioClosed, hstd]
  refine ⟨rfl, ⟨Iris.DFrac.valid_own_one, rfl⟩,
    memPoolFragCore_dataCellRel (Regs := Regs) (V.stateMem s),
    memPoolFragCore_codeMem_rel (Regs := Regs) (V.stateMem s),
    (fun _ _ h => nomatch h), ⟨rfl, rfl⟩,
    Nat.le_refl (V.stateOs s).physMemAvail, (fun _ _ h => nomatch h), Nat.le_refl nfd, trivial,
    ⟨hopen1, hfd1, rfl⟩, ⟨hopen2, hfd2, rfl⟩, ⟨Iris.DFrac.valid_own_one, rfl⟩,
    vaSlotsRelCore_freeVaSlots_at V.vaCfg g (V.stateMem s),
    rfl, rfl, (fun _ h => nomatch h), rfl, rfl, (fun _ h => nomatch h)⟩

private theorem foldl_preserves_fds_core {α : Type} (f : FsState → α → FsState)
    (hf : ∀ fs x, (f fs x).fds = fs.fds) (l : List α) (fs0 : FsState) :
    (l.foldl f fs0).fds = fs0.fds := by
  induction l generalizing fs0 with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, ih, hf]

theorem initFsState_fds_core (inputs : ProcessInputs) (k : BitVec 64) :
    (initFsState inputs).fds k =
      if k == 2#64 then some stdioOutFd
      else if k == 1#64 then some stdioOutFd
      else if k == 0#64 then some (stdioStdinFd 0)
      else none := by
  unfold initFsState
  have h0_entry : ∀ (acc : FsState) (pref : FsPath),
      (acc.setEntry pref (some .dir)).fds = acc.fds := fun _ _ => rfl
  have h1 : ∀ (fs : FsState) (d : String),
      ((FsPath.nonEmptyPrefixes (normalizePath d)).foldl
        (fun acc pref => acc.setEntry pref (some .dir)) fs).fds = fs.fds :=
    fun fs d => foldl_preserves_fds_core _ h0_entry _ fs
  have h2 : ∀ (fs : FsState) (x : String × List (BitVec 8)),
      (let withAnc := ((FsPath.nonEmptyPrefixes (normalizePath x.1)).dropLast).foldl
          (fun acc pref => acc.setEntry pref (some .dir)) fs
       withAnc.setFile x.1 (some (.file x.2))).fds = fs.fds :=
    fun fs ⟨_, _⟩ => foldl_preserves_fds_core _ h0_entry _ fs
  have hfiles : ∀ (fs0 : FsState), fs0.fds = (fun _ => none) →
      (((fs0.setFd 0#64 (some (stdioStdinFd 0))).setFd 1#64 (some stdioOutFd)).setFd 2#64 (some stdioOutFd)).fds k =
        if k == 2#64 then some stdioOutFd
        else if k == 1#64 then some stdioOutFd
        else if k == 0#64 then some (stdioStdinFd 0)
        else none := by
    intro fs0 hfs0; dsimp only [FsState.setFd]; rw [hfs0]
  exact hfiles _ ((foldl_preserves_fds_core _ h2 inputs.files _).trans
    (foldl_preserves_fds_core _ h1 inputs.dirs _))

theorem freeDynamicFds_initFsState_core (inputs : ProcessInputs) :
    freeDynamicFds (initFsState inputs) = FsState.maxOpenFds - 3 := by
  unfold freeDynamicFds
  have hall : ∀ i ∈ List.range (FsState.maxOpenFds - 3),
      ((initFsState inputs).fds (BitVec.ofNat 64 (i + 3)) == none) = true := by
    intro i hi
    have hlt : i < FsState.maxOpenFds - 3 := List.mem_range.mp hi
    rw [initFsState_fds_core]
    have hne2 : BitVec.ofNat 64 (i + 3) ≠ 2#64 := fun h => by
      have hv := congrArg BitVec.toNat h; simp [FsState.maxOpenFds] at hlt hv; omega
    have hne1 : BitVec.ofNat 64 (i + 3) ≠ 1#64 := fun h => by
      have hv := congrArg BitVec.toNat h; simp [FsState.maxOpenFds] at hlt hv; omega
    have hne0 : BitVec.ofNat 64 (i + 3) ≠ 0#64 := fun h => by
      have hv := congrArg BitVec.toNat h; simp [FsState.maxOpenFds] at hlt hv; omega
    simp [hne2, hne1, hne0]
  rw [List.countP_eq_length_filter, List.filter_eq_self.mpr hall, List.length_range]

/-- Direct struct representation of `fullStateFragAtCore V g s`. -/
@[expose] noncomputable def fullStateFragStructAtCore {State Regs : Type}
    (V : LinuxCpuView State Regs) (g : VaGranularity) (s : State) :
    MachineFragCore Regs LinuxUR :=
  { stateBaseFragStructAtCore V g s with
    os := { (stateBaseFragStructAtCore V g s).os with
      stdin := some (.excl ⟨.batch (V.stateOs s).fs.stdin⟩)
      fds   := fun k =>
        if k == 1#64 || k == 2#64 then some (.own 1, Iris.toAgree ⟨stdioOutFd⟩) else none } }

/-- Full initial `MachineFragCore` for a freshly loaded process state (`stdin` + `fds 1/2` +
    `stateBaseFragAtCore V g s`). -/
@[expose] noncomputable def fullStateFragAtCore {State Regs : Type}
    (V : LinuxCpuView State Regs) (g : VaGranularity) (s : State) :
    MachineFragCore Regs LinuxUR :=
  fragStdinCore (V.stateOs s).fs.stdin ⊙
  fragFdOwnCore 1#64 (.own 1) stdioOutFd ⊙
  fragFdOwnCore 2#64 (.own 1) stdioOutFd ⊙
  stateBaseFragAtCore V g s

private theorem fullStateFragCore_op_eq_struct {Regs : Type} {base : MachineFragCore Regs LinuxUR}
    {stdin : List (BitVec 8)}
    (hstdin : base.stdin = none) (hfds : base.fds = fun _ => none) :
    fragStdinCore (Regs := Regs) stdin ⊙ fragFdOwnCore 1#64 (.own 1) stdioOutFd ⊙
      fragFdOwnCore 2#64 (.own 1) stdioOutFd ⊙ base =
    { base with
      os := { base.os with
        stdin := some (.excl ⟨.batch stdin⟩)
        fds := fun k => if k == 1#64 || k == 2#64 then some (.own 1, Iris.toAgree ⟨stdioOutFd⟩) else none } } := by
  refine MachineFragCore.ext rfl rfl rfl rfl rfl
    (LinuxUR.ext rfl rfl ?_ ?_ ?_ ?_ rfl rfl rfl ?_ rfl rfl rfl rfl rfl)
  · exact congrArg NatAdd.mk (by show 0 + (0 + (0 + base.os.physBudget.val)) = base.os.physBudget.val; omega)
  · change (fun _ => none) • ((fragFdOwnCore (Regs := Regs) 1#64 (.own 1) stdioOutFd).fds •
      ((fragFdOwnCore (Regs := Regs) 2#64 (.own 1) stdioOutFd).fds • base.fds)) = _
    rw [dfun_none_op_core, hfds, dfun_op_none_core]
    funext k
    by_cases h1 : k = 1#64
    · subst h1; rfl
    · by_cases h2 : k = 2#64
      · subst h2; rfl
      · have hb1 : (k == 1#64) = false := Bool.eq_false_iff.mpr fun h => h1 (eq_of_beq h)
        have hb2 : (k == 2#64) = false := Bool.eq_false_iff.mpr fun h => h2 (eq_of_beq h)
        have hf1 : (fragFdOwnCore (Regs := Regs) 1#64 (.own 1) stdioOutFd).fds k = none := by
          simp [fragFdOwnCore, h1]
        have hf2 : (fragFdOwnCore (Regs := Regs) 2#64 (.own 1) stdioOutFd).fds k = none := by
          simp [fragFdOwnCore, h2]
        change ((fragFdOwnCore (Regs := Regs) 1#64 (.own 1) stdioOutFd).fds k •
          (fragFdOwnCore (Regs := Regs) 2#64 (.own 1) stdioOutFd).fds k) =
          (if (k == 1#64 || k == 2#64) = true then some (.own 1, Iris.toAgree ⟨stdioOutFd⟩) else none)
        rw [hf1, hf2, hb1, hb2]; rfl
  · exact congrArg NatAdd.mk (by show 0 + (0 + (0 + base.os.fdCredit.val)) = base.os.fdCredit.val; omega)
  · simp only [MachineFragCore.op_os, LinuxUR.op_stdin, fragStdinCore, fragFdOwnCore]
    change some (.excl ⟨.batch stdin⟩) ⊙ ((none : Option _) ⊙ ((none : Option _) ⊙ base.os.stdin)) = _
    have hst : base.os.stdin = none := hstdin
    rw [hst]; rfl
  · simp only [MachineFragCore.op_os, LinuxUR.op_vaSlots, fragStdinCore, fragFdOwnCore, vaAccount_zero_op]

theorem fullStateFragAtCore_eq_struct {State Regs : Type} (V : LinuxCpuView State Regs)
    (g : VaGranularity) (s : State) :
    fullStateFragAtCore V g s = fullStateFragStructAtCore V g s := by
  unfold fullStateFragAtCore fullStateFragStructAtCore
  rw [stateBaseFragAtCore_eq_struct]
  exact fullStateFragCore_op_eq_struct rfl rfl

theorem machineRelPropCore_fullStateFragAt {State Regs : Type} (V : LinuxCpuView State Regs)
    (g : VaGranularity) {s : State}
    (hfd0 : (V.stateOs s).fs.fds 0#64 = some (stdioStdinFd 0))
    (hfd1 : (V.stateOs s).fs.fds 1#64 = some stdioOutFd)
    (hfd2 : (V.stateOs s).fs.fds 2#64 = some stdioOutFd)
    (hstd : (V.stateOs s).fs.stdioClosed = 0#3 := by rfl)
    (hpos : (V.stateOs s).fs.stdinPos = 0 := by rfl)
    (hq : (V.stateOs s).fs.stdinQueue = [] := by rfl) :
    MachineRelPropCore V s (fullStateFragAtCore V g s) := by
  rw [fullStateFragAtCore_eq_struct]
  dsimp only [MachineRelPropCore, MachineRelPropOomCore, fullStateFragStructAtCore, stateBaseFragStructAtCore,
    MachineFragCore.fds, MachineFragCore.vaSlots]
  generalize freeDynamicFds (V.stateOs s).fs = nfd
  have hopen1 : (V.stateOs s).fs.isStdioClosed 1#64 = false := by
    simp [FsState.isStdioClosed, hstd]
  have hopen2 : (V.stateOs s).fs.isStdioClosed 2#64 = false := by
    simp [FsState.isStdioClosed, hstd]
  refine ⟨rfl, ⟨Iris.DFrac.valid_own_one, rfl⟩,
    memPoolFragCore_dataCellRel (Regs := Regs) (V.stateMem s),
    memPoolFragCore_codeMem_rel (Regs := Regs) (V.stateMem s),
    (fun _ _ h => nomatch h), ⟨rfl, rfl⟩,
    Nat.le_refl (V.stateOs s).physMemAvail, ?_, Nat.le_refl nfd,
    ⟨(fun _ h => by cases h), hstd, 0, hfd0, hpos, hq, rfl⟩,
    ⟨hopen1, ⟨stdioOutFd, hfd1, rfl, rfl⟩, rfl⟩,
    ⟨hopen2, ⟨stdioOutFd, hfd2, rfl, rfl⟩, rfl⟩,
    ⟨Iris.DFrac.valid_own_one, rfl⟩,
    vaSlotsRelCore_freeVaSlots_at V.vaCfg g (V.stateMem s),
    rfl, rfl, (fun _ h => nomatch h), rfl, rfl, (fun _ h => nomatch h)⟩
  intro fd x hfd
  by_cases h1 : fd = 1#64
  · subst h1
    simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at hfd
    injection hfd with hx; subst hx
    exact ⟨by decide, Iris.DFrac.valid_own_one, stdioOutFd, rfl, hfd1⟩
  · by_cases h2 : fd = 2#64
    · subst h2
      have hb1 : ((2#64 : BitVec 64) == 1#64) = false := rfl
      simp only [hb1, beq_self_eq_true, Bool.false_or, ↓reduceIte] at hfd
      injection hfd with hx; subst hx
      exact ⟨by decide, Iris.DFrac.valid_own_one, stdioOutFd, rfl, hfd2⟩
    · have hb1 : (fd == 1#64) = false := Bool.eq_false_iff.mpr fun h => h1 (eq_of_beq h)
      have hb2 : (fd == 2#64) = false := Bool.eq_false_iff.mpr fun h => h2 (eq_of_beq h)
      simp [hb1, hb2] at hfd

/-- Direct struct representation of `fullStateInteractiveFragAtCore V g s`. -/
@[expose] noncomputable def fullStateInteractiveFragStructAtCore {State Regs : Type}
    (V : LinuxCpuView State Regs) (g : VaGranularity) (s : State) :
    MachineFragCore Regs LinuxUR :=
  { stateBaseFragStructAtCore V g s with
    os := { (stateBaseFragStructAtCore V g s).os with
      stdin  := some (.excl ⟨.interactive 0 (V.stateOs s).fs.stdin (V.stateOs s).fs.stdinQueue
        (V.stateOs s).fs.stdinKind (V.stateOs s).fs.stdoutKind (V.stateOs s).fs.stderrKind
        (V.stateOs s).fs.stdioClosed⟩)
      stdout := some (.excl ⟨.channel (stdioChannelTrace (V.stateOs s).trace)⟩)
      stderr := some (.excl ⟨.inChannel⟩)
      fds    := fun k =>
        if k == 1#64 || k == 2#64 then some (.own 1, Iris.toAgree ⟨stdioOutFd⟩) else none } }

/-- Full initial interactive `MachineFragCore` for a freshly loaded process state:
    owns `fragStdinInteractiveCore`, `fragChannelTraceCore`, `fds 1/2`, registers, memory pool,
    allocator/signal/fs state (replacing batch `fragStdinCore`/`fragStdoutCore`/`fragStderrCore`). -/
@[expose] noncomputable def fullStateInteractiveFragAtCore {State Regs : Type}
    (V : LinuxCpuView State Regs) (g : VaGranularity) (s : State) :
    MachineFragCore Regs LinuxUR :=
  fragStdinInteractiveCore 0 (V.stateOs s).fs.stdin (V.stateOs s).fs.stdinQueue
    (V.stateOs s).fs.stdinKind (V.stateOs s).fs.stdoutKind (V.stateOs s).fs.stderrKind
    (V.stateOs s).fs.stdioClosed ⊙
  fragChannelTraceCore (stdioChannelTrace (V.stateOs s).trace) ⊙
  fragFdOwnCore 1#64 (.own 1) stdioOutFd ⊙
  fragFdOwnCore 2#64 (.own 1) stdioOutFd ⊙
  fragRegsCore (V.stateRegs s) ⊙
  fragTpidrCore (.own 1) (V.stateTpidr s) ⊙
  fragBrkCore (V.stateOs s).brkStart (V.stateOs s).brk ⊙
  fragPhysMemCore (V.stateOs s).physMemAvail ⊙
  fragFdCreditCore (freeDynamicFds (V.stateOs s).fs) ⊙
  fragVaSlotsAtCore g (freeVaSlotsAtCore V.vaCfg g (V.stateMem s)) ⊙
  fragSigActionsCore (V.stateOs s).sigActions ⊙
  fragSigAltStackCore (V.stateOs s).sigAltStack ⊙
  fragSigMaskCore (V.stateOs s).sigMask ⊙
  fragSigPendingCore (V.stateOs s).sigPending ⊙
  fragFsEntriesCore (.own 1) (V.stateOs s).fs.entries ⊙
  memPoolFragCore (V.stateMem s) (fun _ => true)

theorem fullStateInteractiveFragAtCore_eq_struct {State Regs : Type} (V : LinuxCpuView State Regs)
    (g : VaGranularity) (s : State) :
    fullStateInteractiveFragAtCore V g s = fullStateInteractiveFragStructAtCore V g s := by
  unfold fullStateInteractiveFragAtCore fullStateInteractiveFragStructAtCore stateBaseFragStructAtCore
  generalize freeDynamicFds (V.stateOs s).fs = nfd
  refine MachineFragCore.ext rfl rfl rfl rfl rfl
    (LinuxUR.ext rfl rfl ?_ ?_ ?_ rfl rfl rfl rfl ?_ rfl rfl rfl rfl rfl)
  · exact congrArg NatAdd.mk (by
      show 0 + (0 + (0 + (0 + (0 + (0 + (0 + ((V.stateOs s).physMemAvail +
        (0 + (0 + (0 + (0 + (0 + (0 + (0 + 0)))))))))))))) = (V.stateOs s).physMemAvail
      omega)
  · change (fun _ => none) • ((fun _ => none) •
      ((fragFdOwnCore (Regs := Regs) 1#64 (.own 1) stdioOutFd).fds •
        ((fragFdOwnCore (Regs := Regs) 2#64 (.own 1) stdioOutFd).fds • (fun _ => none)))) = _
    rw [dfun_none_op_core, dfun_none_op_core, dfun_op_none_core]
    funext k
    by_cases h1 : k = 1#64
    · subst h1; rfl
    · by_cases h2 : k = 2#64
      · subst h2; rfl
      · have hb1 : (k == 1#64) = false := Bool.eq_false_iff.mpr fun h => h1 (eq_of_beq h)
        have hb2 : (k == 2#64) = false := Bool.eq_false_iff.mpr fun h => h2 (eq_of_beq h)
        have hf1 : (fragFdOwnCore (Regs := Regs) 1#64 (.own 1) stdioOutFd).fds k = none := by
          simp [fragFdOwnCore, h1]
        have hf2 : (fragFdOwnCore (Regs := Regs) 2#64 (.own 1) stdioOutFd).fds k = none := by
          simp [fragFdOwnCore, h2]
        change ((fragFdOwnCore (Regs := Regs) 1#64 (.own 1) stdioOutFd).fds k •
          (fragFdOwnCore (Regs := Regs) 2#64 (.own 1) stdioOutFd).fds k) =
          (if (k == 1#64 || k == 2#64) = true then some (.own 1, Iris.toAgree ⟨stdioOutFd⟩) else none)
        rw [hf1, hf2, hb1, hb2]; rfl
  · exact congrArg NatAdd.mk (by
      show 0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (nfd +
        (0 + (0 + (0 + (0 + (0 + (0 + 0)))))))))))))) = nfd
      omega)
  · simp only [MachineFragCore.op_os, LinuxUR.op_vaSlots, fragStdinInteractiveCore,
      fragChannelTraceCore, fragFdOwnCore, fragRegsCore, fragTpidrCore, fragBrkCore,
      fragPhysMemCore, fragFdCreditCore, fragVaSlotsAtCore, fragSigActionsCore,
      fragSigAltStackCore, fragSigMaskCore, fragSigPendingCore, fragFsEntriesCore,
      memPoolFragCore, vaAccount_zero_op, vaAccount_op_zero]

theorem machineRelPropCore_fullStateInteractiveFragAt {State Regs : Type}
    (V : LinuxCpuView State Regs) (g : VaGranularity) {s : State}
    (hfd0 : (V.stateOs s).fs.fds 0#64 = some (stdioStdinFd 0))
    (hfd1 : (V.stateOs s).fs.fds 1#64 = some stdioOutFd)
    (hfd2 : (V.stateOs s).fs.fds 2#64 = some stdioOutFd)
    (hpos : (V.stateOs s).fs.stdinPos = 0 := by rfl)
    (hstd : (V.stateOs s).fs.stdioClosed = 0#3 := by rfl) :
    MachineRelPropCore V s (fullStateInteractiveFragAtCore V g s) := by
  rw [fullStateInteractiveFragAtCore_eq_struct]
  dsimp only [MachineRelPropCore, MachineRelPropOomCore, fullStateInteractiveFragStructAtCore, stateBaseFragStructAtCore,
    MachineFragCore.fds, MachineFragCore.vaSlots, StdinViewRel, StdoutViewRel, StderrViewRel]
  generalize freeDynamicFds (V.stateOs s).fs = nfd
  refine ⟨rfl, ⟨Iris.DFrac.valid_own_one, rfl⟩,
    memPoolFragCore_dataCellRel (Regs := Regs) (V.stateMem s),
    memPoolFragCore_codeMem_rel (Regs := Regs) (V.stateMem s),
    (fun _ _ h => nomatch h), ⟨rfl, rfl⟩,
    Nat.le_refl (V.stateOs s).physMemAvail, ?_, Nat.le_refl nfd,
    ⟨rfl, rfl, rfl, rfl, fun _ => ⟨0, Nat.le_refl _, hfd0⟩,
      fun hcl0 => by simp [FsState.isStdioClosed, hstd] at hcl0,
      fun _ => ⟨stdioOutFd, hfd1, rfl, rfl⟩,
      fun hcl1 => by simp [FsState.isStdioClosed, hstd] at hcl1,
      fun _ => ⟨stdioOutFd, hfd2, rfl, rfl⟩,
      fun hcl2 => by simp [FsState.isStdioClosed, hstd] at hcl2,
      hpos, Nat.zero_le _, rfl, rfl, fun _ h => nomatch h⟩,
    ⟨(fun _ h => by cases h), rfl⟩, trivial,
    ⟨Iris.DFrac.valid_own_one, rfl⟩,
    vaSlotsRelCore_freeVaSlots_at V.vaCfg g (V.stateMem s),
    rfl, rfl, (fun _ h => nomatch h), rfl, rfl, (fun _ h => nomatch h)⟩
  intro fd x hfd
  by_cases h1 : fd = 1#64
  · subst h1
    simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at hfd
    injection hfd with hx; subst hx
    exact ⟨by decide, Iris.DFrac.valid_own_one, stdioOutFd, rfl, hfd1⟩
  · by_cases h2 : fd = 2#64
    · subst h2
      have hb1 : ((2#64 : BitVec 64) == 1#64) = false := rfl
      simp only [hb1, beq_self_eq_true, Bool.false_or, ↓reduceIte] at hfd
      injection hfd with hx; subst hx
      exact ⟨by decide, Iris.DFrac.valid_own_one, stdioOutFd, rfl, hfd2⟩
    · have hb1 : (fd == 1#64) = false := Bool.eq_false_iff.mpr fun h => h1 (eq_of_beq h)
      have hb2 : (fd == 2#64) = false := Bool.eq_false_iff.mpr fun h => h2 (eq_of_beq h)
      simp [hb1, hb2] at hfd

/-- Direct struct representation of `stateBaseFragBrkCore V lo hi s`. -/
@[expose] noncomputable def stateBaseFragBrkStructCore {State Regs : Type}
    (V : LinuxCpuView State Regs) (lo hi : Nat) (s : State) :
    MachineFragCore Regs LinuxUR :=
  { stateBaseFragStructAtCore V .gib64 s with
    os := { (stateBaseFragStructAtCore V .gib64 s).os with
      vaSlots := { brkWin := some (.excl ⟨(lo, hi)⟩) } } }

/-- Initial `MachineFragCore` for `s` (excluding `fds 0/1/2`) seeded with an exclusive unmapped
    `SYS_brk` window `fragBrkUnmappedCore lo hi`. -/
@[expose] noncomputable def stateBaseFragBrkCore {State Regs : Type}
    (V : LinuxCpuView State Regs) (lo hi : Nat) (s : State) :
    MachineFragCore Regs LinuxUR :=
  fragRegsCore (V.stateRegs s) ⊙
  fragTpidrCore (.own 1) (V.stateTpidr s) ⊙
  fragBrkCore (V.stateOs s).brkStart (V.stateOs s).brk ⊙
  fragPhysMemCore (V.stateOs s).physMemAvail ⊙
  fragFdCreditCore (freeDynamicFds (V.stateOs s).fs) ⊙
  fragBrkUnmappedCore lo hi ⊙
  fragSigActionsCore (V.stateOs s).sigActions ⊙
  fragSigAltStackCore (V.stateOs s).sigAltStack ⊙
  fragSigMaskCore (V.stateOs s).sigMask ⊙
  fragSigPendingCore (V.stateOs s).sigPending ⊙
  fragStdoutCore (ProcessOutcome.traceStreamBytes .stdout (V.stateOs s).trace) ⊙
  fragStderrCore (ProcessOutcome.traceStreamBytes .stderr (V.stateOs s).trace) ⊙
  fragFsEntriesCore (.own 1) (V.stateOs s).fs.entries ⊙
  memPoolFragCore (V.stateMem s) (fun _ => true)

theorem stateBaseFragBrkCore_eq_struct {State Regs : Type} (V : LinuxCpuView State Regs)
    (lo hi : Nat) (s : State) :
    stateBaseFragBrkCore V lo hi s = stateBaseFragBrkStructCore V lo hi s := by
  unfold stateBaseFragBrkCore stateBaseFragBrkStructCore stateBaseFragStructAtCore
  generalize freeDynamicFds (V.stateOs s).fs = nfd
  refine MachineFragCore.ext rfl rfl rfl rfl rfl
    (LinuxUR.ext rfl rfl ?_ rfl ?_ rfl rfl rfl rfl ?_ rfl rfl rfl rfl rfl)
  · exact congrArg NatAdd.mk (by
      show 0 + (0 + (0 + ((V.stateOs s).physMemAvail + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + 0)))))))))))) = _
      omega)
  · exact congrArg NatAdd.mk (by
      show 0 + (0 + (0 + (0 + (nfd + (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + 0)))))))))))) = _
      omega)
  · simp only [MachineFragCore.op_os, LinuxUR.op_vaSlots, fragRegsCore, fragTpidrCore, fragBrkCore,
      fragPhysMemCore, fragFdCreditCore, fragBrkUnmappedCore, fragSigActionsCore,
      fragSigAltStackCore, fragSigMaskCore, fragSigPendingCore, fragStdoutCore, fragStderrCore,
      fragFsEntriesCore, memPoolFragCore, vaAccount_zero_op, vaAccount_op_zero]

theorem machineRelPropCore_stateBaseFragBrk {State Regs : Type} (V : LinuxCpuView State Regs)
    {lo hi : Nat} {s : State}
    (hlo : lo ≤ hi) (hhi : hi ≤ V.vaCfg.vaLimit)
    (hun : ∀ a : BitVec 64, lo ≤ a.toNat → a.toNat < hi → (V.stateMem s).perm a = none)
    (hstd : (V.stateOs s).fs.stdioClosed = 0#3 := by rfl)
    (hfd1 : ∃ d, (V.stateOs s).fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩)
    (hfd2 : ∃ d, (V.stateOs s).fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩) :
    MachineRelPropCore V s (stateBaseFragBrkCore V lo hi s) := by
  rw [stateBaseFragBrkCore_eq_struct]
  dsimp only [MachineRelPropCore, MachineRelPropOomCore, stateBaseFragBrkStructCore, stateBaseFragStructAtCore,
    MachineFragCore.vaSlots]
  generalize freeDynamicFds (V.stateOs s).fs = nfd
  have hopen1 : (V.stateOs s).fs.isStdioClosed 1#64 = false := by
    simp [FsState.isStdioClosed, hstd]
  have hopen2 : (V.stateOs s).fs.isStdioClosed 2#64 = false := by
    simp [FsState.isStdioClosed, hstd]
  refine ⟨rfl, ⟨Iris.DFrac.valid_own_one, rfl⟩,
    memPoolFragCore_dataCellRel (Regs := Regs) (V.stateMem s),
    memPoolFragCore_codeMem_rel (Regs := Regs) (V.stateMem s),
    (fun _ _ h => nomatch h), ⟨rfl, rfl⟩,
    Nat.le_refl (V.stateOs s).physMemAvail, (fun _ _ h => nomatch h), Nat.le_refl nfd, trivial,
    ⟨hopen1, hfd1, rfl⟩, ⟨hopen2, hfd2, rfl⟩, ⟨Iris.DFrac.valid_own_one, rfl⟩,
    ⟨fun g => by cases g <;> exact VaPool.empty_unit, hlo, hhi, hun⟩,
    rfl, rfl, (fun _ h => nomatch h), rfl, rfl, (fun _ h => nomatch h)⟩

/-- Direct struct representation of `fullStateFragBrkCore V lo hi s`. -/
@[expose] noncomputable def fullStateFragBrkStructCore {State Regs : Type}
    (V : LinuxCpuView State Regs) (lo hi : Nat) (s : State) :
    MachineFragCore Regs LinuxUR :=
  { stateBaseFragBrkStructCore V lo hi s with
    os := { (stateBaseFragBrkStructCore V lo hi s).os with
      stdin := some (.excl ⟨.batch (V.stateOs s).fs.stdin⟩)
      fds   := fun fd =>
        if fd == 1#64 || fd == 2#64 then
          some (.own 1, Iris.toAgree ⟨stdioOutFd⟩)
        else
          none } }

/-- Complete initial `MachineFragCore` for a freshly loaded `s` seeded with an exclusive unmapped
    `SYS_brk` window `fragBrkUnmappedCore lo hi`. -/
@[expose] noncomputable def fullStateFragBrkCore {State Regs : Type}
    (V : LinuxCpuView State Regs) (lo hi : Nat) (s : State) :
    MachineFragCore Regs LinuxUR :=
  fragStdinCore (V.stateOs s).fs.stdin ⊙
  fragFdOwnCore 1#64 (.own 1) stdioOutFd ⊙
  fragFdOwnCore 2#64 (.own 1) stdioOutFd ⊙
  stateBaseFragBrkCore V lo hi s

theorem fullStateFragBrkCore_eq_struct {State Regs : Type} (V : LinuxCpuView State Regs)
    (lo hi : Nat) (s : State) :
    fullStateFragBrkCore V lo hi s = fullStateFragBrkStructCore V lo hi s := by
  unfold fullStateFragBrkCore fullStateFragBrkStructCore
  rw [stateBaseFragBrkCore_eq_struct]
  exact fullStateFragCore_op_eq_struct rfl rfl

theorem machineRelPropCore_fullStateFragBrk {State Regs : Type} (V : LinuxCpuView State Regs)
    {lo hi : Nat} {s : State}
    (hlo : lo ≤ hi) (hhi : hi ≤ V.vaCfg.vaLimit)
    (hun : ∀ a : BitVec 64, lo ≤ a.toNat → a.toNat < hi → (V.stateMem s).perm a = none)
    (hfd0 : (V.stateOs s).fs.fds 0#64 = some (stdioStdinFd 0))
    (hfd1 : (V.stateOs s).fs.fds 1#64 = some stdioOutFd)
    (hfd2 : (V.stateOs s).fs.fds 2#64 = some stdioOutFd)
    (hstd : (V.stateOs s).fs.stdioClosed = 0#3 := by rfl)
    (hpos : (V.stateOs s).fs.stdinPos = 0 := by rfl)
    (hq : (V.stateOs s).fs.stdinQueue = [] := by rfl) :
    MachineRelPropCore V s (fullStateFragBrkCore V lo hi s) := by
  rw [fullStateFragBrkCore_eq_struct]
  dsimp only [MachineRelPropCore, MachineRelPropOomCore, fullStateFragBrkStructCore, stateBaseFragBrkStructCore,
    stateBaseFragStructAtCore, MachineFragCore.fds, MachineFragCore.vaSlots]
  generalize freeDynamicFds (V.stateOs s).fs = nfd
  have hopen1 : (V.stateOs s).fs.isStdioClosed 1#64 = false := by
    simp [FsState.isStdioClosed, hstd]
  have hopen2 : (V.stateOs s).fs.isStdioClosed 2#64 = false := by
    simp [FsState.isStdioClosed, hstd]
  refine ⟨rfl, ⟨Iris.DFrac.valid_own_one, rfl⟩,
    memPoolFragCore_dataCellRel (Regs := Regs) (V.stateMem s),
    memPoolFragCore_codeMem_rel (Regs := Regs) (V.stateMem s),
    (fun _ _ h => nomatch h), ⟨rfl, rfl⟩,
    Nat.le_refl (V.stateOs s).physMemAvail, ?_, Nat.le_refl nfd,
    ⟨(fun _ h => by cases h), hstd, 0, hfd0, hpos, hq, rfl⟩,
    ⟨hopen1, ⟨stdioOutFd, hfd1, rfl, rfl⟩, rfl⟩,
    ⟨hopen2, ⟨stdioOutFd, hfd2, rfl, rfl⟩, rfl⟩,
    ⟨Iris.DFrac.valid_own_one, rfl⟩,
    ⟨fun g => by cases g <;> exact VaPool.empty_unit, hlo, hhi, hun⟩,
    rfl, rfl, (fun _ h => nomatch h), rfl, rfl, (fun _ h => nomatch h)⟩
  intro fd x hfd
  by_cases h1 : fd = 1#64
  · subst h1
    simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at hfd
    injection hfd with hx; subst hx
    exact ⟨by decide, Iris.DFrac.valid_own_one, stdioOutFd, rfl, hfd1⟩
  · by_cases h2 : fd = 2#64
    · subst h2
      have hb1 : ((2#64 : BitVec 64) == 1#64) = false := rfl
      simp only [hb1, beq_self_eq_true, Bool.false_or, ↓reduceIte] at hfd
      injection hfd with hx; subst hx
      exact ⟨by decide, Iris.DFrac.valid_own_one, stdioOutFd, rfl, hfd2⟩
    · have hb1 : (fd == 1#64) = false := Bool.eq_false_iff.mpr fun h => h1 (eq_of_beq h)
      have hb2 : (fd == 2#64) = false := Bool.eq_false_iff.mpr fun h => h2 (eq_of_beq h)
      simp [hb1, hb2] at hfd

/-! ### ELF Stack & `UserVaMappedCore` Loader Helpers -/

theorem va_lt_of_sub_lt_core {vaLimit : Nat} (hlim : vaLimit ≤ 2 ^ 64)
    {a base : BitVec 64} {len : Nat}
    (hbound : base.toNat + len ≤ vaLimit)
    (hlt : (a - base).toNat < len) : a.toNat < vaLimit := by
  have hb := base.isLt
  have ha := a.isLt
  rw [BitVec.toNat_sub] at hlt
  by_cases hge : base.toNat ≤ a.toNat
  · have hmod : (2 ^ 64 - base.toNat + a.toNat) % 2 ^ 64 = a.toNat - base.toNat := by
      have : 2 ^ 64 - base.toNat + a.toNat = (a.toNat - base.toNat) + 1 * 2 ^ 64 := by omega
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod] at hlt; omega
  · omega

theorem userVaMappedCore_mapZero {vaLimit : Nat} (hlim : vaLimit ≤ 2 ^ 64)
    {m : Memory} {base : BitVec 64} {len : Nat}
    (hbound : base.toNat + len ≤ vaLimit) (hm : UserVaMappedCore vaLimit m) :
    UserVaMappedCore vaLimit (m.mapZero base len) := by
  intro a hmap
  by_cases h0 : (m.perm a).mapped = true
  · exact hm a h0
  · unfold Mem.perm Option.mapped Mem.mapZero at hmap
    have h0' : (m.perm a).mapped = false := Bool.eq_false_iff.mpr h0
    simp only [h0', Bool.not_false, Bool.and_true] at hmap
    by_cases hlt : (a - base).toNat < len
    · exact va_lt_of_sub_lt_core hlim hbound hlt
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hmap
      exact hm a hmap

theorem userVaMappedCore_loadCellAt {vaLimit : Nat} (hlim : vaLimit ≤ 2 ^ 64)
    {rs : List Snapshot.Region}
    (hrs : ∀ r ∈ rs, r.start.toNat + r.bytes.length ≤ vaLimit) :
    UserVaMappedCore vaLimit ⟨Snapshot.loadCellAt rs⟩ := by
  intro a hm
  unfold Mem.perm Option.mapped Snapshot.loadCellAt at hm
  induction rs with
  | nil => simp at hm
  | cons r rest ih =>
    simp only [List.findSome?_cons] at hm
    by_cases hlt : (a - r.start).toNat < r.bytes.length
    · exact va_lt_of_sub_lt_core hlim (hrs r (List.mem_cons_self ..)) hlt
    · simp only [hlt, ↓reduceDIte] at hm
      exact ih (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')) hm

private theorem packCStringList_bytes_len_core (baseAddr : BitVec 64) (strs : List (List (BitVec 8))) :
    (packCStringList baseAddr strs).2.1.length =
      strs.foldl (fun n s => n + s.length + 1) 0 := by
  unfold packCStringList
  suffices ∀ (off : Nat) (accB : List (BitVec 8)) (accA : List (BitVec 64)) (n0 : Nat),
      accB.length = n0 →
      (strs.foldl (fun (off, accBytes, accAddrs) s =>
        let entry := s ++ [0#8]
        let addr := baseAddr + BitVec.ofNat 64 off
        (off + entry.length, accBytes ++ entry, accAddrs ++ [addr])) (off, accB, accA)).2.1.length =
      strs.foldl (fun n s => n + s.length + 1) n0 from
    this 0 [] [] 0 rfl
  induction strs with
  | nil => intro _ _ _ _ h; exact h
  | cons s rest ih =>
    intro off accB accA n0 h
    simp only [List.foldl_cons]
    apply ih
    simp [List.length_append, h, Nat.add_assoc]

private theorem except_ite_err_core {ε α : Type} {c : Prop} [inst : Decidable c] {e : ε}
    {k : Except ε α} {v : α} (h : (if c then Except.error e else k) = Except.ok v) :
    ¬ c ∧ k = Except.ok v := by
  cases inst with
  | isTrue hc => simp [hc] at h
  | isFalse hc => simp [hc] at h; exact ⟨hc, h⟩

private theorem except_bind_ite_err_core {ε α : Type} {c : Prop} [inst : Decidable c] {e : ε}
    {k : PUnit → Except ε α} {v : α}
    (h : Except.bind (if c then Except.error e else Except.ok PUnit.unit) k = Except.ok v) :
    ¬ c ∧ k PUnit.unit = Except.ok v := by
  cases inst with
  | isTrue hc => simp [hc, Except.bind] at h
  | isFalse hc => simp [hc, Except.bind] at h; exact ⟨hc, h⟩

theorem buildInitialStackFor_bounds {cfg : ElfArchConfig} {vaLimit : Nat}
    {img : ElfImage} {inputs : ProcessInputs} {sp : BitVec 64} {stackRegion : Snapshot.Region}
    (htop : inputs.init.stackTop.toNat ≤ vaLimit)
    (hb : buildInitialStackFor cfg img inputs = .ok (sp, stackRegion)) :
    inputs.init.stackSize ≤ inputs.init.stackTop.toNat ∧
    img.brkStart.toNat ≤ inputs.init.stackTop.toNat - inputs.init.stackSize ∧
    stackRegion.start.toNat + stackRegion.bytes.length ≤ vaLimit := by
  unfold buildInitialStackFor at hb
  dsimp only [Bind.bind, Pure.pure, Except.pure] at hb
  obtain ⟨hrnd_ne, hb⟩ := by first | exact except_ite_err_core hb | exact except_bind_ite_err_core hb
  obtain ⟨_, hb⟩ := by first | exact except_ite_err_core hb | exact except_bind_ite_err_core hb
  obtain ⟨_, hb⟩ := by first | exact except_ite_err_core hb | exact except_bind_ite_err_core hb
  obtain ⟨_, hb⟩ := by first | exact except_ite_err_core hb | exact except_bind_ite_err_core hb
  obtain ⟨_, hb⟩ := by first | exact except_ite_err_core hb | exact except_bind_ite_err_core hb
  obtain ⟨hsz_gt, hb⟩ := by first | exact except_ite_err_core hb | exact except_bind_ite_err_core hb
  obtain ⟨_, hb⟩ := by first | exact except_ite_err_core hb | exact except_bind_ite_err_core hb
  obtain ⟨hbrk_gt, hb⟩ := by first | exact except_ite_err_core hb | exact except_bind_ite_err_core hb
  obtain ⟨_, hb⟩ := by first | exact except_ite_err_core hb | exact except_bind_ite_err_core hb
  obtain ⟨hinfo_gt, hb⟩ := by first | exact except_ite_err_core hb | exact except_bind_ite_err_core hb
  obtain ⟨hunp_gt, hb⟩ := by first | exact except_ite_err_core hb | exact except_bind_ite_err_core hb
  obtain ⟨htbl_gt, hb⟩ := by first | exact except_ite_err_core hb | exact except_bind_ite_err_core hb
  have hrnd : inputs.init.auxv.randomBytes.length = 16 := by
    by_cases h : inputs.init.auxv.randomBytes.length = 16
    · exact h
    · exact False.elim (hrnd_ne (bne_iff_ne.mpr h))
  have hsz_le : inputs.init.stackSize ≤ inputs.init.stackTop.toNat := by omega
  have hbrk_le : img.brkStart.toNat ≤ inputs.init.stackTop.toNat - inputs.init.stackSize := by omega
  refine ⟨hsz_le, hbrk_le, ?_⟩
  injection hb with hpair
  have hsr := congrArg Prod.snd hpair
  subst hsr
  dsimp only
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
    hrnd, packCStringList_bytes_len_core] at hinfo_gt hunp_gt htbl_gt ⊢
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-! ## 7. Excused-Stop Rules, Non-Terminating Loop Divergence, & Partial Loops (`ExecAtRawCore`) -/

private theorem execAtOomRawCore_of_stop_contra {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred (WorldURCore A.view DivW)}
    (hcontra : ∀ onOomStop : M.State → Prop,
      iprop(StopTraceInterpOomCore A.view DivW onOomStop ∗ P) ⊢ False) :
    P ⊢ ExecAtOomRawCore A onExit pc := by
  unfold ExecAtOomRawCore
  refine Iris.BI.forall_intro fun oomBox => Iris.BI.forall_intro fun s =>
    Iris.BI.wand_intro (Iris.BI.wand_intro (Iris.BI.wand_intro ?_))
  refine (Iris.BI.sep_mono (Iris.BI.sep_mono sep_elim_l_core .rfl) .rfl).trans ?_
  refine (Iris.BI.sep_mono sep_elim_l_core .rfl).trans ?_
  exact Iris.BI.sep_symm.trans ((hcontra oomBox.val).trans Iris.BI.false_elim)

/-- Stop execution immediately at `pc` using `ownStopAllowedCore` and a pure observation extracted
    from `StateInterpCore s ∗ P` (automatically lifting to OOM-partial mode when `P` is OOM-neutral). -/
theorem execAtRawCore_stop_of_obs {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {onStop : M.State → Prop} {P : Iris.UPred (WorldURCore A.view DivW)}
    [NoOomUPredCore A.view DivW P]
    (hobs : ∀ s : M.State, M.statusOf s = .Running → A.statePc s = pc →
      iprop(StateInterpCore A.view DivW s ∗ P) ⊢ ⌜onStop s⌝) :
    iprop(ownStopAllowedCore A.view DivW onStop ∗ P) ⊢ ExecAtRawCore A onExit pc := by
  refine Iris.BI.and_intro ?_ (Iris.BI.and_intro (execAtOomRawCore_of_stop_contra A fun onOomStop =>
    ((Iris.BI.sep_mono .rfl sep_elim_l_core).trans (stopTraceInterpOomCore_ownStopAllowed_false A.view DivW onOomStop onStop))) ?_)
  · unfold ExecAtStrictRawCore StateInterpTraceHCore ownStopAllowedCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    let onStop' := box.val
    have hre :
        iprop(((ownStopTraceCore A.view DivW (fun _ st => onStop st) ∗ P) ∗
          ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW onStop' horizon tr)) ⊢
        iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ ∗
          ((StopTraceInterpHCore A.view DivW onStop' horizon tr ∗
            ownStopTraceCore A.view DivW (fun _ st => onStop st)) ∗
            (StateInterpCore A.view DivW s ∗ P))) := by
      have h1 :
          iprop(((ownStopTraceCore A.view DivW (fun _ st => onStop st) ∗ P) ∗
            ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
            (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW onStop' horizon tr)) ⊢
          iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ ∗
            ((ownStopTraceCore A.view DivW (fun _ st => onStop st) ∗ P) ∗
              (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW onStop' horizon tr))) :=
        (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp
      refine h1.trans (Iris.BI.sep_mono .rfl ?_)
      refine (Iris.BI.sep_mono Iris.BI.sep_symm Iris.BI.sep_symm).trans ?_
      exact sep4_rot_core.trans (Iris.BI.sep_mono Iris.BI.sep_symm .rfl)
    refine hre.trans ?_
    refine pure_sep_elim_l_core fun ⟨hrun, hpc, _⟩ => ?_
    refine (Iris.BI.sep_mono
      (stopTraceInterpHCore_ownStopTrace_agree A.view DivW onStop' (fun _ st => onStop st) horizon tr)
      (hobs s hrun hpc)).trans ?_
    refine pure_sep_elim_l_core fun heq => ?_
    refine (Iris.BI.pure_mono (PROP := Iris.UPred (WorldURCore A.view DivW)) ?_).trans Iris.BIUpdate.intro
    intro hs
    refine SafeRunTraceCore.stop hrun (Or.inl ?_)
    show onStop' tr s
    rw [heq]; exact hs
  · unfold ExecAtOomPartialRawCore StateInterpTraceHOomCore ownStopAllowedCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    let onStop' := box.val
    have hre :
        iprop(((ownStopTraceCore A.view DivW (fun _ st => onStop st) ∗ P) ∗
          ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpOomCore A.view DivW true s ∗ StopTraceInterpHCore A.view DivW onStop' horizon tr)) ⊢
        iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ ∗
          ((StopTraceInterpHCore A.view DivW onStop' horizon tr ∗
            ownStopTraceCore A.view DivW (fun _ st => onStop st)) ∗
            (StateInterpOomCore A.view DivW true s ∗ P))) := by
      have h1 :
          iprop(((ownStopTraceCore A.view DivW (fun _ st => onStop st) ∗ P) ∗
            ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
            (StateInterpOomCore A.view DivW true s ∗ StopTraceInterpHCore A.view DivW onStop' horizon tr)) ⊢
          iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ ∗
            ((ownStopTraceCore A.view DivW (fun _ st => onStop st) ∗ P) ∗
              (StateInterpOomCore A.view DivW true s ∗ StopTraceInterpHCore A.view DivW onStop' horizon tr))) :=
        (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp
      refine h1.trans (Iris.BI.sep_mono .rfl ?_)
      refine (Iris.BI.sep_mono Iris.BI.sep_symm Iris.BI.sep_symm).trans ?_
      exact sep4_rot_core.trans (Iris.BI.sep_mono Iris.BI.sep_symm .rfl)
    refine hre.trans ?_
    refine pure_sep_elim_l_core fun ⟨hrun, hpc, _⟩ => ?_
    have hobsOom : iprop(StateInterpOomCore A.view DivW true s ∗ P) ⊢ |==> ⌜onStop s⌝ :=
      stateInterpOomCore_pure_of_strict A.view DivW ((hobs s hrun hpc).trans Iris.BIUpdate.intro)
    refine (Iris.BI.sep_mono
      (stopTraceInterpHCore_ownStopTrace_agree A.view DivW onStop' (fun _ st => onStop st) horizon tr)
      hobsOom).trans ?_
    refine pure_sep_elim_l_core fun heq => ?_
    refine Iris.BIUpdate.mono (Iris.BI.pure_mono fun hs => ?_)
    refine SafeRunTraceOomCore.stop hrun (Or.inl (Or.inl ?_))
    show onStop' tr s
    rw [heq]; exact hs

/-- Stop execution immediately at `pc` using `ownStopAllowedCore onStop`. -/
theorem execAtRawCore_stop_here {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {onStop : M.State → Prop}
    (hstop : ∀ u : M.State, M.statusOf u = .Running → A.statePc u = pc → onStop u) :
    ownStopAllowedCore A.view DivW onStop ⊢ ExecAtRawCore A onExit pc :=
  have : NoOomUPredCore A.view DivW (iprop(emp) : Iris.UPred (WorldURCore A.view DivW)) :=
    ownFragCore_unit A.view DivW ▸
      instNoOomUPredCore_ownFrag A.view DivW ({} : MachineFragCore Regs LinuxUR)
  Iris.BI.sep_emp.mpr.trans
    (execAtRawCore_stop_of_obs A fun s hrun hpc => Iris.BI.pure_intro (hstop s hrun hpc))

/-- Stop execution immediately at `pc` using `ownStopAllowedCore onStop` and `fragRegsCore rb`. -/
theorem execAtRawCore_stop_regs {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {onStop : M.State → Prop} {rb : Regs}
    (hstop : ∀ u : M.State, M.statusOf u = .Running → A.statePc u = pc →
      A.view.stateRegs u = rb → onStop u) :
    iprop(ownStopAllowedCore A.view DivW onStop ∗ ownFragCore A.view DivW (fragRegsCore rb)) ⊢
      ExecAtRawCore A onExit pc :=
  execAtRawCore_stop_of_obs A fun s hrun hpc =>
    (stateInterpCore_ownFragCore_rel A.view DivW s (fragRegsCore rb)).trans
      (Iris.BI.pure_mono fun hrel => hstop s hrun hpc hrel.1)

/-- Extract `V.stateRegs s = rb ∧ (V.stateMem s).readBytes ptr bs.length = bs`. -/
theorem stateInterpCore_regs_ptsTo_obs {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (s : State) (rb : Regs) (ptr : BitVec 64) (dq : Iris.DFrac) (bs : List (BitVec 8)) :
    iprop(StateInterpCore V DivW s ∗ ownFragCore V DivW (fragRegsCore rb) ∗
      ownFragCore V DivW (fragPtsToCore ptr dq bs)) ⊢
      ⌜V.stateRegs s = rb ∧ (V.stateMem s).readBytes ptr bs.length = bs⌝ := by
  rw [← ownFragCore_op]
  refine (stateInterpCore_ownFragCore_rel V DivW s _).trans (Iris.BI.pure_mono fun hrel => ?_)
  have hrb : V.stateRegs s = rb := (exclOptRel_op_some_frame_none hrel.1).2
  have hrest : MachineRelPropCore V s (fragPtsToCore ptr dq bs • Iris.UORA.unit) := by
    have hr2 : MachineRelPropCore V s (fragPtsToCore ptr dq bs) :=
      machineRelPropCore_mono V hrel ⟨_, Iris.ORA.comm⟩
    rwa [Iris.ORA.comm, Iris.UORA.unit_left_id]
  exact ⟨hrb, (canRead_and_readBytes_of_fragPtsToCore V hrest).2.2.1⟩

/-- Extract `V.stateRegs s = rb` and two `Memory.readBytes` equalities. -/
theorem stateInterpCore_regs_ptsTo2_obs {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    (s : State) (rb : Regs)
    (ptr1 : BitVec 64) (dq1 : Iris.DFrac) (bs1 : List (BitVec 8))
    (ptr2 : BitVec 64) (dq2 : Iris.DFrac) (bs2 : List (BitVec 8)) :
    iprop(StateInterpCore V DivW s ∗ ownFragCore V DivW (fragRegsCore rb) ∗
      ownFragCore V DivW (fragPtsToCore ptr1 dq1 bs1) ∗
      ownFragCore V DivW (fragPtsToCore ptr2 dq2 bs2)) ⊢
      ⌜V.stateRegs s = rb ∧
        (V.stateMem s).readBytes ptr1 bs1.length = bs1 ∧
        (V.stateMem s).readBytes ptr2 bs2.length = bs2⌝ := by
  rw [← ownFragCore_op, ← ownFragCore_op]
  refine (stateInterpCore_ownFragCore_rel V DivW s _).trans (Iris.BI.pure_mono fun hrel => ?_)
  have hrb : V.stateRegs s = rb := (exclOptRel_op_some_frame_none hrel.1).2
  have hrest1 : MachineRelPropCore V s (fragPtsToCore ptr1 dq1 bs1 • fragPtsToCore ptr2 dq2 bs2) :=
    machineRelPropCore_mono V hrel ⟨_, Iris.ORA.comm⟩
  have hbs1 : (V.stateMem s).readBytes ptr1 bs1.length = bs1 :=
    (canRead_and_readBytes_of_fragPtsToCore V hrest1).2.2.1
  have hrest2 : MachineRelPropCore V s (fragPtsToCore ptr2 dq2 bs2 • Iris.UORA.unit) := by
    have hr2 : MachineRelPropCore V s (fragPtsToCore ptr2 dq2 bs2) :=
      machineRelPropCore_mono V hrest1 ⟨_, Iris.ORA.comm⟩
    rwa [Iris.ORA.comm, Iris.UORA.unit_left_id]
  exact ⟨hrb, hbs1, (canRead_and_readBytes_of_fragPtsToCore V hrest2).2.2.1⟩

/-- Stop execution immediately at `pc` observing `fragRegsCore rb` and one `fragPtsToCore` slice. -/
theorem execAtRawCore_stop_ptsTo {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {onStop : M.State → Prop} {rb : Regs}
    {ptr : BitVec 64} {dq : Iris.DFrac} {bs : List (BitVec 8)}
    (hstop : ∀ u : M.State, M.statusOf u = .Running → A.statePc u = pc →
      A.view.stateRegs u = rb → (A.view.stateMem u).readBytes ptr bs.length = bs → onStop u) :
    iprop(ownStopAllowedCore A.view DivW onStop ∗ ownFragCore A.view DivW (fragRegsCore rb) ∗
      ownFragCore A.view DivW (fragPtsToCore ptr dq bs)) ⊢
      ExecAtRawCore A onExit pc :=
  execAtRawCore_stop_of_obs A fun s hrun hpc =>
    (stateInterpCore_regs_ptsTo_obs A.view DivW s rb ptr dq bs).trans
      (Iris.BI.pure_mono fun ⟨hrb, hbs⟩ => hstop s hrun hpc hrb hbs)

/-- Stop execution immediately at `pc` observing `fragRegsCore rb` and two `fragPtsToCore` slices. -/
theorem execAtRawCore_stop_ptsTo2 {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {onStop : M.State → Prop} {rb : Regs}
    {ptr1 : BitVec 64} {dq1 : Iris.DFrac} {bs1 : List (BitVec 8)}
    {ptr2 : BitVec 64} {dq2 : Iris.DFrac} {bs2 : List (BitVec 8)}
    (hstop : ∀ u : M.State, M.statusOf u = .Running → A.statePc u = pc →
      A.view.stateRegs u = rb →
      (A.view.stateMem u).readBytes ptr1 bs1.length = bs1 →
      (A.view.stateMem u).readBytes ptr2 bs2.length = bs2 → onStop u) :
    iprop(ownStopAllowedCore A.view DivW onStop ∗ ownFragCore A.view DivW (fragRegsCore rb) ∗
      ownFragCore A.view DivW (fragPtsToCore ptr1 dq1 bs1) ∗
      ownFragCore A.view DivW (fragPtsToCore ptr2 dq2 bs2)) ⊢
      ExecAtRawCore A onExit pc :=
  execAtRawCore_stop_of_obs A fun s hrun hpc =>
    (stateInterpCore_regs_ptsTo2_obs A.view DivW s rb ptr1 dq1 bs1 ptr2 dq2 bs2).trans
      (Iris.BI.pure_mono fun ⟨hrb, hbs1, hbs2⟩ => hstop s hrun hpc hrb hbs1 hbs2)

/-- Begin tracking the immutable full interactive `stdin` byte stream (`os.fs.allStdin`) from
    position `0`: at `pos = 0`, `os.fs.stdin.drop 0 = avail` and `os.fs.stdinQueue = queue` imply
    `os.fs.allStdin = avail ++ queue.flatten`. -/
theorem stdinInteractive_start_track_core {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3) :
    ownFragCore V DivW (fragStdinInteractiveCore 0 avail queue kIn kOut kErr closed none) ⊢
      |==> ownFragCore V DivW
        (fragStdinInteractiveCore 0 avail queue kIn kOut kErr closed (some (avail ++ queue.flatten))) := by
  refine ownFragCore_bupd_update V DivW fun s bf hrel => ?_
  rcases hrel with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hsi, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩
  have ⟨hfr, hview⟩ := exclOptRel_op_some_frame_none hsi
  change ExclOptRel _
    ((fragStdinInteractiveCore (Regs := Regs) 0 avail queue kIn kOut kErr closed
      (some (avail ++ queue.flatten))).os.stdin • bf.os.stdin)
  rw [hfr]
  obtain ⟨hk1, hk2, hk3, hcl, h0o, h0c, h1o, h1c, h2o, h2c, hpos, hplen, hdrop, hq, _⟩ := hview
  refine ⟨hk1, hk2, hk3, hcl, ?_, h0c, h1o, h1c, h2o, h2c, hpos, hplen, hdrop, hq, ?_⟩
  · intro ho
    obtain ⟨off0, hoff0, hfd0⟩ := h0o ho
    exact ⟨off0, by change off0 ≤ (avail ++ queue.flatten).length; change off0 ≤ 0 at hoff0; omega, hfd0⟩
  · intro bs hbs
    injection hbs with hbs; subst hbs
    simp only [FsState.allStdin, ← hq]
    simpa using congrArg (· ++ (V.stateOs s).fs.stdinQueue.flatten) hdrop

/-- Drop the optional tracked full `stdin` byte stream from an interactive `stdin` fragment when
    either `fd 0` is closed or the stream has reached EOF (`pos = allBytes.length`). -/
theorem stdinInteractive_forget_track_core {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3) (allBytes : List (BitVec 8))
    (hbound : (closed &&& 1#3) = 1#3 ∨ pos = allBytes.length) :
    ownFragCore V DivW
      (fragStdinInteractiveCore pos avail queue kIn kOut kErr closed (some allBytes)) ⊢
      |==> ownFragCore V DivW
        (fragStdinInteractiveCore pos avail queue kIn kOut kErr closed none) := by
  refine ownFragCore_bupd_update V DivW fun s bf hrel => ?_
  rcases hrel with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hsi, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩
  have ⟨hfr, hview⟩ := exclOptRel_op_some_frame_none hsi
  change ExclOptRel _
    ((fragStdinInteractiveCore (Regs := Regs) pos avail queue kIn kOut kErr closed none).os.stdin • bf.os.stdin)
  rw [hfr]
  obtain ⟨hk1, hk2, hk3, hcl, h0o, h0c, h1o, h1c, h2o, h2c, hpos, hplen, hdrop, hq, _⟩ := hview
  refine ⟨hk1, hk2, hk3, hcl, ?_, h0c, h1o, h1c, h2o, h2c, hpos, hplen, hdrop, hq, fun _ h => nomatch h⟩
  intro ho
  rcases hbound with hcl0 | hpeq
  · exfalso
    have hbit : ∀ c : BitVec 3, (c &&& 1#3) = 1#3 →
        (decide ((0#64 : BitVec 64).toNat < 3) && (((c.toNat >>> (0#64 : BitVec 64).toNat) &&& 1) == 1)) = true := by
      decide
    have htrue : (V.stateOs s).fs.isStdioClosed 0#64 = true := by
      simp only [FsState.isStdioClosed, hcl]; exact hbit closed hcl0
    rw [htrue] at ho; cases ho
  · obtain ⟨off0, hoff0, hfd0⟩ := h0o ho
    exact ⟨off0, by change off0 ≤ allBytes.length at hoff0; change off0 ≤ pos; omega, hfd0⟩

/-- Extract registers, executable 32-bit instruction word at `pc`, unread interactive `stdin`,
    channel trace, and filesystem entries from interactive ownership fragments. -/
theorem stateInterpCore_interactive_exit_obs {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type)
    (s : State) (rb : Regs) (pc : BitVec 64) (word : BitVec 32)
    (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3)
    (evs : List StdioChannelEvent) (dq : Iris.DFrac) (entries : FsPath → Option FsEntry)
    (allBytes : Option (List (BitVec 8)) := none) :
    iprop(StateInterpCore V DivW s ∗
      ownFragCore V DivW (fragRegsCore rb) ∗
      ownFragCore V DivW (fragCodeAtCore pc (leBytes32 word)) ∗
      ownFragCore V DivW (fragStdinInteractiveCore pos avail queue kIn kOut kErr closed allBytes) ∗
      ownFragCore V DivW (fragChannelTraceCore evs) ∗
      ownFragCore V DivW (fragFsEntriesCore dq entries)) ⊢
      ⌜V.stateRegs s = rb ∧
        (V.stateMem s).canExec pc 4 = true ∧
        (V.stateMem s).read32 pc = word ∧
        (V.stateOs s).fs.unreadStdin = avail ++ queue.flatten ∧
        stdioChannelTrace (V.stateOs s).trace = evs ∧
        (V.stateOs s).fs.entries = entries⌝ := by
  rw [← ownFragCore_op, ← ownFragCore_op, ← ownFragCore_op, ← ownFragCore_op]
  refine (stateInterpCore_ownFragCore_rel V DivW s _).trans (Iris.BI.pure_mono fun hrel => ?_)
  have hrb : V.stateRegs s = rb := (exclOptRel_op_some_frame_none hrel.1).2
  have hrest1 := machineRelPropCore_mono V hrel ⟨_, Iris.ORA.comm⟩
  have hcode := canExec_and_read32_of_fragCodeAt_word_core V hrest1
  have hrest2 := machineRelPropCore_mono V hrest1 ⟨_, Iris.ORA.comm⟩
  have hsi : ExclOptRel (StdinViewRel (V.stateOs s) _)
      ((fragStdinInteractiveCore (Regs := Regs) pos avail queue kIn kOut kErr closed allBytes).stdin •
        (fragChannelTraceCore (Regs := Regs) evs • fragFsEntriesCore (Regs := Regs) dq entries).stdin) :=
    hrest2.2.2.2.2.2.2.2.2.2.1
  have ⟨_, _, _, _, _, _, _, _, _, _, _, hposEq, hplen, hdrop, hq, _⟩ :=
    exclOptRel_op_some_frame_none hsi
  have hunread : (V.stateOs s).fs.unreadStdin = avail ++ queue.flatten := by
    unfold FsState.unreadStdin FsState.allStdin
    rw [hposEq, List.drop_append_of_le_length hplen, hdrop, hq]
  have hrest3 := machineRelPropCore_mono V hrest2 ⟨_, Iris.ORA.comm⟩
  have hso : ExclOptRel (StdoutViewRel (V.stateOs s) _)
      ((fragChannelTraceCore (Regs := Regs) evs).stdout •
        (fragFsEntriesCore (Regs := Regs) dq entries).stdout) :=
    hrest3.2.2.2.2.2.2.2.2.2.2.1
  have ⟨_, _, hch⟩ := exclOptRel_op_some_frame_none hso
  have hrest4 := machineRelPropCore_mono V hrest3 ⟨_, Iris.ORA.comm⟩
  have hfs : DfracAgreeOptRel (V.stateOs s).fs.entries
      (fragFsEntriesCore (Regs := Regs) dq entries).fsEntries :=
    hrest4.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hentries : (V.stateOs s).fs.entries = entries := by
    obtain ⟨_, hag⟩ := hfs
    exact (congrArg DiscreteVal.val (Iris.Agree.toAgree_inj hag)).symm
  exact ⟨hrb, hcode.1, hcode.2, hunread, hch, hentries⟩

/-- Stop execution immediately at an exit-syscall instruction observing registers, executable
    instruction word at `pc`, interactive `stdin` unread suffix, channel trace, and filesystem
    entries. -/
theorem execAtRawCore_stop_interactive_exit {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {onStop : M.State → Prop} {rb : Regs} {word : BitVec 32}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3}
    {evs : List StdioChannelEvent} {dq : Iris.DFrac} {entries : FsPath → Option FsEntry}
    {allBytes : Option (List (BitVec 8))}
    (hstop : ∀ u : M.State, M.statusOf u = .Running → A.statePc u = pc →
      A.view.stateRegs u = rb →
      (A.view.stateMem u).canExec pc 4 = true →
      (A.view.stateMem u).read32 pc = word →
      (A.view.stateOs u).fs.unreadStdin = avail ++ queue.flatten →
      stdioChannelTrace (A.view.stateOs u).trace = evs →
      (A.view.stateOs u).fs.entries = entries →
      onStop u) :
    iprop(ownStopAllowedCore A.view DivW onStop ∗
      ownFragCore A.view DivW (fragRegsCore rb) ∗
      ownFragCore A.view DivW (fragCodeAtCore pc (leBytes32 word)) ∗
      ownFragCore A.view DivW (fragStdinInteractiveCore pos avail queue kIn kOut kErr closed allBytes) ∗
      ownFragCore A.view DivW (fragChannelTraceCore evs) ∗
      ownFragCore A.view DivW (fragFsEntriesCore dq entries)) ⊢
      ExecAtRawCore A onExit pc :=
  execAtRawCore_stop_of_obs A fun s hrun hpc =>
    (stateInterpCore_interactive_exit_obs A.view DivW s rb pc word pos avail queue kIn kOut kErr closed
      evs dq entries allBytes).trans
      (Iris.BI.pure_mono fun ⟨hrb, hexec, hword, hunread, hch, hentries⟩ =>
        hstop s hrun hpc hrb hexec hword hunread hch hentries)

/-- Raw CPS Hoare judgment over `UPred (WorldURCore A.view DivW)`. -/
@[expose] def ReachesRawCore {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (P : Iris.UPred (WorldURCore A.view DivW))
    (post : BitVec 64 → Iris.UPred (WorldURCore A.view DivW)) : Prop :=
  iprop(P ∗ (∀ pc' : BitVec 64, post pc' -∗ ExecAtRawCore A onExit pc')) ⊢
    ExecAtRawCore A onExit pc

private theorem reachesRawCore_frame_bind_at {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop}
    {pc pc_target : BitVec 64} {R P Q : Iris.UPred (WorldURCore A.view DivW)}
    (hreach : ReachesRawCore A onExit pc P (fun pc' => iprop(⌜pc' = pc_target⌝ ∗ Q)))
    (hcont : iprop(R ∗ Q) ⊢ ExecAtRawCore A onExit pc_target) :
    iprop(R ∗ P) ⊢ ExecAtRawCore A onExit pc := by
  refine Iris.BI.sep_symm.trans ?_
  refine (Iris.BI.sep_mono .rfl ?_).trans hreach
  refine Iris.BI.forall_intro fun pc' => ?_
  apply Iris.BI.wand_intro
  have hre :
      iprop(R ∗ (⌜pc' = pc_target⌝ ∗ Q)) ⊢ iprop(⌜pc' = pc_target⌝ ∗ (R ∗ Q)) :=
    Iris.BI.sep_assoc.mpr.trans
      ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp)
  refine hre.trans (pure_sep_elim_l_core fun hpc' => ?_)
  subst hpc'; exact hcont

private theorem execAtRawCore_intro_traceAt {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred (WorldURCore A.view DivW)}
    (hcontra : ∀ onOomStop : M.State → Prop,
      iprop(StopTraceInterpOomCore A.view DivW onOomStop ∗ P) ⊢ False)
    (h : ∀ (idx : Nat) (st : M.State), M.statusOf st = .Running → A.statePc st = pc →
      iprop(ownTraceAtCore A.view DivW idx st ∗ P) ⊢ ExecAtRawCore A onExit pc) :
    P ⊢ ExecAtRawCore A onExit pc := by
  refine Iris.BI.and_intro ?_ (Iris.BI.and_intro (execAtOomRawCore_of_stop_contra A hcontra) ?_)
  · unfold ExecAtStrictRawCore StateInterpTraceHCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    let onStop := box.val
    have hpure :
        iprop((P ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW onStop horizon tr)) ⊢
        iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ ∗
          (StopTraceInterpHCore A.view DivW onStop horizon tr ∗ (P ∗ StateInterpCore A.view DivW s))) := by
      have h1 :
          iprop((P ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
            (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW onStop horizon tr)) ⊢
          iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ ∗
            (P ∗ (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW onStop horizon tr))) :=
        (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp
      refine h1.trans (Iris.BI.sep_mono .rfl ?_)
      exact (Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans
        (Iris.BI.sep_assoc.mpr.trans
          ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp))
    refine hpure.trans (pure_sep_elim_l_core fun ⟨hrun, hpc, hlast⟩ => ?_)
    let idx := tr.length - 1
    have hget : tr[idx]? = some s := getLast?_to_getElem?_core hlast
    refine (Iris.BI.sep_mono (stopTraceInterpHCore_alloc_traceAt A.view DivW hget) .rfl).trans ?_
    refine Iris.BIUpdate.frame_right.trans ?_
    refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
    have hre :
        iprop((StopTraceInterpHCore A.view DivW onStop horizon tr ∗ ownTraceAtCore A.view DivW idx s) ∗
          (P ∗ StateInterpCore A.view DivW s)) ⊢
        iprop(((ownTraceAtCore A.view DivW idx s ∗ P) ∗
          ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW onStop horizon tr)) :=
      sep4_rot_core.trans
        (Iris.BI.sep_mono ((pure_sep_intro_l_core ⟨hrun, hpc, hlast⟩ .rfl).trans Iris.BI.sep_symm) .rfl)
    refine hre.trans ?_
    have hs := (h idx s hrun hpc).trans Iris.BI.and_elim_l
    unfold ExecAtStrictRawCore StateInterpTraceHCore at hs
    have hs1 := (((hs.trans (Iris.BI.forall_elim box)).trans
      (Iris.BI.forall_elim horizon)).trans (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim s)
    exact (Iris.BI.sep_mono (Iris.BI.wand_elim hs1) .rfl).trans (Iris.BI.wand_elim .rfl)
  · unfold ExecAtOomPartialRawCore StateInterpTraceHOomCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    let onStop := box.val
    have hpure :
        iprop((P ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpOomCore A.view DivW true s ∗ StopTraceInterpHCore A.view DivW onStop horizon tr)) ⊢
        iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ ∗
          (StopTraceInterpHCore A.view DivW onStop horizon tr ∗ (P ∗ StateInterpOomCore A.view DivW true s))) := by
      have h1 :
          iprop((P ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
            (StateInterpOomCore A.view DivW true s ∗ StopTraceInterpHCore A.view DivW onStop horizon tr)) ⊢
          iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ ∗
            (P ∗ (StateInterpOomCore A.view DivW true s ∗ StopTraceInterpHCore A.view DivW onStop horizon tr))) :=
        (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp
      refine h1.trans (Iris.BI.sep_mono .rfl ?_)
      exact (Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans
        (Iris.BI.sep_assoc.mpr.trans
          ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp))
    refine hpure.trans (pure_sep_elim_l_core fun ⟨hrun, hpc, hlast⟩ => ?_)
    let idx := tr.length - 1
    have hget : tr[idx]? = some s := getLast?_to_getElem?_core hlast
    refine (Iris.BI.sep_mono (stopTraceInterpHCore_alloc_traceAt A.view DivW hget) .rfl).trans ?_
    refine Iris.BIUpdate.frame_right.trans ?_
    refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
    have hre :
        iprop((StopTraceInterpHCore A.view DivW onStop horizon tr ∗ ownTraceAtCore A.view DivW idx s) ∗
          (P ∗ StateInterpOomCore A.view DivW true s)) ⊢
        iprop(((ownTraceAtCore A.view DivW idx s ∗ P) ∗
          ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpOomCore A.view DivW true s ∗ StopTraceInterpHCore A.view DivW onStop horizon tr)) :=
      sep4_rot_core.trans
        (Iris.BI.sep_mono ((pure_sep_intro_l_core ⟨hrun, hpc, hlast⟩ .rfl).trans Iris.BI.sep_symm) .rfl)
    refine hre.trans ?_
    have hs := (h idx s hrun hpc).trans (Iris.BI.and_elim_r.trans Iris.BI.and_elim_r)
    unfold ExecAtOomPartialRawCore StateInterpTraceHOomCore at hs
    have hs1 := (((hs.trans (Iris.BI.forall_elim box)).trans
      (Iris.BI.forall_elim horizon)).trans (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim s)
    exact (Iris.BI.sep_mono (Iris.BI.wand_elim hs1) .rfl).trans (Iris.BI.wand_elim .rfl)

private theorem execAtRawCore_advance_traceAt {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {idx0 : Nat} {st0 : M.State} {P : Iris.UPred (WorldURCore A.view DivW)}
    (hne : A.statePc st0 ≠ pc)
    (h : ∀ (idx1 : Nat) (st1 : M.State),
      idx0 < idx1 → M.statusOf st1 = .Running → A.statePc st1 = pc →
      iprop(ownTraceAtCore A.view DivW idx1 st1 ∗ P) ⊢ ExecAtRawCore A onExit pc) :
    iprop(ownTraceAtCore A.view DivW idx0 st0 ∗ P) ⊢ ExecAtRawCore A onExit pc := by
  refine Iris.BI.and_intro ?_ (Iris.BI.and_intro (execAtOomRawCore_of_stop_contra A fun onOomStop =>
    ((Iris.BI.sep_mono .rfl sep_elim_l_core).trans (stopTraceInterpOomCore_ownTraceAt_false A.view DivW onOomStop idx0 st0))) ?_)
  · unfold ExecAtStrictRawCore StateInterpTraceHCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    let onStop := box.val
    have hpure :
        iprop(((ownTraceAtCore A.view DivW idx0 st0 ∗ P) ∗
          ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW onStop horizon tr)) ⊢
        iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ ∗
          ((StopTraceInterpHCore A.view DivW onStop horizon tr ∗ ownTraceAtCore A.view DivW idx0 st0) ∗
            (P ∗ StateInterpCore A.view DivW s))) := by
      have h1 :
          iprop(((ownTraceAtCore A.view DivW idx0 st0 ∗ P) ∗
            ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
            (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW onStop horizon tr)) ⊢
          iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ ∗
            ((ownTraceAtCore A.view DivW idx0 st0 ∗ P) ∗
              (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW onStop horizon tr))) :=
        (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp
      refine h1.trans (Iris.BI.sep_mono .rfl ?_)
      refine (Iris.BI.sep_mono Iris.BI.sep_symm Iris.BI.sep_symm).trans ?_
      exact sep4_rot_core.trans (Iris.BI.sep_mono Iris.BI.sep_symm Iris.BI.sep_symm)
    refine hpure.trans (pure_sep_elim_l_core fun ⟨hrun, hpc, hlast⟩ => ?_)
    have hlook :
        iprop(StopTraceInterpHCore A.view DivW onStop horizon tr ∗ ownTraceAtCore A.view DivW idx0 st0) ⊢
        iprop(⌜tr[idx0]? = some st0⌝ ∗ StopTraceInterpHCore A.view DivW onStop horizon tr) := by
      refine (assert_pure_l_core
        (stopTraceInterpHCore_ownTraceAt_lookup A.view DivW onStop horizon tr idx0 st0)).trans ?_
      exact Iris.BI.sep_mono .rfl sep_elim_l_core
    refine (Iris.BI.sep_mono hlook .rfl).trans (Iris.BI.sep_assoc.mp.trans ?_)
    refine pure_sep_elim_l_core fun hget0 => ?_
    let idx1 := tr.length - 1
    have hget1 : tr[idx1]? = some s := getLast?_to_getElem?_core hlast
    have hlt0_len : idx0 < tr.length := (List.getElem?_eq_some_iff.mp hget0).1
    have hne_idx : idx0 ≠ idx1 := by
      intro heq
      rw [heq, hget1] at hget0
      injection hget0 with hst_eq; subst hst_eq
      exact hne hpc
    have hidx_lt : idx0 < idx1 := by omega
    refine (Iris.BI.sep_mono (stopTraceInterpHCore_alloc_traceAt A.view DivW hget1) .rfl).trans ?_
    refine Iris.BIUpdate.frame_right.trans ?_
    refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
    have hre :
        iprop((StopTraceInterpHCore A.view DivW onStop horizon tr ∗ ownTraceAtCore A.view DivW idx1 s) ∗
          (P ∗ StateInterpCore A.view DivW s)) ⊢
        iprop(((ownTraceAtCore A.view DivW idx1 s ∗ P) ∗
          ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW onStop horizon tr)) :=
      sep4_rot_core.trans
        (Iris.BI.sep_mono ((pure_sep_intro_l_core ⟨hrun, hpc, hlast⟩ .rfl).trans Iris.BI.sep_symm) .rfl)
    refine hre.trans ?_
    have hs := (h idx1 s hidx_lt hrun hpc).trans Iris.BI.and_elim_l
    unfold ExecAtStrictRawCore StateInterpTraceHCore at hs
    have hs1 := (((hs.trans (Iris.BI.forall_elim box)).trans
      (Iris.BI.forall_elim horizon)).trans (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim s)
    exact (Iris.BI.sep_mono (Iris.BI.wand_elim hs1) .rfl).trans (Iris.BI.wand_elim .rfl)
  · unfold ExecAtOomPartialRawCore StateInterpTraceHOomCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    let onStop := box.val
    have hpure :
        iprop(((ownTraceAtCore A.view DivW idx0 st0 ∗ P) ∗
          ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpOomCore A.view DivW true s ∗ StopTraceInterpHCore A.view DivW onStop horizon tr)) ⊢
        iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ ∗
          ((StopTraceInterpHCore A.view DivW onStop horizon tr ∗ ownTraceAtCore A.view DivW idx0 st0) ∗
            (P ∗ StateInterpOomCore A.view DivW true s))) := by
      have h1 :
          iprop(((ownTraceAtCore A.view DivW idx0 st0 ∗ P) ∗
            ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
            (StateInterpOomCore A.view DivW true s ∗ StopTraceInterpHCore A.view DivW onStop horizon tr)) ⊢
          iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ ∗
            ((ownTraceAtCore A.view DivW idx0 st0 ∗ P) ∗
              (StateInterpOomCore A.view DivW true s ∗ StopTraceInterpHCore A.view DivW onStop horizon tr))) :=
        (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp
      refine h1.trans (Iris.BI.sep_mono .rfl ?_)
      refine (Iris.BI.sep_mono Iris.BI.sep_symm Iris.BI.sep_symm).trans ?_
      exact sep4_rot_core.trans (Iris.BI.sep_mono Iris.BI.sep_symm Iris.BI.sep_symm)
    refine hpure.trans (pure_sep_elim_l_core fun ⟨hrun, hpc, hlast⟩ => ?_)
    have hlook :
        iprop(StopTraceInterpHCore A.view DivW onStop horizon tr ∗ ownTraceAtCore A.view DivW idx0 st0) ⊢
        iprop(⌜tr[idx0]? = some st0⌝ ∗ StopTraceInterpHCore A.view DivW onStop horizon tr) := by
      refine (assert_pure_l_core
        (stopTraceInterpHCore_ownTraceAt_lookup A.view DivW onStop horizon tr idx0 st0)).trans ?_
      exact Iris.BI.sep_mono .rfl sep_elim_l_core
    refine (Iris.BI.sep_mono hlook .rfl).trans (Iris.BI.sep_assoc.mp.trans ?_)
    refine pure_sep_elim_l_core fun hget0 => ?_
    let idx1 := tr.length - 1
    have hget1 : tr[idx1]? = some s := getLast?_to_getElem?_core hlast
    have hlt0_len : idx0 < tr.length := (List.getElem?_eq_some_iff.mp hget0).1
    have hne_idx : idx0 ≠ idx1 := by
      intro heq
      rw [heq, hget1] at hget0
      injection hget0 with hst_eq; subst hst_eq
      exact hne hpc
    have hidx_lt : idx0 < idx1 := by omega
    refine (Iris.BI.sep_mono (stopTraceInterpHCore_alloc_traceAt A.view DivW hget1) .rfl).trans ?_
    refine Iris.BIUpdate.frame_right.trans ?_
    refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
    have hre :
        iprop((StopTraceInterpHCore A.view DivW onStop horizon tr ∗ ownTraceAtCore A.view DivW idx1 s) ∗
          (P ∗ StateInterpOomCore A.view DivW true s)) ⊢
        iprop(((ownTraceAtCore A.view DivW idx1 s ∗ P) ∗
          ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpOomCore A.view DivW true s ∗ StopTraceInterpHCore A.view DivW onStop horizon tr)) :=
      sep4_rot_core.trans
        (Iris.BI.sep_mono ((pure_sep_intro_l_core ⟨hrun, hpc, hlast⟩ .rfl).trans Iris.BI.sep_symm) .rfl)
    refine hre.trans ?_
    have hs := (h idx1 s hidx_lt hrun hpc).trans (Iris.BI.and_elim_r.trans Iris.BI.and_elim_r)
    unfold ExecAtOomPartialRawCore StateInterpTraceHOomCore at hs
    have hs1 := (((hs.trans (Iris.BI.forall_elim box)).trans
      (Iris.BI.forall_elim horizon)).trans (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim s)
    exact (Iris.BI.sep_mono (Iris.BI.wand_elim hs1) .rfl).trans (Iris.BI.wand_elim .rfl)

private theorem execAtRawCore_stop_traceAt_len {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {N idx : Nat} {st : M.State} {P : Iris.UPred (WorldURCore A.view DivW)}
    (hle : N ≤ idx) :
    iprop((ownStopTraceCore A.view DivW (fun tr _ => N + 1 ≤ tr.length) ∗
      ownTraceAtCore A.view DivW idx st) ∗ P) ⊢ ExecAtRawCore A onExit pc := by
  refine Iris.BI.and_intro ?_ (Iris.BI.and_intro (execAtOomRawCore_of_stop_contra A fun onOomStop =>
    ((Iris.BI.sep_mono .rfl (sep_elim_l_core.trans sep_elim_l_core)).trans
      (stopTraceInterpOomCore_ownStopTrace_false A.view DivW onOomStop _))) ?_)
  · unfold ExecAtStrictRawCore StateInterpTraceHCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    let onStop := box.val
    have hdrop :
        iprop((((ownStopTraceCore A.view DivW (fun tr' _ => N + 1 ≤ tr'.length) ∗
            ownTraceAtCore A.view DivW idx st) ∗ P) ∗
          ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW onStop horizon tr)) ⊢
        iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ ∗
          (StopTraceInterpHCore A.view DivW onStop horizon tr ∗
            (ownStopTraceCore A.view DivW (fun tr' _ => N + 1 ≤ tr'.length) ∗
              ownTraceAtCore A.view DivW idx st))) := by
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono sep_elim_l_core .rfl) sep_elim_r_core).trans ?_
      refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans ?_
      exact Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_symm)
    refine hdrop.trans (pure_sep_elim_l_core fun ⟨hrun, _, _⟩ => ?_)
    have hag :
        iprop(StopTraceInterpHCore A.view DivW onStop horizon tr ∗
          ownStopTraceCore A.view DivW (fun tr' _ => N + 1 ≤ tr'.length)) ⊢
        iprop(⌜onStop = (fun tr' _ => N + 1 ≤ tr'.length)⌝ ∗
          StopTraceInterpHCore A.view DivW onStop horizon tr) := by
      refine (assert_pure_l_core
        (stopTraceInterpHCore_ownStopTrace_agree A.view DivW onStop _ horizon tr)).trans ?_
      exact Iris.BI.sep_mono .rfl sep_elim_l_core
    refine (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono hag .rfl)).trans ?_
    refine Iris.BI.sep_assoc.mp.trans (pure_sep_elim_l_core fun heq => ?_)
    refine (stopTraceInterpHCore_ownTraceAt_lookup A.view DivW onStop horizon tr idx st).trans ?_
    refine (Iris.BI.pure_mono (PROP := Iris.UPred (WorldURCore A.view DivW)) ?_).trans Iris.BIUpdate.intro
    intro hget
    have hlt : idx < tr.length := (List.getElem?_eq_some_iff.mp hget).1
    refine SafeRunTraceCore.stop hrun (Or.inl ?_)
    show onStop tr s; rw [heq]; omega
  · unfold ExecAtOomPartialRawCore StateInterpTraceHOomCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    let onStop := box.val
    have hdrop :
        iprop((((ownStopTraceCore A.view DivW (fun tr' _ => N + 1 ≤ tr'.length) ∗
            ownTraceAtCore A.view DivW idx st) ∗ P) ∗
          ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpOomCore A.view DivW true s ∗ StopTraceInterpHCore A.view DivW onStop horizon tr)) ⊢
        iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ ∗
          (StopTraceInterpHCore A.view DivW onStop horizon tr ∗
            (ownStopTraceCore A.view DivW (fun tr' _ => N + 1 ≤ tr'.length) ∗
              ownTraceAtCore A.view DivW idx st))) := by
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono sep_elim_l_core .rfl) sep_elim_r_core).trans ?_
      refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans ?_
      exact Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_symm)
    refine hdrop.trans (pure_sep_elim_l_core fun ⟨hrun, _, _⟩ => ?_)
    have hag :
        iprop(StopTraceInterpHCore A.view DivW onStop horizon tr ∗
          ownStopTraceCore A.view DivW (fun tr' _ => N + 1 ≤ tr'.length)) ⊢
        iprop(⌜onStop = (fun tr' _ => N + 1 ≤ tr'.length)⌝ ∗
          StopTraceInterpHCore A.view DivW onStop horizon tr) := by
      refine (assert_pure_l_core
        (stopTraceInterpHCore_ownStopTrace_agree A.view DivW onStop _ horizon tr)).trans ?_
      exact Iris.BI.sep_mono .rfl sep_elim_l_core
    refine (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono hag .rfl)).trans ?_
    refine Iris.BI.sep_assoc.mp.trans (pure_sep_elim_l_core fun heq => ?_)
    refine (stopTraceInterpHCore_ownTraceAt_lookup A.view DivW onStop horizon tr idx st).trans ?_
    refine (Iris.BI.pure_mono (PROP := Iris.UPred (WorldURCore A.view DivW)) ?_).trans Iris.BIUpdate.intro
    intro hget
    have hlt : idx < tr.length := (List.getElem?_eq_some_iff.mp hget).1
    refine SafeRunTraceOomCore.stop hrun (Or.inl (Or.inl ?_))
    show onStop tr s; rw [heq]; omega

private theorem diverge_loop_unroll_iter_core {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {Inv Mid : Nat → Iris.UPred (WorldURCore A.view DivW)}
    (hMid : ∀ r, ReachesRawCore A (fun _ => False) pc_hdr (Inv r)
      (fun pc => iprop(⌜pc = pc_mid r⌝ ∗ Mid r)))
    (hBack : ∀ r, ReachesRawCore A (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv (r + 1))))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (rem : Nat) :
    ∀ (r idx : Nat) (st : M.State),
      r ≤ idx → A.statePc st = pc_hdr →
      iprop((ownStopTraceCore A.view DivW (fun tr _ => (r + rem) + 1 ≤ tr.length) ∗
        ownTraceAtCore A.view DivW idx st) ∗ Inv r) ⊢
        ExecAtRawCore A (fun _ => False) pc_hdr := by
  induction rem with
  | zero =>
    intro r idx st hle _
    simpa only [Nat.add_zero] using execAtRawCore_stop_traceAt_len A hle
  | succ rem' ih =>
    intro r idx st hle hst_pc
    have hadd : r + (rem' + 1) = (r + 1) + rem' := by omega
    rw [hadd]
    let S := ownStopTraceCore A.view DivW (fun tr _ => ((r + 1) + rem') + 1 ≤ tr.length)
    refine reachesRawCore_frame_bind_at A (hMid r) ?_
    have hre1 : iprop((S ∗ ownTraceAtCore A.view DivW idx st) ∗ Mid r) ⊢
        iprop(ownTraceAtCore A.view DivW idx st ∗ (S ∗ Mid r)) :=
      (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp
    refine hre1.trans ?_
    have hne_mid : A.statePc st ≠ pc_mid r := by rw [hst_pc]; exact (hne r).symm
    refine execAtRawCore_advance_traceAt A hne_mid fun idx_mid st_mid hlt_mid _ hpc_mid => ?_
    have hre2 : iprop(ownTraceAtCore A.view DivW idx_mid st_mid ∗ (S ∗ Mid r)) ⊢
        iprop((S ∗ ownTraceAtCore A.view DivW idx_mid st_mid) ∗ Mid r) :=
      Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_symm .rfl)
    refine hre2.trans ?_
    refine reachesRawCore_frame_bind_at A (hBack r) ?_
    have hre3 : iprop((S ∗ ownTraceAtCore A.view DivW idx_mid st_mid) ∗ Inv (r + 1)) ⊢
        iprop(ownTraceAtCore A.view DivW idx_mid st_mid ∗ (S ∗ Inv (r + 1))) :=
      (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp
    refine hre3.trans ?_
    have hne_hdr : A.statePc st_mid ≠ pc_hdr := by rw [hpc_mid]; exact hne r
    refine execAtRawCore_advance_traceAt A hne_hdr fun idx_next st_next hlt_next _ hpc_next => ?_
    have hre4 : iprop(ownTraceAtCore A.view DivW idx_next st_next ∗ (S ∗ Inv (r + 1))) ⊢
        iprop((S ∗ ownTraceAtCore A.view DivW idx_next st_next) ∗ Inv (r + 1)) :=
      Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_symm .rfl)
    exact hre4.trans (ih (r + 1) idx_next st_next (by omega) hpc_next)

/-- Pure extraction of infinite-loop step-productive divergence from an oscillating
    `pc_hdr ↔ pc_mid r` (`pc_mid r ≠ pc_hdr`) `ReachesRawCore (fun _ => False)` cycle. -/
theorem diverge_loop_step_raw_core {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : Iris.UPred (WorldURCore A.view DivW)}
    {Inv Mid : Nat → Iris.UPred (WorldURCore A.view DivW)}
    (hnoStop : NoStopUPredCore A.view DivW P_entry)
    (hEntry : ReachesRawCore A (fun _ => False) pc_entry P_entry
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv 0)))
    (hMid : ∀ r, ReachesRawCore A (fun _ => False) pc_hdr (Inv r)
      (fun pc => iprop(⌜pc = pc_mid r⌝ ∗ Mid r)))
    (hBack : ∀ r, ReachesRawCore A (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv (r + 1))))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (u : M.State) :
    iprop(StateInterpCore A.view DivW u ∗ P_entry) ⊢
      ⌜M.statusOf u = .Running → A.statePc u = pc_entry →
        ∀ sf, M.Steps M.defaultProg u sf →
          M.statusOf sf = .Running ∧ ∃ sf', M.Step M.defaultProg sf sf'⌝ := by
  have hunroll : ∀ K : Nat,
      iprop(ownStopTraceCore A.view DivW (fun tr _ => K + 1 ≤ tr.length) ∗ P_entry) ⊢
        ExecAtRawCore A (fun _ => False) pc_entry := by
    intro K
    refine reachesRawCore_frame_bind_at A hEntry ?_
    refine execAtRawCore_intro_traceAt A (fun onOomStop =>
      ((Iris.BI.sep_mono .rfl sep_elim_l_core).trans (stopTraceInterpOomCore_ownStopTrace_false A.view DivW onOomStop _)))
      fun idx0 st0 _ hpc0 => ?_
    have hre :
        iprop(ownTraceAtCore A.view DivW idx0 st0 ∗
          (ownStopTraceCore A.view DivW (fun tr _ => K + 1 ≤ tr.length) ∗ Inv 0)) ⊢
        iprop((ownStopTraceCore A.view DivW (fun tr _ => (0 + K) + 1 ≤ tr.length) ∗
          ownTraceAtCore A.view DivW idx0 st0) ∗ Inv 0) := by
      rw [Nat.zero_add]
      exact Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_symm .rfl)
    exact hre.trans (diverge_loop_unroll_iter_core A hMid hBack hne K 0 idx0 st0 (Nat.zero_le idx0) hpc0)
  intro n w hsiP hurun hupc sf hsteps
  obtain ⟨K, hstepsK⟩ := A.opLaws.steps_to_stepsN hsteps
  let onStopK : StopPredCore M.State := fun tr _ => (K + 1) + 1 ≤ tr.length
  have hclean_n : iprop(StateInterpCore A.view DivW u ∗ P_entry) n
      ⟨stripStopCore A.view DivW w.val, stripStopCore_validN A.view DivW w.property⟩ :=
    noStopUPredCore_sep A.view DivW (noStopUPredCore_stateInterp A.view DivW u) hnoStop n w.val w.property hsiP
  let w0 : WorldURCore A.view DivW := stripStopCore A.view DivW w.val
  have hv0 : ✓{0} w0 :=
    Iris.ORA.validN_of_le (Nat.zero_le n) (stripStopCore_validN A.view DivW w.property)
  have hclean0 : iprop(StateInterpCore A.view DivW u ∗ P_entry) 0 ⟨w0, hv0⟩ :=
    Iris.UPred.mono iprop(StateInterpCore A.view DivW u ∗ P_entry) hclean_n (Iris.ORA.ordN_refl w0) (Nat.zero_le n)
  let stElem : StopTraceURCore M.State DivW :=
    Iris.ORA.op (authStopTraceCore onStopK [u]) (fragStopTraceCore onStopK)
  let w_ext : WorldURCore A.view DivW := stopTraceWorldCore A.view DivW stElem • w0
  have hv_st : ✓{0} stElem := by
    refine (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore M.State DivW) (n := 0)).mpr ⟨?_, ?_, ?_, EffFragCore.isErasedOnly_unit⟩
    · intro ag hag; injection hag with heq; subst heq; exact .rfl
    · intro _ h; exact nomatch h
    · intro _ _ h; exact nomatch h
  have hw_ext_eq : w_ext = (w0.1, (stElem, w0.2.2)) := by
    refine Prod.ext Iris.UORA.unit_left_id (Prod.ext ?_ Iris.UORA.unit_left_id)
    show stElem • (Iris.UORA.unit : StopTraceURCore M.State DivW) = stElem
    rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
  have hv_ext : ✓{0} w_ext := by
    rw [hw_ext_eq]; exact ⟨hv0.1, ⟨hv_st, hv0.2.2⟩⟩
  have hst_own :
      iprop(StopTraceInterpCore A.view DivW onStopK [u] ∗ ownStopTraceCore A.view DivW onStopK) 0
        ⟨stopTraceWorldCore A.view DivW stElem,
          ⟨Iris.UORA.unit_valid.validN, ⟨hv_st, Iris.UORA.unit_valid.validN⟩⟩⟩ := by
    have hop_eq :
        iprop(StopTraceInterpCore A.view DivW onStopK [u] ∗ ownStopTraceCore A.view DivW onStopK) =
          UPred.ownM (stopTraceWorldCore A.view DivW stElem) := by
      unfold StopTraceInterpCore StopTraceInterpHCore ownStopTraceCore stElem
      rw [← (UPred.ownM_op _ _).to_eq, ← stopTraceWorldCore_op]
    rw [hop_eq]
    exact Iris.ORA.ordN_refl _
  have hcomb0 :
      iprop((StopTraceInterpCore A.view DivW onStopK [u] ∗ ownStopTraceCore A.view DivW onStopK) ∗
        (StateInterpCore A.view DivW u ∗ P_entry)) 0 ⟨w_ext, hv_ext⟩ :=
    ⟨stopTraceWorldCore A.view DivW stElem, w0, .rfl, hst_own, hclean0⟩
  have hgoal :
      iprop((StopTraceInterpCore A.view DivW onStopK [u] ∗ ownStopTraceCore A.view DivW onStopK) ∗
        (StateInterpCore A.view DivW u ∗ P_entry)) ⊢
        (⌜SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg) (fun _ => False) onStopK [u] u⌝ : Iris.UPred (WorldURCore A.view DivW)) := by
    have h1 := (hunroll (K + 1)).trans Iris.BI.and_elim_l
    unfold ExecAtStrictRawCore StateInterpTraceHCore at h1
    have h2 := ((((h1.trans (Iris.BI.forall_elim (DiscreteVal.mk onStopK))).trans
      (Iris.BI.forall_elim (none : Option Nat))).trans
      (Iris.BI.forall_elim [u])).trans (Iris.BI.forall_elim u))
    have h3 : iprop(ownStopTraceCore A.view DivW onStopK ∗ P_entry) ⊢
        iprop((StateInterpCore A.view DivW u ∗ StopTraceInterpCore A.view DivW onStopK [u]) -∗
          |==> ⌜SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg) (fun _ => False) (addHorizonCore onStopK none) [u] u⌝) :=
      (pure_sep_intro_l_core ⟨hurun, hupc, rfl⟩ h2).trans
        (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
    have hre :
        iprop((StopTraceInterpCore A.view DivW onStopK [u] ∗ ownStopTraceCore A.view DivW onStopK) ∗
          (StateInterpCore A.view DivW u ∗ P_entry)) ⊢
        iprop((ownStopTraceCore A.view DivW onStopK ∗ P_entry) ∗
          (StateInterpCore A.view DivW u ∗ StopTraceInterpCore A.view DivW onStopK [u])) :=
      (Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans sep4_rot_core
    exact ((hre.trans ((Iris.BI.sep_mono h3 .rfl).trans (Iris.BI.wand_elim .rfl))).trans
      bupd_pure_elim_core).trans
      (Iris.BI.pure_mono (SafeRunTraceCore.mono_stop fun _ _ h =>
        h.elim id fun ⟨_, hsome, _⟩ => nomatch hsome))
  have hsafe : SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg) (fun _ => False) onStopK [u] u :=
    hgoal 0 ⟨w_ext, hv_ext⟩ hcomb0
  exact safeRunTraceCore_stepsN_running_step hsafe hstepsK (by show 1 + K < (K + 1) + 1; omega)

/-- Pure extraction of infinite-loop divergence (`∀ sf, M.Steps M.defaultProg u sf → M.statusOf sf = .Running`). -/
theorem diverge_loop_raw_core {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : Iris.UPred (WorldURCore A.view DivW)}
    {Inv Mid : Nat → Iris.UPred (WorldURCore A.view DivW)}
    (hnoStop : NoStopUPredCore A.view DivW P_entry)
    (hEntry : ReachesRawCore A (fun _ => False) pc_entry P_entry
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv 0)))
    (hMid : ∀ r, ReachesRawCore A (fun _ => False) pc_hdr (Inv r)
      (fun pc => iprop(⌜pc = pc_mid r⌝ ∗ Mid r)))
    (hBack : ∀ r, ReachesRawCore A (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv (r + 1))))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (u : M.State) :
    iprop(StateInterpCore A.view DivW u ∗ P_entry) ⊢
      ⌜M.statusOf u = .Running → A.statePc u = pc_entry →
        ∀ sf, M.Steps M.defaultProg u sf → M.statusOf sf = .Running⌝ :=
  (diverge_loop_step_raw_core A hnoStop hEntry hMid hBack hne u).trans
    (Iris.BI.pure_mono fun h hrun hpc sf hsteps => (h hrun hpc sf hsteps).1)

/-- Pure extraction of OOM-tolerant infinite-loop partial safety
    (`PartialOomRunCore ... (fun _ => False) u`) under `StateInterpOomCore true u`. -/
private theorem diverge_loop_step_oom_raw_core {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : Iris.UPred (WorldURCore A.view DivW)}
    {Inv Mid : Nat → Iris.UPred (WorldURCore A.view DivW)}
    (hnoStop : NoStopUPredCore A.view DivW P_entry)
    (hEntry : ReachesRawCore A (fun _ => False) pc_entry P_entry
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv 0)))
    (hMid : ∀ r, ReachesRawCore A (fun _ => False) pc_hdr (Inv r)
      (fun pc => iprop(⌜pc = pc_mid r⌝ ∗ Mid r)))
    (hBack : ∀ r, ReachesRawCore A (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv (r + 1))))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (u : M.State) :
    iprop(StateInterpOomCore A.view DivW true u ∗ P_entry) ⊢
      ⌜M.statusOf u = .Running → A.statePc u = pc_entry →
        PartialOomRunCore M.statusOf M.osOf (M.Step M.defaultProg) (fun _ => False) u⌝ := by
  have hunroll : ∀ K : Nat,
      iprop(ownStopTraceCore A.view DivW (fun tr _ => K + 1 ≤ tr.length) ∗ P_entry) ⊢
        ExecAtRawCore A (fun _ => False) pc_entry := by
    intro K
    refine reachesRawCore_frame_bind_at A hEntry ?_
    refine execAtRawCore_intro_traceAt A (fun onOomStop =>
      ((Iris.BI.sep_mono .rfl sep_elim_l_core).trans (stopTraceInterpOomCore_ownStopTrace_false A.view DivW onOomStop _)))
      fun idx0 st0 _ hpc0 => ?_
    have hre :
        iprop(ownTraceAtCore A.view DivW idx0 st0 ∗
          (ownStopTraceCore A.view DivW (fun tr _ => K + 1 ≤ tr.length) ∗ Inv 0)) ⊢
        iprop((ownStopTraceCore A.view DivW (fun tr _ => (0 + K) + 1 ≤ tr.length) ∗
          ownTraceAtCore A.view DivW idx0 st0) ∗ Inv 0) := by
      rw [Nat.zero_add]
      exact Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_symm .rfl)
    exact hre.trans (diverge_loop_unroll_iter_core A hMid hBack hne K 0 idx0 st0 (Nat.zero_le idx0) hpc0)
  intro n w hsiP hurun hupc sf hsteps
  obtain ⟨K, hstepsK⟩ := stepsRelCore_to_stepsN hsteps
  let onStopK : StopPredCore M.State := fun tr _ => (K + 1) + 1 ≤ tr.length
  have hclean_n : iprop(StateInterpOomCore A.view DivW true u ∗ P_entry) n
      ⟨stripStopCore A.view DivW w.val, stripStopCore_validN A.view DivW w.property⟩ :=
    noStopUPredCore_sep A.view DivW (noStopUPredCore_stateInterpOom A.view DivW true u) hnoStop n w.val w.property hsiP
  let w0 : WorldURCore A.view DivW := stripStopCore A.view DivW w.val
  have hv0 : ✓{0} w0 :=
    Iris.ORA.validN_of_le (Nat.zero_le n) (stripStopCore_validN A.view DivW w.property)
  have hclean0 : iprop(StateInterpOomCore A.view DivW true u ∗ P_entry) 0 ⟨w0, hv0⟩ :=
    Iris.UPred.mono iprop(StateInterpOomCore A.view DivW true u ∗ P_entry) hclean_n (Iris.ORA.ordN_refl w0) (Nat.zero_le n)
  let stElem : StopTraceURCore M.State DivW :=
    Iris.ORA.op (authStopTraceCore onStopK [u]) (fragStopTraceCore onStopK)
  let w_ext : WorldURCore A.view DivW := stopTraceWorldCore A.view DivW stElem • w0
  have hv_st : ✓{0} stElem := by
    refine (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore M.State DivW) (n := 0)).mpr ⟨?_, ?_, ?_, EffFragCore.isErasedOnly_unit⟩
    · intro ag hag; injection hag with heq; subst heq; exact .rfl
    · intro _ h; exact nomatch h
    · intro _ _ h; exact nomatch h
  have hw_ext_eq : w_ext = (w0.1, (stElem, w0.2.2)) := by
    refine Prod.ext Iris.UORA.unit_left_id (Prod.ext ?_ Iris.UORA.unit_left_id)
    show stElem • (Iris.UORA.unit : StopTraceURCore M.State DivW) = stElem
    rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
  have hv_ext : ✓{0} w_ext := by
    rw [hw_ext_eq]; exact ⟨hv0.1, ⟨hv_st, hv0.2.2⟩⟩
  have hst_own :
      iprop(StopTraceInterpCore A.view DivW onStopK [u] ∗ ownStopTraceCore A.view DivW onStopK) 0
        ⟨stopTraceWorldCore A.view DivW stElem,
          ⟨Iris.UORA.unit_valid.validN, ⟨hv_st, Iris.UORA.unit_valid.validN⟩⟩⟩ := by
    have hop_eq :
        iprop(StopTraceInterpCore A.view DivW onStopK [u] ∗ ownStopTraceCore A.view DivW onStopK) =
          UPred.ownM (stopTraceWorldCore A.view DivW stElem) := by
      unfold StopTraceInterpCore StopTraceInterpHCore ownStopTraceCore stElem
      rw [← (UPred.ownM_op _ _).to_eq, ← stopTraceWorldCore_op]
    rw [hop_eq]
    exact Iris.ORA.ordN_refl _
  have hcomb0 :
      iprop((StopTraceInterpCore A.view DivW onStopK [u] ∗ ownStopTraceCore A.view DivW onStopK) ∗
        (StateInterpOomCore A.view DivW true u ∗ P_entry)) 0 ⟨w_ext, hv_ext⟩ :=
    ⟨stopTraceWorldCore A.view DivW stElem, w0, .rfl, hst_own, hclean0⟩
  have hgoal :
      iprop((StopTraceInterpCore A.view DivW onStopK [u] ∗ ownStopTraceCore A.view DivW onStopK) ∗
        (StateInterpOomCore A.view DivW true u ∗ P_entry)) ⊢
        (⌜SafeRunTraceOomCore M.statusOf M.osOf (M.Step M.defaultProg) (fun _ => False)
          (oomRelaxStopCore M.statusOf M.osOf (M.Step M.defaultProg) (fun _ => False) onStopK) [u] u⌝ :
          Iris.UPred (WorldURCore A.view DivW)) := by
    have h1 := (hunroll (K + 1)).trans (Iris.BI.and_elim_r.trans Iris.BI.and_elim_r)
    unfold ExecAtOomPartialRawCore StateInterpTraceHOomCore at h1
    have h2 := ((((h1.trans (Iris.BI.forall_elim (DiscreteVal.mk onStopK))).trans
      (Iris.BI.forall_elim (none : Option Nat))).trans
      (Iris.BI.forall_elim [u])).trans (Iris.BI.forall_elim u))
    have h3 : iprop(ownStopTraceCore A.view DivW onStopK ∗ P_entry) ⊢
        iprop((StateInterpOomCore A.view DivW true u ∗ StopTraceInterpCore A.view DivW onStopK [u]) -∗
          |==> ⌜SafeRunTraceOomCore M.statusOf M.osOf (M.Step M.defaultProg) (fun _ => False)
            (addHorizonCore (oomRelaxStopCore M.statusOf M.osOf (M.Step M.defaultProg) (fun _ => False) onStopK) none) [u] u⌝) :=
      (pure_sep_intro_l_core ⟨hurun, hupc, rfl⟩ h2).trans
        (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
    have hre :
        iprop((StopTraceInterpCore A.view DivW onStopK [u] ∗ ownStopTraceCore A.view DivW onStopK) ∗
          (StateInterpOomCore A.view DivW true u ∗ P_entry)) ⊢
        iprop((ownStopTraceCore A.view DivW onStopK ∗ P_entry) ∗
          (StateInterpOomCore A.view DivW true u ∗ StopTraceInterpCore A.view DivW onStopK [u])) :=
      (Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans sep4_rot_core
    exact ((hre.trans ((Iris.BI.sep_mono h3 .rfl).trans (Iris.BI.wand_elim .rfl))).trans
      bupd_pure_elim_core).trans
      (Iris.BI.pure_mono (SafeRunTraceOomCore.mono_stop fun _ _ h =>
        h.elim id fun ⟨_, hsome, _⟩ => nomatch hsome))
  have hsafe : SafeRunTraceOomCore M.statusOf M.osOf (M.Step M.defaultProg) (fun _ => False)
      (oomRelaxStopCore M.statusOf M.osOf (M.Step M.defaultProg) (fun _ => False) onStopK) [u] u :=
    hgoal 0 ⟨w_ext, hv_ext⟩ hcomb0
  have hsafeH := hsafe.mono_stop
    (onStop2 := addHorizonCore
      (oomRelaxStopCore M.statusOf M.osOf (M.Step M.defaultProg) (fun _ => False) (fun _ _ => False))
      (some ((K + 1) + 1)))
    (fun tr' s' h => match h with
      | Or.inl hlen => Or.inr ⟨(K + 1) + 1, rfl, hlen⟩
      | Or.inr hp => Or.inl (Or.inr hp))
  exact safeRunTraceOomCore_stepsN_partial A.opLaws hsafeH (fun _ _ _ hf => False.elim hf)
    hstepsK (by show 1 + K < (K + 1) + 1; omega)

/-- Turnkey excused-stop + step-productive infinite-loop divergence rule with observation `hobs`. -/
theorem execAtRawCore_stop_diverge_loop_step_of_obs {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop}
    {onStop onStopCore : M.State → Prop}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : Iris.UPred (WorldURCore A.view DivW)}
    {Inv Mid : Nat → Iris.UPred (WorldURCore A.view DivW)}
    (hnoStop : NoStopUPredCore A.view DivW P_entry)
    (hobs : ∀ u : M.State, M.statusOf u = .Running → A.statePc u = pc_entry →
      iprop(StateInterpCore A.view DivW u ∗ P_entry) ⊢ ⌜onStopCore u⌝)
    (hEntry : ReachesRawCore A (fun _ => False) pc_entry P_entry
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv 0)))
    (hMid : ∀ r, ReachesRawCore A (fun _ => False) pc_hdr (Inv r)
      (fun pc => iprop(⌜pc = pc_mid r⌝ ∗ Mid r)))
    (hBack : ∀ r, ReachesRawCore A (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv (r + 1))))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : M.State,
      M.statusOf u = .Running → A.statePc u = pc_entry → onStopCore u →
      (∀ sf, M.Steps M.defaultProg u sf →
        M.statusOf sf = .Running ∧ ∃ sf', M.Step M.defaultProg sf sf') → onStop u) :
    iprop(ownStopAllowedCore A.view DivW onStop ∗ P_entry) ⊢ ExecAtRawCore A onExit pc_entry := by
  refine Iris.BI.and_intro ?_ (Iris.BI.and_intro (execAtOomRawCore_of_stop_contra A fun onOomStop =>
    ((Iris.BI.sep_mono .rfl sep_elim_l_core).trans (stopTraceInterpOomCore_ownStopAllowed_false A.view DivW onOomStop onStop))) ?_)
  · unfold ExecAtStrictRawCore StateInterpTraceHCore ownStopAllowedCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    let onStop' := box.val
    have hre :
        iprop(((ownStopTraceCore A.view DivW (fun _ st => onStop st) ∗ P_entry) ∗
          ⌜M.statusOf s = .Running ∧ A.statePc s = pc_entry ∧ tr.getLast? = some s⌝) ∗
          (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW onStop' horizon tr)) ⊢
        iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc_entry ∧ tr.getLast? = some s⌝ ∗
          ((StopTraceInterpHCore A.view DivW onStop' horizon tr ∗
            ownStopTraceCore A.view DivW (fun _ st => onStop st)) ∗
            (StateInterpCore A.view DivW s ∗ P_entry))) := by
      have h1 :
          iprop(((ownStopTraceCore A.view DivW (fun _ st => onStop st) ∗ P_entry) ∗
            ⌜M.statusOf s = .Running ∧ A.statePc s = pc_entry ∧ tr.getLast? = some s⌝) ∗
            (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW onStop' horizon tr)) ⊢
          iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc_entry ∧ tr.getLast? = some s⌝ ∗
            ((ownStopTraceCore A.view DivW (fun _ st => onStop st) ∗ P_entry) ∗
              (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW onStop' horizon tr))) :=
        (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp
      refine h1.trans (Iris.BI.sep_mono .rfl ?_)
      refine (Iris.BI.sep_mono Iris.BI.sep_symm Iris.BI.sep_symm).trans ?_
      exact sep4_rot_core.trans (Iris.BI.sep_mono Iris.BI.sep_symm .rfl)
    refine hre.trans (pure_sep_elim_l_core fun ⟨hrun, hpc, _⟩ => ?_)
    have hdiv := diverge_loop_step_raw_core A hnoStop hEntry hMid hBack hne s
    have hcomb : iprop(StateInterpCore A.view DivW s ∗ P_entry) ⊢ ⌜onStop s⌝ := by
      have hboth := Iris.BI.and_intro (hobs s hrun hpc) hdiv
      intro n w hw
      obtain ⟨hcore, hdiv'⟩ := hboth n w hw
      exact hstop s hrun hpc hcore (hdiv' hrun hpc)
    refine (Iris.BI.sep_mono
      (stopTraceInterpHCore_ownStopTrace_agree A.view DivW onStop' (fun _ st => onStop st) horizon tr)
      hcomb).trans ?_
    refine pure_sep_elim_l_core fun heq => ?_
    refine (Iris.BI.pure_mono (PROP := Iris.UPred (WorldURCore A.view DivW)) ?_).trans Iris.BIUpdate.intro
    intro hs
    refine SafeRunTraceCore.stop hrun (Or.inl ?_)
    show onStop' tr s
    rw [heq]; exact hs
  · unfold ExecAtOomPartialRawCore StateInterpTraceHOomCore ownStopAllowedCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    have hre :
        iprop(((ownStopTraceCore A.view DivW (fun _ st => onStop st) ∗ P_entry) ∗
          ⌜M.statusOf s = .Running ∧ A.statePc s = pc_entry ∧ tr.getLast? = some s⌝) ∗
          (StateInterpOomCore A.view DivW true s ∗ StopTraceInterpHCore A.view DivW box.val horizon tr)) ⊢
        iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc_entry ∧ tr.getLast? = some s⌝ ∗
          (StateInterpOomCore A.view DivW true s ∗ P_entry)) := by
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono sep_elim_r_core .rfl) sep_elim_l_core).trans ?_
      exact (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans
        (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_symm))
    refine hre.trans (pure_sep_elim_l_core fun ⟨hrun, hpc, _⟩ => ?_)
    refine (diverge_loop_step_oom_raw_core A hnoStop hEntry hMid hBack hne s).trans ?_
    refine (Iris.BI.pure_mono (PROP := Iris.UPred (WorldURCore A.view DivW)) fun hpart => ?_).trans Iris.BIUpdate.intro
    exact SafeRunTraceOomCore.stop hrun (Or.inl (Or.inr ((hpart hrun hpc).mono_exit fun _ hf => False.elim hf)))

/-- Turnkey excused-stop + infinite-loop divergence rule with general observation `hobs`. -/
theorem execAtRawCore_stop_diverge_loop_of_obs {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop}
    {onStop onStopCore : M.State → Prop}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : Iris.UPred (WorldURCore A.view DivW)}
    {Inv Mid : Nat → Iris.UPred (WorldURCore A.view DivW)}
    (hnoStop : NoStopUPredCore A.view DivW P_entry)
    (hobs : ∀ u : M.State, M.statusOf u = .Running → A.statePc u = pc_entry →
      iprop(StateInterpCore A.view DivW u ∗ P_entry) ⊢ ⌜onStopCore u⌝)
    (hEntry : ReachesRawCore A (fun _ => False) pc_entry P_entry
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv 0)))
    (hMid : ∀ r, ReachesRawCore A (fun _ => False) pc_hdr (Inv r)
      (fun pc => iprop(⌜pc = pc_mid r⌝ ∗ Mid r)))
    (hBack : ∀ r, ReachesRawCore A (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv (r + 1))))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : M.State,
      M.statusOf u = .Running → A.statePc u = pc_entry → onStopCore u →
      (∀ sf, M.Steps M.defaultProg u sf → M.statusOf sf = .Running) → onStop u) :
    iprop(ownStopAllowedCore A.view DivW onStop ∗ P_entry) ⊢ ExecAtRawCore A onExit pc_entry :=
  execAtRawCore_stop_diverge_loop_step_of_obs A hnoStop hobs hEntry hMid hBack hne
    fun u hrun hpc hc hd => hstop u hrun hpc hc fun sf hsf => (hd sf hsf).1

private theorem reachesRawCore_frame_bind_or {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop}
    {pc pc_target : BitVec 64} {R P Q : Iris.UPred (WorldURCore A.view DivW)}
    {post : BitVec 64 → Iris.UPred (WorldURCore A.view DivW)}
    (hreach : ReachesRawCore A onExit pc P (fun pc' => iprop((⌜pc' = pc_target⌝ ∗ Q) ∨ post pc')))
    (hcont : iprop((R ∗ (∀ pc' : BitVec 64, post pc' -∗ ExecAtRawCore A onExit pc')) ∗ Q) ⊢
      ExecAtRawCore A onExit pc_target) :
    iprop((R ∗ (∀ pc' : BitVec 64, post pc' -∗ ExecAtRawCore A onExit pc')) ∗ P) ⊢
      ExecAtRawCore A onExit pc := by
  let Cont : Iris.UPred (WorldURCore A.view DivW) :=
    iprop(∀ pc' : BitVec 64, post pc' -∗ ExecAtRawCore A onExit pc')
  change iprop((R ∗ Cont) ∗ P) ⊢ ExecAtRawCore A onExit pc
  refine Iris.BI.sep_symm.trans ?_
  refine (Iris.BI.sep_mono .rfl ?_).trans hreach
  refine Iris.BI.forall_intro fun pc' => ?_
  apply Iris.BI.wand_intro
  refine Iris.BI.sep_symm.trans (Iris.BI.wand_elim (Iris.BI.or_elim ?_ ?_))
  · apply Iris.BI.wand_intro
    have hre :
        iprop((⌜pc' = pc_target⌝ ∗ Q) ∗ (R ∗ Cont)) ⊢
        iprop(⌜pc' = pc_target⌝ ∗ ((R ∗ Cont) ∗ Q)) :=
      Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_symm)
    refine hre.trans (pure_sep_elim_l_core fun hpc' => ?_)
    subst hpc'; exact hcont
  · apply Iris.BI.wand_intro
    refine Iris.BI.sep_symm.trans ((Iris.BI.sep_mono sep_elim_r_core .rfl).trans ?_)
    exact Iris.BI.wand_elim (Iris.BI.forall_elim pc')

private theorem reachesRawCore_frame_bind_or_ne {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop}
    {pc pc_hdr : BitVec 64} {R P : Iris.UPred (WorldURCore A.view DivW)}
    {Mid post : BitVec 64 → Iris.UPred (WorldURCore A.view DivW)}
    (hreach : ReachesRawCore A onExit pc P (fun pc' => iprop((⌜pc' ≠ pc_hdr⌝ ∗ Mid pc') ∨ post pc')))
    (hcont : ∀ pc', pc' ≠ pc_hdr →
      iprop((R ∗ (∀ pc'' : BitVec 64, post pc'' -∗ ExecAtRawCore A onExit pc'')) ∗ Mid pc') ⊢
        ExecAtRawCore A onExit pc') :
    iprop((R ∗ (∀ pc'' : BitVec 64, post pc'' -∗ ExecAtRawCore A onExit pc'')) ∗ P) ⊢
      ExecAtRawCore A onExit pc := by
  let Cont : Iris.UPred (WorldURCore A.view DivW) :=
    iprop(∀ pc'' : BitVec 64, post pc'' -∗ ExecAtRawCore A onExit pc'')
  change iprop((R ∗ Cont) ∗ P) ⊢ ExecAtRawCore A onExit pc
  refine Iris.BI.sep_symm.trans ?_
  refine (Iris.BI.sep_mono .rfl ?_).trans hreach
  refine Iris.BI.forall_intro fun pc' => ?_
  apply Iris.BI.wand_intro
  refine Iris.BI.sep_symm.trans (Iris.BI.wand_elim (Iris.BI.or_elim ?_ ?_))
  · apply Iris.BI.wand_intro
    have hre :
        iprop((⌜pc' ≠ pc_hdr⌝ ∗ Mid pc') ∗ (R ∗ Cont)) ⊢
        iprop(⌜pc' ≠ pc_hdr⌝ ∗ ((R ∗ Cont) ∗ Mid pc')) :=
      Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_symm)
    exact hre.trans (pure_sep_elim_l_core fun hne => hcont pc' hne)
  · apply Iris.BI.wand_intro
    refine Iris.BI.sep_symm.trans ((Iris.BI.sep_mono sep_elim_r_core .rfl).trans ?_)
    exact Iris.BI.wand_elim (Iris.BI.forall_elim pc')

private theorem execAtRawCore_stop_horizon_zero {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred (WorldURCore A.view DivW)} :
    iprop(ownHorizonCore A.view DivW 0 ∗ P) ⊢ ExecAtRawCore A onExit pc := by
  refine Iris.BI.and_intro ?_ (Iris.BI.and_intro (execAtOomRawCore_of_stop_contra A fun onOomStop =>
    ((Iris.BI.sep_mono .rfl sep_elim_l_core).trans (stopTraceInterpOomCore_ownHorizon_false A.view DivW onOomStop 0))) ?_)
  · unfold ExecAtStrictRawCore StateInterpTraceHCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    have hdrop :
        iprop(((ownHorizonCore A.view DivW 0 ∗ P) ∗
          ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW box.val horizon tr)) ⊢
        iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ ∗
          (StopTraceInterpHCore A.view DivW box.val horizon tr ∗ ownHorizonCore A.view DivW 0)) := by
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono sep_elim_l_core .rfl) sep_elim_r_core).trans ?_
      refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans ?_
      exact Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_symm)
    refine hdrop.trans (pure_sep_elim_l_core fun ⟨hrun, _, _⟩ => ?_)
    refine (stopTraceInterpHCore_ownHorizon_agree A.view DivW box.val horizon tr 0).trans ?_
    refine (Iris.BI.pure_mono (PROP := Iris.UPred (WorldURCore A.view DivW)) ?_).trans Iris.BIUpdate.intro
    intro hhor
    exact SafeRunTraceCore.stop hrun (Or.inr ⟨0, hhor, Nat.zero_le _⟩)
  · unfold ExecAtOomPartialRawCore StateInterpTraceHOomCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    have hdrop :
        iprop(((ownHorizonCore A.view DivW 0 ∗ P) ∗
          ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpOomCore A.view DivW true s ∗ StopTraceInterpHCore A.view DivW box.val horizon tr)) ⊢
        iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ ∗
          (StopTraceInterpHCore A.view DivW box.val horizon tr ∗ ownHorizonCore A.view DivW 0)) := by
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono sep_elim_l_core .rfl) sep_elim_r_core).trans ?_
      refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans ?_
      exact Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_symm)
    refine hdrop.trans (pure_sep_elim_l_core fun ⟨hrun, _, _⟩ => ?_)
    refine (stopTraceInterpHCore_ownHorizon_agree A.view DivW box.val horizon tr 0).trans ?_
    refine (Iris.BI.pure_mono (PROP := Iris.UPred (WorldURCore A.view DivW)) ?_).trans Iris.BIUpdate.intro
    intro hhor
    exact SafeRunTraceOomCore.stop hrun (Or.inr ⟨0, hhor, Nat.zero_le _⟩)

private theorem execAtRawCore_stop_horizon_traceAt {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {N idx : Nat} {st : M.State} {P : Iris.UPred (WorldURCore A.view DivW)} (hle : N ≤ idx) :
    iprop((ownHorizonCore A.view DivW (N + 1) ∗ ownTraceAtCore A.view DivW idx st) ∗ P) ⊢
      ExecAtRawCore A onExit pc := by
  refine Iris.BI.and_intro ?_ (Iris.BI.and_intro (execAtOomRawCore_of_stop_contra A fun onOomStop =>
    ((Iris.BI.sep_mono .rfl (sep_elim_l_core.trans sep_elim_l_core)).trans
      (stopTraceInterpOomCore_ownHorizon_false A.view DivW onOomStop (N + 1)))) ?_)
  · unfold ExecAtStrictRawCore StateInterpTraceHCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    have hdrop :
        iprop((((ownHorizonCore A.view DivW (N + 1) ∗ ownTraceAtCore A.view DivW idx st) ∗ P) ∗
          ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW box.val horizon tr)) ⊢
        iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ ∗
          (StopTraceInterpHCore A.view DivW box.val horizon tr ∗
            (ownHorizonCore A.view DivW (N + 1) ∗ ownTraceAtCore A.view DivW idx st))) := by
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono sep_elim_l_core .rfl) sep_elim_r_core).trans ?_
      refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans ?_
      exact Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_symm)
    refine hdrop.trans (pure_sep_elim_l_core fun ⟨hrun, _, _⟩ => ?_)
    have hag :
        iprop(StopTraceInterpHCore A.view DivW box.val horizon tr ∗ ownHorizonCore A.view DivW (N + 1)) ⊢
        iprop(⌜horizon = some (N + 1)⌝ ∗ StopTraceInterpHCore A.view DivW box.val horizon tr) := by
      refine (assert_pure_l_core
        (stopTraceInterpHCore_ownHorizon_agree A.view DivW box.val horizon tr (N + 1))).trans ?_
      exact Iris.BI.sep_mono .rfl sep_elim_l_core
    refine (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono hag .rfl)).trans ?_
    refine Iris.BI.sep_assoc.mp.trans (pure_sep_elim_l_core fun hhor => ?_)
    refine (stopTraceInterpHCore_ownTraceAt_lookup A.view DivW box.val horizon tr idx st).trans ?_
    refine (Iris.BI.pure_mono (PROP := Iris.UPred (WorldURCore A.view DivW)) ?_).trans Iris.BIUpdate.intro
    intro hget
    have hlt : idx < tr.length := (List.getElem?_eq_some_iff.mp hget).1
    exact SafeRunTraceCore.stop hrun (Or.inr ⟨N + 1, hhor, by omega⟩)
  · unfold ExecAtOomPartialRawCore StateInterpTraceHOomCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    have hdrop :
        iprop((((ownHorizonCore A.view DivW (N + 1) ∗ ownTraceAtCore A.view DivW idx st) ∗ P) ∗
          ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpOomCore A.view DivW true s ∗ StopTraceInterpHCore A.view DivW box.val horizon tr)) ⊢
        iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ ∗
          (StopTraceInterpHCore A.view DivW box.val horizon tr ∗
            (ownHorizonCore A.view DivW (N + 1) ∗ ownTraceAtCore A.view DivW idx st))) := by
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono sep_elim_l_core .rfl) sep_elim_r_core).trans ?_
      refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans ?_
      exact Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_symm)
    refine hdrop.trans (pure_sep_elim_l_core fun ⟨hrun, _, _⟩ => ?_)
    have hag :
        iprop(StopTraceInterpHCore A.view DivW box.val horizon tr ∗ ownHorizonCore A.view DivW (N + 1)) ⊢
        iprop(⌜horizon = some (N + 1)⌝ ∗ StopTraceInterpHCore A.view DivW box.val horizon tr) := by
      refine (assert_pure_l_core
        (stopTraceInterpHCore_ownHorizon_agree A.view DivW box.val horizon tr (N + 1))).trans ?_
      exact Iris.BI.sep_mono .rfl sep_elim_l_core
    refine (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono hag .rfl)).trans ?_
    refine Iris.BI.sep_assoc.mp.trans (pure_sep_elim_l_core fun hhor => ?_)
    refine (stopTraceInterpHCore_ownTraceAt_lookup A.view DivW box.val horizon tr idx st).trans ?_
    refine (Iris.BI.pure_mono (PROP := Iris.UPred (WorldURCore A.view DivW)) ?_).trans Iris.BIUpdate.intro
    intro hget
    have hlt : idx < tr.length := (List.getElem?_eq_some_iff.mp hget).1
    exact SafeRunTraceOomCore.stop hrun (Or.inr ⟨N + 1, hhor, by omega⟩)

private theorem partial_loop_unroll_iter_core {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop}
    {pc_hdr : BitVec 64} {Inv : Iris.UPred (WorldURCore A.view DivW)}
    {Mid post : BitVec 64 → Iris.UPred (WorldURCore A.view DivW)}
    (hMid : ReachesRawCore A onExit pc_hdr Inv
      (fun pc => iprop((⌜pc ≠ pc_hdr⌝ ∗ Mid pc) ∨ post pc)))
    (hBack : ∀ pc_mid, pc_mid ≠ pc_hdr →
      ReachesRawCore A onExit pc_mid (Mid pc_mid)
        (fun pc => iprop((⌜pc = pc_hdr⌝ ∗ Inv) ∨ post pc)))
    (rem : Nat) :
    ∀ (N idx : Nat) (st : M.State),
      N ≤ idx → A.statePc st = pc_hdr →
      iprop(((ownHorizonCore A.view DivW ((N + rem) + 1) ∗ ownTraceAtCore A.view DivW idx st) ∗
        (∀ pc' : BitVec 64, post pc' -∗ ExecAtRawCore A onExit pc')) ∗ Inv) ⊢
        ExecAtRawCore A onExit pc_hdr := by
  let Cont : Iris.UPred (WorldURCore A.view DivW) :=
    iprop(∀ pc' : BitVec 64, post pc' -∗ ExecAtRawCore A onExit pc')
  induction rem with
  | zero =>
    intro N idx st hle _
    rw [Nat.add_zero]
    exact Iris.BI.sep_assoc.mp.trans (execAtRawCore_stop_horizon_traceAt A hle)
  | succ rem' ih =>
    intro N idx st hle hst_pc
    have hadd : N + (rem' + 1) = (N + 1) + rem' := by omega
    rw [hadd]
    let S := ownHorizonCore A.view DivW (((N + 1) + rem') + 1)
    refine reachesRawCore_frame_bind_or_ne A hMid fun pc_mid hne_mid => ?_
    have hre1 : iprop(((S ∗ ownTraceAtCore A.view DivW idx st) ∗ Cont) ∗ Mid pc_mid) ⊢
        iprop(ownTraceAtCore A.view DivW idx st ∗ ((S ∗ Cont) ∗ Mid pc_mid)) := by
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono Iris.BI.sep_symm .rfl) .rfl).trans ?_
      exact (Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl).trans Iris.BI.sep_assoc.mp
    refine hre1.trans ?_
    have hne_st : A.statePc st ≠ pc_mid := by rw [hst_pc]; exact hne_mid.symm
    refine execAtRawCore_advance_traceAt A hne_st fun idx_mid st_mid hlt_mid _ hpc_mid => ?_
    have hre2 : iprop(ownTraceAtCore A.view DivW idx_mid st_mid ∗ ((S ∗ Cont) ∗ Mid pc_mid)) ⊢
        iprop(((S ∗ ownTraceAtCore A.view DivW idx_mid st_mid) ∗ Cont) ∗ Mid pc_mid) := by
      refine Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono ?_ .rfl)
      exact Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_symm .rfl)
    refine hre2.trans ?_
    refine reachesRawCore_frame_bind_or A (hBack pc_mid hne_mid) ?_
    have hre3 : iprop(((S ∗ ownTraceAtCore A.view DivW idx_mid st_mid) ∗ Cont) ∗ Inv) ⊢
        iprop(ownTraceAtCore A.view DivW idx_mid st_mid ∗ ((S ∗ Cont) ∗ Inv)) := by
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono Iris.BI.sep_symm .rfl) .rfl).trans ?_
      exact (Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl).trans Iris.BI.sep_assoc.mp
    refine hre3.trans ?_
    have hne_hdr : A.statePc st_mid ≠ pc_hdr := by rw [hpc_mid]; exact hne_mid
    refine execAtRawCore_advance_traceAt A hne_hdr fun idx_next st_next hlt_next _ hpc_next => ?_
    have hre4 : iprop(ownTraceAtCore A.view DivW idx_next st_next ∗ ((S ∗ Cont) ∗ Inv)) ⊢
        iprop(((S ∗ ownTraceAtCore A.view DivW idx_next st_next) ∗ Cont) ∗ Inv) := by
      refine Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono ?_ .rfl)
      exact Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_symm .rfl)
    exact hre4.trans (ih (N + 1) idx_next st_next (by omega) hpc_next)

private theorem partial_loop_unroll_core {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop}
    {pc_hdr : BitVec 64} {Inv : Iris.UPred (WorldURCore A.view DivW)}
    {Mid post : BitVec 64 → Iris.UPred (WorldURCore A.view DivW)}
    (hMid : ReachesRawCore A onExit pc_hdr Inv
      (fun pc => iprop((⌜pc ≠ pc_hdr⌝ ∗ Mid pc) ∨ post pc)))
    (hBack : ∀ pc_mid, pc_mid ≠ pc_hdr →
      ReachesRawCore A onExit pc_mid (Mid pc_mid)
        (fun pc => iprop((⌜pc = pc_hdr⌝ ∗ Inv) ∨ post pc)))
    (H : Nat) :
    iprop((ownHorizonCore A.view DivW H ∗
      (∀ pc' : BitVec 64, post pc' -∗ ExecAtRawCore A onExit pc')) ∗ Inv) ⊢
      ExecAtRawCore A onExit pc_hdr := by
  cases H with
  | zero =>
    exact Iris.BI.sep_assoc.mp.trans (execAtRawCore_stop_horizon_zero A)
  | succ H' =>
    refine execAtRawCore_intro_traceAt A (fun onOomStop =>
      ((Iris.BI.sep_mono .rfl (sep_elim_l_core.trans sep_elim_l_core)).trans
        (stopTraceInterpOomCore_ownHorizon_false A.view DivW onOomStop (H' + 1))))
      fun idx0 st0 _ hpc0 => ?_
    have hre :
        iprop(ownTraceAtCore A.view DivW idx0 st0 ∗
          ((ownHorizonCore A.view DivW (H' + 1) ∗
            (∀ pc' : BitVec 64, post pc' -∗ ExecAtRawCore A onExit pc')) ∗ Inv)) ⊢
        iprop(((ownHorizonCore A.view DivW ((0 + H') + 1) ∗ ownTraceAtCore A.view DivW idx0 st0) ∗
          (∀ pc' : BitVec 64, post pc' -∗ ExecAtRawCore A onExit pc')) ∗ Inv) := by
      rw [Nat.zero_add]
      refine Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono ?_ .rfl)
      exact Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_symm .rfl)
    exact hre.trans (partial_loop_unroll_iter_core A hMid hBack H' 0 idx0 st0 (Nat.zero_le idx0) hpc0)

private theorem dfrac_not_validN_own_one_op_core (dq : Iris.DFrac) :
    ¬ ✓{0} (Iris.DFrac.own 1 • dq) := by
  intro hv
  have hv' : ✓ (Iris.DFrac.own 1 • dq) := Iris.ORA.Discrete.discrete_valid hv
  cases dq with
  | own q =>
    have hle : (1 : Iris.Qp).val + q.val ≤ 1 := hv'
    have hpos : 0 < q.val := q.property
    have h1 : (1 : Iris.Qp).val = 1 := rfl
    grind
  | discard =>
    have hlt : (1 : Iris.Qp).val < 1 := hv'
    have h1 : (1 : Iris.Qp).val = 1 := rfl
    grind
  | ownDiscard q =>
    have hlt : (1 : Iris.Qp).val + q.val < 1 := hv'
    have hpos : 0 < q.val := q.property
    have h1 : (1 : Iris.Qp).val = 1 := rfl
    grind

/-- Multi-midpoint partial-correctness loop rule (`pc_hdr → pc_mid ≠ pc_hdr → pc_hdr`) under
    `ownStopAllowedCore onStop`. Supports sequential and nested partial loops without `[NoStopUPredCore]`. -/
theorem reachesRawCore_partial_loop_multi {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop} {onStop : M.State → Prop}
    {pc_hdr : BitVec 64} {Inv : Iris.UPred (WorldURCore A.view DivW)}
    {Mid post : BitVec 64 → Iris.UPred (WorldURCore A.view DivW)}
    (hMid : ReachesRawCore A onExit pc_hdr Inv
      (fun pc => iprop((⌜pc ≠ pc_hdr⌝ ∗ Mid pc) ∨ post pc)))
    (hBack : ∀ pc_mid, pc_mid ≠ pc_hdr →
      ReachesRawCore A onExit pc_mid (Mid pc_mid)
        (fun pc => iprop((⌜pc = pc_hdr⌝ ∗ Inv) ∨ post pc)))
    (hstop_elim : ∀ u : M.State, M.statusOf u = .Running → onStop u →
      ProcessPartialRunsTo M M.defaultProg u onExit (fun _ => False))
    (hstop_intro : ∀ u : M.State, M.statusOf u = .Running → A.statePc u = pc_hdr →
      ProcessPartialRunsTo M M.defaultProg u onExit (fun _ => False) → onStop u) :
    ReachesRawCore A onExit pc_hdr iprop(ownStopAllowedCore A.view DivW onStop ∗ Inv) post := by
  let Cont : Iris.UPred (WorldURCore A.view DivW) :=
    iprop(∀ pc' : BitVec 64, post pc' -∗ ExecAtRawCore A onExit pc')
  change iprop((ownStopAllowedCore A.view DivW onStop ∗ Inv) ∗ Cont) ⊢ ExecAtRawCore A onExit pc_hdr
  have hStrict : iprop((ownStopAllowedCore A.view DivW onStop ∗ Inv) ∗ Cont) ⊢
      ExecAtStrictRawCore A onExit pc_hdr := by
    unfold ExecAtStrictRawCore StateInterpTraceHCore ownStopAllowedCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    let onStop' := box.val
    have hre :
        iprop((((ownStopTraceCore A.view DivW (fun _ st => onStop st) ∗ Inv) ∗ Cont) ∗
          ⌜M.statusOf s = .Running ∧ A.statePc s = pc_hdr ∧ tr.getLast? = some s⌝) ∗
          (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW onStop' horizon tr)) ⊢
        iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc_hdr ∧ tr.getLast? = some s⌝ ∗
          ((StopTraceInterpHCore A.view DivW onStop' horizon tr ∗
            ownStopTraceCore A.view DivW (fun _ st => onStop st)) ∗
            ((Inv ∗ Cont) ∗ StateInterpCore A.view DivW s))) := by
      have h1 :
          iprop((((ownStopTraceCore A.view DivW (fun _ st => onStop st) ∗ Inv) ∗ Cont) ∗
            ⌜M.statusOf s = .Running ∧ A.statePc s = pc_hdr ∧ tr.getLast? = some s⌝) ∗
            (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW onStop' horizon tr)) ⊢
          iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc_hdr ∧ tr.getLast? = some s⌝ ∗
            (((Inv ∗ Cont) ∗ ownStopTraceCore A.view DivW (fun _ st => onStop st)) ∗
              (StopTraceInterpHCore A.view DivW onStop' horizon tr ∗ StateInterpCore A.view DivW s))) := by
        refine ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp).trans
          (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono ?_ Iris.BI.sep_symm))
        exact (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans
          (Iris.BI.sep_assoc.mp.trans
            ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr))
      exact h1.trans (Iris.BI.sep_mono .rfl
        (sep4_rot_core.trans (Iris.BI.sep_mono Iris.BI.sep_symm Iris.BI.sep_symm)))
    refine hre.trans (pure_sep_elim_l_core fun ⟨hrun, hpc, hlast⟩ => ?_)
    have hag :
        iprop(StopTraceInterpHCore A.view DivW onStop' horizon tr ∗
          ownStopTraceCore A.view DivW (fun _ st => onStop st)) ⊢
        iprop(⌜onStop' = (fun _ st => onStop st)⌝ ∗
          StopTraceInterpHCore A.view DivW onStop' horizon tr) := by
      refine (assert_pure_l_core
        (stopTraceInterpHCore_ownStopTrace_agree A.view DivW onStop' (fun _ st => onStop st) horizon tr)).trans ?_
      exact Iris.BI.sep_mono .rfl sep_elim_l_core
    refine (Iris.BI.sep_mono hag .rfl).trans (Iris.BI.sep_assoc.mp.trans ?_)
    refine pure_sep_elim_l_core fun hbox_eq => ?_
    cases horizon with
    | some H =>
      refine (Iris.BI.sep_mono
        (stopTraceInterpHCore_alloc_horizon A.view DivW (onStop := onStop') (M := H) (tr := tr)) .rfl).trans ?_
      refine Iris.BIUpdate.frame_right.trans ?_
      refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
      have hreM :
          iprop((StopTraceInterpHCore A.view DivW onStop' (some H) tr ∗ ownHorizonCore A.view DivW H) ∗
            ((Inv ∗ Cont) ∗ StateInterpCore A.view DivW s)) ⊢
          iprop((((ownHorizonCore A.view DivW H ∗ Cont) ∗ Inv) ∗
            ⌜M.statusOf s = .Running ∧ A.statePc s = pc_hdr ∧ tr.getLast? = some s⌝) ∗
            (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW onStop' (some H) tr)) := by
        have hswap :
            iprop((StopTraceInterpHCore A.view DivW onStop' (some H) tr ∗ ownHorizonCore A.view DivW H) ∗
              ((Inv ∗ Cont) ∗ StateInterpCore A.view DivW s)) ⊢
            iprop(((ownHorizonCore A.view DivW H ∗ Cont) ∗ Inv) ∗
              (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW onStop' (some H) tr)) :=
          sep4_rot_core.trans
            (Iris.BI.sep_mono
              ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
              .rfl)
        exact hswap.trans
          (Iris.BI.sep_mono ((pure_sep_intro_l_core ⟨hrun, hpc, hlast⟩ .rfl).trans Iris.BI.sep_symm) .rfl)
      refine hreM.trans ?_
      have hu := (partial_loop_unroll_core A hMid hBack H).trans Iris.BI.and_elim_l
      unfold ExecAtStrictRawCore StateInterpTraceHCore at hu
      have hu1 := (((hu.trans (Iris.BI.forall_elim box)).trans
        (Iris.BI.forall_elim (some H))).trans (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim s)
      exact (Iris.BI.sep_mono (Iris.BI.wand_elim hu1) .rfl).trans (Iris.BI.wand_elim .rfl)
    | none =>
      refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
      intro n ⟨w, hv⟩ hsat
      have hv0 : ✓{0} w := Iris.ORA.validN_of_le (Nat.zero_le n) hv
      have hsat0 :
          iprop(StopTraceInterpHCore A.view DivW onStop' none tr ∗
            ((Inv ∗ Cont) ∗ StateInterpCore A.view DivW s)) 0 ⟨w, hv0⟩ :=
        Iris.UPred.mono _ hsat (Iris.ORA.ordN_refl w) (Nat.zero_le n)
      refine SafeRunTraceCore.stop hrun (Or.inl ?_)
      show onStop' tr s
      rw [hbox_eq]
      refine hstop_intro s hrun hpc ?_
      intro sf tr_eff hstepsTrace
      obtain ⟨K, hstepsK⟩ := A.opLaws.steps_to_stepsN (stepsTrace_to_steps_core A.opLaws hstepsTrace)
      let H : Nat := tr.length + K + 1
      rcases hsat0 with ⟨wTr, wICS, hdw, hincTr_ord, hICS⟩
      rcases hICS with ⟨wIC, wState, hdwICS, hIC, hState⟩
      obtain ⟨rTr, hincTr⟩ := Iris.OrdIncN.ordN_incN hincTr_ord
      have hv_sub : ✓{0} (wTr • (wIC • wState)) :=
        Iris.ORA.validN_of_ordN
          ((Iris.ORA.op_monoN_right_ord wTr hdwICS).trans hdw) hv0
      have hwTr_eq : wTr = stopTraceWorldCore A.view DivW (authStopTraceHCore onStop' none tr) • rTr :=
        Iris.OFE.Discrete.discrete_0 hincTr
      have hv_st_tot : ✓{0} (Iris.ORA.op (authStopTraceHCore (DivW := DivW) onStop' none tr) wIC.2.1) := by
        have hv_all : ✓{0} (Iris.ORA.op (authStopTraceHCore (DivW := DivW) onStop' none tr)
            (Iris.ORA.op rTr.2.1 (Iris.ORA.op wIC.2.1 wState.2.1))) := by
          have h := hv_sub.2.1
          rw [hwTr_eq] at h
          change ✓{0} ((authStopTraceHCore onStop' none tr • rTr.2.1) • (wIC.2.1 • wState.2.1)) at h
          rwa [← Iris.ORA.assoc] at h
        have hperm :
            Iris.ORA.op (authStopTraceHCore (DivW := DivW) onStop' none tr)
              (Iris.ORA.op rTr.2.1 (Iris.ORA.op wIC.2.1 wState.2.1)) =
            Iris.ORA.op (Iris.ORA.op (authStopTraceHCore (DivW := DivW) onStop' none tr) wIC.2.1)
              (Iris.ORA.op rTr.2.1 wState.2.1) := by
          rw [Iris.ORA.comm (x := rTr.2.1) (y := wIC.2.1 • wState.2.1),
              ← Iris.ORA.assoc (x := wIC.2.1),
              Iris.ORA.assoc (x := authStopTraceHCore (DivW := DivW) onStop' none tr),
              Iris.ORA.comm (x := wState.2.1) (y := rTr.2.1)]
        exact Iris.ORA.validN_op_left (hperm ▸ hv_all)
      rcases hwIC_st : wIC.2.1 with ⟨stAuth, stFrag⟩
      have hstAuth_none : stAuth = none := by
        cases stAuth with
        | none => rfl
        | some pa =>
          rcases pa with ⟨dq, _⟩
          rw [hwIC_st] at hv_st_tot
          dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op,
            authStopTraceHCore, authStopTraceEffCore, Iris.optionOp] at hv_st_tot
          exact False.elim (dfrac_not_validN_own_one_op_core dq hv_st_tot.1)
      subst hstAuth_none
      have hrel_ic : StopTraceViewRelCore M.State DivW 0
          (DiscreteVal.mk (((Sum.inl onStop', none), tr), (false, ({} : EffAuthCore DivW)))) stFrag := by
        rw [hwIC_st] at hv_st_tot
        exact (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore M.State DivW) (n := 0)).mp hv_st_tot
      have hhor_none : stFrag.1.1.2 = none := by
        cases hh : stFrag.1.1.2 with
        | none => rfl
        | some ag =>
          obtain ⟨_, hsome, _⟩ := hrel_ic.2.1 ag hh
          exact nomatch hsome
      let stNew : StopTraceURCore M.State DivW :=
        Iris.ORA.op (authStopTraceHCore onStop' (some H) tr) (fragHorizonCore H)
      let wStateClean : WorldURCore A.view DivW := stripStopCore A.view DivW wState
      have hv_state : ✓{0} wState := by
        have hv_ics : ✓{0} (wIC • wState) :=
          Iris.ORA.validN_op_left (Iris.ORA.comm (x := wTr) ▸ hv_sub)
        exact Iris.ORA.validN_op_left (Iris.ORA.comm (x := wIC) ▸ hv_ics)
      have hStateClean : StateInterpCore A.view DivW s 0
          ⟨wStateClean, stripStopCore_validN A.view DivW hv_state⟩ :=
        noStopUPredCore_stateInterp A.view DivW s 0 wState hv_state hState
      let w_ext : WorldURCore A.view DivW := (stopTraceWorldCore A.view DivW stNew • wStateClean) • wIC
      have hv_stNew : ✓{0} stNew := by
        refine (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore M.State DivW) (n := 0)).mpr ⟨?_, ?_, ?_, EffFragCore.isErasedOnly_unit⟩
        · intro _ h; exact nomatch h
        · intro ag hag; injection hag with heq; subst heq; exact ⟨H, rfl, .rfl⟩
        · intro _ _ h; exact nomatch h
      have hv_ext_m : ✓{0} w_ext.1 := by
        have hm_eq : w_ext.1 = wState.1 • wIC.1 := by
          change ((Iris.UORA.unit : MachineURCore A.view) • wState.1) • wIC.1 = wState.1 • wIC.1
          rw [Iris.UORA.unit_left_id]
        rw [hm_eq]
        have h : ✓{0} (wTr.1 • (wIC.1 • wState.1)) := hv_sub.1
        have hperm : wTr.1 • (wIC.1 • wState.1) = (wState.1 • wIC.1) • wTr.1 := by
          rw [Iris.ORA.comm (x := wTr.1), Iris.ORA.comm (x := wIC.1)]
        exact Iris.ORA.validN_op_left (hperm ▸ h)
      have hv_ext_g : ✓{0} w_ext.2.2 := by
        have hg_eq : w_ext.2.2 = wState.2.2 • wIC.2.2 := by
          change ((Iris.UORA.unit : GhostUR) • wState.2.2) • wIC.2.2 = wState.2.2 • wIC.2.2
          rw [Iris.UORA.unit_left_id]
        rw [hg_eq]
        have h : ✓{0} (wTr.2.2 • (wIC.2.2 • wState.2.2)) := hv_sub.2.2
        have hperm : wTr.2.2 • (wIC.2.2 • wState.2.2) = (wState.2.2 • wIC.2.2) • wTr.2.2 := by
          rw [Iris.ORA.comm (x := wTr.2.2), Iris.ORA.comm (x := wIC.2.2)]
        exact Iris.ORA.validN_op_left (hperm ▸ h)
      have hv_ext_st : ✓{0} w_ext.2.1 := by
        have hst_eq : w_ext.2.1 =
            Iris.ORA.op (authStopTraceHCore onStop' (some H) tr)
              (◯V (((((none, some (Iris.toAgree ⟨H⟩)), fun _ => none), {}) : StopTraceFragURCore M.State DivW) • stFrag)) := by
          change ((authStopTraceHCore onStop' (some H) tr • fragHorizonCore H) •
            (Iris.UORA.unit : StopTraceURCore M.State DivW)) • wIC.2.1 = _
          rw [Iris.ORA.comm (x := authStopTraceHCore onStop' (some H) tr • fragHorizonCore H),
              Iris.UORA.unit_left_id, hwIC_st, ← Iris.ORA.assoc]
          rfl
        rw [hst_eq]
        refine (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore M.State DivW) (n := 0)).mpr ⟨?_, ?_, ?_, ?_⟩
        · intro ag hag; exact hrel_ic.1 ag hag
        · intro ag hag
          have hag' : some (Iris.toAgree (DiscreteVal.mk H)) = some ag := by
            change (some (Iris.toAgree (DiscreteVal.mk H)) • stFrag.1.1.2) = some ag at hag
            rw [hhor_none] at hag; exact hag
          injection hag' with heq; subst heq; exact ⟨H, rfl, .rfl⟩
        · intro idx ag hag; exact hrel_ic.2.2.1 idx ag hag
        · have hfr2 : stFrag.2.isErasedOnly := hrel_ic.2.2.2
          change (({} : EffFragCore DivW) • stFrag.2).isErasedOnly
          exact EffFragCore.isErasedOnly_op EffFragCore.isErasedOnly_unit hfr2
      have hv_ext : ✓{0} w_ext := ⟨hv_ext_m, ⟨hv_ext_st, hv_ext_g⟩⟩
      have hst_own :
          iprop(StopTraceInterpHCore A.view DivW onStop' (some H) tr ∗ ownHorizonCore A.view DivW H) 0
            ⟨stopTraceWorldCore A.view DivW stNew,
              ⟨Iris.UORA.unit_valid.validN, ⟨hv_stNew, Iris.UORA.unit_valid.validN⟩⟩⟩ := by
        have hop_eq :
            iprop(StopTraceInterpHCore A.view DivW onStop' (some H) tr ∗ ownHorizonCore A.view DivW H) =
              UPred.ownM (stopTraceWorldCore A.view DivW stNew) := by
          unfold StopTraceInterpHCore ownHorizonCore stNew
          rw [← (UPred.ownM_op _ _).to_eq, ← stopTraceWorldCore_op]
        rw [hop_eq]
        exact Iris.ORA.ordN_refl _
      have hcomb0 :
          iprop(((StopTraceInterpHCore A.view DivW onStop' (some H) tr ∗ ownHorizonCore A.view DivW H) ∗
            StateInterpCore A.view DivW s) ∗ (Inv ∗ Cont)) 0 ⟨w_ext, hv_ext⟩ :=
        ⟨stopTraceWorldCore A.view DivW stNew • wStateClean, wIC, Iris.ORA.ordN_refl _,
          ⟨stopTraceWorldCore A.view DivW stNew, wStateClean, .rfl, hst_own, hStateClean⟩, hIC⟩
      have hgoal :
          iprop(((StopTraceInterpHCore A.view DivW onStop' (some H) tr ∗ ownHorizonCore A.view DivW H) ∗
            StateInterpCore A.view DivW s) ∗ (Inv ∗ Cont)) ⊢
            (⌜SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg) onExit (addHorizonCore onStop' (some H)) tr s⌝ :
              Iris.UPred (WorldURCore A.view DivW)) := by
        have hu := (partial_loop_unroll_core A hMid hBack H).trans Iris.BI.and_elim_l
        unfold ExecAtStrictRawCore StateInterpTraceHCore at hu
        have hu1 := (((hu.trans (Iris.BI.forall_elim box)).trans
          (Iris.BI.forall_elim (some H))).trans (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim s)
        have hu2 :
            iprop((ownHorizonCore A.view DivW H ∗ Cont) ∗ Inv) ⊢
            iprop((StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW onStop' (some H) tr) -∗
              |==> ⌜SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg) onExit (addHorizonCore onStop' (some H)) tr s⌝) :=
          (pure_sep_intro_l_core ⟨hrun, hpc, hlast⟩ hu1).trans
            (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
        have hre_g :
            iprop(((StopTraceInterpHCore A.view DivW onStop' (some H) tr ∗ ownHorizonCore A.view DivW H) ∗
              StateInterpCore A.view DivW s) ∗ (Inv ∗ Cont)) ⊢
            iprop(((ownHorizonCore A.view DivW H ∗ Cont) ∗ Inv) ∗
              (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW onStop' (some H) tr)) := by
          have h1 :
              iprop(((StopTraceInterpHCore A.view DivW onStop' (some H) tr ∗ ownHorizonCore A.view DivW H) ∗
                StateInterpCore A.view DivW s) ∗ (Inv ∗ Cont)) ⊢
              iprop((StopTraceInterpHCore A.view DivW onStop' (some H) tr ∗ ownHorizonCore A.view DivW H) ∗
                ((Inv ∗ Cont) ∗ StateInterpCore A.view DivW s)) :=
            Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_symm)
          exact h1.trans (sep4_rot_core.trans
            (Iris.BI.sep_mono
              ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
              .rfl))
        exact (hre_g.trans ((Iris.BI.sep_mono hu2 .rfl).trans (Iris.BI.wand_elim .rfl))).trans
          bupd_pure_elim_core
      have hsafe : SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg) onExit (addHorizonCore onStop' (some H)) tr s :=
        hgoal 0 ⟨w_ext, hv_ext⟩ hcomb0
      rw [hbox_eq] at hsafe
      exact ⟨trivial, safeRunTraceCore_stepsN_partial A.opLaws hsafe hstop_elim hstepsK (by dsimp only [H]; omega)⟩
  refine Iris.BI.and_intro hStrict
    (Iris.BI.and_intro (execAtOomRawCore_of_stop_contra A fun onOomStop =>
      ((Iris.BI.sep_mono .rfl (sep_elim_l_core.trans sep_elim_l_core)).trans
        (stopTraceInterpOomCore_ownStopAllowed_false A.view DivW onOomStop onStop))) ?_)
  · unfold ExecAtOomPartialRawCore StateInterpTraceHOomCore ownStopAllowedCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    let onStop' := box.val
    have hre :
        iprop((((ownStopTraceCore A.view DivW (fun _ st => onStop st) ∗ Inv) ∗ Cont) ∗
          ⌜M.statusOf s = .Running ∧ A.statePc s = pc_hdr ∧ tr.getLast? = some s⌝) ∗
          (StateInterpOomCore A.view DivW true s ∗ StopTraceInterpHCore A.view DivW onStop' horizon tr)) ⊢
        iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc_hdr ∧ tr.getLast? = some s⌝ ∗
          ((StopTraceInterpHCore A.view DivW onStop' horizon tr ∗
            ownStopTraceCore A.view DivW (fun _ st => onStop st)) ∗
            ((Inv ∗ Cont) ∗ StateInterpOomCore A.view DivW true s))) := by
      have h1 :
          iprop((((ownStopTraceCore A.view DivW (fun _ st => onStop st) ∗ Inv) ∗ Cont) ∗
            ⌜M.statusOf s = .Running ∧ A.statePc s = pc_hdr ∧ tr.getLast? = some s⌝) ∗
            (StateInterpOomCore A.view DivW true s ∗ StopTraceInterpHCore A.view DivW onStop' horizon tr)) ⊢
          iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc_hdr ∧ tr.getLast? = some s⌝ ∗
            (((Inv ∗ Cont) ∗ ownStopTraceCore A.view DivW (fun _ st => onStop st)) ∗
              (StopTraceInterpHCore A.view DivW onStop' horizon tr ∗ StateInterpOomCore A.view DivW true s))) := by
        refine ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp).trans
          (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono ?_ Iris.BI.sep_symm))
        exact (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans
          (Iris.BI.sep_assoc.mp.trans
            ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr))
      exact h1.trans (Iris.BI.sep_mono .rfl
        (sep4_rot_core.trans (Iris.BI.sep_mono Iris.BI.sep_symm Iris.BI.sep_symm)))
    refine hre.trans (pure_sep_elim_l_core fun ⟨hrun, hpc, hlast⟩ => ?_)
    have hag :
        iprop(StopTraceInterpHCore A.view DivW onStop' horizon tr ∗
          ownStopTraceCore A.view DivW (fun _ st => onStop st)) ⊢
        iprop(⌜onStop' = (fun _ st => onStop st)⌝ ∗
          StopTraceInterpHCore A.view DivW onStop' horizon tr) := by
      refine (assert_pure_l_core
        (stopTraceInterpHCore_ownStopTrace_agree A.view DivW onStop' (fun _ st => onStop st) horizon tr)).trans ?_
      exact Iris.BI.sep_mono .rfl sep_elim_l_core
    refine (Iris.BI.sep_mono hag .rfl).trans (Iris.BI.sep_assoc.mp.trans ?_)
    refine pure_sep_elim_l_core fun hbox_eq => ?_
    cases horizon with
    | some H =>
      refine (Iris.BI.sep_mono
        (stopTraceInterpHCore_alloc_horizon A.view DivW (onStop := onStop') (M := H) (tr := tr)) .rfl).trans ?_
      refine Iris.BIUpdate.frame_right.trans ?_
      refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
      have hreM :
          iprop((StopTraceInterpHCore A.view DivW onStop' (some H) tr ∗ ownHorizonCore A.view DivW H) ∗
            ((Inv ∗ Cont) ∗ StateInterpOomCore A.view DivW true s)) ⊢
          iprop((((ownHorizonCore A.view DivW H ∗ Cont) ∗ Inv) ∗
            ⌜M.statusOf s = .Running ∧ A.statePc s = pc_hdr ∧ tr.getLast? = some s⌝) ∗
            (StateInterpOomCore A.view DivW true s ∗ StopTraceInterpHCore A.view DivW onStop' (some H) tr)) := by
        have hswap :
            iprop((StopTraceInterpHCore A.view DivW onStop' (some H) tr ∗ ownHorizonCore A.view DivW H) ∗
              ((Inv ∗ Cont) ∗ StateInterpOomCore A.view DivW true s)) ⊢
            iprop(((ownHorizonCore A.view DivW H ∗ Cont) ∗ Inv) ∗
              (StateInterpOomCore A.view DivW true s ∗ StopTraceInterpHCore A.view DivW onStop' (some H) tr)) :=
          sep4_rot_core.trans
            (Iris.BI.sep_mono
              ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
              .rfl)
        exact hswap.trans
          (Iris.BI.sep_mono ((pure_sep_intro_l_core ⟨hrun, hpc, hlast⟩ .rfl).trans Iris.BI.sep_symm) .rfl)
      refine hreM.trans ?_
      have hu := (partial_loop_unroll_core A hMid hBack H).trans (Iris.BI.and_elim_r.trans Iris.BI.and_elim_r)
      unfold ExecAtOomPartialRawCore StateInterpTraceHOomCore at hu
      have hu1 := (((hu.trans (Iris.BI.forall_elim box)).trans
        (Iris.BI.forall_elim (some H))).trans (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim s)
      exact (Iris.BI.sep_mono (Iris.BI.wand_elim hu1) .rfl).trans (Iris.BI.wand_elim .rfl)
    | none =>
      refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
      intro n ⟨w, hv⟩ hsat
      have hv0 : ✓{0} w := Iris.ORA.validN_of_le (Nat.zero_le n) hv
      have hsat0 :
          iprop(StopTraceInterpHCore A.view DivW onStop' none tr ∗
            ((Inv ∗ Cont) ∗ StateInterpOomCore A.view DivW true s)) 0 ⟨w, hv0⟩ :=
        Iris.UPred.mono _ hsat (Iris.ORA.ordN_refl w) (Nat.zero_le n)
      refine SafeRunTraceOomCore.stop hrun (Or.inl (Or.inr ?_))
      intro sf hsteps
      obtain ⟨K, hstepsK⟩ := stepsRelCore_to_stepsN hsteps
      let H : Nat := tr.length + K + 1
      rcases hsat0 with ⟨wTr, wICS, hdw, hincTr_ord, hICS⟩
      rcases hICS with ⟨wIC, wState, hdwICS, hIC, hState⟩
      obtain ⟨rTr, hincTr⟩ := Iris.OrdIncN.ordN_incN hincTr_ord
      have hv_sub : ✓{0} (wTr • (wIC • wState)) :=
        Iris.ORA.validN_of_ordN
          ((Iris.ORA.op_monoN_right_ord wTr hdwICS).trans hdw) hv0
      have hwTr_eq : wTr = stopTraceWorldCore A.view DivW (authStopTraceHCore onStop' none tr) • rTr :=
        Iris.OFE.Discrete.discrete_0 hincTr
      have hv_st_tot : ✓{0} (Iris.ORA.op (authStopTraceHCore (DivW := DivW) onStop' none tr) wIC.2.1) := by
        have hv_all : ✓{0} (Iris.ORA.op (authStopTraceHCore (DivW := DivW) onStop' none tr)
            (Iris.ORA.op rTr.2.1 (Iris.ORA.op wIC.2.1 wState.2.1))) := by
          have h := hv_sub.2.1
          rw [hwTr_eq] at h
          change ✓{0} ((authStopTraceHCore onStop' none tr • rTr.2.1) • (wIC.2.1 • wState.2.1)) at h
          rwa [← Iris.ORA.assoc] at h
        have hperm :
            Iris.ORA.op (authStopTraceHCore (DivW := DivW) onStop' none tr)
              (Iris.ORA.op rTr.2.1 (Iris.ORA.op wIC.2.1 wState.2.1)) =
            Iris.ORA.op (Iris.ORA.op (authStopTraceHCore (DivW := DivW) onStop' none tr) wIC.2.1)
              (Iris.ORA.op rTr.2.1 wState.2.1) := by
          rw [Iris.ORA.comm (x := rTr.2.1) (y := wIC.2.1 • wState.2.1),
              ← Iris.ORA.assoc (x := wIC.2.1),
              Iris.ORA.assoc (x := authStopTraceHCore (DivW := DivW) onStop' none tr),
              Iris.ORA.comm (x := wState.2.1) (y := rTr.2.1)]
        exact Iris.ORA.validN_op_left (hperm ▸ hv_all)
      rcases hwIC_st : wIC.2.1 with ⟨stAuth, stFrag⟩
      have hstAuth_none : stAuth = none := by
        cases stAuth with
        | none => rfl
        | some pa =>
          rcases pa with ⟨dq, _⟩
          rw [hwIC_st] at hv_st_tot
          dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op,
            authStopTraceHCore, authStopTraceEffCore, Iris.optionOp] at hv_st_tot
          exact False.elim (dfrac_not_validN_own_one_op_core dq hv_st_tot.1)
      subst hstAuth_none
      have hrel_ic : StopTraceViewRelCore M.State DivW 0
          (DiscreteVal.mk (((Sum.inl onStop', none), tr), (false, ({} : EffAuthCore DivW)))) stFrag := by
        rw [hwIC_st] at hv_st_tot
        exact (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore M.State DivW) (n := 0)).mp hv_st_tot
      have hhor_none : stFrag.1.1.2 = none := by
        cases hh : stFrag.1.1.2 with
        | none => rfl
        | some ag =>
          obtain ⟨_, hsome, _⟩ := hrel_ic.2.1 ag hh
          exact nomatch hsome
      let stNew : StopTraceURCore M.State DivW :=
        Iris.ORA.op (authStopTraceHCore onStop' (some H) tr) (fragHorizonCore H)
      let wStateClean : WorldURCore A.view DivW := stripStopCore A.view DivW wState
      have hv_state : ✓{0} wState := by
        have hv_ics : ✓{0} (wIC • wState) :=
          Iris.ORA.validN_op_left (Iris.ORA.comm (x := wTr) ▸ hv_sub)
        exact Iris.ORA.validN_op_left (Iris.ORA.comm (x := wIC) ▸ hv_ics)
      have hStateClean : StateInterpOomCore A.view DivW true s 0
          ⟨wStateClean, stripStopCore_validN A.view DivW hv_state⟩ :=
        noStopUPredCore_stateInterpOom A.view DivW true s 0 wState hv_state hState
      let w_ext : WorldURCore A.view DivW := (stopTraceWorldCore A.view DivW stNew • wStateClean) • wIC
      have hv_stNew : ✓{0} stNew := by
        refine (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore M.State DivW) (n := 0)).mpr ⟨?_, ?_, ?_, EffFragCore.isErasedOnly_unit⟩
        · intro _ h; exact nomatch h
        · intro ag hag; injection hag with heq; subst heq; exact ⟨H, rfl, .rfl⟩
        · intro _ _ h; exact nomatch h
      have hv_ext_m : ✓{0} w_ext.1 := by
        have hm_eq : w_ext.1 = wState.1 • wIC.1 := by
          change ((Iris.UORA.unit : MachineURCore A.view) • wState.1) • wIC.1 = wState.1 • wIC.1
          rw [Iris.UORA.unit_left_id]
        rw [hm_eq]
        have h : ✓{0} (wTr.1 • (wIC.1 • wState.1)) := hv_sub.1
        have hperm : wTr.1 • (wIC.1 • wState.1) = (wState.1 • wIC.1) • wTr.1 := by
          rw [Iris.ORA.comm (x := wTr.1), Iris.ORA.comm (x := wIC.1)]
        exact Iris.ORA.validN_op_left (hperm ▸ h)
      have hv_ext_g : ✓{0} w_ext.2.2 := by
        have hg_eq : w_ext.2.2 = wState.2.2 • wIC.2.2 := by
          change ((Iris.UORA.unit : GhostUR) • wState.2.2) • wIC.2.2 = wState.2.2 • wIC.2.2
          rw [Iris.UORA.unit_left_id]
        rw [hg_eq]
        have h : ✓{0} (wTr.2.2 • (wIC.2.2 • wState.2.2)) := hv_sub.2.2
        have hperm : wTr.2.2 • (wIC.2.2 • wState.2.2) = (wState.2.2 • wIC.2.2) • wTr.2.2 := by
          rw [Iris.ORA.comm (x := wTr.2.2), Iris.ORA.comm (x := wIC.2.2)]
        exact Iris.ORA.validN_op_left (hperm ▸ h)
      have hv_ext_st : ✓{0} w_ext.2.1 := by
        have hst_eq : w_ext.2.1 =
            Iris.ORA.op (authStopTraceHCore onStop' (some H) tr)
              (◯V (((((none, some (Iris.toAgree ⟨H⟩)), fun _ => none), {}) : StopTraceFragURCore M.State DivW) • stFrag)) := by
          change ((authStopTraceHCore onStop' (some H) tr • fragHorizonCore H) •
            (Iris.UORA.unit : StopTraceURCore M.State DivW)) • wIC.2.1 = _
          rw [Iris.ORA.comm (x := authStopTraceHCore onStop' (some H) tr • fragHorizonCore H),
              Iris.UORA.unit_left_id, hwIC_st, ← Iris.ORA.assoc]
          rfl
        rw [hst_eq]
        refine (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore M.State DivW) (n := 0)).mpr ⟨?_, ?_, ?_, ?_⟩
        · intro ag hag; exact hrel_ic.1 ag hag
        · intro ag hag
          have hag' : some (Iris.toAgree (DiscreteVal.mk H)) = some ag := by
            change (some (Iris.toAgree (DiscreteVal.mk H)) • stFrag.1.1.2) = some ag at hag
            rw [hhor_none] at hag; exact hag
          injection hag' with heq; subst heq; exact ⟨H, rfl, .rfl⟩
        · intro idx ag hag; exact hrel_ic.2.2.1 idx ag hag
        · have hfr2 : stFrag.2.isErasedOnly := hrel_ic.2.2.2
          change (({} : EffFragCore DivW) • stFrag.2).isErasedOnly
          exact EffFragCore.isErasedOnly_op EffFragCore.isErasedOnly_unit hfr2
      have hv_ext : ✓{0} w_ext := ⟨hv_ext_m, ⟨hv_ext_st, hv_ext_g⟩⟩
      have hst_own :
          iprop(StopTraceInterpHCore A.view DivW onStop' (some H) tr ∗ ownHorizonCore A.view DivW H) 0
            ⟨stopTraceWorldCore A.view DivW stNew,
              ⟨Iris.UORA.unit_valid.validN, ⟨hv_stNew, Iris.UORA.unit_valid.validN⟩⟩⟩ := by
        have hop_eq :
            iprop(StopTraceInterpHCore A.view DivW onStop' (some H) tr ∗ ownHorizonCore A.view DivW H) =
              UPred.ownM (stopTraceWorldCore A.view DivW stNew) := by
          unfold StopTraceInterpHCore ownHorizonCore stNew
          rw [← (UPred.ownM_op _ _).to_eq, ← stopTraceWorldCore_op]
        rw [hop_eq]
        exact Iris.ORA.ordN_refl _
      have hcomb0 :
          iprop(((StopTraceInterpHCore A.view DivW onStop' (some H) tr ∗ ownHorizonCore A.view DivW H) ∗
            StateInterpOomCore A.view DivW true s) ∗ (Inv ∗ Cont)) 0 ⟨w_ext, hv_ext⟩ :=
        ⟨stopTraceWorldCore A.view DivW stNew • wStateClean, wIC, Iris.ORA.ordN_refl _,
          ⟨stopTraceWorldCore A.view DivW stNew, wStateClean, .rfl, hst_own, hStateClean⟩, hIC⟩
      have hgoal :
          iprop(((StopTraceInterpHCore A.view DivW onStop' (some H) tr ∗ ownHorizonCore A.view DivW H) ∗
            StateInterpOomCore A.view DivW true s) ∗ (Inv ∗ Cont)) ⊢
            (⌜SafeRunTraceOomCore M.statusOf M.osOf (M.Step M.defaultProg) onExit
              (addHorizonCore (oomRelaxStopCore M.statusOf M.osOf (M.Step M.defaultProg) onExit onStop') (some H)) tr s⌝ :
              Iris.UPred (WorldURCore A.view DivW)) := by
        have hu := (partial_loop_unroll_core A hMid hBack H).trans (Iris.BI.and_elim_r.trans Iris.BI.and_elim_r)
        unfold ExecAtOomPartialRawCore StateInterpTraceHOomCore at hu
        have hu1 := (((hu.trans (Iris.BI.forall_elim box)).trans
          (Iris.BI.forall_elim (some H))).trans (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim s)
        have hu2 :
            iprop((ownHorizonCore A.view DivW H ∗ Cont) ∗ Inv) ⊢
            iprop((StateInterpOomCore A.view DivW true s ∗ StopTraceInterpHCore A.view DivW onStop' (some H) tr) -∗
              |==> ⌜SafeRunTraceOomCore M.statusOf M.osOf (M.Step M.defaultProg) onExit
                (addHorizonCore (oomRelaxStopCore M.statusOf M.osOf (M.Step M.defaultProg) onExit onStop') (some H)) tr s⌝) :=
          (pure_sep_intro_l_core ⟨hrun, hpc, hlast⟩ hu1).trans
            (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
        have hre_g :
            iprop(((StopTraceInterpHCore A.view DivW onStop' (some H) tr ∗ ownHorizonCore A.view DivW H) ∗
              StateInterpOomCore A.view DivW true s) ∗ (Inv ∗ Cont)) ⊢
            iprop(((ownHorizonCore A.view DivW H ∗ Cont) ∗ Inv) ∗
              (StateInterpOomCore A.view DivW true s ∗ StopTraceInterpHCore A.view DivW onStop' (some H) tr)) := by
          have h1 :
              iprop(((StopTraceInterpHCore A.view DivW onStop' (some H) tr ∗ ownHorizonCore A.view DivW H) ∗
                StateInterpOomCore A.view DivW true s) ∗ (Inv ∗ Cont)) ⊢
              iprop((StopTraceInterpHCore A.view DivW onStop' (some H) tr ∗ ownHorizonCore A.view DivW H) ∗
                ((Inv ∗ Cont) ∗ StateInterpOomCore A.view DivW true s)) :=
            Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_symm)
          exact h1.trans (sep4_rot_core.trans
            (Iris.BI.sep_mono
              ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
              .rfl))
        exact (hre_g.trans ((Iris.BI.sep_mono hu2 .rfl).trans (Iris.BI.wand_elim .rfl))).trans
          bupd_pure_elim_core
      have hsafe : SafeRunTraceOomCore M.statusOf M.osOf (M.Step M.defaultProg) onExit
          (addHorizonCore (oomRelaxStopCore M.statusOf M.osOf (M.Step M.defaultProg) onExit onStop') (some H)) tr s :=
        hgoal 0 ⟨w_ext, hv_ext⟩ hcomb0
      rw [hbox_eq] at hsafe
      exact safeRunTraceOomCore_stepsN_partial A.opLaws hsafe
        (fun _ u hrun_u hon => PartialOomRunCore.of_processPartialRunsTo A.opLaws (hstop_elim u hrun_u hon))
        hstepsK (by dsimp only [H]; omega)

/-- Single-midpoint partial-correctness loop rule (`pc_hdr ↔ pc_mid`, `pc_mid ≠ pc_hdr`) under
    `ownStopAllowedCore onStop`. -/
theorem reachesRawCore_partial_loop_here {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop} {onStop : M.State → Prop}
    {pc_hdr pc_mid : BitVec 64}
    {Inv Mid : Iris.UPred (WorldURCore A.view DivW)}
    {post : BitVec 64 → Iris.UPred (WorldURCore A.view DivW)}
    (hne : pc_mid ≠ pc_hdr)
    (hMid : ReachesRawCore A onExit pc_hdr Inv
      (fun pc => iprop((⌜pc = pc_mid⌝ ∗ Mid) ∨ post pc)))
    (hBack : ReachesRawCore A onExit pc_mid Mid
      (fun pc => iprop((⌜pc = pc_hdr⌝ ∗ Inv) ∨ post pc)))
    (hstop_elim : ∀ u : M.State, M.statusOf u = .Running → onStop u →
      ProcessPartialRunsTo M M.defaultProg u onExit (fun _ => False))
    (hstop_intro : ∀ u : M.State, M.statusOf u = .Running → A.statePc u = pc_hdr →
      ProcessPartialRunsTo M M.defaultProg u onExit (fun _ => False) → onStop u) :
    ReachesRawCore A onExit pc_hdr iprop(ownStopAllowedCore A.view DivW onStop ∗ Inv) post := by
  refine reachesRawCore_partial_loop_multi A
    (Mid := fun pc => iprop(⌜pc = pc_mid⌝ ∗ Mid))
    ?_ ?_ hstop_elim hstop_intro
  · refine (Iris.BI.sep_mono .rfl (Iris.BI.forall_mono fun pc =>
      Iris.BI.wand_mono ?_ .rfl)).trans hMid
    exact Iris.BI.or_mono
      (pure_sep_elim_l_core fun hpc =>
        pure_sep_intro_l_core (hpc ▸ hne) (pure_sep_intro_l_core hpc .rfl))
      .rfl
  · intro pc' _
    refine Iris.BI.sep_assoc.mp.trans (pure_sep_elim_l_core fun hpc => ?_)
    subst hpc; exact hBack

end AtomSep
