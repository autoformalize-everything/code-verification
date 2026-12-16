/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Process.Semantics
public import ProofLib.Core.WorldCore
public import ProofLib.Core.ModelCore
public import Iris.BI.DerivedLaws

/-!
# ISA-Neutral Effect-Trace Operational Model & Adequacy (`ProofLib.Core.ModelEffectsCore`)

- **Layer / Role**: Internal engine model (`ProofLib:Core`, zero ISA-specific imports).
- **Purpose**: Factors the architecture-independent effect-traced operational model over
  `AsmCore.Effect DivW` and `WorldURCore V DivW` so concrete ISA backends supply only their
  `LinuxEffArch` witness and ISA-specific instruction/syscall effect rules:
  1. Inductive traced total-safety witness `SafeRunEffCore` and projections to
     `ProcessExitsWith`, `ProcessPartialRunsTo`, and `ProcessRunsTo`.
  2. Continuation-passing traced execution anchor `ExecAtEffRawCore`, `bupd_execAtEffRawCore`,
     and `execAtEffRawCore_mono`.
  3. Composable orthogonal channel specifications (`EffFragStepCore`, `RawSlotSpecCore`,
     `CtSlotSpecCore`, `SyscSlotSpecCore`, `MemSlotSpecCore`, `DitSlotSpecCore`,
     `EffFragStepCore.of_channels`) and exit observations (`EffExitObsRawCore`).
  4. Generic traced single-step transition rule `step_exec_eff_frag_raw_core` and fixed-PC
     continuation helper `cont_fixed_pc_eff_core`.
  5. Initial effect-channel fragment (`initEffFragCore`, `ownEffFragCore_initEffFragCore`) and
     budgeted traced adequacy (`adequacy_safeRunEff_raw_budget_core`,
     `adequacy_processRunsTo_eff_raw_budget_core`).
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep

open AsmCore AsmCore.Process

/-! ## 1. Traced Inductive Total Safety (`SafeRunEffCore`) -/

/-- Inductive total-correctness witness over a small-step relation `stepRel` accumulating
    `stepEffects s s'` along every execution branch. -/
inductive SafeRunEffCore {State Eff : Type}
    (statusOf : State → ExecStatus)
    (osOf : State → LinuxOsState)
    (stepRel : State → State → Prop)
    (stepEffects : State → State → List Eff)
    (onExit : ProcessOutcome → List Eff → Prop) :
    List Eff → State → Prop where
  | exited {eff : List Eff} {s : State} {code : BitVec 64}
      (hst : statusOf s = .Exited code)
      (hout : onExit (ProcessOutcome.ofOsState code (osOf s)) eff) :
      SafeRunEffCore statusOf osOf stepRel stepEffects onExit eff s
  | signaled {eff : List Eff} {s : State} {sig : BitVec 7}
      (hst : statusOf s = .Signaled sig)
      (hout : onExit (ProcessOutcome.ofOsSignal sig (osOf s)) eff) :
      SafeRunEffCore statusOf osOf stepRel stepEffects onExit eff s
  | step {eff : List Eff} {s : State}
      (hrun : statusOf s = .Running)
      (hprog : ∃ s', stepRel s s')
      (hnext : ∀ s', stepRel s s' →
        SafeRunEffCore statusOf osOf stepRel stepEffects onExit (eff ++ stepEffects s s') s') :
      SafeRunEffCore statusOf osOf stepRel stepEffects onExit eff s

namespace SafeRunEffCore

theorem mono {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit1 onExit2 : ProcessOutcome → List Eff → Prop}
    (himp : ∀ out tr, onExit1 out tr → onExit2 out tr) {eff : List Eff} {s : State}
    (h : SafeRunEffCore statusOf osOf stepRel stepEffects onExit1 eff s) :
    SafeRunEffCore statusOf osOf stepRel stepEffects onExit2 eff s := by
  induction h with
  | exited hst hout => exact .exited hst (himp _ _ hout)
  | signaled hst hout => exact .signaled hst (himp _ _ hout)
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem to_exits {M : Machine} (L : MachineOpLaws M)
    {onExit : ProcessOutcome → List M.Effect → Prop} {eff : List M.Effect} {s0 : M.State}
    (h : SafeRunEffCore M.statusOf M.osOf (M.Step M.defaultProg)
      (L.stepEffects M.defaultProg) onExit eff s0) :
    ∃ out tr, ProcessExitsWith M M.defaultProg s0 out tr ∧ onExit out (eff ++ tr) := by
  induction h with
  | exited hst hout =>
    exact ⟨ProcessOutcome.ofOsState _ (M.osOf _), [],
      ⟨_, L.stepsTrace_refl _, Or.inl ⟨_, hst, rfl⟩⟩, by simpa using hout⟩
  | signaled hst hout =>
    exact ⟨ProcessOutcome.ofOsSignal _ (M.osOf _), [],
      ⟨_, L.stepsTrace_refl _, Or.inr ⟨_, hst, rfl⟩⟩, by simpa using hout⟩
  | step _ hprog _ ih =>
    obtain ⟨s', hstep⟩ := hprog
    obtain ⟨out, tr, ⟨sf, hsteps, hterm⟩, hout⟩ := ih s' hstep
    refine ⟨out, _, ⟨sf, L.stepsTrace_step hstep hsteps, hterm⟩, ?_⟩
    simpa [List.append_assoc] using hout

theorem stepsTrace_inv {M : Machine} (L : MachineOpLaws M)
    {onExit : ProcessOutcome → List M.Effect → Prop}
    {eff tr : List M.Effect} {s0 s' : M.State}
    (h : SafeRunEffCore M.statusOf M.osOf (M.Step M.defaultProg)
      (L.stepEffects M.defaultProg) onExit eff s0)
    (hsteps : M.StepsTrace M.defaultProg s0 s' tr) :
    SafeRunEffCore M.statusOf M.osOf (M.Step M.defaultProg)
      (L.stepEffects M.defaultProg) onExit (eff ++ tr) s' := by
  refine L.stepsTrace_ind
    (P := fun a b tr' => ∀ eff0,
      SafeRunEffCore M.statusOf M.osOf (M.Step M.defaultProg)
        (L.stepEffects M.defaultProg) onExit eff0 a →
      SafeRunEffCore M.statusOf M.osOf (M.Step M.defaultProg)
        (L.stepEffects M.defaultProg) onExit (eff0 ++ tr') b)
    (fun _ eff0 ha => by simpa using ha)
    (fun s1 s2 _ _ h1 _ ih eff0 ha => by
      cases ha with
      | exited hst _ =>
        have hr := L.step_status_running h1; rw [hst] at hr; cases hr
      | signaled hst _ =>
        have hr := L.step_status_running h1; rw [hst] at hr; cases hr
      | step _ _ hnext =>
        have hres := ih (eff0 ++ L.stepEffects M.defaultProg s1 s2) (hnext _ h1)
        simpa [List.append_assoc] using hres)
    hsteps eff h

theorem to_processPartialRunsTo {M : Machine} (L : MachineOpLaws M)
    {onExit : ProcessOutcome → Prop}
    {tracePost : ProcessOutcome → List M.Effect → Prop} {s0 : M.State}
    (h : SafeRunEffCore M.statusOf M.osOf (M.Step M.defaultProg)
      (L.stepEffects M.defaultProg) (fun out tr => onExit out ∧ tracePost out tr) [] s0) :
    ProcessPartialRunsTo M M.defaultProg s0 onExit (fun _ => False) tracePost := by
  intro s' tr hsteps
  refine ⟨trivial, ?_⟩
  have hinv := stepsTrace_inv L h hsteps
  simp only [List.nil_append] at hinv
  cases hinv with
  | exited hst hout =>
    exact Or.inl ⟨_, Or.inl ⟨_, hst, rfl⟩, hout.1, hout.2⟩
  | signaled hst hout =>
    exact Or.inl ⟨_, Or.inr ⟨_, hst, rfl⟩, hout.1, hout.2⟩
  | step hrun hprog _ =>
    exact Or.inr (Or.inr ⟨hrun, hprog⟩)

/-- `SafeRunEffCore` implies trusted `ProcessRunsTo M M.defaultProg` with `tracePost`. -/
theorem to_processRunsTo {M : Machine} (L : MachineOpLaws M)
    {onExit : ProcessOutcome → Prop}
    {tracePost : ProcessOutcome → List M.Effect → Prop} {s0 : M.State}
    (h : SafeRunEffCore M.statusOf M.osOf (M.Step M.defaultProg)
      (L.stepEffects M.defaultProg) (fun out tr => onExit out ∧ tracePost out tr) [] s0) :
    ProcessRunsTo M M.defaultProg s0 onExit (fun _ => False) tracePost := by
  unfold ProcessRunsTo
  generalize heff : ([] : List M.Effect) = eff at h ⊢
  clear heff
  induction h with
  | exited hst hout =>
    exact L.stepReachesTrace_here (Or.inl ⟨_, Or.inl ⟨_, hst, rfl⟩, hout.1, hout.2⟩)
  | signaled hst hout =>
    exact L.stepReachesTrace_here (Or.inl ⟨_, Or.inr ⟨_, hst, rfl⟩, hout.1, hout.2⟩)
  | step hrun hprog _ ih =>
    exact L.stepReachesTrace_step hrun hprog ih

end SafeRunEffCore

/-- Stop-predicate-aware inductive traced total-safety witness over `stepRel` accumulating both
    the state trace `tr` (for stop/horizon checks) and the effect trace `eff`. -/
inductive SafeRunTraceEffCore {State Eff : Type}
    (statusOf : State → ExecStatus)
    (osOf : State → LinuxOsState)
    (stepRel : State → State → Prop)
    (stepEffects : State → State → List Eff)
    (onExit : ProcessOutcome → List Eff → Prop)
    (onStop : StopPredCore State) :
    List State → List Eff → State → Prop where
  | exited {tr : List State} {eff : List Eff} {s : State} {code : BitVec 64}
      (hst : statusOf s = .Exited code)
      (hout : onExit (ProcessOutcome.ofOsState code (osOf s)) eff) :
      SafeRunTraceEffCore statusOf osOf stepRel stepEffects onExit onStop tr eff s
  | signaled {tr : List State} {eff : List Eff} {s : State} {sig : BitVec 7}
      (hst : statusOf s = .Signaled sig)
      (hout : onExit (ProcessOutcome.ofOsSignal sig (osOf s)) eff) :
      SafeRunTraceEffCore statusOf osOf stepRel stepEffects onExit onStop tr eff s
  | stop {tr : List State} {eff : List Eff} {s : State}
      (hrun : statusOf s = .Running)
      (hstop : onStop tr s) :
      SafeRunTraceEffCore statusOf osOf stepRel stepEffects onExit onStop tr eff s
  | step {tr : List State} {eff : List Eff} {s : State}
      (hrun : statusOf s = .Running)
      (hprog : ∃ s', stepRel s s')
      (hnext : ∀ s', stepRel s s' →
        SafeRunTraceEffCore statusOf osOf stepRel stepEffects onExit onStop
          (tr ++ [s']) (eff ++ stepEffects s s') s') :
      SafeRunTraceEffCore statusOf osOf stepRel stepEffects onExit onStop tr eff s

namespace SafeRunTraceEffCore

theorem mono {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit1 onExit2 : ProcessOutcome → List Eff → Prop}
    {onStop : StopPredCore State}
    (himp : ∀ out eff, onExit1 out eff → onExit2 out eff)
    {tr : List State} {eff : List Eff} {s : State}
    (h : SafeRunTraceEffCore statusOf osOf stepRel stepEffects onExit1 onStop tr eff s) :
    SafeRunTraceEffCore statusOf osOf stepRel stepEffects onExit2 onStop tr eff s := by
  induction h with
  | exited hst hout => exact .exited hst (himp _ _ hout)
  | signaled hst hout => exact .signaled hst (himp _ _ hout)
  | stop hrun hstop => exact .stop hrun hstop
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem to_safeRunEff {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit : ProcessOutcome → List Eff → Prop} {onStop : StopPredCore State}
    (hnoStop : ∀ tr s, ¬ onStop tr s)
    {tr : List State} {eff : List Eff} {s : State}
    (h : SafeRunTraceEffCore statusOf osOf stepRel stepEffects onExit onStop tr eff s) :
    SafeRunEffCore statusOf osOf stepRel stepEffects onExit eff s := by
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | stop _ hstop => exact False.elim (hnoStop _ _ hstop)
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem to_safeRunTrace {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit : ProcessOutcome → Prop} {onStop : StopPredCore State}
    {tr : List State} {eff : List Eff} {s : State}
    (h : SafeRunTraceEffCore statusOf osOf stepRel stepEffects (fun out _ => onExit out) onStop tr eff s) :
    SafeRunTraceCore statusOf osOf stepRel onExit onStop tr s := by
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | stop hrun hstop => exact .stop hrun hstop
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem of_safeRunTrace {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit : ProcessOutcome → Prop} {onStop : StopPredCore State}
    {tr : List State} {s : State}
    (h : SafeRunTraceCore statusOf osOf stepRel onExit onStop tr s) (eff : List Eff) :
    SafeRunTraceEffCore statusOf osOf stepRel stepEffects (fun out _ => onExit out) onStop tr eff s := by
  induction h generalizing eff with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | stop hrun hstop => exact .stop hrun hstop
  | step hrun hprog _ ih => exact .step hrun hprog fun s' hs' => ih s' hs' _

end SafeRunTraceEffCore

/-- OOM-tolerant traced inductive safety predicate: like `SafeRunEffCore` without a stop
    predicate, additionally permitting `.OutOfMemory` termination. -/
inductive SafeRunEffOomCore {State Eff : Type}
    (statusOf : State → ExecStatus)
    (osOf : State → LinuxOsState)
    (stepRel : State → State → Prop)
    (stepEffects : State → State → List Eff)
    (onExit : ProcessOutcome → List Eff → Prop) : List Eff → State → Prop where
  | exited {eff : List Eff} {s : State} {code : BitVec 64} :
      statusOf s = .Exited code →
      onExit (ProcessOutcome.ofOsState code (osOf s)) eff →
      SafeRunEffOomCore statusOf osOf stepRel stepEffects onExit eff s
  | signaled {eff : List Eff} {s : State} {sig : BitVec 7} :
      statusOf s = .Signaled sig →
      onExit (ProcessOutcome.ofOsSignal sig (osOf s)) eff →
      SafeRunEffOomCore statusOf osOf stepRel stepEffects onExit eff s
  | oom {eff : List Eff} {s : State} :
      statusOf s = .OutOfMemory →
      SafeRunEffOomCore statusOf osOf stepRel stepEffects onExit eff s
  | step {eff : List Eff} {s : State} :
      statusOf s = .Running →
      (∃ s', stepRel s s') →
      (∀ s', stepRel s s' →
        SafeRunEffOomCore statusOf osOf stepRel stepEffects onExit (eff ++ stepEffects s s') s') →
      SafeRunEffOomCore statusOf osOf stepRel stepEffects onExit eff s

namespace SafeRunEffOomCore

theorem mono {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit1 onExit2 : ProcessOutcome → List Eff → Prop}
    (himp : ∀ out tr, onExit1 out tr → onExit2 out tr)
    {eff : List Eff} {s : State}
    (h : SafeRunEffOomCore statusOf osOf stepRel stepEffects onExit1 eff s) :
    SafeRunEffOomCore statusOf osOf stepRel stepEffects onExit2 eff s := by
  induction h with
  | exited hst hout => exact .exited hst (himp _ _ hout)
  | signaled hst hout => exact .signaled hst (himp _ _ hout)
  | oom hst => exact .oom hst
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem to_safeRunOom {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit : ProcessOutcome → Prop} {eff : List Eff} {s : State}
    (h : SafeRunEffOomCore statusOf osOf stepRel stepEffects (fun out _ => onExit out) eff s) :
    SafeRunOomCore statusOf osOf stepRel onExit s := by
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | oom hst => exact .oom hst
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem of_safeRunOom {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit : ProcessOutcome → Prop} {s : State}
    (h : SafeRunOomCore statusOf osOf stepRel onExit s) (eff : List Eff) :
    SafeRunEffOomCore statusOf osOf stepRel stepEffects (fun out _ => onExit out) eff s := by
  induction h generalizing eff with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | oom hst => exact .oom hst
  | step hrun hprog _ ih => exact .step hrun hprog fun s' hs' => ih s' hs' _

end SafeRunEffOomCore

/-- OOM-tolerant traced demonic safety witness parameterized by an OOM-mode stop predicate
    `onOomStop` (mirroring `SafeRunOomOrCore`). -/
inductive SafeRunEffOomOrCore {State Eff : Type}
    (statusOf : State → ExecStatus) (osOf : State → LinuxOsState)
    (stepRel : State → State → Prop) (stepEffects : State → State → List Eff)
    (onExit : ProcessOutcome → List Eff → Prop) (onOomStop : State → Prop) :
    List Eff → State → Prop where
  | exited {s : State} {code : BitVec 64} {eff : List Eff} :
      statusOf s = .Exited code →
      onExit (ProcessOutcome.ofOsState code (osOf s)) eff →
      SafeRunEffOomOrCore statusOf osOf stepRel stepEffects onExit onOomStop eff s
  | signaled {s : State} {sig : BitVec 7} {eff : List Eff} :
      statusOf s = .Signaled sig →
      onExit (ProcessOutcome.ofOsSignal sig (osOf s)) eff →
      SafeRunEffOomOrCore statusOf osOf stepRel stepEffects onExit onOomStop eff s
  | oom {s : State} {eff : List Eff} :
      statusOf s = .OutOfMemory →
      SafeRunEffOomOrCore statusOf osOf stepRel stepEffects onExit onOomStop eff s
  | stop {s : State} {eff : List Eff} :
      statusOf s = .Running →
      onOomStop s →
      SafeRunEffOomOrCore statusOf osOf stepRel stepEffects onExit onOomStop eff s
  | step {s : State} {eff : List Eff} :
      statusOf s = .Running →
      (∃ s', stepRel s s') →
      (∀ s', stepRel s s' →
        SafeRunEffOomOrCore statusOf osOf stepRel stepEffects onExit onOomStop (eff ++ stepEffects s s') s') →
      SafeRunEffOomOrCore statusOf osOf stepRel stepEffects onExit onOomStop eff s

namespace SafeRunEffOomOrCore

theorem mono {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit1 onExit2 : ProcessOutcome → List Eff → Prop} {onOomStop : State → Prop}
    (himp : ∀ out tr, onExit1 out tr → onExit2 out tr)
    {eff : List Eff} {s : State}
    (h : SafeRunEffOomOrCore statusOf osOf stepRel stepEffects onExit1 onOomStop eff s) :
    SafeRunEffOomOrCore statusOf osOf stepRel stepEffects onExit2 onOomStop eff s := by
  induction h with
  | exited hst hout => exact .exited hst (himp _ _ hout)
  | signaled hst hout => exact .signaled hst (himp _ _ hout)
  | oom hst => exact .oom hst
  | stop hrun hstop => exact .stop hrun hstop
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem to_safeRunOomOr {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit : ProcessOutcome → Prop} {onOomStop : State → Prop} {eff : List Eff} {s : State}
    (h : SafeRunEffOomOrCore statusOf osOf stepRel stepEffects (fun out _ => onExit out) onOomStop eff s) :
    SafeRunOomOrCore statusOf osOf stepRel onExit onOomStop s := by
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | oom hst => exact .oom hst
  | stop hrun hstop => exact .stop hrun hstop
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem of_safeRunOomOr {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit : ProcessOutcome → Prop} {onOomStop : State → Prop} {s : State}
    (h : SafeRunOomOrCore statusOf osOf stepRel onExit onOomStop s) (eff : List Eff) :
    SafeRunEffOomOrCore statusOf osOf stepRel stepEffects (fun out _ => onExit out) onOomStop eff s := by
  induction h generalizing eff with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | oom hst => exact .oom hst
  | stop hrun hstop => exact .stop hrun hstop
  | step hrun hprog _ ih => exact .step hrun hprog fun s' hs' => ih s' hs' _

theorem to_safeRunEffOom {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit : ProcessOutcome → List Eff → Prop} {eff : List Eff} {s : State}
    (h : SafeRunEffOomOrCore statusOf osOf stepRel stepEffects onExit (fun _ => False) eff s) :
    SafeRunEffOomCore statusOf osOf stepRel stepEffects onExit eff s := by
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | oom hst => exact .oom hst
  | stop _ hstop => exact False.elim hstop
  | step hrun hprog _ ih => exact .step hrun hprog ih

end SafeRunEffOomOrCore

/-- Reflexive-transitive closure of `stepRel` accumulating per-step effects. -/
inductive StepsTraceRelCore {State Eff : Type} (stepRel : State → State → Prop)
    (stepEffects : State → State → List Eff) : State → State → List Eff → Prop where
  | refl (s : State) : StepsTraceRelCore stepRel stepEffects s s []
  | step {s1 s2 s3 : State} {tr : List Eff} :
      stepRel s1 s2 →
      StepsTraceRelCore stepRel stepEffects s2 s3 tr →
      StepsTraceRelCore stepRel stepEffects s1 s3 (stepEffects s1 s2 ++ tr)

theorem stepsTraceRelCore_to_stepsRelCore {State Eff : Type} {stepRel : State → State → Prop}
    {stepEffects : State → State → List Eff} {s1 s2 : State} {tr : List Eff}
    (h : StepsTraceRelCore stepRel stepEffects s1 s2 tr) :
    StepsRelCore stepRel s1 s2 := by
  induction h with
  | refl s => exact .refl s
  | step h1 _ ih => exact .step h1 ih

theorem stepsRelCore_to_stepsTraceRelCore {State Eff : Type} {stepRel : State → State → Prop}
    (stepEffects : State → State → List Eff) {s1 s2 : State}
    (h : StepsRelCore stepRel s1 s2) :
    ∃ tr, StepsTraceRelCore stepRel stepEffects s1 s2 tr := by
  induction h with
  | refl s => exact ⟨[], .refl s⟩
  | step h1 _ ih =>
    obtain ⟨tr, htr⟩ := ih
    exact ⟨_, .step h1 htr⟩

/-- Partial + OOM traced safety over `stepRel` starting from accumulated effects `eff`. -/
def PartialOomRunEffCore {State Eff : Type}
    (statusOf : State → ExecStatus) (osOf : State → LinuxOsState)
    (stepRel : State → State → Prop) (stepEffects : State → State → List Eff)
    (onExit : ProcessOutcome → List Eff → Prop) (eff : List Eff) (s : State) : Prop :=
  ∀ sf tr, StepsTraceRelCore stepRel stepEffects s sf tr →
    (∃ code, statusOf sf = .Exited code ∧
      onExit (ProcessOutcome.ofOsState code (osOf sf)) (eff ++ tr)) ∨
    (∃ sig, statusOf sf = .Signaled sig ∧
      onExit (ProcessOutcome.ofOsSignal sig (osOf sf)) (eff ++ tr)) ∨
    statusOf sf = .OutOfMemory ∨
    (statusOf sf = .Running ∧ ∃ sf', stepRel sf sf')

/-- Relaxed traced stop predicate for OOM-partial mode. -/
def oomRelaxStopEffCore {State Eff : Type}
    (statusOf : State → ExecStatus) (osOf : State → LinuxOsState)
    (stepRel : State → State → Prop) (stepEffects : State → State → List Eff)
    (onExit : ProcessOutcome → List Eff → Prop) (onStop : List State → State → Prop) :
    List State → List Eff → State → Prop :=
  fun tr eff u =>
    onStop tr u ∨ PartialOomRunEffCore statusOf osOf stepRel stepEffects onExit eff u

/-- OOM-tolerant traced safety witness parameterized by an explicit history-and-effect stop
    predicate `onStop` (mirroring `SafeRunTraceOomCore`). -/
inductive SafeRunTraceEffOomCore {State Eff : Type}
    (statusOf : State → ExecStatus) (osOf : State → LinuxOsState)
    (stepRel : State → State → Prop) (stepEffects : State → State → List Eff)
    (onExit : ProcessOutcome → List Eff → Prop) (onStop : List State → List Eff → State → Prop) :
    List State → List Eff → State → Prop where
  | exited {tr : List State} {eff : List Eff} {s : State} {code : BitVec 64}
      (hst : statusOf s = .Exited code)
      (hout : onExit (ProcessOutcome.ofOsState code (osOf s)) eff) :
      SafeRunTraceEffOomCore statusOf osOf stepRel stepEffects onExit onStop tr eff s
  | signaled {tr : List State} {eff : List Eff} {s : State} {sig : BitVec 7}
      (hst : statusOf s = .Signaled sig)
      (hout : onExit (ProcessOutcome.ofOsSignal sig (osOf s)) eff) :
      SafeRunTraceEffOomCore statusOf osOf stepRel stepEffects onExit onStop tr eff s
  | oom {tr : List State} {eff : List Eff} {s : State}
      (hst : statusOf s = .OutOfMemory) :
      SafeRunTraceEffOomCore statusOf osOf stepRel stepEffects onExit onStop tr eff s
  | stop {tr : List State} {eff : List Eff} {s : State}
      (hrun : statusOf s = .Running)
      (hstop : onStop tr eff s) :
      SafeRunTraceEffOomCore statusOf osOf stepRel stepEffects onExit onStop tr eff s
  | step {tr : List State} {eff : List Eff} {s : State}
      (hrun : statusOf s = .Running)
      (hprog : ∃ s', stepRel s s')
      (hnext : ∀ s', stepRel s s' →
        SafeRunTraceEffOomCore statusOf osOf stepRel stepEffects onExit onStop
          (tr ++ [s']) (eff ++ stepEffects s s') s') :
      SafeRunTraceEffOomCore statusOf osOf stepRel stepEffects onExit onStop tr eff s

namespace SafeRunTraceEffOomCore

theorem mono {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit1 onExit2 : ProcessOutcome → List Eff → Prop}
    {onStop1 onStop2 : List State → List Eff → State → Prop}
    (himp : ∀ out tr, onExit1 out tr → onExit2 out tr)
    (hstopImp : ∀ tr eff u, onStop1 tr eff u → onStop2 tr eff u)
    {tr : List State} {eff : List Eff} {s : State}
    (h : SafeRunTraceEffOomCore statusOf osOf stepRel stepEffects onExit1 onStop1 tr eff s) :
    SafeRunTraceEffOomCore statusOf osOf stepRel stepEffects onExit2 onStop2 tr eff s := by
  induction h with
  | exited hst hout => exact .exited hst (himp _ _ hout)
  | signaled hst hout => exact .signaled hst (himp _ _ hout)
  | oom hst => exact .oom hst
  | stop hrun hstop => exact .stop hrun (hstopImp _ _ _ hstop)
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem to_safeRunTraceOom {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit : ProcessOutcome → Prop} {onStop : List State → State → Prop}
    {tr : List State} {eff : List Eff} {s : State}
    (h : SafeRunTraceEffOomCore statusOf osOf stepRel stepEffects (fun out _ => onExit out)
      (oomRelaxStopEffCore statusOf osOf stepRel stepEffects (fun out _ => onExit out) onStop)
      tr eff s) :
    SafeRunTraceOomCore statusOf osOf stepRel onExit
      (oomRelaxStopCore statusOf osOf stepRel onExit onStop) tr s := by
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | oom hst => exact .oom hst
  | stop hrun hstop =>
    refine .stop hrun ?_
    rcases hstop with hst | hpart
    · exact Or.inl hst
    · refine Or.inr fun sf hsteps => ?_
      obtain ⟨effTr, htr⟩ := stepsRelCore_to_stepsTraceRelCore stepEffects hsteps
      exact hpart sf effTr htr
  | step hrun hprog _ ih => exact .step hrun hprog ih

theorem of_safeRunTraceOom {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit : ProcessOutcome → Prop} {onStop : List State → State → Prop}
    {tr : List State} {s : State}
    (h : SafeRunTraceOomCore statusOf osOf stepRel onExit
      (oomRelaxStopCore statusOf osOf stepRel onExit onStop) tr s) (eff : List Eff) :
    SafeRunTraceEffOomCore statusOf osOf stepRel stepEffects (fun out _ => onExit out)
      (oomRelaxStopEffCore statusOf osOf stepRel stepEffects (fun out _ => onExit out) onStop)
      tr eff s := by
  induction h generalizing eff with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | oom hst => exact .oom hst
  | stop hrun hstop =>
    refine .stop hrun ?_
    rcases hstop with hst | hpart
    · exact Or.inl hst
    · exact Or.inr fun sf _ htr => hpart sf (stepsTraceRelCore_to_stepsRelCore htr)
  | step hrun hprog _ ih => exact .step hrun hprog fun s' hs' => ih s' hs' _

end SafeRunTraceEffOomCore

/-! ## 2. Traced Execution Anchor `ExecAtEffRawCore`, `EffFragStepCore`, & Generic Step Rule -/

/-- ISA-agnostic traced operational + resource-view architecture bundle over
    `AsmCore.Effect DivW` and `WorldURCore view DivW`. -/
structure LinuxEffArch (State Regs DivW : Type) where
  view : LinuxCpuView State Regs
  statePc : State → BitVec 64
  stateDit : State → Bool
  stepRel : State → State → Prop
  stepEffects : State → State → List (AsmCore.Effect DivW)

/-- Strict (budgeted, `oom := False`) traced continuation-passing execution anchor at `pc`. -/
@[expose] def ExecAtEffStrictRawCore {State Regs DivW : Type}
    (A : LinuxEffArch State Regs DivW)
    (onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop) (pc : BitVec 64) :
    Iris.UPred (WorldURCore A.view DivW) :=
  iprop(∀ (box : DiscreteVal (StopPredCore State)) (horizon : Option Nat) (tr : List State)
      (eff : List (AsmCore.Effect DivW)) (memCap : Option Nat) (s : State),
    ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ -∗
    (StateInterpCore A.view DivW s ∗
      StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon) -∗
    |==> ⌜SafeRunTraceEffCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
      onExit (addHorizonCore box.val horizon) tr eff s⌝)

/-- OOM-tolerant (`oom := True`) traced continuation-passing execution anchor at `pc`. -/
@[expose] def ExecAtEffOomRawCore {State Regs DivW : Type}
    (A : LinuxEffArch State Regs DivW)
    (onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop) (pc : BitVec 64) :
    Iris.UPred (WorldURCore A.view DivW) :=
  iprop(∀ (oomBox : DiscreteVal (State → Prop)) (eff : List (AsmCore.Effect DivW))
      (memCap : Option Nat) (s : State),
    ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc⌝ -∗
    (StateInterpOomCore A.view DivW true s ∗
      StopTraceEffInterpOomCore A.view DivW oomBox.val true eff (A.stateDit s) memCap) -∗
    |==> ⌜SafeRunEffOomOrCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
      onExit oomBox.val eff s⌝)

/-- OOM-tolerant trace-stop traced continuation-passing execution anchor at `pc`: combines
    `StateInterpOomCore true` with `StopTraceEffInterpCore` so `oomAllowed` and
    `stopAllowed` can be used simultaneously. -/
@[expose] def ExecAtEffOomPartialRawCore {State Regs DivW : Type}
    (A : LinuxEffArch State Regs DivW)
    (onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop) (pc : BitVec 64) :
    Iris.UPred (WorldURCore A.view DivW) :=
  iprop(∀ (box : DiscreteVal (StopPredCore State)) (horizon : Option Nat) (tr : List State)
      (eff : List (AsmCore.Effect DivW)) (memCap : Option Nat) (s : State),
    ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ -∗
    (StateInterpOomCore A.view DivW true s ∗
      StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon) -∗
    |==> ⌜SafeRunTraceEffOomCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
      onExit
      (oomRelaxStopEffCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects onExit
        (addHorizonCore box.val horizon))
      tr eff s⌝)

/-- Continuation-passing traced execution anchor at `pc` in `UPred (WorldURCore A.view DivW)`:
    conjunction of the strict budgeted anchor, the OOM-tolerant total anchor, and the
    OOM-tolerant trace-stop partial anchor. -/
@[expose] def ExecAtEffRawCore {State Regs DivW : Type}
    (A : LinuxEffArch State Regs DivW)
    (onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop) (pc : BitVec 64) :
    Iris.UPred (WorldURCore A.view DivW) :=
  iprop(ExecAtEffStrictRawCore A onExit pc ∧
    (ExecAtEffOomRawCore A onExit pc ∧ ExecAtEffOomPartialRawCore A onExit pc))

/-- `ExecAtEffRawCore` absorbs leading basic updates. -/
theorem bupd_execAtEffRawCore {State Regs DivW : Type} (A : LinuxEffArch State Regs DivW)
    {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop} {pc : BitVec 64} :
    (|==> ExecAtEffRawCore A onExit pc) ⊢ ExecAtEffRawCore A onExit pc := by
  let Body := ExecAtEffRawCore A onExit pc
  change (|==> Body) ⊢ ExecAtEffRawCore A onExit pc
  unfold ExecAtEffRawCore
  apply Iris.BI.and_intro
  · unfold ExecAtEffStrictRawCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun eff => ?_
    refine Iris.BI.forall_intro fun memCap => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    have h1 :
        iprop(((|==> Body) ∗ ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpCore A.view DivW s ∗
            StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon)) ⊢
        iprop(|==> ((Body ∗ ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpCore A.view DivW s ∗
            StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon))) :=
      (Iris.BI.sep_mono Iris.BIUpdate.frame_right .rfl).trans Iris.BIUpdate.frame_right
    refine h1.trans ?_
    refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
    have hb : Body ⊢ iprop(⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ -∗
        (StateInterpCore A.view DivW s ∗
          StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon) -∗
        |==> ⌜SafeRunTraceEffCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
          onExit (addHorizonCore box.val horizon) tr eff s⌝) := by
      dsimp only [Body]
      refine Iris.BI.and_elim_l.trans ?_
      unfold ExecAtEffStrictRawCore
      exact (((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
        (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim eff)).trans
        (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim s)
    refine (Iris.BI.sep_mono (Iris.BI.sep_mono hb .rfl) .rfl).trans ?_
    exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)
  · apply Iris.BI.and_intro
    · unfold ExecAtEffOomRawCore
      refine Iris.BI.forall_intro fun oomBox => ?_
      refine Iris.BI.forall_intro fun eff => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      have h1 :
          iprop(((|==> Body) ∗ ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc⌝) ∗
            (StateInterpOomCore A.view DivW true s ∗
              StopTraceEffInterpOomCore A.view DivW oomBox.val true eff (A.stateDit s) memCap)) ⊢
          iprop(|==> ((Body ∗ ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc⌝) ∗
            (StateInterpOomCore A.view DivW true s ∗
              StopTraceEffInterpOomCore A.view DivW oomBox.val true eff (A.stateDit s) memCap))) :=
        (Iris.BI.sep_mono Iris.BIUpdate.frame_right .rfl).trans Iris.BIUpdate.frame_right
      refine h1.trans ?_
      refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
      have hb : Body ⊢ iprop(⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc⌝ -∗
          (StateInterpOomCore A.view DivW true s ∗
            StopTraceEffInterpOomCore A.view DivW oomBox.val true eff (A.stateDit s) memCap) -∗
          |==> ⌜SafeRunEffOomOrCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
            onExit oomBox.val eff s⌝) := by
        dsimp only [Body]
        refine Iris.BI.and_elim_r.trans (Iris.BI.and_elim_l.trans ?_)
        unfold ExecAtEffOomRawCore
        exact (((Iris.BI.forall_elim oomBox).trans (Iris.BI.forall_elim eff)).trans
          (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim s)
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono hb .rfl) .rfl).trans ?_
      exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)
    · unfold ExecAtEffOomPartialRawCore
      refine Iris.BI.forall_intro fun box => ?_
      refine Iris.BI.forall_intro fun horizon => ?_
      refine Iris.BI.forall_intro fun tr => ?_
      refine Iris.BI.forall_intro fun eff => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      have h1 :
          iprop(((|==> Body) ∗ ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
            (StateInterpOomCore A.view DivW true s ∗
              StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon)) ⊢
          iprop(|==> ((Body ∗ ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
            (StateInterpOomCore A.view DivW true s ∗
              StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon))) :=
        (Iris.BI.sep_mono Iris.BIUpdate.frame_right .rfl).trans Iris.BIUpdate.frame_right
      refine h1.trans ?_
      refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
      have hb : Body ⊢ iprop(⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ -∗
          (StateInterpOomCore A.view DivW true s ∗
            StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon) -∗
          |==> ⌜SafeRunTraceEffOomCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
            onExit
            (oomRelaxStopEffCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects onExit
              (addHorizonCore box.val horizon))
            tr eff s⌝) := by
        dsimp only [Body]
        refine Iris.BI.and_elim_r.trans (Iris.BI.and_elim_r.trans ?_)
        unfold ExecAtEffOomPartialRawCore
        exact (((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
          (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim eff)).trans
          (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim s)
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono hb .rfl) .rfl).trans ?_
      exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)

theorem execAtEffRawCore_mono {State Regs DivW : Type} (A : LinuxEffArch State Regs DivW)
    {onExit1 onExit2 : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    (himp : ∀ out tr, onExit1 out tr → onExit2 out tr) (pc : BitVec 64) :
    ExecAtEffRawCore A onExit1 pc ⊢ ExecAtEffRawCore A onExit2 pc := by
  let Body1 := ExecAtEffRawCore A onExit1 pc
  change Body1 ⊢ ExecAtEffRawCore A onExit2 pc
  unfold ExecAtEffRawCore
  apply Iris.BI.and_intro
  · unfold ExecAtEffStrictRawCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun eff => ?_
    refine Iris.BI.forall_intro fun memCap => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    have hb1 : Body1 ⊢ iprop(⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ -∗
        (StateInterpCore A.view DivW s ∗
          StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon) -∗
        |==> ⌜SafeRunTraceEffCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
          onExit1 (addHorizonCore box.val horizon) tr eff s⌝) := by
      dsimp only [Body1]
      refine Iris.BI.and_elim_l.trans ?_
      unfold ExecAtEffStrictRawCore
      exact (((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
        (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim eff)).trans
        (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim s)
    have h1 :
        iprop((Body1 ∗ ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpCore A.view DivW s ∗
            StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon)) ⊢
        iprop(|==> ⌜SafeRunTraceEffCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
          onExit1 (addHorizonCore box.val horizon) tr eff s⌝) := by
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono hb1 .rfl) .rfl).trans ?_
      exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)
    refine h1.trans (Iris.BIUpdate.mono ?_)
    exact Iris.BI.pure_mono (SafeRunTraceEffCore.mono himp)
  · apply Iris.BI.and_intro
    · unfold ExecAtEffOomRawCore
      refine Iris.BI.forall_intro fun oomBox => ?_
      refine Iris.BI.forall_intro fun eff => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      have hb1 : Body1 ⊢ iprop(⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc⌝ -∗
          (StateInterpOomCore A.view DivW true s ∗
            StopTraceEffInterpOomCore A.view DivW oomBox.val true eff (A.stateDit s) memCap) -∗
          |==> ⌜SafeRunEffOomOrCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
            onExit1 oomBox.val eff s⌝) := by
        dsimp only [Body1]
        refine Iris.BI.and_elim_r.trans (Iris.BI.and_elim_l.trans ?_)
        unfold ExecAtEffOomRawCore
        exact (((Iris.BI.forall_elim oomBox).trans (Iris.BI.forall_elim eff)).trans
          (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim s)
      have h1 :
          iprop((Body1 ∗ ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc⌝) ∗
            (StateInterpOomCore A.view DivW true s ∗
              StopTraceEffInterpOomCore A.view DivW oomBox.val true eff (A.stateDit s) memCap)) ⊢
          iprop(|==> ⌜SafeRunEffOomOrCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
            onExit1 oomBox.val eff s⌝) := by
        refine (Iris.BI.sep_mono (Iris.BI.sep_mono hb1 .rfl) .rfl).trans ?_
        exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)
      refine h1.trans (Iris.BIUpdate.mono ?_)
      exact Iris.BI.pure_mono (SafeRunEffOomOrCore.mono himp)
    · unfold ExecAtEffOomPartialRawCore
      refine Iris.BI.forall_intro fun box => ?_
      refine Iris.BI.forall_intro fun horizon => ?_
      refine Iris.BI.forall_intro fun tr => ?_
      refine Iris.BI.forall_intro fun eff => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      have hb1 : Body1 ⊢ iprop(⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ -∗
          (StateInterpOomCore A.view DivW true s ∗
            StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon) -∗
          |==> ⌜SafeRunTraceEffOomCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
            onExit1
            (oomRelaxStopEffCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects onExit1
              (addHorizonCore box.val horizon))
            tr eff s⌝) := by
        dsimp only [Body1]
        refine Iris.BI.and_elim_r.trans (Iris.BI.and_elim_r.trans ?_)
        unfold ExecAtEffOomPartialRawCore
        exact (((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
          (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim eff)).trans
          (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim s)
      have h1 :
          iprop((Body1 ∗ ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
            (StateInterpOomCore A.view DivW true s ∗
              StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon)) ⊢
          iprop(|==> ⌜SafeRunTraceEffOomCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
            onExit1
            (oomRelaxStopEffCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects onExit1
              (addHorizonCore box.val horizon))
            tr eff s⌝) := by
        refine (Iris.BI.sep_mono (Iris.BI.sep_mono hb1 .rfl) .rfl).trans ?_
        exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)
      refine h1.trans (Iris.BIUpdate.mono ?_)
      refine Iris.BI.pure_mono (SafeRunTraceEffOomCore.mono himp ?_)
      intro tr' eff' u hst
      rcases hst with h1 | hpart
      · exact Or.inl h1
      · refine Or.inr fun sf trE htrE => ?_
        rcases hpart sf trE htrE with ⟨c, hc, ho⟩ | ⟨sg, hsg, ho⟩ | hoom | hrun
        · exact Or.inl ⟨c, hc, himp _ _ ho⟩
        · exact Or.inr (Or.inl ⟨sg, hsg, himp _ _ ho⟩)
        · exact Or.inr (Or.inr (Or.inl hoom))
        · exact Or.inr (Or.inr (Or.inr hrun))

private theorem stateInterpOomCore_materialize_uninit {State Regs DivW : Type}
    (V : LinuxCpuView State Regs) (allowOom : Bool) (s : State) (addr : BitVec 64) (len : Nat) :
    iprop(StateInterpOomCore V DivW allowOom s ∗ ownFragCore V DivW (fragPtsToUninitCore addr len)) ⊢
      |==> iprop(StateInterpOomCore V DivW allowOom s ∗
        ownFragCore V DivW (fragPtsToCore addr (.own 1)
          (List.ofFn fun i : Fin len => (V.stateMem s).read8 (addr + BitVec.ofNat 64 i.val)))) := by
  let bs : List (BitVec 8) :=
    List.ofFn fun i : Fin len => (V.stateMem s).read8 (addr + BitVec.ofNat 64 i.val)
  have hbs_len : bs.length = len := List.length_ofFn
  refine stateInterpOomCore_ownFragCore_bupd_update V DivW (allowOom := allowOom) fun bf hrel => ?_
  by_cases hlen : len ≤ 2 ^ 64
  · have hbs64 : bs.length ≤ 2 ^ 64 := by omega
    rcases hrel with ⟨hr_r, hr_tp, hr_d, hr_c, hr_a, hr_b, hr_p, hr_f, hr_fc,
                      hr_si, hr_so, hr_se, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp, hr_oom⟩
    refine ⟨hr_r, hr_tp, ?_, hr_c, hr_a, hr_b, hr_p, hr_f, hr_fc,
            hr_si, hr_so, hr_se, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp, hr_oom⟩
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
    exact hr1.2.2.1 0#64 .invalid hd0

/-- Materialize `ownFragCore (fragPtsToUninitCore addr len)` into
    `ownFragCore (fragPtsToCore addr (.own 1) bs)` on demand from `StateInterpCore`
    under traced execution (`ExecAtEffRawCore`). -/
theorem execAtEffRawCore_materialize_uninit {State Regs DivW : Type}
    (A : LinuxEffArch State Regs DivW)
    {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop} {pc : BitVec 64}
    {P : Iris.UPred (WorldURCore A.view DivW)} (addr : BitVec 64) (len : Nat)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      iprop(ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs) ∗ P) ⊢
        ExecAtEffRawCore A onExit pc) :
    iprop(ownFragCore A.view DivW (fragPtsToUninitCore addr len) ∗ P) ⊢
      ExecAtEffRawCore A onExit pc := by
  unfold ExecAtEffRawCore
  apply Iris.BI.and_intro
  · unfold ExecAtEffStrictRawCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun eff => ?_
    refine Iris.BI.forall_intro fun memCap => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    let bs : List (BitVec 8) :=
      List.ofFn fun i : Fin len => (A.view.stateMem s).read8 (addr + BitVec.ofNat 64 i.val)
    have hbs_len : bs.length = len := List.length_ofFn
    have hupd0 := stateInterpOomCore_materialize_uninit (DivW := DivW) A.view false s addr len
    let SInterp : Iris.UPred (WorldURCore A.view DivW) :=
      iprop(StateInterpCore A.view DivW s ∗
        StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon)
    have hupd :
        iprop(SInterp ∗ ownFragCore A.view DivW (fragPtsToUninitCore addr len)) ⊢
          |==> iprop(SInterp ∗ ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs)) := by
      dsimp only [SInterp]
      have hin :
          iprop((StateInterpCore A.view DivW s ∗
              StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon) ∗
            ownFragCore A.view DivW (fragPtsToUninitCore addr len)) ⊢
          iprop((StateInterpCore A.view DivW s ∗ ownFragCore A.view DivW (fragPtsToUninitCore addr len)) ∗
            StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon) :=
        Iris.BI.sep_assoc.mp.trans
          ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
      have hout :
          iprop((StateInterpCore A.view DivW s ∗ ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs)) ∗
            StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon) ⊢
          iprop((StateInterpCore A.view DivW s ∗
              StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon) ∗
            ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs)) :=
        Iris.BI.sep_assoc.mp.trans
          ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
      exact hin.trans (((Iris.BI.sep_mono hupd0 .rfl).trans Iris.BIUpdate.frame_right).trans
        (Iris.BIUpdate.mono hout))
    let R0 : Iris.UPred (WorldURCore A.view DivW) :=
      iprop(P ∗ ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝)
    have hpre :
        iprop(((ownFragCore A.view DivW (fragPtsToUninitCore addr len) ∗ P) ∗
          ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          SInterp) ⊢
        iprop((SInterp ∗ ownFragCore A.view DivW (fragPtsToUninitCore addr len)) ∗ R0) := by
      refine (Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl).trans ?_
      exact Iris.BI.sep_symm.trans Iris.BI.sep_assoc.mpr
    have hpost :
        iprop((SInterp ∗ ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs)) ∗ R0) ⊢
        iprop(((ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs) ∗ P) ∗
          ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          SInterp) := by
      refine (Iris.BI.sep_assoc.mp.trans Iris.BI.sep_symm).trans ?_
      exact Iris.BI.sep_mono Iris.BI.sep_assoc.mpr .rfl
    refine hpre.trans ?_
    refine ((Iris.BI.sep_mono hupd .rfl).trans Iris.BIUpdate.frame_right).trans ?_
    refine (Iris.BIUpdate.mono (hpost.trans ?_)).trans Iris.BIUpdate.trans
    have hs := (h bs hbs_len).trans Iris.BI.and_elim_l
    unfold ExecAtEffStrictRawCore at hs
    have hs1 := (((((hs.trans (Iris.BI.forall_elim box)).trans
      (Iris.BI.forall_elim horizon)).trans (Iris.BI.forall_elim tr)).trans
      (Iris.BI.forall_elim eff)).trans (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim s)
    exact (Iris.BI.sep_mono (Iris.BI.wand_elim hs1) .rfl).trans (Iris.BI.wand_elim .rfl)
  · apply Iris.BI.and_intro
    · unfold ExecAtEffOomRawCore
      refine Iris.BI.forall_intro fun oomBox => ?_
      refine Iris.BI.forall_intro fun eff => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      let bs : List (BitVec 8) :=
        List.ofFn fun i : Fin len => (A.view.stateMem s).read8 (addr + BitVec.ofNat 64 i.val)
      have hbs_len : bs.length = len := List.length_ofFn
      have hupd0 := stateInterpOomCore_materialize_uninit (DivW := DivW) A.view true s addr len
      let SInterp : Iris.UPred (WorldURCore A.view DivW) :=
        iprop(StateInterpOomCore A.view DivW true s ∗
          StopTraceEffInterpOomCore A.view DivW oomBox.val true eff (A.stateDit s) memCap)
      have hupd :
          iprop(SInterp ∗ ownFragCore A.view DivW (fragPtsToUninitCore addr len)) ⊢
            |==> iprop(SInterp ∗ ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs)) := by
        dsimp only [SInterp]
        have hin :
            iprop((StateInterpOomCore A.view DivW true s ∗
                StopTraceEffInterpOomCore A.view DivW oomBox.val true eff (A.stateDit s) memCap) ∗
              ownFragCore A.view DivW (fragPtsToUninitCore addr len)) ⊢
            iprop((StateInterpOomCore A.view DivW true s ∗ ownFragCore A.view DivW (fragPtsToUninitCore addr len)) ∗
              StopTraceEffInterpOomCore A.view DivW oomBox.val true eff (A.stateDit s) memCap) :=
          Iris.BI.sep_assoc.mp.trans
            ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
        have hout :
            iprop((StateInterpOomCore A.view DivW true s ∗ ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs)) ∗
              StopTraceEffInterpOomCore A.view DivW oomBox.val true eff (A.stateDit s) memCap) ⊢
            iprop((StateInterpOomCore A.view DivW true s ∗
                StopTraceEffInterpOomCore A.view DivW oomBox.val true eff (A.stateDit s) memCap) ∗
              ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs)) :=
          Iris.BI.sep_assoc.mp.trans
            ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
        exact hin.trans (((Iris.BI.sep_mono hupd0 .rfl).trans Iris.BIUpdate.frame_right).trans
          (Iris.BIUpdate.mono hout))
      let R0 : Iris.UPred (WorldURCore A.view DivW) :=
        iprop(P ∗ ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc⌝)
      have hpre :
          iprop(((ownFragCore A.view DivW (fragPtsToUninitCore addr len) ∗ P) ∗
            ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc⌝) ∗
            SInterp) ⊢
          iprop((SInterp ∗ ownFragCore A.view DivW (fragPtsToUninitCore addr len)) ∗ R0) := by
        refine (Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl).trans ?_
        exact Iris.BI.sep_symm.trans Iris.BI.sep_assoc.mpr
      have hpost :
          iprop((SInterp ∗ ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs)) ∗ R0) ⊢
          iprop(((ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs) ∗ P) ∗
            ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc⌝) ∗
            SInterp) := by
        refine (Iris.BI.sep_assoc.mp.trans Iris.BI.sep_symm).trans ?_
        exact Iris.BI.sep_mono Iris.BI.sep_assoc.mpr .rfl
      refine hpre.trans ?_
      refine ((Iris.BI.sep_mono hupd .rfl).trans Iris.BIUpdate.frame_right).trans ?_
      refine (Iris.BIUpdate.mono (hpost.trans ?_)).trans Iris.BIUpdate.trans
      have hs := (h bs hbs_len).trans (Iris.BI.and_elim_r.trans Iris.BI.and_elim_l)
      unfold ExecAtEffOomRawCore at hs
      have hs1 := (((hs.trans (Iris.BI.forall_elim oomBox)).trans (Iris.BI.forall_elim eff)).trans
        (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim s)
      exact (Iris.BI.sep_mono (Iris.BI.wand_elim hs1) .rfl).trans (Iris.BI.wand_elim .rfl)
    · unfold ExecAtEffOomPartialRawCore
      refine Iris.BI.forall_intro fun box => ?_
      refine Iris.BI.forall_intro fun horizon => ?_
      refine Iris.BI.forall_intro fun tr => ?_
      refine Iris.BI.forall_intro fun eff => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      let bs : List (BitVec 8) :=
        List.ofFn fun i : Fin len => (A.view.stateMem s).read8 (addr + BitVec.ofNat 64 i.val)
      have hbs_len : bs.length = len := List.length_ofFn
      have hupd0 := stateInterpOomCore_materialize_uninit (DivW := DivW) A.view true s addr len
      let SInterp : Iris.UPred (WorldURCore A.view DivW) :=
        iprop(StateInterpOomCore A.view DivW true s ∗
          StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon)
      have hupd :
          iprop(SInterp ∗ ownFragCore A.view DivW (fragPtsToUninitCore addr len)) ⊢
            |==> iprop(SInterp ∗ ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs)) := by
        dsimp only [SInterp]
        have hin :
            iprop((StateInterpOomCore A.view DivW true s ∗
                StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon) ∗
              ownFragCore A.view DivW (fragPtsToUninitCore addr len)) ⊢
            iprop((StateInterpOomCore A.view DivW true s ∗ ownFragCore A.view DivW (fragPtsToUninitCore addr len)) ∗
              StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon) :=
          Iris.BI.sep_assoc.mp.trans
            ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
        have hout :
            iprop((StateInterpOomCore A.view DivW true s ∗ ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs)) ∗
              StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon) ⊢
            iprop((StateInterpOomCore A.view DivW true s ∗
                StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon) ∗
              ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs)) :=
          Iris.BI.sep_assoc.mp.trans
            ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
        exact hin.trans (((Iris.BI.sep_mono hupd0 .rfl).trans Iris.BIUpdate.frame_right).trans
          (Iris.BIUpdate.mono hout))
      let R0 : Iris.UPred (WorldURCore A.view DivW) :=
        iprop(P ∗ ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝)
      have hpre :
          iprop(((ownFragCore A.view DivW (fragPtsToUninitCore addr len) ∗ P) ∗
            ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
            SInterp) ⊢
          iprop((SInterp ∗ ownFragCore A.view DivW (fragPtsToUninitCore addr len)) ∗ R0) := by
        refine (Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl).trans ?_
        exact Iris.BI.sep_symm.trans Iris.BI.sep_assoc.mpr
      have hpost :
          iprop((SInterp ∗ ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs)) ∗ R0) ⊢
          iprop(((ownFragCore A.view DivW (fragPtsToCore addr (.own 1) bs) ∗ P) ∗
            ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
            SInterp) := by
        refine (Iris.BI.sep_assoc.mp.trans Iris.BI.sep_symm).trans ?_
        exact Iris.BI.sep_mono Iris.BI.sep_assoc.mpr .rfl
      refine hpre.trans ?_
      refine ((Iris.BI.sep_mono hupd .rfl).trans Iris.BIUpdate.frame_right).trans ?_
      refine (Iris.BIUpdate.mono (hpost.trans ?_)).trans Iris.BIUpdate.trans
      have hs := (h bs hbs_len).trans (Iris.BI.and_elim_r.trans Iris.BI.and_elim_r)
      unfold ExecAtEffOomPartialRawCore at hs
      have hs1 := (((((hs.trans (Iris.BI.forall_elim box)).trans
        (Iris.BI.forall_elim horizon)).trans (Iris.BI.forall_elim tr)).trans
        (Iris.BI.forall_elim eff)).trans (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim s)
      exact (Iris.BI.sep_mono (Iris.BI.wand_elim hs1) .rfl).trans (Iris.BI.wand_elim .rfl)

/-! ### Composable Channel Specifications (`EffFragStepCore` & `EffExitObsRawCore`) -/

/-- Frame-preserving channel transition specification for one traced step emitting `delta`
    satisfying `Pdelta`, with timing-mode flag constrained by `Pdit` and updated by `ditNext`. -/
structure EffFragStepCore {DivW : Type} (Pdelta : List (AsmCore.Effect DivW) → Prop)
    (Pdit : Bool → Prop) (ditNext : Bool → Bool) (fPre fPost : EffFragCore DivW) : Prop where
  dit_ok : ∀ a : EffAuthCore DivW, EffFragRelCore a fPre → Pdit a.dit
  upd : ∀ (eff delta : List (AsmCore.Effect DivW)) (d : Bool) (memCap : Option Nat)
      (bf : EffFragCore DivW),
    Pdelta delta →
    EffFragRelCore ⟨eff, d, memCap⟩ (fPre • bf) →
    EffFragRelCore ⟨eff ++ delta, ditNext d, memCap⟩ (fPost • bf)

/-- Per-channel raw-effect slot transition. -/
inductive RawSlotSpecCore {DivW : Type} (Pdelta : List (AsmCore.Effect DivW) → Prop) :
    TrackSlot (List (AsmCore.Effect DivW)) → TrackSlot (List (AsmCore.Effect DivW)) → Prop where
  | own (eff delta : List (AsmCore.Effect DivW)) (h : ∀ d, Pdelta d → d = delta) :
      RawSlotSpecCore Pdelta (.own eff) (.own (eff ++ delta))
  | ignored : RawSlotSpecCore Pdelta .ignored .ignored

/-- Per-channel constant-time trace slot transition. -/
inductive CtSlotSpecCore {DivW : Type} (Pdelta : List (AsmCore.Effect DivW) → Prop) :
    TrackSlot (List (AsmCore.Effect DivW)) → TrackSlot (List (AsmCore.Effect DivW)) → Prop where
  | own (ct ctD : List (AsmCore.Effect DivW)) (h : ∀ d, Pdelta d → ctTrace? d = some ctD) :
      CtSlotSpecCore Pdelta (.own ct) (.own (ct ++ ctD))
  | ignored : CtSlotSpecCore Pdelta .ignored .ignored

/-- Per-channel external syscall-trace slot transition. -/
inductive SyscSlotSpecCore {DivW : Type} (Pdelta : List (AsmCore.Effect DivW) → Prop) :
    TrackSlot (List SyscallEvent) → TrackSlot (List SyscallEvent) → Prop where
  | own (st stD : List SyscallEvent) (h : ∀ d, Pdelta d → syscallTrace d = stD) :
      SyscSlotSpecCore Pdelta (.own st) (.own (st ++ stD))
  | ignored : SyscSlotSpecCore Pdelta .ignored .ignored
  | unchanged (h : ∀ d, Pdelta d → syscallTrace d = []) :
      SyscSlotSpecCore Pdelta .none .none

/-- Per-channel memory-access credit/spent transition. -/
inductive MemSlotSpecCore {DivW : Type} (Pdelta : List (AsmCore.Effect DivW) → Prop) :
    MemCredit → NatAdd → MemCredit → NatAdd → Prop where
  | spend (k : Nat) (h : ∀ d, Pdelta d → memAccessBytes d = k) :
      MemSlotSpecCore Pdelta (.finite k) ⟨0⟩ (.finite 0) ⟨k⟩
  | spendLe (k : Nat) (h : ∀ d, Pdelta d → memAccessBytes d ≤ k) :
      MemSlotSpecCore Pdelta (.finite k) ⟨0⟩ (.finite 0) ⟨0⟩
  | unbounded :
      MemSlotSpecCore Pdelta .unbounded ⟨0⟩ .unbounded ⟨0⟩
  | zero (h : ∀ d, Pdelta d → memAccessBytes d = 0) :
      MemSlotSpecCore Pdelta (.finite 0) ⟨0⟩ (.finite 0) ⟨0⟩

/-- Per-channel data-independent-timing flag transition. -/
inductive DitSlotSpecCore :
    (Bool → Prop) → (Bool → Bool) →
    Option (Iris.DFrac × Iris.Agree (DiscreteVal Bool)) →
    Option (Iris.DFrac × Iris.Agree (DiscreteVal Bool)) → Prop where
  | any : DitSlotSpecCore (fun _ => True) id none none
  | read (dq : Iris.DFrac) (d : Bool) :
      DitSlotSpecCore (fun x => x = d) id
        (some (dq, Iris.toAgree ⟨d⟩)) (some (dq, Iris.toAgree ⟨d⟩))
  | write (oldDit newDit : Bool) :
      DitSlotSpecCore (fun x => x = oldDit) (fun _ => newDit)
        (some (.own 1, Iris.toAgree ⟨oldDit⟩)) (some (.own 1, Iris.toAgree ⟨newDit⟩))

/-- Assemble an `EffFragStepCore` from five orthogonal per-channel specifications. -/
theorem EffFragStepCore.of_channels {DivW : Type} {Pdelta : List (AsmCore.Effect DivW) → Prop}
    {Pdit : Bool → Prop} {ditNext : Bool → Bool}
    {r1 r2 : TrackSlot (List (AsmCore.Effect DivW))}
    {c1 c2 : TrackSlot (List (AsmCore.Effect DivW))}
    {s1 s2 : TrackSlot (List SyscallEvent)}
    {mc1 mc2 : MemCredit} {ms1 ms2 : NatAdd}
    {d1 d2 : Option (Iris.DFrac × Iris.Agree (DiscreteVal Bool))}
    (hr : RawSlotSpecCore Pdelta r1 r2)
    (hc : CtSlotSpecCore Pdelta c1 c2)
    (hs : SyscSlotSpecCore Pdelta s1 s2)
    (hm : MemSlotSpecCore Pdelta mc1 ms1 mc2 ms2)
    (hd : DitSlotSpecCore Pdit ditNext d1 d2) :
    EffFragStepCore Pdelta Pdit ditNext
      { eff := r1, ct := c1, sysc := s1, dit := d1, memCred := mc1, memSpent := ms1 }
      { eff := r2, ct := c2, sysc := s2, dit := d2, memCred := mc2, memSpent := ms2 } where
  dit_ok := fun a hrel => by
    cases hd with
    | any => trivial
    | read dq d =>
      have heq : (⟨d⟩ : DiscreteVal Bool) = ⟨a.dit⟩ :=
        Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hrel.2.2.2.1.2)
      exact (congrArg DiscreteVal.val heq).symm
    | write oldDit _ =>
      have heq : (⟨oldDit⟩ : DiscreteVal Bool) = ⟨a.dit⟩ :=
        Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hrel.2.2.2.1.2)
      exact (congrArg DiscreteVal.val heq).symm
  upd := fun eff delta d memCap bf hpd hrel => by
    rcases hrel with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · cases hr with
      | own eff0 d0 heq =>
        obtain ⟨hbf, heff_eq⟩ := TrackSlot.op_own_frame_none h1
        change eff = eff0 at heff_eq
        change TrackSlot.Rel (fun e => eff ++ delta = e) (TrackSlot.own (eff0 ++ d0) • bf.eff)
        rw [hbf, heq delta hpd, heff_eq]
        exact rfl
      | ignored =>
        exact TrackSlot.op_ignored_preserved (TrackSlot.op_ignored_frame h1)
    · cases hc with
      | own ct0 ctD hct =>
        obtain ⟨hbf, hct_eq⟩ := TrackSlot.op_own_frame_none h2
        change TrackSlot.Rel (fun ct => ctTrace? (eff ++ delta) = some ct)
          (TrackSlot.own (ct0 ++ ctD) • bf.ct)
        rw [hbf]
        exact ctTrace?_append_some_world hct_eq (hct delta hpd)
      | ignored =>
        exact TrackSlot.op_ignored_preserved (TrackSlot.op_ignored_frame h2)
    · cases hs with
      | own st0 stD hsy =>
        obtain ⟨hbf, hst_eq⟩ := TrackSlot.op_own_frame_none h3
        change TrackSlot.Rel (fun st => syscallTrace (eff ++ delta) = st)
          (TrackSlot.own (st0 ++ stD) • bf.sysc)
        rw [hbf]
        change syscallTrace (eff ++ delta) = st0 ++ stD
        rw [syscallTrace_append_world, hst_eq, hsy delta hpd]
      | ignored =>
        exact TrackSlot.op_ignored_preserved (TrackSlot.op_ignored_frame h3)
      | unchanged hnil =>
        change TrackSlot.Rel (fun st => syscallTrace (eff ++ delta) = st)
          ((TrackSlot.none : TrackSlot (List SyscallEvent)) • bf.sysc)
        rw [syscallTrace_append_world, hnil delta hpd, List.append_nil]
        exact h3
    · cases hd with
      | any => exact h4
      | read _ _ => exact h4
      | write oldDit newDit =>
        obtain ⟨hbf, _⟩ := dfracAgreeOptRel_op_own_one_frame_none h4
        change DfracAgreeOptRel newDit
          (some (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk newDit)) • bf.dit)
        rw [hbf]
        exact ⟨Iris.DFrac.valid_own_one, rfl⟩
    · exact h5
    · change MemCredit.Rel (memAccessBytes (eff ++ delta)) memCap (mc2 • bf.memCred)
      rw [memAccessBytes_append_world]
      cases hm with
      | spend k hk =>
        rw [hk delta hpd]
        exact MemCredit.rel_spend h6
      | spendLe k hle =>
        have hmle := hle delta hpd
        cases memCap with
        | none => trivial
        | some B =>
          change MemCredit.Rel (memAccessBytes eff) (some B) (MemCredit.finite k • bf.memCred) at h6
          cases hbfc : bf.memCred with
          | finite f =>
            rw [hbfc] at h6
            change memAccessBytes eff + (k + f) ≤ B at h6
            change (memAccessBytes eff + memAccessBytes delta) + (0 + f) ≤ B
            omega
          | unbounded =>
            rw [hbfc] at h6
            exact False.elim h6
      | unbounded =>
        cases memCap with
        | none => trivial
        | some B =>
          change MemCredit.Rel (memAccessBytes eff) (some B) (MemCredit.unbounded • bf.memCred) at h6
          cases hbfc : bf.memCred <;> (rw [hbfc] at h6; exact False.elim h6)
      | zero hz =>
        rw [hz delta hpd, Nat.add_zero]
        exact h6
    · change (ms2 • bf.memSpent).val ≤ memAccessBytes (eff ++ delta)
      rw [memAccessBytes_append_world]
      cases hm with
      | spend k hk =>
        rw [hk delta hpd]
        change 0 + bf.memSpent.val ≤ memAccessBytes eff at h7
        change k + bf.memSpent.val ≤ memAccessBytes eff + k
        omega
      | spendLe _ _ | unbounded | zero _ =>
        change 0 + bf.memSpent.val ≤ memAccessBytes eff at h7
        change 0 + bf.memSpent.val ≤ memAccessBytes eff + memAccessBytes delta
        omega
    · intro hlock
      have her := h8 hlock
      have hpre := EffFragCore.isErasedOnly_op_left her
      have hbf := EffFragCore.isErasedOnly_op_left (by rw [Iris.ORA.comm] at her; exact her)
      have hpost : ({ eff := r2, ct := c2, sysc := s2, dit := d2, memCred := mc2, memSpent := ms2 } :
          EffFragCore DivW).isErasedOnly := by
        refine ⟨?_, ?_, ?_, ?_, rfl⟩
        · cases hr with
          | own _ _ _ => rcases hpre.1 with h | h <;> exact nomatch h
          | ignored => exact Or.inr rfl
        · cases hc with
          | own _ _ _ => rcases hpre.2.1 with h | h <;> exact nomatch h
          | ignored => exact Or.inr rfl
        · cases hs with
          | own _ _ _ => rcases hpre.2.2.1 with h | h <;> exact nomatch h
          | ignored => exact Or.inr rfl
          | unchanged _ => exact Or.inl rfl
        · cases hd with
          | any => rfl
          | read _ _ => exact nomatch hpre.2.2.2.1
          | write _ _ => exact nomatch hpre.2.2.2.1
      exact EffFragCore.isErasedOnly_op hpost hbf

/-- Frame-compatible exit observation `EffExitObsRawCore fObs Pobs`: owning `ownEffFragCore fObs`
    at termination guarantees `Pobs eff` for the accumulated effect trace `eff` prior to exit. -/
structure EffExitObsRawCore {DivW : Type} (fObs : EffFragCore DivW)
    (Pobs : List (AsmCore.Effect DivW) → Prop) : Prop where
  extract : ∀ (eff : List (AsmCore.Effect DivW)) (d : Bool) (memCap : Option Nat),
    EffFragRelCore ⟨eff, d, memCap⟩ fObs → Pobs eff

namespace EffExitObsRawCore

theorem emp {DivW : Type} : EffExitObsRawCore ({} : EffFragCore DivW) (fun _ => True) :=
  ⟨fun _ _ _ _ => trivial⟩

theorem raw {DivW : Type} (eff : List (AsmCore.Effect DivW)) :
    EffExitObsRawCore { eff := .own eff } (fun e => e = eff) :=
  ⟨fun _ _ _ hr => hr.1⟩

theorem ct {DivW : Type} (ct : List (AsmCore.Effect DivW)) :
    EffExitObsRawCore { ct := .own ct } (fun e => ctTrace? e = some ct) :=
  ⟨fun _ _ _ hr => hr.2.1⟩

theorem sysc {DivW : Type} (st : List SyscallEvent) :
    EffExitObsRawCore (DivW := DivW) { sysc := .own st } (fun e => syscallTrace e = st) :=
  ⟨fun _ _ _ hr => hr.2.2.1⟩

theorem memBound {DivW : Type} (B : Nat) :
    EffExitObsRawCore (DivW := DivW) { memCap := some (Iris.toAgree ⟨some B⟩) }
      (fun e => memAccessBytes e ≤ B) :=
  ⟨fun e _ memCap hr => by
    have hdist := hr.2.2.2.2.1 (Iris.toAgree ⟨some B⟩) rfl
    have heqCap : (⟨some B⟩ : DiscreteVal (Option Nat)) = ⟨memCap⟩ :=
      Iris.Agree.toAgree_injN hdist
    have hcap : memCap = some B := (congrArg DiscreteVal.val heqCap).symm
    subst hcap
    have hle : memAccessBytes e + 0 ≤ B := hr.2.2.2.2.2.1
    omega⟩

theorem memBoundCredits {DivW : Type} (B r : Nat) :
    EffExitObsRawCore (DivW := DivW) { memCap := some (Iris.toAgree ⟨some B⟩), memCred := .finite r }
      (fun e => memAccessBytes e + r ≤ B) :=
  ⟨fun e _ memCap hr => by
    have hdist := hr.2.2.2.2.1 (Iris.toAgree ⟨some B⟩) rfl
    have heqCap : (⟨some B⟩ : DiscreteVal (Option Nat)) = ⟨memCap⟩ :=
      Iris.Agree.toAgree_injN hdist
    have hcap : memCap = some B := (congrArg DiscreteVal.val heqCap).symm
    subst hcap
    exact hr.2.2.2.2.2.1⟩

theorem memSpent {DivW : Type} (k : Nat) :
    EffExitObsRawCore (DivW := DivW) { memSpent := ⟨k⟩ } (fun e => k ≤ memAccessBytes e) :=
  ⟨fun _ _ _ hr => hr.2.2.2.2.2.2.1⟩

theorem sep {DivW : Type} {f1 f2 : EffFragCore DivW}
    {P1 P2 : List (AsmCore.Effect DivW) → Prop}
    (h1 : EffExitObsRawCore f1 P1) (h2 : EffExitObsRawCore f2 P2) :
    EffExitObsRawCore (f1 • f2) (fun e => P1 e ∧ P2 e) :=
  ⟨fun e d cap hr =>
    ⟨h1.extract e d cap (effFragRelCore_mono hr),
     h2.extract e d cap (effFragRelCore_mono (by rw [Iris.ORA.comm]; exact hr))⟩⟩

end EffExitObsRawCore

/-- Helper lifting a fixed-`nextPc` continuation into the universal `∀ pc'` continuation form. -/
theorem cont_fixed_pc_eff_core {State Regs DivW : Type} (A : LinuxEffArch State Regs DivW)
    {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    {nextPc : BitVec 64} {R Q : Iris.UPred (WorldURCore A.view DivW)} :
    iprop((R ∗ Q) -∗ ExecAtEffRawCore A onExit nextPc) ⊢
      iprop(∀ pc' : BitVec 64, (R ∗ (⌜pc' = nextPc⌝ ∗ Q)) -∗ ExecAtEffRawCore A onExit pc') := by
  refine Iris.BI.forall_intro fun pc' => ?_
  apply Iris.BI.wand_intro
  have h1 : iprop(R ∗ (⌜pc' = nextPc⌝ ∗ Q)) ⊢ iprop(⌜pc' = nextPc⌝ ∗ (R ∗ Q)) :=
    Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp)
  refine ((Iris.BI.sep_mono .rfl h1).trans
    (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans
      Iris.BI.sep_assoc.mp))).trans (pure_sep_elim_l_core fun hpc' => ?_)
  subst hpc'
  exact Iris.BI.wand_elim .rfl

/-- Per-state core of `step_exec_eff_frag_raw_core`, allowing callers whose effect-channel step
    depends on a property of the current state `s` (e.g. `STXR` commit vs spurious failure) to
    select different `EffFragStepCore` transitions per branch. -/
theorem step_exec_eff_frag_raw_core_at {State Regs DivW : Type} (A : LinuxEffArch State Regs DivW)
    {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    {pc : BitVec 64}
    {Pdelta : List (AsmCore.Effect DivW) → Prop} {Pdit : Bool → Prop} {ditNext : Bool → Bool}
    {fPre fPost : EffFragCore DivW}
    {Pcode P : Iris.UPred (WorldURCore A.view DivW)}
    {Q : BitVec 64 → Iris.UPred (WorldURCore A.view DivW)}
    (box : DiscreteVal (StopPredCore State)) (horizon : Option Nat) (tr : List State)
    (eff0 : List (AsmCore.Effect DivW)) (memCap : Option Nat) (s : State)
    (hprog : ∀ {s : State}, A.view.stateStatus s = .Running → ∃ s', A.stepRel s s')
    (heff : EffFragStepCore Pdelta Pdit ditNext fPre fPost)
    (hstep : A.view.stateStatus s = .Running → A.statePc s = pc → Pdit (A.stateDit s) →
      ∀ s' : State, A.stepRel s s' →
        iprop(StateInterpCore A.view DivW s ∗ Pcode ∗ P) ⊢
          |==> ∃ nextPc : BitVec 64,
            iprop(⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
                   A.stateDit s' = ditNext (A.stateDit s) ∧
                   Pdelta (A.stepEffects s s')⌝ ∗
                  StateInterpCore A.view DivW s' ∗ Q nextPc)) :
    iprop(((Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗
      (∀ nextPc : BitVec 64, (ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗
        ExecAtEffRawCore A onExit nextPc)) ∗
      ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
      (StateInterpCore A.view DivW s ∗
        StopTraceEffInterpCore A.view DivW box.val tr true eff0 (A.stateDit s) memCap horizon)) ⊢
      iprop(|==> ⌜SafeRunTraceEffCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
        onExit (addHorizonCore box.val horizon) tr eff0 s⌝) := by
  let Cont : Iris.UPred (WorldURCore A.view DivW) :=
    iprop(∀ nextPc : BitVec 64, (ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗
      ExecAtEffRawCore A onExit nextPc)
  let onStop := box.val
  have hpure :
      iprop(((Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗ Cont) ∗
        ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
        (StateInterpCore A.view DivW s ∗
          StopTraceEffInterpCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon)) ⊢
      iprop(⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ ∗
        (((StateInterpCore A.view DivW s ∗ Pcode ∗ P) ∗
          (StopTraceEffInterpCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon ∗
            ownEffFragCore A.view DivW fPre)) ∗ Cont)) := by
    have h1 :
        iprop(((Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗ Cont) ∗
          ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpCore A.view DivW s ∗
            StopTraceEffInterpCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon)) ⊢
        iprop(⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ ∗
          ((Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗ Cont) ∗
            (StateInterpCore A.view DivW s ∗
              StopTraceEffInterpCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon))) :=
      (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp
    refine h1.trans (Iris.BI.sep_mono .rfl ?_)
    have hsplit :
        iprop(Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗ Cont) ⊢
        iprop(((Pcode ∗ P) ∗ ownEffFragCore A.view DivW fPre) ∗ Cont) := by
      have ha : iprop(ownEffFragCore A.view DivW fPre ∗ P ∗ Cont) ⊢
          iprop((P ∗ ownEffFragCore A.view DivW fPre) ∗ Cont) :=
        Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_symm .rfl)
      refine (Iris.BI.sep_mono .rfl ha).trans ?_
      refine Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono ?_ .rfl)
      exact Iris.BI.sep_assoc.mpr
    refine (Iris.BI.sep_mono hsplit .rfl).trans ?_
    refine Iris.BI.sep_symm.trans ?_
    refine Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono ?_ .rfl)
    refine Iris.BI.sep_assoc.mp.trans ?_
    refine (Iris.BI.sep_mono .rfl ?_).trans Iris.BI.sep_assoc.mpr
    refine Iris.BI.sep_symm.trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    exact Iris.BI.sep_mono .rfl Iris.BI.sep_symm
  refine hpure.trans (pure_sep_elim_l_core fun ⟨hrun, hpc, _⟩ => ?_)
  have hdit_agree :
      iprop(StopTraceEffInterpCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon ∗
        ownEffFragCore A.view DivW fPre) ⊢
      iprop(⌜Pdit (A.stateDit s)⌝ ∗
        (StopTraceEffInterpCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon ∗
          ownEffFragCore A.view DivW fPre)) :=
    assert_pure_l_core (stopTraceEffInterpCore_ownEffFrag_extract A.view DivW onStop tr eff0
      (A.stateDit s) memCap fPre (fun hr => heff.dit_ok ⟨eff0, A.stateDit s, memCap⟩ hr) horizon)
  refine (Iris.BI.sep_mono (Iris.BI.sep_mono .rfl hdit_agree) .rfl).trans ?_
  refine (Iris.BI.sep_mono (Iris.BI.sep_symm.trans Iris.BI.sep_assoc.mp) .rfl).trans ?_
  refine Iris.BI.sep_assoc.mp.trans (pure_sep_elim_l_core fun hdit_ok => ?_)
  refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans ?_
  refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
  intro n x hA
  refine SafeRunTraceEffCore.step hrun (hprog hrun) fun s' hmstep => ?_
  have hlast' : (tr ++ [s']).getLast? = some s' := getLast?_concat_core tr s'
  let delta := A.stepEffects s s'
  have hbranch :
      iprop(((StateInterpCore A.view DivW s ∗ Pcode ∗ P) ∗
        (StopTraceEffInterpCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon ∗
          ownEffFragCore A.view DivW fPre)) ∗ Cont) ⊢
      iprop(|==> ⌜SafeRunTraceEffCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
        onExit (addHorizonCore onStop horizon) (tr ++ [s']) (eff0 ++ delta) s'⌝) := by
    have hstep_bupd := hstep hrun hpc hdit_ok s' hmstep
    have h1 :
        iprop(((StateInterpCore A.view DivW s ∗ Pcode ∗ P) ∗
          (StopTraceEffInterpCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon ∗
            ownEffFragCore A.view DivW fPre)) ∗ Cont) ⊢
        iprop(|==> (((∃ nextPc : BitVec 64,
            ⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
             A.stateDit s' = ditNext (A.stateDit s) ∧ Pdelta delta⌝ ∗
            StateInterpCore A.view DivW s' ∗ Q nextPc) ∗
          (StopTraceEffInterpCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon ∗
            ownEffFragCore A.view DivW fPre)) ∗ Cont)) :=
      (Iris.BI.sep_mono ((Iris.BI.sep_mono hstep_bupd .rfl).trans Iris.BIUpdate.frame_right) .rfl).trans
        Iris.BIUpdate.frame_right
    refine h1.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
    refine (Iris.BI.sep_mono Iris.BI.sep_exists_right.mp .rfl).trans ?_
    refine Iris.BI.sep_exists_right.mp.trans ?_
    refine Iris.BI.exists_elim fun nextPc => ?_
    have hpull :
        iprop(((⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
                A.stateDit s' = ditNext (A.stateDit s) ∧ Pdelta delta⌝ ∗
            StateInterpCore A.view DivW s' ∗ Q nextPc) ∗
          (StopTraceEffInterpCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon ∗
            ownEffFragCore A.view DivW fPre)) ∗ Cont) ⊢
        iprop(⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
              A.stateDit s' = ditNext (A.stateDit s) ∧ Pdelta delta⌝ ∗
          (((StateInterpCore A.view DivW s' ∗ Q nextPc) ∗
            (StopTraceEffInterpCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon ∗
              ownEffFragCore A.view DivW fPre)) ∗ Cont)) :=
      (Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl).trans Iris.BI.sep_assoc.mp
    refine hpull.trans (pure_sep_elim_l_core fun ⟨hrun', hpc', hdit', hpd⟩ => ?_)
    have hst_upd :
        iprop(StopTraceEffInterpCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon ∗
          ownEffFragCore A.view DivW fPre) ⊢
        iprop(|==> (StopTraceEffInterpCore A.view DivW onStop (tr ++ [s']) true (eff0 ++ delta)
          (A.stateDit s') memCap horizon ∗ ownEffFragCore A.view DivW fPost)) := by
      rw [hdit']
      exact stopTraceEffInterpCore_step_update_general A.view DivW onStop tr eff0 delta
        (A.stateDit s) (ditNext (A.stateDit s)) memCap s' fPre fPost
        (fun bf hr => heff.upd eff0 delta (A.stateDit s) memCap bf hpd hr) horizon
    have h2 :
        iprop(((StateInterpCore A.view DivW s' ∗ Q nextPc) ∗
          (StopTraceEffInterpCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon ∗
            ownEffFragCore A.view DivW fPre)) ∗ Cont) ⊢
        iprop(|==> (((StateInterpCore A.view DivW s' ∗ Q nextPc) ∗
          (StopTraceEffInterpCore A.view DivW onStop (tr ++ [s']) true (eff0 ++ delta)
            (A.stateDit s') memCap horizon ∗ ownEffFragCore A.view DivW fPost)) ∗ Cont)) := by
      have ha :
          iprop((StateInterpCore A.view DivW s' ∗ Q nextPc) ∗
            (StopTraceEffInterpCore A.view DivW onStop tr true eff0 (A.stateDit s) memCap horizon ∗
              ownEffFragCore A.view DivW fPre)) ⊢
          iprop(|==> ((StateInterpCore A.view DivW s' ∗ Q nextPc) ∗
            (StopTraceEffInterpCore A.view DivW onStop (tr ++ [s']) true (eff0 ++ delta)
              (A.stateDit s') memCap horizon ∗ ownEffFragCore A.view DivW fPost))) :=
        (Iris.BI.sep_mono .rfl hst_upd).trans
          (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
      exact (Iris.BI.sep_mono ha .rfl).trans Iris.BIUpdate.frame_right
    refine h2.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
    have hc1 : Cont ⊢ iprop((ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗
        ExecAtEffRawCore A onExit nextPc) :=
      Iris.BI.forall_elim nextPc
    refine (Iris.BI.sep_mono .rfl hc1).trans ?_
    have hre :
        iprop(((StateInterpCore A.view DivW s' ∗ Q nextPc) ∗
          (StopTraceEffInterpCore A.view DivW onStop (tr ++ [s']) true (eff0 ++ delta)
            (A.stateDit s') memCap horizon ∗ ownEffFragCore A.view DivW fPost)) ∗
          ((ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗ ExecAtEffRawCore A onExit nextPc)) ⊢
        iprop(((ownEffFragCore A.view DivW fPost ∗ Q nextPc) ∗
            ((ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗ ExecAtEffRawCore A onExit nextPc)) ∗
          (StateInterpCore A.view DivW s' ∗
            StopTraceEffInterpCore A.view DivW onStop (tr ++ [s']) true (eff0 ++ delta)
              (A.stateDit s') memCap horizon)) := by
      have ha1 :
          iprop((StateInterpCore A.view DivW s' ∗ Q nextPc) ∗
            (StopTraceEffInterpCore A.view DivW onStop (tr ++ [s']) true (eff0 ++ delta)
              (A.stateDit s') memCap horizon ∗ ownEffFragCore A.view DivW fPost)) ⊢
          iprop((StateInterpCore A.view DivW s' ∗
              StopTraceEffInterpCore A.view DivW onStop (tr ++ [s']) true (eff0 ++ delta)
                (A.stateDit s') memCap horizon) ∗
            (ownEffFragCore A.view DivW fPost ∗ Q nextPc)) := by
        refine Iris.BI.sep_assoc.mp.trans ?_
        refine (Iris.BI.sep_mono .rfl ?_).trans Iris.BI.sep_assoc.mpr
        refine Iris.BI.sep_symm.trans ?_
        exact Iris.BI.sep_assoc.mp
      exact (Iris.BI.sep_mono ha1 .rfl).trans (Iris.BI.sep_assoc.mp.trans Iris.BI.sep_symm)
    refine hre.trans ?_
    have hq_elim :
        iprop((ownEffFragCore A.view DivW fPost ∗ Q nextPc) ∗
          ((ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗ ExecAtEffRawCore A onExit nextPc)) ⊢
        iprop((StateInterpCore A.view DivW s' ∗
            StopTraceEffInterpCore A.view DivW onStop (tr ++ [s']) true (eff0 ++ delta)
              (A.stateDit s') memCap horizon) -∗
          |==> ⌜SafeRunTraceEffCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
            onExit (addHorizonCore onStop horizon) (tr ++ [s']) (eff0 ++ delta) s'⌝) := by
      have h1 :
          iprop((ownEffFragCore A.view DivW fPost ∗ Q nextPc) ∗
            ((ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗ ExecAtEffRawCore A onExit nextPc)) ⊢
          ExecAtEffRawCore A onExit nextPc :=
        Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl)
      have h2 :
          ExecAtEffRawCore A onExit nextPc ⊢
          iprop(⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
              (tr ++ [s']).getLast? = some s'⌝ -∗
            (StateInterpCore A.view DivW s' ∗
              StopTraceEffInterpCore A.view DivW onStop (tr ++ [s']) true (eff0 ++ delta)
                (A.stateDit s') memCap horizon) -∗
            |==> ⌜SafeRunTraceEffCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
              onExit (addHorizonCore onStop horizon) (tr ++ [s']) (eff0 ++ delta) s'⌝) := by
        refine Iris.BI.and_elim_l.trans ?_
        unfold ExecAtEffStrictRawCore
        exact (((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
          (Iris.BI.forall_elim (tr ++ [s']))).trans
          (Iris.BI.forall_elim (eff0 ++ delta))).trans (Iris.BI.forall_elim memCap)).trans
          (Iris.BI.forall_elim s')
      exact (pure_sep_intro_l_core ⟨hrun', hpc', hlast'⟩ (h1.trans h2)).trans
        (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
    exact (Iris.BI.sep_mono hq_elim .rfl).trans (Iris.BI.wand_elim .rfl)
  exact (hbranch.trans bupd_pure_elim_core) n x hA

/-- OOM-mode per-state core for traced single-step transitions. -/
theorem step_exec_eff_frag_oom_core_at {State Regs DivW : Type} (A : LinuxEffArch State Regs DivW)
    {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    {pc : BitVec 64}
    {Pdelta : List (AsmCore.Effect DivW) → Prop} {Pdit : Bool → Prop} {ditNext : Bool → Bool}
    {fPre fPost : EffFragCore DivW}
    {Pcode P : Iris.UPred (WorldURCore A.view DivW)}
    {Q : BitVec 64 → Iris.UPred (WorldURCore A.view DivW)}
    (oomBox : DiscreteVal (State → Prop))
    (eff0 : List (AsmCore.Effect DivW)) (memCap : Option Nat) (s : State)
    (hprog : ∀ {s : State}, A.view.stateStatus s = .Running → ∃ s', A.stepRel s s')
    (heff : EffFragStepCore Pdelta Pdit ditNext fPre fPost)
    (hstep : A.view.stateStatus s = .Running → A.statePc s = pc → Pdit (A.stateDit s) →
      ∀ s' : State, A.stepRel s s' →
        iprop(StateInterpOomCore A.view DivW true s ∗ Pcode ∗ P) ⊢
          |==> (⌜A.view.stateStatus s' = .OutOfMemory⌝ ∨
            ∃ nextPc : BitVec 64,
              iprop(⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
                     A.stateDit s' = ditNext (A.stateDit s) ∧
                     Pdelta (A.stepEffects s s')⌝ ∗
                    StateInterpOomCore A.view DivW true s' ∗ Q nextPc))) :
    iprop(((Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗
      (∀ nextPc : BitVec 64, (ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗
        ExecAtEffRawCore A onExit nextPc)) ∗
      ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc⌝) ∗
      (StateInterpOomCore A.view DivW true s ∗
        StopTraceEffInterpOomCore A.view DivW oomBox.val true eff0 (A.stateDit s) memCap)) ⊢
      iprop(|==> ⌜SafeRunEffOomOrCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
        onExit oomBox.val eff0 s⌝) := by
  let Cont : Iris.UPred (WorldURCore A.view DivW) :=
    iprop(∀ nextPc : BitVec 64, (ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗
      ExecAtEffRawCore A onExit nextPc)
  have hpure :
      iprop(((Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗ Cont) ∗
        ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc⌝) ∗
        (StateInterpOomCore A.view DivW true s ∗
          StopTraceEffInterpOomCore A.view DivW oomBox.val true eff0 (A.stateDit s) memCap)) ⊢
      iprop(⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc⌝ ∗
        (((StateInterpOomCore A.view DivW true s ∗ Pcode ∗ P) ∗
          (StopTraceEffInterpOomCore A.view DivW oomBox.val true eff0 (A.stateDit s) memCap ∗
            ownEffFragCore A.view DivW fPre)) ∗ Cont)) := by
    have h1 :
        iprop(((Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗ Cont) ∗
          ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc⌝) ∗
          (StateInterpOomCore A.view DivW true s ∗
            StopTraceEffInterpOomCore A.view DivW oomBox.val true eff0 (A.stateDit s) memCap)) ⊢
        iprop(⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc⌝ ∗
          ((Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗ Cont) ∗
            (StateInterpOomCore A.view DivW true s ∗
              StopTraceEffInterpOomCore A.view DivW oomBox.val true eff0 (A.stateDit s) memCap))) :=
      (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp
    refine h1.trans (Iris.BI.sep_mono .rfl ?_)
    have hsplit :
        iprop(Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗ Cont) ⊢
        iprop(((Pcode ∗ P) ∗ ownEffFragCore A.view DivW fPre) ∗ Cont) := by
      have ha : iprop(ownEffFragCore A.view DivW fPre ∗ P ∗ Cont) ⊢
          iprop((P ∗ ownEffFragCore A.view DivW fPre) ∗ Cont) :=
        Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_symm .rfl)
      refine (Iris.BI.sep_mono .rfl ha).trans ?_
      refine Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono ?_ .rfl)
      exact Iris.BI.sep_assoc.mpr
    refine (Iris.BI.sep_mono hsplit .rfl).trans ?_
    refine Iris.BI.sep_symm.trans ?_
    refine Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono ?_ .rfl)
    refine Iris.BI.sep_assoc.mp.trans ?_
    refine (Iris.BI.sep_mono .rfl ?_).trans Iris.BI.sep_assoc.mpr
    refine Iris.BI.sep_symm.trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    exact Iris.BI.sep_mono .rfl Iris.BI.sep_symm
  refine hpure.trans (pure_sep_elim_l_core fun ⟨hrun, hpc⟩ => ?_)
  have hdit_agree :
      iprop(StopTraceEffInterpOomCore A.view DivW oomBox.val true eff0 (A.stateDit s) memCap ∗
        ownEffFragCore A.view DivW fPre) ⊢
      iprop(⌜Pdit (A.stateDit s)⌝ ∗
        (StopTraceEffInterpOomCore A.view DivW oomBox.val true eff0 (A.stateDit s) memCap ∗
          ownEffFragCore A.view DivW fPre)) :=
    assert_pure_l_core (stopTraceEffInterpOomCore_ownEffFrag_extract A.view DivW oomBox.val eff0
      (A.stateDit s) memCap fPre (fun hr => heff.dit_ok ⟨eff0, A.stateDit s, memCap⟩ hr))
  refine (Iris.BI.sep_mono (Iris.BI.sep_mono .rfl hdit_agree) .rfl).trans ?_
  refine (Iris.BI.sep_mono (Iris.BI.sep_symm.trans Iris.BI.sep_assoc.mp) .rfl).trans ?_
  refine Iris.BI.sep_assoc.mp.trans (pure_sep_elim_l_core fun hdit_ok => ?_)
  refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans ?_
  refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
  intro n x hA
  refine SafeRunEffOomOrCore.step hrun (hprog hrun) fun s' hmstep => ?_
  let delta := A.stepEffects s s'
  have hbranch :
      iprop(((StateInterpOomCore A.view DivW true s ∗ Pcode ∗ P) ∗
        (StopTraceEffInterpOomCore A.view DivW oomBox.val true eff0 (A.stateDit s) memCap ∗
          ownEffFragCore A.view DivW fPre)) ∗ Cont) ⊢
      iprop(|==> ⌜SafeRunEffOomOrCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
        onExit oomBox.val (eff0 ++ delta) s'⌝) := by
    have hstep_bupd := hstep hrun hpc hdit_ok s' hmstep
    have h1 :
        iprop(((StateInterpOomCore A.view DivW true s ∗ Pcode ∗ P) ∗
          (StopTraceEffInterpOomCore A.view DivW oomBox.val true eff0 (A.stateDit s) memCap ∗
            ownEffFragCore A.view DivW fPre)) ∗ Cont) ⊢
        iprop(|==> (((⌜A.view.stateStatus s' = .OutOfMemory⌝ ∨
            ∃ nextPc : BitVec 64,
              ⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
               A.stateDit s' = ditNext (A.stateDit s) ∧ Pdelta delta⌝ ∗
              StateInterpOomCore A.view DivW true s' ∗ Q nextPc) ∗
          (StopTraceEffInterpOomCore A.view DivW oomBox.val true eff0 (A.stateDit s) memCap ∗
            ownEffFragCore A.view DivW fPre)) ∗ Cont)) :=
      (Iris.BI.sep_mono ((Iris.BI.sep_mono hstep_bupd .rfl).trans Iris.BIUpdate.frame_right) .rfl).trans
        Iris.BIUpdate.frame_right
    refine h1.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
    refine (Iris.BI.sep_mono Iris.BI.sep_or_right.mp .rfl).trans ?_
    refine Iris.BI.sep_or_right.mp.trans ?_
    refine Iris.BI.or_elim ?_ ?_
    · refine (Iris.BI.sep_mono sep_elim_l_core .rfl).trans (sep_elim_l_core.trans ?_)
      exact (Iris.BI.pure_mono SafeRunEffOomOrCore.oom).trans Iris.BIUpdate.intro
    refine (Iris.BI.sep_mono Iris.BI.sep_exists_right.mp .rfl).trans ?_
    refine Iris.BI.sep_exists_right.mp.trans ?_
    refine Iris.BI.exists_elim fun nextPc => ?_
    have hpull :
        iprop(((⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
                A.stateDit s' = ditNext (A.stateDit s) ∧ Pdelta delta⌝ ∗
            StateInterpOomCore A.view DivW true s' ∗ Q nextPc) ∗
          (StopTraceEffInterpOomCore A.view DivW oomBox.val true eff0 (A.stateDit s) memCap ∗
            ownEffFragCore A.view DivW fPre)) ∗ Cont) ⊢
        iprop(⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
              A.stateDit s' = ditNext (A.stateDit s) ∧ Pdelta delta⌝ ∗
          (((StateInterpOomCore A.view DivW true s' ∗ Q nextPc) ∗
            (StopTraceEffInterpOomCore A.view DivW oomBox.val true eff0 (A.stateDit s) memCap ∗
              ownEffFragCore A.view DivW fPre)) ∗ Cont)) :=
      (Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl).trans Iris.BI.sep_assoc.mp
    refine hpull.trans (pure_sep_elim_l_core fun ⟨hrun', hpc', hdit', hpd⟩ => ?_)
    have hst_upd :
        iprop(StopTraceEffInterpOomCore A.view DivW oomBox.val true eff0 (A.stateDit s) memCap ∗
          ownEffFragCore A.view DivW fPre) ⊢
        iprop(|==> (StopTraceEffInterpOomCore A.view DivW oomBox.val true (eff0 ++ delta)
          (A.stateDit s') memCap ∗ ownEffFragCore A.view DivW fPost)) := by
      rw [hdit']
      exact stopTraceEffInterpOomCore_step_update_general A.view DivW oomBox.val eff0 delta
        (A.stateDit s) (ditNext (A.stateDit s)) memCap fPre fPost
        (fun bf hr => heff.upd eff0 delta (A.stateDit s) memCap bf hpd hr)
    have h2 :
        iprop(((StateInterpOomCore A.view DivW true s' ∗ Q nextPc) ∗
          (StopTraceEffInterpOomCore A.view DivW oomBox.val true eff0 (A.stateDit s) memCap ∗
            ownEffFragCore A.view DivW fPre)) ∗ Cont) ⊢
        iprop(|==> (((StateInterpOomCore A.view DivW true s' ∗ Q nextPc) ∗
          (StopTraceEffInterpOomCore A.view DivW oomBox.val true (eff0 ++ delta)
            (A.stateDit s') memCap ∗ ownEffFragCore A.view DivW fPost)) ∗ Cont)) := by
      have ha :
          iprop((StateInterpOomCore A.view DivW true s' ∗ Q nextPc) ∗
            (StopTraceEffInterpOomCore A.view DivW oomBox.val true eff0 (A.stateDit s) memCap ∗
              ownEffFragCore A.view DivW fPre)) ⊢
          iprop(|==> ((StateInterpOomCore A.view DivW true s' ∗ Q nextPc) ∗
            (StopTraceEffInterpOomCore A.view DivW oomBox.val true (eff0 ++ delta)
              (A.stateDit s') memCap ∗ ownEffFragCore A.view DivW fPost))) :=
        (Iris.BI.sep_mono .rfl hst_upd).trans
          (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
      exact (Iris.BI.sep_mono ha .rfl).trans Iris.BIUpdate.frame_right
    refine h2.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
    have hc1 : Cont ⊢ iprop((ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗
        ExecAtEffRawCore A onExit nextPc) :=
      Iris.BI.forall_elim nextPc
    refine (Iris.BI.sep_mono .rfl hc1).trans ?_
    have hre :
        iprop(((StateInterpOomCore A.view DivW true s' ∗ Q nextPc) ∗
          (StopTraceEffInterpOomCore A.view DivW oomBox.val true (eff0 ++ delta)
            (A.stateDit s') memCap ∗ ownEffFragCore A.view DivW fPost)) ∗
          ((ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗ ExecAtEffRawCore A onExit nextPc)) ⊢
        iprop(((ownEffFragCore A.view DivW fPost ∗ Q nextPc) ∗
            ((ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗ ExecAtEffRawCore A onExit nextPc)) ∗
          (StateInterpOomCore A.view DivW true s' ∗
            StopTraceEffInterpOomCore A.view DivW oomBox.val true (eff0 ++ delta)
              (A.stateDit s') memCap)) := by
      have ha1 :
          iprop((StateInterpOomCore A.view DivW true s' ∗ Q nextPc) ∗
            (StopTraceEffInterpOomCore A.view DivW oomBox.val true (eff0 ++ delta)
              (A.stateDit s') memCap ∗ ownEffFragCore A.view DivW fPost)) ⊢
          iprop((StateInterpOomCore A.view DivW true s' ∗
              StopTraceEffInterpOomCore A.view DivW oomBox.val true (eff0 ++ delta)
                (A.stateDit s') memCap) ∗
            (ownEffFragCore A.view DivW fPost ∗ Q nextPc)) := by
        refine Iris.BI.sep_assoc.mp.trans ?_
        refine (Iris.BI.sep_mono .rfl ?_).trans Iris.BI.sep_assoc.mpr
        refine Iris.BI.sep_symm.trans ?_
        exact Iris.BI.sep_assoc.mp
      exact (Iris.BI.sep_mono ha1 .rfl).trans (Iris.BI.sep_assoc.mp.trans Iris.BI.sep_symm)
    refine hre.trans ?_
    have hq_elim :
        iprop((ownEffFragCore A.view DivW fPost ∗ Q nextPc) ∗
          ((ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗ ExecAtEffRawCore A onExit nextPc)) ⊢
        iprop((StateInterpOomCore A.view DivW true s' ∗
            StopTraceEffInterpOomCore A.view DivW oomBox.val true (eff0 ++ delta)
              (A.stateDit s') memCap) -∗
          |==> ⌜SafeRunEffOomOrCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
            onExit oomBox.val (eff0 ++ delta) s'⌝) := by
      have h1 :
          iprop((ownEffFragCore A.view DivW fPost ∗ Q nextPc) ∗
            ((ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗ ExecAtEffRawCore A onExit nextPc)) ⊢
          ExecAtEffRawCore A onExit nextPc :=
        Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl)
      have h2 :
          ExecAtEffRawCore A onExit nextPc ⊢
          iprop(⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc⌝ -∗
            (StateInterpOomCore A.view DivW true s' ∗
              StopTraceEffInterpOomCore A.view DivW oomBox.val true (eff0 ++ delta)
                (A.stateDit s') memCap) -∗
            |==> ⌜SafeRunEffOomOrCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
              onExit oomBox.val (eff0 ++ delta) s'⌝) := by
        refine Iris.BI.and_elim_r.trans (Iris.BI.and_elim_l.trans ?_)
        unfold ExecAtEffOomRawCore
        exact (((Iris.BI.forall_elim oomBox).trans (Iris.BI.forall_elim (eff0 ++ delta))).trans
          (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim s')
      exact (pure_sep_intro_l_core ⟨hrun', hpc'⟩ (h1.trans h2)).trans
        (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
    exact (Iris.BI.sep_mono hq_elim .rfl).trans (Iris.BI.wand_elim .rfl)
  exact (hbranch.trans bupd_pure_elim_core) n x hA

/-- OOM-partial per-state core for traced single-step transitions. -/
theorem step_exec_eff_frag_oom_partial_core_at {State Regs DivW : Type}
    (A : LinuxEffArch State Regs DivW)
    {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    {pc : BitVec 64}
    {Pdelta : List (AsmCore.Effect DivW) → Prop} {Pdit : Bool → Prop} {ditNext : Bool → Bool}
    {fPre fPost : EffFragCore DivW}
    {Pcode P : Iris.UPred (WorldURCore A.view DivW)}
    {Q : BitVec 64 → Iris.UPred (WorldURCore A.view DivW)}
    (box : DiscreteVal (StopPredCore State)) (horizon : Option Nat) (tr : List State)
    (eff0 : List (AsmCore.Effect DivW)) (memCap : Option Nat) (s : State)
    (hprog : ∀ {s : State}, A.view.stateStatus s = .Running → ∃ s', A.stepRel s s')
    (heff : EffFragStepCore Pdelta Pdit ditNext fPre fPost)
    (hstep : A.view.stateStatus s = .Running → A.statePc s = pc → Pdit (A.stateDit s) →
      ∀ s' : State, A.stepRel s s' →
        iprop(StateInterpOomCore A.view DivW true s ∗ Pcode ∗ P) ⊢
          |==> (⌜A.view.stateStatus s' = .OutOfMemory⌝ ∨
            ∃ nextPc : BitVec 64,
              iprop(⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
                     A.stateDit s' = ditNext (A.stateDit s) ∧
                     Pdelta (A.stepEffects s s')⌝ ∗
                    StateInterpOomCore A.view DivW true s' ∗ Q nextPc))) :
    iprop(((Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗
      (∀ nextPc : BitVec 64, (ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗
        ExecAtEffRawCore A onExit nextPc)) ∗
      ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
      (StateInterpOomCore A.view DivW true s ∗
        StopTraceEffInterpCore A.view DivW box.val tr true eff0 (A.stateDit s) memCap horizon)) ⊢
      iprop(|==> ⌜SafeRunTraceEffOomCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
        onExit
        (oomRelaxStopEffCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects onExit
          (addHorizonCore box.val horizon))
        tr eff0 s⌝) := by
  let Cont : Iris.UPred (WorldURCore A.view DivW) :=
    iprop(∀ nextPc : BitVec 64, (ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗
      ExecAtEffRawCore A onExit nextPc)
  have hpure :
      iprop(((Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗ Cont) ∗
        ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
        (StateInterpOomCore A.view DivW true s ∗
          StopTraceEffInterpCore A.view DivW box.val tr true eff0 (A.stateDit s) memCap horizon)) ⊢
      iprop(⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ ∗
        (((StateInterpOomCore A.view DivW true s ∗ Pcode ∗ P) ∗
          (StopTraceEffInterpCore A.view DivW box.val tr true eff0 (A.stateDit s) memCap horizon ∗
            ownEffFragCore A.view DivW fPre)) ∗ Cont)) := by
    have h1 :
        iprop(((Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗ Cont) ∗
          ⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpOomCore A.view DivW true s ∗
            StopTraceEffInterpCore A.view DivW box.val tr true eff0 (A.stateDit s) memCap horizon)) ⊢
        iprop(⌜A.view.stateStatus s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ ∗
          ((Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗ Cont) ∗
            (StateInterpOomCore A.view DivW true s ∗
              StopTraceEffInterpCore A.view DivW box.val tr true eff0 (A.stateDit s) memCap horizon))) :=
      (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp
    refine h1.trans (Iris.BI.sep_mono .rfl ?_)
    have hsplit :
        iprop(Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗ Cont) ⊢
        iprop(((Pcode ∗ P) ∗ ownEffFragCore A.view DivW fPre) ∗ Cont) := by
      have ha : iprop(ownEffFragCore A.view DivW fPre ∗ P ∗ Cont) ⊢
          iprop((P ∗ ownEffFragCore A.view DivW fPre) ∗ Cont) :=
        Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_symm .rfl)
      refine (Iris.BI.sep_mono .rfl ha).trans ?_
      refine Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono ?_ .rfl)
      exact Iris.BI.sep_assoc.mpr
    refine (Iris.BI.sep_mono hsplit .rfl).trans ?_
    refine Iris.BI.sep_symm.trans ?_
    refine Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono ?_ .rfl)
    refine Iris.BI.sep_assoc.mp.trans ?_
    refine (Iris.BI.sep_mono .rfl ?_).trans Iris.BI.sep_assoc.mpr
    refine Iris.BI.sep_symm.trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    exact Iris.BI.sep_mono .rfl Iris.BI.sep_symm
  refine hpure.trans (pure_sep_elim_l_core fun ⟨hrun, hpc, _⟩ => ?_)
  have hdit_agree :
      iprop(StopTraceEffInterpCore A.view DivW box.val tr true eff0 (A.stateDit s) memCap horizon ∗
        ownEffFragCore A.view DivW fPre) ⊢
      iprop(⌜Pdit (A.stateDit s)⌝ ∗
        (StopTraceEffInterpCore A.view DivW box.val tr true eff0 (A.stateDit s) memCap horizon ∗
          ownEffFragCore A.view DivW fPre)) :=
    assert_pure_l_core (stopTraceEffInterpCore_ownEffFrag_extract A.view DivW box.val tr eff0
      (A.stateDit s) memCap fPre (fun hr => heff.dit_ok ⟨eff0, A.stateDit s, memCap⟩ hr) horizon)
  refine (Iris.BI.sep_mono (Iris.BI.sep_mono .rfl hdit_agree) .rfl).trans ?_
  refine (Iris.BI.sep_mono (Iris.BI.sep_symm.trans Iris.BI.sep_assoc.mp) .rfl).trans ?_
  refine Iris.BI.sep_assoc.mp.trans (pure_sep_elim_l_core fun hdit_ok => ?_)
  refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans ?_
  refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
  intro n x hA
  refine SafeRunTraceEffOomCore.step hrun (hprog hrun) fun s' hmstep => ?_
  let delta := A.stepEffects s s'
  have hlast' : (tr ++ [s']).getLast? = some s' := by simp
  have hbranch :
      iprop(((StateInterpOomCore A.view DivW true s ∗ Pcode ∗ P) ∗
        (StopTraceEffInterpCore A.view DivW box.val tr true eff0 (A.stateDit s) memCap horizon ∗
          ownEffFragCore A.view DivW fPre)) ∗ Cont) ⊢
      iprop(|==> ⌜SafeRunTraceEffOomCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
        onExit
        (oomRelaxStopEffCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects onExit
          (addHorizonCore box.val horizon))
        (tr ++ [s']) (eff0 ++ delta) s'⌝) := by
    have hstep_bupd := hstep hrun hpc hdit_ok s' hmstep
    have h1 :
        iprop(((StateInterpOomCore A.view DivW true s ∗ Pcode ∗ P) ∗
          (StopTraceEffInterpCore A.view DivW box.val tr true eff0 (A.stateDit s) memCap horizon ∗
            ownEffFragCore A.view DivW fPre)) ∗ Cont) ⊢
        iprop(|==> (((⌜A.view.stateStatus s' = .OutOfMemory⌝ ∨
            ∃ nextPc : BitVec 64,
              ⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
               A.stateDit s' = ditNext (A.stateDit s) ∧ Pdelta delta⌝ ∗
              StateInterpOomCore A.view DivW true s' ∗ Q nextPc) ∗
          (StopTraceEffInterpCore A.view DivW box.val tr true eff0 (A.stateDit s) memCap horizon ∗
            ownEffFragCore A.view DivW fPre)) ∗ Cont)) :=
      (Iris.BI.sep_mono ((Iris.BI.sep_mono hstep_bupd .rfl).trans Iris.BIUpdate.frame_right) .rfl).trans
        Iris.BIUpdate.frame_right
    refine h1.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
    refine (Iris.BI.sep_mono Iris.BI.sep_or_right.mp .rfl).trans ?_
    refine Iris.BI.sep_or_right.mp.trans ?_
    refine Iris.BI.or_elim ?_ ?_
    · refine (Iris.BI.sep_mono sep_elim_l_core .rfl).trans (sep_elim_l_core.trans ?_)
      exact (Iris.BI.pure_mono SafeRunTraceEffOomCore.oom).trans Iris.BIUpdate.intro
    refine (Iris.BI.sep_mono Iris.BI.sep_exists_right.mp .rfl).trans ?_
    refine Iris.BI.sep_exists_right.mp.trans ?_
    refine Iris.BI.exists_elim fun nextPc => ?_
    have hpull :
        iprop(((⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
                A.stateDit s' = ditNext (A.stateDit s) ∧ Pdelta delta⌝ ∗
            StateInterpOomCore A.view DivW true s' ∗ Q nextPc) ∗
          (StopTraceEffInterpCore A.view DivW box.val tr true eff0 (A.stateDit s) memCap horizon ∗
            ownEffFragCore A.view DivW fPre)) ∗ Cont) ⊢
        iprop(⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
              A.stateDit s' = ditNext (A.stateDit s) ∧ Pdelta delta⌝ ∗
          (((StateInterpOomCore A.view DivW true s' ∗ Q nextPc) ∗
            (StopTraceEffInterpCore A.view DivW box.val tr true eff0 (A.stateDit s) memCap horizon ∗
              ownEffFragCore A.view DivW fPre)) ∗ Cont)) :=
      (Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl).trans Iris.BI.sep_assoc.mp
    refine hpull.trans (pure_sep_elim_l_core fun ⟨hrun', hpc', hdit', hpd⟩ => ?_)
    have hst_upd :
        iprop(StopTraceEffInterpCore A.view DivW box.val tr true eff0 (A.stateDit s) memCap horizon ∗
          ownEffFragCore A.view DivW fPre) ⊢
        iprop(|==> (StopTraceEffInterpCore A.view DivW box.val (tr ++ [s']) true (eff0 ++ delta)
          (A.stateDit s') memCap horizon ∗ ownEffFragCore A.view DivW fPost)) := by
      rw [hdit']
      exact stopTraceEffInterpCore_step_update_general A.view DivW box.val tr eff0 delta
        (A.stateDit s) (ditNext (A.stateDit s)) memCap s' fPre fPost
        (fun bf hr => heff.upd eff0 delta (A.stateDit s) memCap bf hpd hr) horizon
    have h2 :
        iprop(((StateInterpOomCore A.view DivW true s' ∗ Q nextPc) ∗
          (StopTraceEffInterpCore A.view DivW box.val tr true eff0 (A.stateDit s) memCap horizon ∗
            ownEffFragCore A.view DivW fPre)) ∗ Cont) ⊢
        iprop(|==> (((StateInterpOomCore A.view DivW true s' ∗ Q nextPc) ∗
          (StopTraceEffInterpCore A.view DivW box.val (tr ++ [s']) true (eff0 ++ delta)
            (A.stateDit s') memCap horizon ∗ ownEffFragCore A.view DivW fPost)) ∗ Cont)) := by
      have ha :
          iprop((StateInterpOomCore A.view DivW true s' ∗ Q nextPc) ∗
            (StopTraceEffInterpCore A.view DivW box.val tr true eff0 (A.stateDit s) memCap horizon ∗
              ownEffFragCore A.view DivW fPre)) ⊢
          iprop(|==> ((StateInterpOomCore A.view DivW true s' ∗ Q nextPc) ∗
            (StopTraceEffInterpCore A.view DivW box.val (tr ++ [s']) true (eff0 ++ delta)
              (A.stateDit s') memCap horizon ∗ ownEffFragCore A.view DivW fPost))) :=
        (Iris.BI.sep_mono .rfl hst_upd).trans
          (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
      exact (Iris.BI.sep_mono ha .rfl).trans Iris.BIUpdate.frame_right
    refine h2.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
    have hc1 : Cont ⊢ iprop((ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗
        ExecAtEffRawCore A onExit nextPc) :=
      Iris.BI.forall_elim nextPc
    refine (Iris.BI.sep_mono .rfl hc1).trans ?_
    have hre :
        iprop(((StateInterpOomCore A.view DivW true s' ∗ Q nextPc) ∗
          (StopTraceEffInterpCore A.view DivW box.val (tr ++ [s']) true (eff0 ++ delta)
            (A.stateDit s') memCap horizon ∗ ownEffFragCore A.view DivW fPost)) ∗
          ((ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗ ExecAtEffRawCore A onExit nextPc)) ⊢
        iprop(((ownEffFragCore A.view DivW fPost ∗ Q nextPc) ∗
            ((ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗ ExecAtEffRawCore A onExit nextPc)) ∗
          (StateInterpOomCore A.view DivW true s' ∗
            StopTraceEffInterpCore A.view DivW box.val (tr ++ [s']) true (eff0 ++ delta)
              (A.stateDit s') memCap horizon)) := by
      have ha1 :
          iprop((StateInterpOomCore A.view DivW true s' ∗ Q nextPc) ∗
            (StopTraceEffInterpCore A.view DivW box.val (tr ++ [s']) true (eff0 ++ delta)
              (A.stateDit s') memCap horizon ∗ ownEffFragCore A.view DivW fPost)) ⊢
          iprop((StateInterpOomCore A.view DivW true s' ∗
              StopTraceEffInterpCore A.view DivW box.val (tr ++ [s']) true (eff0 ++ delta)
                (A.stateDit s') memCap horizon) ∗
            (ownEffFragCore A.view DivW fPost ∗ Q nextPc)) := by
        refine Iris.BI.sep_assoc.mp.trans ?_
        refine (Iris.BI.sep_mono .rfl ?_).trans Iris.BI.sep_assoc.mpr
        refine Iris.BI.sep_symm.trans ?_
        exact Iris.BI.sep_assoc.mp
      exact (Iris.BI.sep_mono ha1 .rfl).trans (Iris.BI.sep_assoc.mp.trans Iris.BI.sep_symm)
    refine hre.trans ?_
    have hq_elim :
        iprop((ownEffFragCore A.view DivW fPost ∗ Q nextPc) ∗
          ((ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗ ExecAtEffRawCore A onExit nextPc)) ⊢
        iprop((StateInterpOomCore A.view DivW true s' ∗
            StopTraceEffInterpCore A.view DivW box.val (tr ++ [s']) true (eff0 ++ delta)
              (A.stateDit s') memCap horizon) -∗
          |==> ⌜SafeRunTraceEffOomCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
            onExit
            (oomRelaxStopEffCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects onExit
              (addHorizonCore box.val horizon))
            (tr ++ [s']) (eff0 ++ delta) s'⌝) := by
      have h1 :
          iprop((ownEffFragCore A.view DivW fPost ∗ Q nextPc) ∗
            ((ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗ ExecAtEffRawCore A onExit nextPc)) ⊢
          ExecAtEffRawCore A onExit nextPc :=
        Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl)
      have h2 :
          ExecAtEffRawCore A onExit nextPc ⊢
          iprop(⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
              (tr ++ [s']).getLast? = some s'⌝ -∗
            (StateInterpOomCore A.view DivW true s' ∗
              StopTraceEffInterpCore A.view DivW box.val (tr ++ [s']) true (eff0 ++ delta)
                (A.stateDit s') memCap horizon) -∗
            |==> ⌜SafeRunTraceEffOomCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
              onExit
              (oomRelaxStopEffCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects onExit
                (addHorizonCore box.val horizon))
              (tr ++ [s']) (eff0 ++ delta) s'⌝) := by
        refine Iris.BI.and_elim_r.trans (Iris.BI.and_elim_r.trans ?_)
        unfold ExecAtEffOomPartialRawCore
        exact (((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
          (Iris.BI.forall_elim (tr ++ [s']))).trans
          (Iris.BI.forall_elim (eff0 ++ delta))).trans (Iris.BI.forall_elim memCap)).trans
          (Iris.BI.forall_elim s')
      exact (pure_sep_intro_l_core ⟨hrun', hpc', hlast'⟩ (h1.trans h2)).trans
        (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
    exact (Iris.BI.sep_mono hq_elim .rfl).trans (Iris.BI.wand_elim .rfl)
  exact (hbranch.trans bupd_pure_elim_core) n x hA

/-- Unified ISA-neutral relational single-step traced transition rule over any
    `EffFragStepCore Pdelta Pdit ditNext fPre fPost` and arbitrary code assertion `Pcode`. -/
theorem step_exec_eff_frag_raw_core {State Regs DivW : Type} (A : LinuxEffArch State Regs DivW)
    {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    {pc : BitVec 64}
    {Pdelta : List (AsmCore.Effect DivW) → Prop} {Pdit : Bool → Prop} {ditNext : Bool → Bool}
    {fPre fPost : EffFragCore DivW}
    {Pcode P : Iris.UPred (WorldURCore A.view DivW)}
    {Q : BitVec 64 → Iris.UPred (WorldURCore A.view DivW)}
    [NoOomUPredCore A.view DivW Pcode]
    [NoOomUPredCore A.view DivW P]
    [∀ pc', NoOomUPredCore A.view DivW (Q pc')]
    (hprog : ∀ {s : State}, A.view.stateStatus s = .Running → ∃ s', A.stepRel s s')
    (heff : EffFragStepCore Pdelta Pdit ditNext fPre fPost)
    (hstep : ∀ s : State, A.view.stateStatus s = .Running → A.statePc s = pc → Pdit (A.stateDit s) →
      ∀ s' : State, A.stepRel s s' →
        iprop(StateInterpCore A.view DivW s ∗ Pcode ∗ P) ⊢
          |==> ∃ nextPc : BitVec 64,
            iprop(⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
                   A.stateDit s' = ditNext (A.stateDit s) ∧
                   Pdelta (A.stepEffects s s')⌝ ∗
                  StateInterpCore A.view DivW s' ∗ Q nextPc)) :
    iprop(Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗
      (∀ nextPc : BitVec 64, (ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗
        ExecAtEffRawCore A onExit nextPc)) ⊢
      ExecAtEffRawCore A onExit pc := by
  unfold ExecAtEffRawCore
  apply Iris.BI.and_intro
  · unfold ExecAtEffStrictRawCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun eff0 => ?_
    refine Iris.BI.forall_intro fun memCap => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    exact step_exec_eff_frag_raw_core_at A box horizon tr eff0 memCap s hprog heff (hstep s)
  · apply Iris.BI.and_intro
    · unfold ExecAtEffOomRawCore
      refine Iris.BI.forall_intro fun oomBox => ?_
      refine Iris.BI.forall_intro fun eff0 => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      refine step_exec_eff_frag_oom_core_at A oomBox eff0 memCap s hprog heff fun hrun hpc hdit s' hmstep => ?_
      have h1 :
          iprop(StateInterpCore A.view DivW s ∗ (Pcode ∗ P)) ⊢
          |==> iprop(StateInterpCore A.view DivW s' ∗
            (⌜A.view.stateStatus s' = .Running ∧ A.stateDit s' = ditNext (A.stateDit s) ∧
               Pdelta (A.stepEffects s s')⌝ ∗ Q (A.statePc s'))) := by
        refine (hstep s hrun hpc hdit s' hmstep).trans (Iris.BIUpdate.mono ?_)
        refine Iris.BI.exists_elim fun nextPc => ?_
        refine pure_sep_elim_l_core fun ⟨hrun', hpc', hdit', hpd⟩ => ?_
        subst hpc'
        exact Iris.BI.sep_mono .rfl (pure_sep_intro_l_core ⟨hrun', hdit', hpd⟩ .rfl)
      have h2 := stateInterpOomCore_step_of_strict A.view DivW h1
      refine h2.trans (Iris.BIUpdate.mono (Iris.BI.Entails.trans ?_ Iris.BI.or_intro_r))
      refine Iris.BI.exists_intro_trans (A.statePc s') ?_
      refine Iris.BI.sep_assoc.mpr.trans ?_
      refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans (Iris.BI.sep_assoc.mp.trans ?_)
      refine pure_sep_elim_l_core fun ⟨hrun', hdit', hpd⟩ => ?_
      exact pure_sep_intro_l_core ⟨hrun', rfl, hdit', hpd⟩ .rfl
    · unfold ExecAtEffOomPartialRawCore
      refine Iris.BI.forall_intro fun box => ?_
      refine Iris.BI.forall_intro fun horizon => ?_
      refine Iris.BI.forall_intro fun tr => ?_
      refine Iris.BI.forall_intro fun eff0 => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      refine step_exec_eff_frag_oom_partial_core_at A box horizon tr eff0 memCap s hprog heff fun hrun hpc hdit s' hmstep => ?_
      have h1 :
          iprop(StateInterpCore A.view DivW s ∗ (Pcode ∗ P)) ⊢
          |==> iprop(StateInterpCore A.view DivW s' ∗
            (⌜A.view.stateStatus s' = .Running ∧ A.stateDit s' = ditNext (A.stateDit s) ∧
               Pdelta (A.stepEffects s s')⌝ ∗ Q (A.statePc s'))) := by
        refine (hstep s hrun hpc hdit s' hmstep).trans (Iris.BIUpdate.mono ?_)
        refine Iris.BI.exists_elim fun nextPc => ?_
        refine pure_sep_elim_l_core fun ⟨hrun', hpc', hdit', hpd⟩ => ?_
        subst hpc'
        exact Iris.BI.sep_mono .rfl (pure_sep_intro_l_core ⟨hrun', hdit', hpd⟩ .rfl)
      have h2 := stateInterpOomCore_step_of_strict A.view DivW h1
      refine h2.trans (Iris.BIUpdate.mono (Iris.BI.Entails.trans ?_ Iris.BI.or_intro_r))
      refine Iris.BI.exists_intro_trans (A.statePc s') ?_
      refine Iris.BI.sep_assoc.mpr.trans ?_
      refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans (Iris.BI.sep_assoc.mp.trans ?_)
      refine pure_sep_elim_l_core fun ⟨hrun', hdit', hpd⟩ => ?_
      exact pure_sep_intro_l_core ⟨hrun', rfl, hdit', hpd⟩ .rfl

/-- OOM-aware single-step traced transition rule over `EffFragStepCore`: works for arbitrary
    (possibly OOM-sensitive) `P`, `Q` by taking an explicit `allowOom : Bool` step rule that may
    exit with `ExecStatus.OutOfMemory` when `allowOom = true`. -/
theorem step_exec_eff_frag_oom_raw_core {State Regs DivW : Type} (A : LinuxEffArch State Regs DivW)
    {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    {pc : BitVec 64}
    {Pdelta : List (AsmCore.Effect DivW) → Prop} {Pdit : Bool → Prop} {ditNext : Bool → Bool}
    {fPre fPost : EffFragCore DivW}
    {Pcode P : Iris.UPred (WorldURCore A.view DivW)}
    {Q : BitVec 64 → Iris.UPred (WorldURCore A.view DivW)}
    (hprog : ∀ {s : State}, A.view.stateStatus s = .Running → ∃ s', A.stepRel s s')
    (heff : EffFragStepCore Pdelta Pdit ditNext fPre fPost)
    (hstep : ∀ (allowOom : Bool) (s : State),
      A.view.stateStatus s = .Running → A.statePc s = pc → Pdit (A.stateDit s) →
      ∀ s' : State, A.stepRel s s' →
        iprop(StateInterpOomCore A.view DivW allowOom s ∗ Pcode ∗ P) ⊢
          |==> (⌜allowOom = true ∧ A.view.stateStatus s' = .OutOfMemory⌝ ∨
            ∃ nextPc : BitVec 64,
              iprop(⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
                     A.stateDit s' = ditNext (A.stateDit s) ∧
                     Pdelta (A.stepEffects s s')⌝ ∗
                    StateInterpOomCore A.view DivW allowOom s' ∗ Q nextPc))) :
    iprop(Pcode ∗ ownEffFragCore A.view DivW fPre ∗ P ∗
      (∀ nextPc : BitVec 64, (ownEffFragCore A.view DivW fPost ∗ Q nextPc) -∗
        ExecAtEffRawCore A onExit nextPc)) ⊢
      ExecAtEffRawCore A onExit pc := by
  unfold ExecAtEffRawCore
  apply Iris.BI.and_intro
  · unfold ExecAtEffStrictRawCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun eff0 => ?_
    refine Iris.BI.forall_intro fun memCap => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    refine step_exec_eff_frag_raw_core_at A box horizon tr eff0 memCap s hprog heff
      fun hrun hpc hdit s' hmstep => ?_
    refine (hstep false s hrun hpc hdit s' hmstep).trans (Iris.BIUpdate.mono ?_)
    exact Iris.BI.or_elim (Iris.BI.pure_elim' fun ⟨hf, _⟩ => by cases hf) .rfl
  · apply Iris.BI.and_intro
    · unfold ExecAtEffOomRawCore
      refine Iris.BI.forall_intro fun oomBox => ?_
      refine Iris.BI.forall_intro fun eff0 => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      refine step_exec_eff_frag_oom_core_at A oomBox eff0 memCap s hprog heff
        fun hrun hpc hdit s' hmstep => ?_
      refine (hstep true s hrun hpc hdit s' hmstep).trans (Iris.BIUpdate.mono ?_)
      exact Iris.BI.or_elim ((Iris.BI.pure_mono And.right).trans Iris.BI.or_intro_l) Iris.BI.or_intro_r
    · unfold ExecAtEffOomPartialRawCore
      refine Iris.BI.forall_intro fun box => ?_
      refine Iris.BI.forall_intro fun horizon => ?_
      refine Iris.BI.forall_intro fun tr => ?_
      refine Iris.BI.forall_intro fun eff0 => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      refine step_exec_eff_frag_oom_partial_core_at A box horizon tr eff0 memCap s hprog heff
        fun hrun hpc hdit s' hmstep => ?_
      refine (hstep true s hrun hpc hdit s' hmstep).trans (Iris.BIUpdate.mono ?_)
      exact Iris.BI.or_elim ((Iris.BI.pure_mono And.right).trans Iris.BI.or_intro_l) Iris.BI.or_intro_r

/-- Two-branch single-step traced transition rule splitting on a boolean predicate `cond s`,
    allowing distinct `EffFragStepCore` transitions (and therefore distinct trace deltas and
    memory-credit charges) on the `false` and `true` branches from a shared precondition `Rpre`. -/
theorem step_exec_eff_frag_if_core {State Regs DivW : Type} (A : LinuxEffArch State Regs DivW)
    {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    {pc nextPc : BitVec 64} (cond : State → Bool)
    {PdeltaF PdeltaT : List (AsmCore.Effect DivW) → Prop} {Pdit : Bool → Prop}
    {ditNext : Bool → Bool}
    {fPreF fPostF fPreT fPostT : EffFragCore DivW}
    {Pcode Rpre P QF QT : Iris.UPred (WorldURCore A.view DivW)}
    [NoOomUPredCore A.view DivW Pcode]
    [NoOomUPredCore A.view DivW P]
    [NoOomUPredCore A.view DivW QF]
    [NoOomUPredCore A.view DivW QT]
    (hprog : ∀ {s : State}, A.view.stateStatus s = .Running → ∃ s', A.stepRel s s')
    (hpreF : Rpre ⊢ ownEffFragCore A.view DivW fPreF)
    (heffF : EffFragStepCore PdeltaF Pdit ditNext fPreF fPostF)
    (hpreT : Rpre ⊢ ownEffFragCore A.view DivW fPreT)
    (heffT : EffFragStepCore PdeltaT Pdit ditNext fPreT fPostT)
    (hstep : ∀ s : State, A.view.stateStatus s = .Running → A.statePc s = pc → Pdit (A.stateDit s) →
      ∀ s' : State, A.stepRel s s' →
        iprop(StateInterpCore A.view DivW s ∗ Pcode ∗ P) ⊢
          |==> iprop(⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
                      A.stateDit s' = ditNext (A.stateDit s) ∧
                      (if cond s then PdeltaT (A.stepEffects s s')
                       else PdeltaF (A.stepEffects s s'))⌝ ∗
                     StateInterpCore A.view DivW s' ∗ (if cond s then QT else QF))) :
    iprop(Pcode ∗ Rpre ∗ P ∗
      (((ownEffFragCore A.view DivW fPostF ∗ QF) ∨ (ownEffFragCore A.view DivW fPostT ∗ QT)) -∗
        ExecAtEffRawCore A onExit nextPc)) ⊢
      ExecAtEffRawCore A onExit pc := by
  unfold ExecAtEffRawCore
  apply Iris.BI.and_intro
  · unfold ExecAtEffStrictRawCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun eff0 => ?_
    refine Iris.BI.forall_intro fun memCap => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    cases hc : cond s with
    | false =>
      have hcont :
          iprop(((ownEffFragCore A.view DivW fPostF ∗ QF) ∨
                 (ownEffFragCore A.view DivW fPostT ∗ QT)) -∗
                ExecAtEffRawCore A onExit nextPc) ⊢
          iprop(∀ pc' : BitVec 64,
            (ownEffFragCore A.view DivW fPostF ∗ (⌜pc' = nextPc⌝ ∗ QF)) -∗
            ExecAtEffRawCore A onExit pc') :=
        (Iris.BI.wand_mono Iris.BI.or_intro_l .rfl).trans (cont_fixed_pc_eff_core A)
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono
        (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono hpreF (Iris.BI.sep_mono .rfl hcont))) .rfl) .rfl).trans ?_
      refine step_exec_eff_frag_raw_core_at A box horizon tr eff0 memCap s hprog heffF
        fun hrun hpc hdit s' hmstep => ?_
      have hs := hstep s hrun hpc hdit s' hmstep
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at hs
      refine hs.trans (Iris.BIUpdate.mono ?_)
      exact Iris.BI.exists_intro_trans nextPc
        (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (pure_sep_intro_l_core rfl .rfl)))
    | true =>
      have hcont :
          iprop(((ownEffFragCore A.view DivW fPostF ∗ QF) ∨
                 (ownEffFragCore A.view DivW fPostT ∗ QT)) -∗
                ExecAtEffRawCore A onExit nextPc) ⊢
          iprop(∀ pc' : BitVec 64,
            (ownEffFragCore A.view DivW fPostT ∗ (⌜pc' = nextPc⌝ ∗ QT)) -∗
            ExecAtEffRawCore A onExit pc') :=
        (Iris.BI.wand_mono Iris.BI.or_intro_r .rfl).trans (cont_fixed_pc_eff_core A)
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono
        (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono hpreT (Iris.BI.sep_mono .rfl hcont))) .rfl) .rfl).trans ?_
      refine step_exec_eff_frag_raw_core_at A box horizon tr eff0 memCap s hprog heffT
        fun hrun hpc hdit s' hmstep => ?_
      have hs := hstep s hrun hpc hdit s' hmstep
      simp only [hc, ↓reduceIte] at hs
      refine hs.trans (Iris.BIUpdate.mono ?_)
      exact Iris.BI.exists_intro_trans nextPc
        (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (pure_sep_intro_l_core rfl .rfl)))
  · apply Iris.BI.and_intro
    · unfold ExecAtEffOomRawCore
      refine Iris.BI.forall_intro fun oomBox => ?_
      refine Iris.BI.forall_intro fun eff0 => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      cases hc : cond s with
      | false =>
        have hcont :
            iprop(((ownEffFragCore A.view DivW fPostF ∗ QF) ∨
                   (ownEffFragCore A.view DivW fPostT ∗ QT)) -∗
                  ExecAtEffRawCore A onExit nextPc) ⊢
            iprop(∀ pc' : BitVec 64,
              (ownEffFragCore A.view DivW fPostF ∗ (⌜pc' = nextPc⌝ ∗ QF)) -∗
              ExecAtEffRawCore A onExit pc') :=
          (Iris.BI.wand_mono Iris.BI.or_intro_l .rfl).trans (cont_fixed_pc_eff_core A)
        refine (Iris.BI.sep_mono (Iris.BI.sep_mono
          (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono hpreF (Iris.BI.sep_mono .rfl hcont))) .rfl) .rfl).trans ?_
        refine step_exec_eff_frag_oom_core_at A oomBox eff0 memCap s hprog heffF
          fun hrun hpc hdit s' hmstep => ?_
        have hs := hstep s hrun hpc hdit s' hmstep
        simp only [hc, Bool.false_eq_true, ↓reduceIte] at hs
        have h1 :
            iprop(StateInterpCore A.view DivW s ∗ (Pcode ∗ P)) ⊢
            |==> iprop(StateInterpCore A.view DivW s' ∗
              (⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
                 A.stateDit s' = ditNext (A.stateDit s) ∧
                 PdeltaF (A.stepEffects s s')⌝ ∗ QF)) := by
          refine hs.trans (Iris.BIUpdate.mono ?_)
          refine pure_sep_elim_l_core fun hp => ?_
          exact Iris.BI.sep_mono .rfl (pure_sep_intro_l_core hp .rfl)
        have h2 := stateInterpOomCore_step_of_strict A.view DivW h1
        refine h2.trans (Iris.BIUpdate.mono (Iris.BI.Entails.trans ?_ Iris.BI.or_intro_r))
        refine Iris.BI.exists_intro_trans nextPc ?_
        refine Iris.BI.sep_assoc.mpr.trans ?_
        refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans (Iris.BI.sep_assoc.mp.trans ?_)
        refine pure_sep_elim_l_core fun hp => ?_
        exact pure_sep_intro_l_core hp (Iris.BI.sep_mono .rfl (pure_sep_intro_l_core rfl .rfl))
      | true =>
        have hcont :
            iprop(((ownEffFragCore A.view DivW fPostF ∗ QF) ∨
                   (ownEffFragCore A.view DivW fPostT ∗ QT)) -∗
                  ExecAtEffRawCore A onExit nextPc) ⊢
            iprop(∀ pc' : BitVec 64,
              (ownEffFragCore A.view DivW fPostT ∗ (⌜pc' = nextPc⌝ ∗ QT)) -∗
              ExecAtEffRawCore A onExit pc') :=
          (Iris.BI.wand_mono Iris.BI.or_intro_r .rfl).trans (cont_fixed_pc_eff_core A)
        refine (Iris.BI.sep_mono (Iris.BI.sep_mono
          (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono hpreT (Iris.BI.sep_mono .rfl hcont))) .rfl) .rfl).trans ?_
        refine step_exec_eff_frag_oom_core_at A oomBox eff0 memCap s hprog heffT
          fun hrun hpc hdit s' hmstep => ?_
        have hs := hstep s hrun hpc hdit s' hmstep
        simp only [hc, ↓reduceIte] at hs
        have h1 :
            iprop(StateInterpCore A.view DivW s ∗ (Pcode ∗ P)) ⊢
            |==> iprop(StateInterpCore A.view DivW s' ∗
              (⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
                 A.stateDit s' = ditNext (A.stateDit s) ∧
                 PdeltaT (A.stepEffects s s')⌝ ∗ QT)) := by
          refine hs.trans (Iris.BIUpdate.mono ?_)
          refine pure_sep_elim_l_core fun hp => ?_
          exact Iris.BI.sep_mono .rfl (pure_sep_intro_l_core hp .rfl)
        have h2 := stateInterpOomCore_step_of_strict A.view DivW h1
        refine h2.trans (Iris.BIUpdate.mono (Iris.BI.Entails.trans ?_ Iris.BI.or_intro_r))
        refine Iris.BI.exists_intro_trans nextPc ?_
        refine Iris.BI.sep_assoc.mpr.trans ?_
        refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans (Iris.BI.sep_assoc.mp.trans ?_)
        refine pure_sep_elim_l_core fun hp => ?_
        exact pure_sep_intro_l_core hp (Iris.BI.sep_mono .rfl (pure_sep_intro_l_core rfl .rfl))
    · unfold ExecAtEffOomPartialRawCore
      refine Iris.BI.forall_intro fun box => ?_
      refine Iris.BI.forall_intro fun horizon => ?_
      refine Iris.BI.forall_intro fun tr => ?_
      refine Iris.BI.forall_intro fun eff0 => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      cases hc : cond s with
      | false =>
        have hcont :
            iprop(((ownEffFragCore A.view DivW fPostF ∗ QF) ∨
                   (ownEffFragCore A.view DivW fPostT ∗ QT)) -∗
                  ExecAtEffRawCore A onExit nextPc) ⊢
            iprop(∀ pc' : BitVec 64,
              (ownEffFragCore A.view DivW fPostF ∗ (⌜pc' = nextPc⌝ ∗ QF)) -∗
              ExecAtEffRawCore A onExit pc') :=
          (Iris.BI.wand_mono Iris.BI.or_intro_l .rfl).trans (cont_fixed_pc_eff_core A)
        refine (Iris.BI.sep_mono (Iris.BI.sep_mono
          (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono hpreF (Iris.BI.sep_mono .rfl hcont))) .rfl) .rfl).trans ?_
        refine step_exec_eff_frag_oom_partial_core_at A box horizon tr eff0 memCap s hprog heffF
          fun hrun hpc hdit s' hmstep => ?_
        have hs := hstep s hrun hpc hdit s' hmstep
        simp only [hc, Bool.false_eq_true, ↓reduceIte] at hs
        have h1 :
            iprop(StateInterpCore A.view DivW s ∗ (Pcode ∗ P)) ⊢
            |==> iprop(StateInterpCore A.view DivW s' ∗
              (⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
                 A.stateDit s' = ditNext (A.stateDit s) ∧
                 PdeltaF (A.stepEffects s s')⌝ ∗ QF)) := by
          refine hs.trans (Iris.BIUpdate.mono ?_)
          refine pure_sep_elim_l_core fun hp => ?_
          exact Iris.BI.sep_mono .rfl (pure_sep_intro_l_core hp .rfl)
        have h2 := stateInterpOomCore_step_of_strict A.view DivW h1
        refine h2.trans (Iris.BIUpdate.mono (Iris.BI.Entails.trans ?_ Iris.BI.or_intro_r))
        refine Iris.BI.exists_intro_trans nextPc ?_
        refine Iris.BI.sep_assoc.mpr.trans ?_
        refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans (Iris.BI.sep_assoc.mp.trans ?_)
        refine pure_sep_elim_l_core fun hp => ?_
        exact pure_sep_intro_l_core hp (Iris.BI.sep_mono .rfl (pure_sep_intro_l_core rfl .rfl))
      | true =>
        have hcont :
            iprop(((ownEffFragCore A.view DivW fPostF ∗ QF) ∨
                   (ownEffFragCore A.view DivW fPostT ∗ QT)) -∗
                  ExecAtEffRawCore A onExit nextPc) ⊢
            iprop(∀ pc' : BitVec 64,
              (ownEffFragCore A.view DivW fPostT ∗ (⌜pc' = nextPc⌝ ∗ QT)) -∗
              ExecAtEffRawCore A onExit pc') :=
          (Iris.BI.wand_mono Iris.BI.or_intro_r .rfl).trans (cont_fixed_pc_eff_core A)
        refine (Iris.BI.sep_mono (Iris.BI.sep_mono
          (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono hpreT (Iris.BI.sep_mono .rfl hcont))) .rfl) .rfl).trans ?_
        refine step_exec_eff_frag_oom_partial_core_at A box horizon tr eff0 memCap s hprog heffT
          fun hrun hpc hdit s' hmstep => ?_
        have hs := hstep s hrun hpc hdit s' hmstep
        simp only [hc, ↓reduceIte] at hs
        have h1 :
            iprop(StateInterpCore A.view DivW s ∗ (Pcode ∗ P)) ⊢
            |==> iprop(StateInterpCore A.view DivW s' ∗
              (⌜A.view.stateStatus s' = .Running ∧ A.statePc s' = nextPc ∧
                 A.stateDit s' = ditNext (A.stateDit s) ∧
                 PdeltaT (A.stepEffects s s')⌝ ∗ QT)) := by
          refine hs.trans (Iris.BIUpdate.mono ?_)
          refine pure_sep_elim_l_core fun hp => ?_
          exact Iris.BI.sep_mono .rfl (pure_sep_intro_l_core hp .rfl)
        have h2 := stateInterpOomCore_step_of_strict A.view DivW h1
        refine h2.trans (Iris.BIUpdate.mono (Iris.BI.Entails.trans ?_ Iris.BI.or_intro_r))
        refine Iris.BI.exists_intro_trans nextPc ?_
        refine Iris.BI.sep_assoc.mpr.trans ?_
        refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans (Iris.BI.sep_assoc.mp.trans ?_)
        refine pure_sep_elim_l_core fun hp => ?_
        exact pure_sep_intro_l_core hp (Iris.BI.sep_mono .rfl (pure_sep_intro_l_core rfl .rfl))

/-! ## 3. Initial Effect Fragment & Traced Adequacy (`adequacy_safeRunEff_raw_budget_core`) -/

/-- Initial orthogonal effect-channel fragment for adequacy at optional memory-access cap `memCap`. -/
@[expose] def initEffFragCore {DivW : Type} (dit : Bool) (memCap : Option Nat) : EffFragCore DivW where
  eff      := .own []
  ct       := .own []
  sysc     := .own []
  dit      := some (.own 1, Iris.toAgree ⟨dit⟩)
  memCap   := some (Iris.toAgree ⟨memCap⟩)
  memCred  := match memCap with | none => .unbounded | some B => .finite B
  memSpent := ⟨0⟩

/-- Decompose `ownEffFragCore V DivW (initEffFragCore dit memCap)` into individual channel resources. -/
theorem ownEffFragCore_initEffFragCore {State Regs : Type} (V : LinuxCpuView State Regs)
    (DivW : Type) (dit : Bool) (memCap : Option Nat) :
    ownEffFragCore V DivW (initEffFragCore dit memCap) =
      iprop(ownEffectsCore V DivW [] ∗ ownCtTraceCore V DivW [] ∗ ownSyscallTraceCore V DivW [] ∗
        ownDitCore V DivW (.own 1) dit ∗ ownMemCapCore V DivW memCap ∗
        match memCap with
        | none => ownMemCreditsUnboundedCore V DivW
        | some B => ownMemCreditsCore V DivW B) := by
  have heq : initEffFragCore (DivW := DivW) dit memCap =
      ({ eff := .own [] } : EffFragCore DivW) •
      (({ ct := .own [] } : EffFragCore DivW) •
      (({ sysc := .own [] } : EffFragCore DivW) •
      (({ dit := some (.own 1, Iris.toAgree ⟨dit⟩) } : EffFragCore DivW) •
      (({ memCap := some (Iris.toAgree ⟨memCap⟩) } : EffFragCore DivW) •
      ({ memCred := match memCap with | none => .unbounded | some B => .finite B } : EffFragCore DivW))))) := by
    cases memCap with
    | none => apply EffFragCore.ext <;> rfl
    | some B =>
      apply EffFragCore.ext
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · show MemCredit.finite B = MemCredit.finite (0 + (0 + (0 + (0 + (0 + B)))))
        exact congrArg MemCredit.finite (by omega)
      · rfl
      · rfl
  rw [heq, ownEffFragCore_op, ownEffFragCore_op, ownEffFragCore_op, ownEffFragCore_op, ownEffFragCore_op]
  cases memCap <;> rfl

/-- Core traced adequacy theorem for `ExecAtEffRawCore` with optional memory-access cap `memCap`,
    seeding all orthogonal effect, CT, syscall, DIT, and memory-access channels. -/
theorem adequacy_safeRunEff_raw_budget_core {State Regs DivW : Type}
    (A : LinuxEffArch State Regs DivW)
    {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    {s0 : State} {entryPc : BitVec 64} {f0 : MachineFragCore Regs LinuxUR} (memCap : Option Nat)
    (hrun : A.view.stateStatus s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hrel : MachineRelPropCore A.view s0 f0)
    (hexec : iprop(ownFragCore A.view DivW f0 ∗
        ownEffFragCore A.view DivW (initEffFragCore (A.stateDit s0) memCap)) ⊢
      ExecAtEffRawCore A onExit entryPc)
    (hsig : SigStateInvCore (A.view.stateOs s0)) :
    SafeRunEffCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects onExit [] s0 := by
  let onStopFalse : StopPredCore State := fun _ _ => False
  have h1 : iprop(ownFragCore A.view DivW f0 ∗
        ownEffFragCore A.view DivW (initEffFragCore (A.stateDit s0) memCap)) ⊢
      iprop(⌜A.view.stateStatus s0 = .Running ∧ A.statePc s0 = entryPc ∧
          ([s0] : List State).getLast? = some s0⌝ -∗
        (StateInterpCore A.view DivW s0 ∗
          StopTraceEffInterpCore A.view DivW onStopFalse [s0] true [] (A.stateDit s0) memCap none) -∗
        |==> ⌜SafeRunTraceEffCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
          onExit (addHorizonCore onStopFalse none) [s0] [] s0⌝) := by
    have hexec' := hexec.trans Iris.BI.and_elim_l
    unfold ExecAtEffStrictRawCore at hexec'
    exact (((((hexec'.trans (Iris.BI.forall_elim (DiscreteVal.mk onStopFalse))).trans
      (Iris.BI.forall_elim (none : Option Nat))).trans
      (Iris.BI.forall_elim [s0])).trans (Iris.BI.forall_elim [])).trans
      (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim s0)
  have h2 :
      iprop((StateInterpCore A.view DivW s0 ∗
          StopTraceEffInterpCore A.view DivW onStopFalse [s0] true [] (A.stateDit s0) memCap none) ∗
        (ownFragCore A.view DivW f0 ∗
          ownEffFragCore A.view DivW (initEffFragCore (A.stateDit s0) memCap))) ⊢
        |==> (⌜SafeRunTraceEffCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
          onExit (addHorizonCore onStopFalse none) [s0] [] s0⌝ :
          Iris.UPred (WorldURCore A.view DivW)) := by
    have h1' : iprop(ownFragCore A.view DivW f0 ∗
          ownEffFragCore A.view DivW (initEffFragCore (A.stateDit s0) memCap)) ⊢
        iprop((StateInterpCore A.view DivW s0 ∗
            StopTraceEffInterpCore A.view DivW onStopFalse [s0] true [] (A.stateDit s0) memCap none) -∗
          |==> ⌜SafeRunTraceEffCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
            onExit (addHorizonCore onStopFalse none) [s0] [] s0⌝) :=
      (pure_sep_intro_l_core ⟨hrun, hpc, rfl⟩ h1).trans
        (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
    exact Iris.BI.sep_symm.trans ((Iris.BI.sep_mono h1' .rfl).trans (Iris.BI.wand_elim .rfl))
  have h3 :
      iprop((StateInterpCore A.view DivW s0 ∗
          StopTraceEffInterpCore A.view DivW onStopFalse [s0] true [] (A.stateDit s0) memCap none) ∗
        (ownFragCore A.view DivW f0 ∗
          ownEffFragCore A.view DivW (initEffFragCore (A.stateDit s0) memCap))) ⊢
        (⌜SafeRunTraceEffCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
          onExit (addHorizonCore onStopFalse none) [s0] [] s0⌝ :
          Iris.UPred (WorldURCore A.view DivW)) :=
    h2.trans bupd_pure_elim_core
  let x0 : WorldURCore A.view DivW :=
    (Iris.ORA.op (authStateCore A.view s0) (◯V f0),
      (Iris.ORA.op (authStopTraceEffCore onStopFalse [s0] true [] (A.stateDit s0) memCap none)
        (fragEffCore (initEffFragCore (A.stateDit s0) memCap)),
        (Iris.UORA.unit : GhostUR)))
  have hv0 : ✓{0} x0 := by
    refine ⟨?_, ⟨?_, Iris.UORA.unit_valid.validN⟩⟩
    · exact (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore A.view) (n := 0)).mpr ⟨hva, hsig, hrel⟩
    · refine (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State DivW) (n := 0)).mpr
        (And.intro (fun _ h => nomatch h)
          (And.intro (fun _ h => nomatch h)
            (And.intro (fun _ _ h => nomatch h) ?_)))
      refine ⟨rfl, rfl, rfl, ⟨Iris.DFrac.valid_own_one, rfl⟩, ?_, ?_, Nat.le_refl 0, fun h => nomatch h⟩
      · intro ag hag; injection hag with heq; subst heq; exact .rfl
      · cases memCap with
        | none => trivial
        | some B =>
          change memAccessBytes ([] : List (AsmCore.Effect DivW)) + B ≤ B
          simp [memAccessBytes]
  have hop_eq :
      iprop((StateInterpCore A.view DivW s0 ∗
          StopTraceEffInterpCore A.view DivW onStopFalse [s0] true [] (A.stateDit s0) memCap none) ∗
        (ownFragCore A.view DivW f0 ∗
          ownEffFragCore A.view DivW (initEffFragCore (A.stateDit s0) memCap))) = UPred.ownM x0 := by
    have hsi :
        iprop(StateInterpCore A.view DivW s0 ∗
            StopTraceEffInterpCore A.view DivW onStopFalse [s0] true [] (A.stateDit s0) memCap none) =
          UPred.ownM (authStateCore A.view s0,
            (authStopTraceEffCore onStopFalse [s0] true [] (A.stateDit s0) memCap none,
              (Iris.UORA.unit : GhostUR))) := by
      unfold StateInterpCore StateInterpOomCore StopTraceEffInterpCore stopTraceWorldCore
      rw [← (UPred.ownM_op _ _).to_eq]
      exact congrArg UPred.ownM
        (Prod.ext
          (by change Iris.ORA.op (authStateCore A.view s0) Iris.UORA.unit = authStateCore A.view s0
              rw [Iris.ORA.comm, Iris.UORA.unit_left_id])
          (Prod.ext Iris.UORA.unit_left_id Iris.UORA.unit_left_id))
    have hfr :
        iprop(ownFragCore A.view DivW f0 ∗
            ownEffFragCore A.view DivW (initEffFragCore (A.stateDit s0) memCap)) =
          UPred.ownM (◯V f0,
            (fragEffCore (initEffFragCore (A.stateDit s0) memCap), (Iris.UORA.unit : GhostUR))) := by
      unfold ownFragCore ownEffFragCore machineFragWorldCore stopTraceWorldCore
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
  exact SafeRunTraceEffCore.to_safeRunEff
    (fun _ _ h => by rcases h with h | ⟨_, h, _⟩ <;> exact nomatch h)
    (h3 0 ⟨x0, hv0⟩ hown0)

/-! ## 4. Exact Erased-Mode Bridge Between `ExecAtRawCore` and `ExecAtEffRawCore` -/

/-- Lift a `LinuxModelArch` and `stepEffects` function into a `LinuxEffArch` sharing the same
    resource view and transition relation. -/
@[expose] def LinuxModelArch.toEffArch {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW)
    (stepEffects : M.State → M.State → List (AsmCore.Effect DivW)) :
    LinuxEffArch M.State Regs DivW where
  view := A.view
  statePc := A.statePc
  stateDit := A.stateDit
  stepRel := M.Step M.defaultProg
  stepEffects := stepEffects

/-- Untracked `ExecAtRawCore` can always conjure persistent `ownEffErasedCore` via a
    frame-preserving update on `StopTraceInterpHCore` / `StopTraceInterpOomCore`. -/
theorem effErased_elim_execAtRawCore {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop} {pc : BitVec 64} :
    iprop(ownEffErasedCore A.view DivW -∗ ExecAtRawCore A onExit pc) ⊢
      ExecAtRawCore A onExit pc := by
  let Body := iprop(ownEffErasedCore A.view DivW -∗ ExecAtRawCore A onExit pc)
  change Body ⊢ ExecAtRawCore A onExit pc
  unfold ExecAtRawCore
  apply Iris.BI.and_intro
  · unfold ExecAtStrictRawCore StateInterpTraceHCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    have halloc := stopTraceInterpHCore_alloc_effErased A.view DivW box.val horizon tr
    have h1 :
        iprop((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW box.val horizon tr)) ⊢
        iprop(|==> ((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpCore A.view DivW s ∗
            (StopTraceInterpHCore A.view DivW box.val horizon tr ∗ ownEffErasedCore A.view DivW)))) := by
      have ha :
          iprop(StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW box.val horizon tr) ⊢
          iprop(|==> (StateInterpCore A.view DivW s ∗
            (StopTraceInterpHCore A.view DivW box.val horizon tr ∗ ownEffErasedCore A.view DivW))) :=
        (Iris.BI.sep_mono .rfl halloc).trans
          (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
      exact (Iris.BI.sep_mono .rfl ha).trans
        (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
    refine h1.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
    have hre :
        iprop((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpCore A.view DivW s ∗
            (StopTraceInterpHCore A.view DivW box.val horizon tr ∗ ownEffErasedCore A.view DivW))) ⊢
        iprop(((ownEffErasedCore A.view DivW ∗ Body) ∗
            ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW box.val horizon tr)) := by
      have hpull :
          iprop(StateInterpCore A.view DivW s ∗
            (StopTraceInterpHCore A.view DivW box.val horizon tr ∗ ownEffErasedCore A.view DivW)) ⊢
          iprop(ownEffErasedCore A.view DivW ∗
            (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW box.val horizon tr)) :=
        Iris.BI.sep_assoc.mpr.trans Iris.BI.sep_symm
      refine (Iris.BI.sep_mono .rfl hpull).trans ?_
      refine Iris.BI.sep_symm.trans (Iris.BI.sep_assoc.mp.trans ?_)
      refine (Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans ?_
      refine Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono ?_ .rfl)
      exact Iris.BI.sep_assoc.mpr
    refine hre.trans ?_
    have hw : iprop(ownEffErasedCore A.view DivW ∗ Body) ⊢ ExecAtRawCore A onExit pc :=
      Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl)
    have hexec :
        ExecAtRawCore A onExit pc ⊢
        iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ -∗
          (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW box.val horizon tr) -∗
          |==> ⌜SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg) onExit
            (addHorizonCore box.val horizon) tr s⌝) := by
      refine Iris.BI.and_elim_l.trans ?_
      unfold ExecAtStrictRawCore StateInterpTraceHCore
      exact (((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
        (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim s)
    refine (Iris.BI.sep_mono (Iris.BI.sep_mono (hw.trans hexec) .rfl) .rfl).trans ?_
    exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)
  · apply Iris.BI.and_intro
    · unfold ExecAtOomRawCore
      refine Iris.BI.forall_intro fun oomBox => Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      refine Iris.BI.sep_assoc.mp.trans ?_
      have halloc := stopTraceInterpOomCore_alloc_effErased A.view DivW oomBox.val
      have h1 :
          iprop((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝) ∗
            (StateInterpOomCore A.view DivW true s ∗ StopTraceInterpOomCore A.view DivW oomBox.val)) ⊢
          iprop(|==> ((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝) ∗
            (StateInterpOomCore A.view DivW true s ∗
              (StopTraceInterpOomCore A.view DivW oomBox.val ∗ ownEffErasedCore A.view DivW)))) := by
        have ha :
            iprop(StateInterpOomCore A.view DivW true s ∗ StopTraceInterpOomCore A.view DivW oomBox.val) ⊢
            iprop(|==> (StateInterpOomCore A.view DivW true s ∗
              (StopTraceInterpOomCore A.view DivW oomBox.val ∗ ownEffErasedCore A.view DivW))) :=
          (Iris.BI.sep_mono .rfl halloc).trans
            (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
        exact (Iris.BI.sep_mono .rfl ha).trans
          (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
      refine h1.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
      have hre :
          iprop((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝) ∗
            (StateInterpOomCore A.view DivW true s ∗
              (StopTraceInterpOomCore A.view DivW oomBox.val ∗ ownEffErasedCore A.view DivW))) ⊢
          iprop(((ownEffErasedCore A.view DivW ∗ Body) ∗
              ⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝) ∗
            (StateInterpOomCore A.view DivW true s ∗ StopTraceInterpOomCore A.view DivW oomBox.val)) := by
        have hpull :
            iprop(StateInterpOomCore A.view DivW true s ∗
              (StopTraceInterpOomCore A.view DivW oomBox.val ∗ ownEffErasedCore A.view DivW)) ⊢
            iprop(ownEffErasedCore A.view DivW ∗
              (StateInterpOomCore A.view DivW true s ∗ StopTraceInterpOomCore A.view DivW oomBox.val)) :=
          Iris.BI.sep_assoc.mpr.trans Iris.BI.sep_symm
        refine (Iris.BI.sep_mono .rfl hpull).trans ?_
        refine Iris.BI.sep_symm.trans (Iris.BI.sep_assoc.mp.trans ?_)
        refine (Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans ?_
        refine Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono ?_ .rfl)
        exact Iris.BI.sep_assoc.mpr
      refine hre.trans ?_
      have hw : iprop(ownEffErasedCore A.view DivW ∗ Body) ⊢ ExecAtRawCore A onExit pc :=
        Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl)
      have hexec :
          ExecAtRawCore A onExit pc ⊢
          iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝ -∗
            StateInterpOomCore A.view DivW true s -∗
            StopTraceInterpOomCore A.view DivW oomBox.val ==∗
            ⌜SafeRunOomOrCore M.statusOf M.osOf (M.Step M.defaultProg) onExit oomBox.val s⌝) := by
        refine Iris.BI.and_elim_r.trans (Iris.BI.and_elim_l.trans ?_)
        unfold ExecAtOomRawCore
        exact (Iris.BI.forall_elim oomBox).trans (Iris.BI.forall_elim s)
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono (hw.trans hexec) .rfl) .rfl).trans ?_
      refine (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans ?_
      refine Iris.BI.sep_assoc.mpr.trans ?_
      exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)
    · unfold ExecAtOomPartialRawCore StateInterpTraceHOomCore
      refine Iris.BI.forall_intro fun box => ?_
      refine Iris.BI.forall_intro fun horizon => ?_
      refine Iris.BI.forall_intro fun tr => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      have halloc := stopTraceInterpHCore_alloc_effErased A.view DivW box.val horizon tr
      have h1 :
          iprop((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
            (StateInterpOomCore A.view DivW true s ∗ StopTraceInterpHCore A.view DivW box.val horizon tr)) ⊢
          iprop(|==> ((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
            (StateInterpOomCore A.view DivW true s ∗
              (StopTraceInterpHCore A.view DivW box.val horizon tr ∗ ownEffErasedCore A.view DivW)))) := by
        have ha :
            iprop(StateInterpOomCore A.view DivW true s ∗ StopTraceInterpHCore A.view DivW box.val horizon tr) ⊢
            iprop(|==> (StateInterpOomCore A.view DivW true s ∗
              (StopTraceInterpHCore A.view DivW box.val horizon tr ∗ ownEffErasedCore A.view DivW))) :=
          (Iris.BI.sep_mono .rfl halloc).trans
            (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
        exact (Iris.BI.sep_mono .rfl ha).trans
          (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
      refine h1.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
      have hre :
          iprop((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
            (StateInterpOomCore A.view DivW true s ∗
              (StopTraceInterpHCore A.view DivW box.val horizon tr ∗ ownEffErasedCore A.view DivW))) ⊢
          iprop(((ownEffErasedCore A.view DivW ∗ Body) ∗
              ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
            (StateInterpOomCore A.view DivW true s ∗ StopTraceInterpHCore A.view DivW box.val horizon tr)) := by
        have hpull :
            iprop(StateInterpOomCore A.view DivW true s ∗
              (StopTraceInterpHCore A.view DivW box.val horizon tr ∗ ownEffErasedCore A.view DivW)) ⊢
            iprop(ownEffErasedCore A.view DivW ∗
              (StateInterpOomCore A.view DivW true s ∗ StopTraceInterpHCore A.view DivW box.val horizon tr)) :=
          Iris.BI.sep_assoc.mpr.trans Iris.BI.sep_symm
        refine (Iris.BI.sep_mono .rfl hpull).trans ?_
        refine Iris.BI.sep_symm.trans (Iris.BI.sep_assoc.mp.trans ?_)
        refine (Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans ?_
        refine Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono ?_ .rfl)
        exact Iris.BI.sep_assoc.mpr
      refine hre.trans ?_
      have hw : iprop(ownEffErasedCore A.view DivW ∗ Body) ⊢ ExecAtRawCore A onExit pc :=
        Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl)
      have hexec :
          ExecAtRawCore A onExit pc ⊢
          iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ -∗
            (StateInterpOomCore A.view DivW true s ∗ StopTraceInterpHCore A.view DivW box.val horizon tr) -∗
            |==> ⌜SafeRunTraceOomCore M.statusOf M.osOf (M.Step M.defaultProg) onExit
              (addHorizonCore (oomRelaxStopCore M.statusOf M.osOf (M.Step M.defaultProg) onExit box.val)
                horizon) tr s⌝) := by
        refine Iris.BI.and_elim_r.trans (Iris.BI.and_elim_r.trans ?_)
        unfold ExecAtOomPartialRawCore StateInterpTraceHOomCore
        exact (((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
          (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim s)
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono (hw.trans hexec) .rfl) .rfl).trans ?_
      exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)

/-- Under persistent `ownEffErasedCore`, untracked `ExecAtRawCore` implies effect-erased
    `ExecAtEffRawCore`. -/
theorem effErased_execAtRawCore_to_execAtEffRawCore {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW)
    (stepEffects : M.State → M.State → List (AsmCore.Effect DivW))
    (hstatus : A.view.stateStatus = M.statusOf)
    (hos : A.view.stateOs = M.osOf)
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} :
    iprop(ownEffErasedCore A.view DivW ∗ ExecAtRawCore A onExit pc) ⊢
      ExecAtEffRawCore (A.toEffArch stepEffects) (fun out _ => onExit out) pc := by
  let Body := ExecAtRawCore A onExit pc
  change iprop(ownEffErasedCore A.view DivW ∗ Body) ⊢
    ExecAtEffRawCore (A.toEffArch stepEffects) (fun out _ => onExit out) pc
  unfold ExecAtEffRawCore
  apply Iris.BI.and_intro
  · unfold ExecAtEffStrictRawCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun eff => ?_
    refine Iris.BI.forall_intro fun memCap => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    have hre :
        iprop(((ownEffErasedCore A.view DivW ∗ Body) ∗
            ⌜(A.toEffArch stepEffects).view.stateStatus s = .Running ∧
              (A.toEffArch stepEffects).statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpCore A.view DivW s ∗
            StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon)) ⊢
        iprop((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpCore A.view DivW s ∗
            (StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon ∗
              ownEffErasedCore A.view DivW))) := by
      have hst : (A.toEffArch stepEffects).view.stateStatus s = M.statusOf s :=
        congrFun hstatus s
      rw [hst]
      change iprop(((ownEffErasedCore A.view DivW ∗ Body) ∗
          ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
        (StateInterpCore A.view DivW s ∗
          StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon)) ⊢ _
      have h1 :
          iprop((ownEffErasedCore A.view DivW ∗ Body) ∗
            ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ⊢
          iprop(ownEffErasedCore A.view DivW ∗
            (Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝)) :=
        Iris.BI.sep_assoc.mp
      refine (Iris.BI.sep_mono h1 .rfl).trans ?_
      refine Iris.BI.sep_assoc.mp.trans ?_
      refine Iris.BI.sep_symm.trans (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp))
    refine hre.trans ?_
    have hupd := stopTraceEffInterpCore_to_untracked_of_erased A.view DivW box.val tr eff (A.stateDit s) memCap horizon
    have h2 :
        iprop((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpCore A.view DivW s ∗
            (StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon ∗
              ownEffErasedCore A.view DivW))) ⊢
        iprop(|==> ((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpCore A.view DivW s ∗
            (StopTraceInterpHCore A.view DivW box.val horizon tr ∗ ownEffErasedCore A.view DivW)))) := by
      have ha :
          iprop(StateInterpCore A.view DivW s ∗
            (StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon ∗
              ownEffErasedCore A.view DivW)) ⊢
          iprop(|==> (StateInterpCore A.view DivW s ∗
            (StopTraceInterpHCore A.view DivW box.val horizon tr ∗ ownEffErasedCore A.view DivW))) :=
        (Iris.BI.sep_mono .rfl hupd).trans
          (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
      exact (Iris.BI.sep_mono .rfl ha).trans
        (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
    refine h2.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
    have hdrop :
        iprop(StopTraceInterpHCore A.view DivW box.val horizon tr ∗ ownEffErasedCore A.view DivW) ⊢
          StopTraceInterpHCore A.view DivW box.val horizon tr :=
      sep_elim_l_core
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl hdrop)).trans ?_
    have hexec :
        Body ⊢
        iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ -∗
          (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW box.val horizon tr) -∗
          |==> ⌜SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg) onExit
            (addHorizonCore box.val horizon) tr s⌝) := by
      dsimp only [Body]
      refine Iris.BI.and_elim_l.trans ?_
      unfold ExecAtStrictRawCore StateInterpTraceHCore
      exact (((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
        (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim s)
    refine ((Iris.BI.sep_mono (Iris.BI.sep_mono hexec .rfl) .rfl).trans
      ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl))).trans ?_
    refine Iris.BIUpdate.mono (Iris.BI.pure_mono fun hsafe => ?_)
    change SafeRunTraceEffCore A.view.stateStatus A.view.stateOs (M.Step M.defaultProg) stepEffects
      (fun out _ => onExit out) (addHorizonCore box.val horizon) tr eff s
    rw [hstatus, hos]
    exact SafeRunTraceEffCore.of_safeRunTrace hsafe eff
  · apply Iris.BI.and_intro
    · unfold ExecAtEffOomRawCore
      refine Iris.BI.forall_intro fun oomBox => ?_
      refine Iris.BI.forall_intro fun eff => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      have hre :
          iprop(((ownEffErasedCore A.view DivW ∗ Body) ∗
              ⌜(A.toEffArch stepEffects).view.stateStatus s = .Running ∧
                (A.toEffArch stepEffects).statePc s = pc⌝) ∗
            (StateInterpOomCore A.view DivW true s ∗
              StopTraceEffInterpOomCore A.view DivW oomBox.val true eff (A.stateDit s) memCap)) ⊢
          iprop((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝) ∗
            (StateInterpOomCore A.view DivW true s ∗
              (StopTraceEffInterpOomCore A.view DivW oomBox.val true eff (A.stateDit s) memCap ∗
                ownEffErasedCore A.view DivW))) := by
        have hst : (A.toEffArch stepEffects).view.stateStatus s = M.statusOf s :=
          congrFun hstatus s
        rw [hst]
        change iprop(((ownEffErasedCore A.view DivW ∗ Body) ∗
            ⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝) ∗
          (StateInterpOomCore A.view DivW true s ∗
            StopTraceEffInterpOomCore A.view DivW oomBox.val true eff (A.stateDit s) memCap)) ⊢ _
        have h1 :
            iprop((ownEffErasedCore A.view DivW ∗ Body) ∗
              ⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝) ⊢
            iprop(ownEffErasedCore A.view DivW ∗
              (Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝)) :=
          Iris.BI.sep_assoc.mp
        refine (Iris.BI.sep_mono h1 .rfl).trans ?_
        refine Iris.BI.sep_assoc.mp.trans ?_
        refine Iris.BI.sep_symm.trans (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp))
      refine hre.trans ?_
      have hupd := stopTraceEffInterpOomCore_to_untracked_of_erased A.view DivW oomBox.val eff (A.stateDit s) memCap
      have h2 :
          iprop((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝) ∗
            (StateInterpOomCore A.view DivW true s ∗
              (StopTraceEffInterpOomCore A.view DivW oomBox.val true eff (A.stateDit s) memCap ∗
                ownEffErasedCore A.view DivW))) ⊢
          iprop(|==> ((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝) ∗
            (StateInterpOomCore A.view DivW true s ∗
              (StopTraceInterpOomCore A.view DivW oomBox.val ∗ ownEffErasedCore A.view DivW)))) := by
        have ha :
            iprop(StateInterpOomCore A.view DivW true s ∗
              (StopTraceEffInterpOomCore A.view DivW oomBox.val true eff (A.stateDit s) memCap ∗
                ownEffErasedCore A.view DivW)) ⊢
            iprop(|==> (StateInterpOomCore A.view DivW true s ∗
              (StopTraceInterpOomCore A.view DivW oomBox.val ∗ ownEffErasedCore A.view DivW))) :=
          (Iris.BI.sep_mono .rfl hupd).trans
            (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
        exact (Iris.BI.sep_mono .rfl ha).trans
          (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
      refine h2.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
      have hdrop :
          iprop(StopTraceInterpOomCore A.view DivW oomBox.val ∗ ownEffErasedCore A.view DivW) ⊢
            StopTraceInterpOomCore A.view DivW oomBox.val :=
        sep_elim_l_core
      refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl hdrop)).trans ?_
      have hexec :
          Body ⊢
          iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝ -∗
            StateInterpOomCore A.view DivW true s -∗
            StopTraceInterpOomCore A.view DivW oomBox.val ==∗
            ⌜SafeRunOomOrCore M.statusOf M.osOf (M.Step M.defaultProg) onExit oomBox.val s⌝) := by
        dsimp only [Body]
        refine Iris.BI.and_elim_r.trans (Iris.BI.and_elim_l.trans ?_)
        unfold ExecAtOomRawCore
        exact (Iris.BI.forall_elim oomBox).trans (Iris.BI.forall_elim s)
      refine ((Iris.BI.sep_mono (Iris.BI.sep_mono hexec .rfl) .rfl).trans
        ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans
          (Iris.BI.sep_assoc.mpr.trans
            ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl))))).trans ?_
      refine Iris.BIUpdate.mono (Iris.BI.pure_mono fun hsafe => ?_)
      change SafeRunEffOomOrCore A.view.stateStatus A.view.stateOs (M.Step M.defaultProg) stepEffects
        (fun out _ => onExit out) oomBox.val eff s
      rw [hstatus, hos]
      exact SafeRunEffOomOrCore.of_safeRunOomOr hsafe eff
    · unfold ExecAtEffOomPartialRawCore
      refine Iris.BI.forall_intro fun box => ?_
      refine Iris.BI.forall_intro fun horizon => ?_
      refine Iris.BI.forall_intro fun tr => ?_
      refine Iris.BI.forall_intro fun eff => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      have hre :
          iprop(((ownEffErasedCore A.view DivW ∗ Body) ∗
              ⌜(A.toEffArch stepEffects).view.stateStatus s = .Running ∧
                (A.toEffArch stepEffects).statePc s = pc ∧ tr.getLast? = some s⌝) ∗
            (StateInterpOomCore A.view DivW true s ∗
              StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon)) ⊢
          iprop((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
            (StateInterpOomCore A.view DivW true s ∗
              (StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon ∗
                ownEffErasedCore A.view DivW))) := by
        have hst : (A.toEffArch stepEffects).view.stateStatus s = M.statusOf s :=
          congrFun hstatus s
        rw [hst]
        change iprop(((ownEffErasedCore A.view DivW ∗ Body) ∗
            ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterpOomCore A.view DivW true s ∗
            StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon)) ⊢ _
        have h1 :
            iprop((ownEffErasedCore A.view DivW ∗ Body) ∗
              ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ⊢
            iprop(ownEffErasedCore A.view DivW ∗
              (Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝)) :=
          Iris.BI.sep_assoc.mp
        refine (Iris.BI.sep_mono h1 .rfl).trans ?_
        refine Iris.BI.sep_assoc.mp.trans ?_
        refine Iris.BI.sep_symm.trans (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp))
      refine hre.trans ?_
      have hupd := stopTraceEffInterpCore_to_untracked_of_erased A.view DivW box.val tr eff (A.stateDit s) memCap horizon
      have h2 :
          iprop((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
            (StateInterpOomCore A.view DivW true s ∗
              (StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon ∗
                ownEffErasedCore A.view DivW))) ⊢
          iprop(|==> ((Body ∗ ⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝) ∗
            (StateInterpOomCore A.view DivW true s ∗
              (StopTraceInterpHCore A.view DivW box.val horizon tr ∗ ownEffErasedCore A.view DivW)))) := by
        have ha :
            iprop(StateInterpOomCore A.view DivW true s ∗
              (StopTraceEffInterpCore A.view DivW box.val tr true eff (A.stateDit s) memCap horizon ∗
                ownEffErasedCore A.view DivW)) ⊢
            iprop(|==> (StateInterpOomCore A.view DivW true s ∗
              (StopTraceInterpHCore A.view DivW box.val horizon tr ∗ ownEffErasedCore A.view DivW))) :=
          (Iris.BI.sep_mono .rfl hupd).trans
            (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
        exact (Iris.BI.sep_mono .rfl ha).trans
          (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
      refine h2.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
      have hdrop :
          iprop(StopTraceInterpHCore A.view DivW box.val horizon tr ∗ ownEffErasedCore A.view DivW) ⊢
            StopTraceInterpHCore A.view DivW box.val horizon tr :=
        sep_elim_l_core
      refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl hdrop)).trans ?_
      have hexec :
          Body ⊢
          iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ -∗
            (StateInterpOomCore A.view DivW true s ∗ StopTraceInterpHCore A.view DivW box.val horizon tr) -∗
            |==> ⌜SafeRunTraceOomCore M.statusOf M.osOf (M.Step M.defaultProg) onExit
              (addHorizonCore (oomRelaxStopCore M.statusOf M.osOf (M.Step M.defaultProg) onExit box.val)
                horizon) tr s⌝) := by
        dsimp only [Body]
        refine Iris.BI.and_elim_r.trans (Iris.BI.and_elim_r.trans ?_)
        unfold ExecAtOomPartialRawCore StateInterpTraceHOomCore
        exact (((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
          (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim s)
      refine ((Iris.BI.sep_mono (Iris.BI.sep_mono hexec .rfl) .rfl).trans
        ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl))).trans ?_
      refine Iris.BIUpdate.mono (Iris.BI.pure_mono fun hsafe => ?_)
      change SafeRunTraceEffOomCore A.view.stateStatus A.view.stateOs (M.Step M.defaultProg) stepEffects
        (fun out _ => onExit out)
        (oomRelaxStopEffCore A.view.stateStatus A.view.stateOs (M.Step M.defaultProg) stepEffects
          (fun out _ => onExit out) (addHorizonCore box.val horizon))
        tr eff s
      rw [hstatus, hos]
      refine SafeRunTraceEffOomCore.of_safeRunTraceOom ?_ eff
      refine SafeRunTraceOomCore.mono_stop (fun tr' u hst => ?_) hsafe
      rcases hst with (hb | hp) | hh
      · exact Or.inl (Or.inl hb)
      · exact Or.inr hp
      · exact Or.inl (Or.inr hh)

private theorem dfrac_not_validN_own_one_op_eff (dq : Iris.DFrac) :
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

/-- Effect-erased `ExecAtEffRawCore` unconditionally implies untracked `ExecAtRawCore`. -/
theorem execAtEffRawCore_to_execAtRawCore {M : Machine} {Regs DivW : Type}
    (A : LinuxModelArch M Regs DivW)
    (stepEffects : M.State → M.State → List (AsmCore.Effect DivW))
    (hstatus : A.view.stateStatus = M.statusOf)
    (hos : A.view.stateOs = M.osOf)
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} :
    ExecAtEffRawCore (A.toEffArch stepEffects) (fun out _ => onExit out) pc ⊢
      ExecAtRawCore A onExit pc := by
  let Body := ExecAtEffRawCore (A.toEffArch stepEffects) (fun out _ => onExit out) pc
  change Body ⊢ ExecAtRawCore A onExit pc
  unfold ExecAtRawCore
  apply Iris.BI.and_intro
  · unfold ExecAtStrictRawCore StateInterpTraceHCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    refine ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp).trans ?_
    refine pure_sep_elim_l_core fun ⟨hrun, hpc, hlast⟩ => ?_
    refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
    intro n x hx
    rcases hx with ⟨x_exec, x_si, hdist, hexec, hsi⟩
    rcases hsi with ⟨x_m, x_st, hdist_si, hm, hst⟩
    obtain ⟨zst, hzst⟩ := Iris.OrdIncN.ordN_incN hst
    have hvn : ✓{n} (x_exec • (x_m • x_st)) :=
      Iris.ORA.validN_of_ordN ((Iris.ORA.op_monoN_right_ord x_exec hdist_si).trans hdist) x.property
    have hst_eq : x_st = stopTraceWorldCore A.view DivW (authStopTraceHCore box.val horizon tr) • zst :=
      Iris.OFE.Discrete.discrete_0 (hzst.le (Nat.zero_le n))
    have hv_st0 : ✓{0} (authStopTraceHCore (DivW := DivW) box.val horizon tr •
        ((x_exec.2.1 • x_m.2.1) • zst.2.1)) := by
      have h0 : ✓{0} (x_exec.2.1 • (x_m.2.1 • (authStopTraceHCore (DivW := DivW) box.val horizon tr • zst.2.1))) := by
        have hv0 := Iris.ORA.validN_of_le (Nat.zero_le n) hvn.2.1
        rw [hst_eq] at hv0
        exact hv0
      have hperm :
          x_exec.2.1 • (x_m.2.1 • (authStopTraceHCore (DivW := DivW) box.val horizon tr • zst.2.1)) =
          authStopTraceHCore (DivW := DivW) box.val horizon tr • ((x_exec.2.1 • x_m.2.1) • zst.2.1) := by
        rw [Iris.ORA.assoc (x := x_exec.2.1), Iris.ORA.comm (x := x_exec.2.1 • x_m.2.1),
            ← Iris.ORA.assoc (x := authStopTraceHCore (DivW := DivW) box.val horizon tr),
            Iris.ORA.comm (x := zst.2.1)]
      exact hperm ▸ h0
    rcases hrest : ((x_exec.2.1 • x_m.2.1) • zst.2.1) with ⟨restAuth, restFrag⟩
    have hrestAuth : restAuth = none := by
      cases restAuth with
      | none => rfl
      | some pa =>
        rcases pa with ⟨dq, _⟩
        rw [hrest] at hv_st0
        dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op,
          authStopTraceHCore, authStopTraceEffCore, Iris.optionOp] at hv_st0
        exact False.elim (dfrac_not_validN_own_one_op_eff dq hv_st0.1)
    subst hrestAuth
    have hrel_old :
        StopTraceViewRelCore M.State DivW 0
          (DiscreteVal.mk (((Sum.inl box.val, horizon), tr), (false, ({} : EffAuthCore DivW)))) restFrag := by
      rw [hrest] at hv_st0
      exact (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore M.State DivW) (n := 0)).mp hv_st0
    have her : restFrag.2.isErasedOnly := hrel_old.2.2.2
    let k_spent : Nat := restFrag.2.memSpent.val
    let eff0 : List (AsmCore.Effect DivW) := [.memRead 0#64 k_spent]
    let x_st' : WorldURCore A.view DivW :=
      stopTraceWorldCore A.view DivW (authStopTraceEffCore box.val tr true eff0 (A.stateDit s) none horizon) • zst
    let x' : WorldURCore A.view DivW := x_exec • (x_m • x_st')
    have hv_x' : ✓{n} x' := by
      refine ⟨?_, ⟨?_, ?_⟩⟩
      · have hm_eq : x'.1 = (x_exec • (x_m • x_st)).1 := by
          rw [hst_eq]; rfl
        rw [hm_eq]; exact hvn.1
      · have hperm' :
            x'.2.1 =
            authStopTraceEffCore box.val tr true eff0 (A.stateDit s) none horizon •
              ((x_exec.2.1 • x_m.2.1) • zst.2.1) := by
          change x_exec.2.1 • (x_m.2.1 • (authStopTraceEffCore box.val tr true eff0 (A.stateDit s) none horizon • zst.2.1)) = _
          rw [Iris.ORA.assoc (x := x_exec.2.1), Iris.ORA.comm (x := x_exec.2.1 • x_m.2.1),
              ← Iris.ORA.assoc (x := authStopTraceEffCore box.val tr true eff0 (A.stateDit s) none horizon),
              Iris.ORA.comm (x := zst.2.1)]
        rw [hperm', hrest]
        refine (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore M.State DivW) (n := n)).mpr ?_
        refine ⟨hrel_old.1, hrel_old.2.1, hrel_old.2.2.1, ?_⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, trivial, ?_, fun _ => her⟩
        · rcases her.1 with he | he <;> (rw [he]; trivial)
        · rcases her.2.1 with hc | hc <;> (rw [hc]; trivial)
        · rcases her.2.2.1 with hs | hs <;> (rw [hs]; trivial)
        · rw [her.2.2.2.1]; trivial
        · intro ag hag; rw [her.2.2.2.2] at hag; exact nomatch hag
        · change k_spent ≤ memAccessBytes [.memRead 0#64 k_spent]
          simp [memAccessBytes]
      · have hg_eq : x'.2.2 = (x_exec • (x_m • x_st)).2.2 := by
          rw [hst_eq]; rfl
        rw [hg_eq]; exact hvn.2.2
    have hsi' :
        iprop(StateInterpCore A.view DivW s ∗
          StopTraceEffInterpCore A.view DivW box.val tr true eff0 (A.stateDit s) none horizon)
          n ⟨x_m • x_st', Iris.ORA.validN_op_left (Iris.ORA.validN_ne (Iris.OFE.Dist.of_eq Iris.ORA.comm) hv_x')⟩ :=
      ⟨x_m, x_st', Iris.ORA.ordN_refl _, hm, Iris.IncOrd.incN_ordN ⟨zst, .rfl⟩⟩
    have happ :
        iprop(Body ∗ (StateInterpCore A.view DivW s ∗
          StopTraceEffInterpCore A.view DivW box.val tr true eff0 (A.stateDit s) none horizon)) ⊢
        iprop(⌜SafeRunTraceEffCore A.view.stateStatus A.view.stateOs (M.Step M.defaultProg) stepEffects
          (fun out _ => onExit out) (addHorizonCore box.val horizon) tr eff0 s⌝) := by
      have h1 :
          Body ⊢
          iprop(⌜(A.toEffArch stepEffects).view.stateStatus s = .Running ∧
              (A.toEffArch stepEffects).statePc s = pc ∧ tr.getLast? = some s⌝ -∗
            (StateInterpCore A.view DivW s ∗
              StopTraceEffInterpCore A.view DivW box.val tr true eff0 (A.stateDit s) none horizon) -∗
            |==> ⌜SafeRunTraceEffCore A.view.stateStatus A.view.stateOs (M.Step M.defaultProg) stepEffects
              (fun out _ => onExit out) (addHorizonCore box.val horizon) tr eff0 s⌝) := by
        dsimp only [Body]
        refine Iris.BI.and_elim_l.trans ?_
        unfold ExecAtEffStrictRawCore
        exact (((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
          (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim eff0)).trans
          (Iris.BI.forall_elim (none : Option Nat))).trans (Iris.BI.forall_elim s)
      have hrun' : (A.toEffArch stepEffects).view.stateStatus s = .Running := by
        change A.view.stateStatus s = .Running
        rw [hstatus]; exact hrun
      have h2 :
          Body ⊢
          iprop((StateInterpCore A.view DivW s ∗
              StopTraceEffInterpCore A.view DivW box.val tr true eff0 (A.stateDit s) none horizon) -∗
            |==> ⌜SafeRunTraceEffCore A.view.stateStatus A.view.stateOs (M.Step M.defaultProg) stepEffects
              (fun out _ => onExit out) (addHorizonCore box.val horizon) tr eff0 s⌝) :=
        (pure_sep_intro_l_core ⟨hrun', hpc, hlast⟩ h1).trans
          (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
      exact ((Iris.BI.sep_mono h2 .rfl).trans (Iris.BI.wand_elim .rfl)).trans bupd_pure_elim_core
    have hres := happ n ⟨x', hv_x'⟩ ⟨x_exec, x_m • x_st', Iris.ORA.ordN_refl _, hexec, hsi'⟩
    rw [hstatus, hos] at hres
    exact SafeRunTraceEffCore.to_safeRunTrace hres
  · apply Iris.BI.and_intro
    · unfold ExecAtOomRawCore
      refine Iris.BI.forall_intro fun oomBox => Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      refine Iris.BI.sep_assoc.mp.trans ?_
      refine ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp).trans ?_
      refine pure_sep_elim_l_core fun ⟨hrun, hpc⟩ => ?_
      refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
      intro n x hx
      rcases hx with ⟨x_exec, x_si, hdist, hexec, hsi⟩
      rcases hsi with ⟨x_m, x_st, hdist_si, hm, hst⟩
      obtain ⟨zst, hzst⟩ := Iris.OrdIncN.ordN_incN hst
      have hvn : ✓{n} (x_exec • (x_m • x_st)) :=
        Iris.ORA.validN_of_ordN ((Iris.ORA.op_monoN_right_ord x_exec hdist_si).trans hdist) x.property
      have hst_eq : x_st = stopTraceWorldCore A.view DivW (authStopTraceOomCore (State := M.State) (DivW := DivW) oomBox.val) • zst :=
        Iris.OFE.Discrete.discrete_0 (hzst.le (Nat.zero_le n))
      have hv_st0 : ✓{0} (authStopTraceOomCore (State := M.State) (DivW := DivW) oomBox.val •
          ((x_exec.2.1 • x_m.2.1) • zst.2.1)) := by
        have h0 : ✓{0} (x_exec.2.1 • (x_m.2.1 • (authStopTraceOomCore (State := M.State) (DivW := DivW) oomBox.val • zst.2.1))) := by
          have hv0 := Iris.ORA.validN_of_le (Nat.zero_le n) hvn.2.1
          rw [hst_eq] at hv0
          exact hv0
        have hperm :
            x_exec.2.1 • (x_m.2.1 • (authStopTraceOomCore (State := M.State) (DivW := DivW) oomBox.val • zst.2.1)) =
            authStopTraceOomCore (State := M.State) (DivW := DivW) oomBox.val • ((x_exec.2.1 • x_m.2.1) • zst.2.1) := by
          rw [Iris.ORA.assoc (x := x_exec.2.1), Iris.ORA.comm (x := x_exec.2.1 • x_m.2.1),
              ← Iris.ORA.assoc (x := authStopTraceOomCore (State := M.State) (DivW := DivW) oomBox.val),
              Iris.ORA.comm (x := zst.2.1)]
        exact hperm ▸ h0
      rcases hrest : ((x_exec.2.1 • x_m.2.1) • zst.2.1) with ⟨restAuth, restFrag⟩
      have hrestAuth : restAuth = none := by
        cases restAuth with
        | none => rfl
        | some pa =>
          rcases pa with ⟨dq, _⟩
          rw [hrest] at hv_st0
          dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op,
            authStopTraceOomCore, authStopTraceEffOomCore, Iris.optionOp] at hv_st0
          exact False.elim (dfrac_not_validN_own_one_op_eff dq hv_st0.1)
      subst hrestAuth
      have hrel_old :
          StopTraceViewRelCore M.State DivW 0
            (DiscreteVal.mk (((Sum.inr oomBox.val, none), ([] : List M.State)), (false, ({} : EffAuthCore DivW)))) restFrag := by
        rw [hrest] at hv_st0
        exact (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore M.State DivW) (n := 0)).mp hv_st0
      have her : restFrag.2.isErasedOnly := hrel_old.2.2.2
      let k_spent : Nat := restFrag.2.memSpent.val
      let eff0 : List (AsmCore.Effect DivW) := [.memRead 0#64 k_spent]
      let x_st' : WorldURCore A.view DivW :=
        stopTraceWorldCore A.view DivW (authStopTraceEffOomCore oomBox.val true eff0 (A.stateDit s) none) • zst
      let x' : WorldURCore A.view DivW := x_exec • (x_m • x_st')
      have hv_x' : ✓{n} x' := by
        refine ⟨?_, ⟨?_, ?_⟩⟩
        · have hm_eq : x'.1 = (x_exec • (x_m • x_st)).1 := by
            rw [hst_eq]; rfl
          rw [hm_eq]; exact hvn.1
        · have hperm' :
              x'.2.1 =
              authStopTraceEffOomCore oomBox.val true eff0 (A.stateDit s) none •
                ((x_exec.2.1 • x_m.2.1) • zst.2.1) := by
            change x_exec.2.1 • (x_m.2.1 • (authStopTraceEffOomCore oomBox.val true eff0 (A.stateDit s) none • zst.2.1)) = _
            rw [Iris.ORA.assoc (x := x_exec.2.1), Iris.ORA.comm (x := x_exec.2.1 • x_m.2.1),
                ← Iris.ORA.assoc (x := authStopTraceEffOomCore oomBox.val true eff0 (A.stateDit s) none),
                Iris.ORA.comm (x := zst.2.1)]
          rw [hperm', hrest]
          refine (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore M.State DivW) (n := n)).mpr ?_
          refine ⟨hrel_old.1, hrel_old.2.1, hrel_old.2.2.1, ?_⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, trivial, ?_, fun _ => her⟩
          · rcases her.1 with he | he <;> (rw [he]; trivial)
          · rcases her.2.1 with hc | hc <;> (rw [hc]; trivial)
          · rcases her.2.2.1 with hs | hs <;> (rw [hs]; trivial)
          · rw [her.2.2.2.1]; trivial
          · intro ag hag; rw [her.2.2.2.2] at hag; exact nomatch hag
          · change k_spent ≤ memAccessBytes [.memRead 0#64 k_spent]
            simp [memAccessBytes]
        · have hg_eq : x'.2.2 = (x_exec • (x_m • x_st)).2.2 := by
            rw [hst_eq]; rfl
          rw [hg_eq]; exact hvn.2.2
      have hsi' :
          iprop(StateInterpOomCore A.view DivW true s ∗
            StopTraceEffInterpOomCore A.view DivW oomBox.val true eff0 (A.stateDit s) none)
            n ⟨x_m • x_st', Iris.ORA.validN_op_left (Iris.ORA.validN_ne (Iris.OFE.Dist.of_eq Iris.ORA.comm) hv_x')⟩ :=
        ⟨x_m, x_st', Iris.ORA.ordN_refl _, hm, Iris.IncOrd.incN_ordN ⟨zst, .rfl⟩⟩
      have happ :
          iprop(Body ∗ (StateInterpOomCore A.view DivW true s ∗
            StopTraceEffInterpOomCore A.view DivW oomBox.val true eff0 (A.stateDit s) none)) ⊢
          iprop(⌜SafeRunEffOomOrCore A.view.stateStatus A.view.stateOs (M.Step M.defaultProg) stepEffects
            (fun out _ => onExit out) oomBox.val eff0 s⌝) := by
        have h1 :
            Body ⊢
            iprop(⌜(A.toEffArch stepEffects).view.stateStatus s = .Running ∧
                (A.toEffArch stepEffects).statePc s = pc⌝ -∗
              (StateInterpOomCore A.view DivW true s ∗
                StopTraceEffInterpOomCore A.view DivW oomBox.val true eff0 (A.stateDit s) none) -∗
              |==> ⌜SafeRunEffOomOrCore A.view.stateStatus A.view.stateOs (M.Step M.defaultProg) stepEffects
                (fun out _ => onExit out) oomBox.val eff0 s⌝) := by
          dsimp only [Body]
          refine Iris.BI.and_elim_r.trans (Iris.BI.and_elim_l.trans ?_)
          unfold ExecAtEffOomRawCore
          exact (((Iris.BI.forall_elim oomBox).trans (Iris.BI.forall_elim eff0)).trans
            (Iris.BI.forall_elim (none : Option Nat))).trans (Iris.BI.forall_elim s)
        have hrun' : (A.toEffArch stepEffects).view.stateStatus s = .Running := by
          change A.view.stateStatus s = .Running
          rw [hstatus]; exact hrun
        have h2 :
            Body ⊢
            iprop((StateInterpOomCore A.view DivW true s ∗
                StopTraceEffInterpOomCore A.view DivW oomBox.val true eff0 (A.stateDit s) none) -∗
              |==> ⌜SafeRunEffOomOrCore A.view.stateStatus A.view.stateOs (M.Step M.defaultProg) stepEffects
                (fun out _ => onExit out) oomBox.val eff0 s⌝) :=
          (pure_sep_intro_l_core ⟨hrun', hpc⟩ h1).trans
            (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
        exact ((Iris.BI.sep_mono h2 .rfl).trans (Iris.BI.wand_elim .rfl)).trans bupd_pure_elim_core
      have hres := happ n ⟨x', hv_x'⟩ ⟨x_exec, x_m • x_st', Iris.ORA.ordN_refl _, hexec, hsi'⟩
      rw [hstatus, hos] at hres
      exact SafeRunEffOomOrCore.to_safeRunOomOr hres
    · unfold ExecAtOomPartialRawCore StateInterpTraceHOomCore
      refine Iris.BI.forall_intro fun box => ?_
      refine Iris.BI.forall_intro fun horizon => ?_
      refine Iris.BI.forall_intro fun tr => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      refine ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp).trans ?_
      refine pure_sep_elim_l_core fun ⟨hrun, hpc, hlast⟩ => ?_
      refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
      intro n x hx
      rcases hx with ⟨x_exec, x_si, hdist, hexec, hsi⟩
      rcases hsi with ⟨x_m, x_st, hdist_si, hm, hst⟩
      obtain ⟨zst, hzst⟩ := Iris.OrdIncN.ordN_incN hst
      have hvn : ✓{n} (x_exec • (x_m • x_st)) :=
        Iris.ORA.validN_of_ordN ((Iris.ORA.op_monoN_right_ord x_exec hdist_si).trans hdist) x.property
      have hst_eq : x_st = stopTraceWorldCore A.view DivW (authStopTraceHCore box.val horizon tr) • zst :=
        Iris.OFE.Discrete.discrete_0 (hzst.le (Nat.zero_le n))
      have hv_st0 : ✓{0} (authStopTraceHCore (DivW := DivW) box.val horizon tr •
          ((x_exec.2.1 • x_m.2.1) • zst.2.1)) := by
        have h0 : ✓{0} (x_exec.2.1 • (x_m.2.1 • (authStopTraceHCore (DivW := DivW) box.val horizon tr • zst.2.1))) := by
          have hv0 := Iris.ORA.validN_of_le (Nat.zero_le n) hvn.2.1
          rw [hst_eq] at hv0
          exact hv0
        have hperm :
            x_exec.2.1 • (x_m.2.1 • (authStopTraceHCore (DivW := DivW) box.val horizon tr • zst.2.1)) =
            authStopTraceHCore (DivW := DivW) box.val horizon tr • ((x_exec.2.1 • x_m.2.1) • zst.2.1) := by
          rw [Iris.ORA.assoc (x := x_exec.2.1), Iris.ORA.comm (x := x_exec.2.1 • x_m.2.1),
              ← Iris.ORA.assoc (x := authStopTraceHCore (DivW := DivW) box.val horizon tr),
              Iris.ORA.comm (x := zst.2.1)]
        exact hperm ▸ h0
      rcases hrest : ((x_exec.2.1 • x_m.2.1) • zst.2.1) with ⟨restAuth, restFrag⟩
      have hrestAuth : restAuth = none := by
        cases restAuth with
        | none => rfl
        | some pa =>
          rcases pa with ⟨dq, _⟩
          rw [hrest] at hv_st0
          dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op,
            authStopTraceHCore, authStopTraceEffCore, Iris.optionOp] at hv_st0
          exact False.elim (dfrac_not_validN_own_one_op_eff dq hv_st0.1)
      subst hrestAuth
      have hrel_old :
          StopTraceViewRelCore M.State DivW 0
            (DiscreteVal.mk (((Sum.inl box.val, horizon), tr), (false, ({} : EffAuthCore DivW)))) restFrag := by
        rw [hrest] at hv_st0
        exact (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore M.State DivW) (n := 0)).mp hv_st0
      have her : restFrag.2.isErasedOnly := hrel_old.2.2.2
      let k_spent : Nat := restFrag.2.memSpent.val
      let eff0 : List (AsmCore.Effect DivW) := [.memRead 0#64 k_spent]
      let x_st' : WorldURCore A.view DivW :=
        stopTraceWorldCore A.view DivW (authStopTraceEffCore box.val tr true eff0 (A.stateDit s) none horizon) • zst
      let x' : WorldURCore A.view DivW := x_exec • (x_m • x_st')
      have hv_x' : ✓{n} x' := by
        refine ⟨?_, ⟨?_, ?_⟩⟩
        · have hm_eq : x'.1 = (x_exec • (x_m • x_st)).1 := by
            rw [hst_eq]; rfl
          rw [hm_eq]; exact hvn.1
        · have hperm' :
              x'.2.1 =
              authStopTraceEffCore box.val tr true eff0 (A.stateDit s) none horizon •
                ((x_exec.2.1 • x_m.2.1) • zst.2.1) := by
            change x_exec.2.1 • (x_m.2.1 • (authStopTraceEffCore box.val tr true eff0 (A.stateDit s) none horizon • zst.2.1)) = _
            rw [Iris.ORA.assoc (x := x_exec.2.1), Iris.ORA.comm (x := x_exec.2.1 • x_m.2.1),
                ← Iris.ORA.assoc (x := authStopTraceEffCore box.val tr true eff0 (A.stateDit s) none horizon),
                Iris.ORA.comm (x := zst.2.1)]
          rw [hperm', hrest]
          refine (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore M.State DivW) (n := n)).mpr ?_
          refine ⟨hrel_old.1, hrel_old.2.1, hrel_old.2.2.1, ?_⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, trivial, ?_, fun _ => her⟩
          · rcases her.1 with he | he <;> (rw [he]; trivial)
          · rcases her.2.1 with hc | hc <;> (rw [hc]; trivial)
          · rcases her.2.2.1 with hs | hs <;> (rw [hs]; trivial)
          · rw [her.2.2.2.1]; trivial
          · intro ag hag; rw [her.2.2.2.2] at hag; exact nomatch hag
          · change k_spent ≤ memAccessBytes [.memRead 0#64 k_spent]
            simp [memAccessBytes]
        · have hg_eq : x'.2.2 = (x_exec • (x_m • x_st)).2.2 := by
            rw [hst_eq]; rfl
          rw [hg_eq]; exact hvn.2.2
      have hsi' :
          iprop(StateInterpOomCore A.view DivW true s ∗
            StopTraceEffInterpCore A.view DivW box.val tr true eff0 (A.stateDit s) none horizon)
            n ⟨x_m • x_st', Iris.ORA.validN_op_left (Iris.ORA.validN_ne (Iris.OFE.Dist.of_eq Iris.ORA.comm) hv_x')⟩ :=
        ⟨x_m, x_st', Iris.ORA.ordN_refl _, hm, Iris.IncOrd.incN_ordN ⟨zst, .rfl⟩⟩
      have happ :
          iprop(Body ∗ (StateInterpOomCore A.view DivW true s ∗
            StopTraceEffInterpCore A.view DivW box.val tr true eff0 (A.stateDit s) none horizon)) ⊢
          iprop(⌜SafeRunTraceEffOomCore A.view.stateStatus A.view.stateOs (M.Step M.defaultProg) stepEffects
            (fun out _ => onExit out)
            (oomRelaxStopEffCore A.view.stateStatus A.view.stateOs (M.Step M.defaultProg) stepEffects
              (fun out _ => onExit out) (addHorizonCore box.val horizon))
            tr eff0 s⌝) := by
        have h1 :
            Body ⊢
            iprop(⌜(A.toEffArch stepEffects).view.stateStatus s = .Running ∧
                (A.toEffArch stepEffects).statePc s = pc ∧ tr.getLast? = some s⌝ -∗
              (StateInterpOomCore A.view DivW true s ∗
                StopTraceEffInterpCore A.view DivW box.val tr true eff0 (A.stateDit s) none horizon) -∗
              |==> ⌜SafeRunTraceEffOomCore A.view.stateStatus A.view.stateOs (M.Step M.defaultProg) stepEffects
                (fun out _ => onExit out)
                (oomRelaxStopEffCore A.view.stateStatus A.view.stateOs (M.Step M.defaultProg) stepEffects
                  (fun out _ => onExit out) (addHorizonCore box.val horizon))
                tr eff0 s⌝) := by
          dsimp only [Body]
          refine Iris.BI.and_elim_r.trans (Iris.BI.and_elim_r.trans ?_)
          unfold ExecAtEffOomPartialRawCore
          exact (((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
            (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim eff0)).trans
            (Iris.BI.forall_elim (none : Option Nat))).trans (Iris.BI.forall_elim s)
        have hrun' : (A.toEffArch stepEffects).view.stateStatus s = .Running := by
          change A.view.stateStatus s = .Running
          rw [hstatus]; exact hrun
        have h2 :
            Body ⊢
            iprop((StateInterpOomCore A.view DivW true s ∗
                StopTraceEffInterpCore A.view DivW box.val tr true eff0 (A.stateDit s) none horizon) -∗
              |==> ⌜SafeRunTraceEffOomCore A.view.stateStatus A.view.stateOs (M.Step M.defaultProg) stepEffects
                (fun out _ => onExit out)
                (oomRelaxStopEffCore A.view.stateStatus A.view.stateOs (M.Step M.defaultProg) stepEffects
                  (fun out _ => onExit out) (addHorizonCore box.val horizon))
                tr eff0 s⌝) :=
          (pure_sep_intro_l_core ⟨hrun', hpc, hlast⟩ h1).trans
            (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
        exact ((Iris.BI.sep_mono h2 .rfl).trans (Iris.BI.wand_elim .rfl)).trans bupd_pure_elim_core
      have hres := happ n ⟨x', hv_x'⟩ ⟨x_exec, x_m • x_st', Iris.ORA.ordN_refl _, hexec, hsi'⟩
      rw [hstatus, hos] at hres
      refine SafeRunTraceOomCore.mono_stop (fun tr' u hst => ?_)
        (SafeRunTraceEffOomCore.to_safeRunTraceOom hres)
      rcases hst with (hb | hh) | hp
      · exact Or.inl (Or.inl hb)
      · exact Or.inr hh
      · exact Or.inl (Or.inr hp)

end AtomSep
