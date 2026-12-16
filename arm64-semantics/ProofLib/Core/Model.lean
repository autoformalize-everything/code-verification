/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.World
public import ProofLib.Core.VaSlots
public import ProofLib.Core.ModelCore
public import Iris.BI.DerivedLaws

/-!
# Operational Execution Anchor, Step Soundness, & Adequacy (`ProofLib.Core.Model`)

- **Layer / Role**: Internal engine model (`ProofLib:Proof`, imported **privately** by
  `ProofLib.Logic.Core` and forbidden everywhere else by `tcb-map`).
- **Purpose**: Specializes the ISA-neutral execution model (`ProofLib.Core.ModelCore`) to
  AArch64 (`arm64Machine`, `arm64LinuxCpuView`, `arm64ModelArch`) and proves the AArch64-specific
  operational step rules:
  1. `Program.pureMem` stepping laws (`step_pureMem_non_svc_eq`, `step_pureMem_svc_iff`,
     `step_pureMem_exists_of_running`) and `arm64MachineOpLaws` / `arm64ModelArch`.
  2. Backward-compatible specializations of `SafeRun`, `SafeRunOr`, `SafeRunTrace`, `ExecAtRaw`,
     `ReachesRaw`, byte-level `Memory` lemmas, initial memory pool, adequacy, excused-stop,
     divergence, and partial-loop rules delegating to `ProofLib.Core.ModelCore`.
  3. AArch64 instruction and `SVC #0` invariant preservation (`UserVaMapped`, `SigStateInv`) and
     primitive step soundness rules for `execInstPure`, `TPIDR_EL0`, and Linux AArch64 syscalls.
-/

@[expose] public section

local stepindex Nat

namespace AtomSep

open Arm64 Arm64.Process

/-! ## Pure `bupd` Elimination in `UPred WorldUR` -/

/-- Soundness of the basic update modality on pure propositions in `UPred WorldUR`. -/
theorem bupd_pure_elim {φ : Prop} :
    (|==> (⌜φ⌝ : Iris.UPred WorldUR)) ⊢ ⌜φ⌝ :=
  bupd_pure_elim_core

theorem pure_sep_intro_l {φ : Prop} {P Q : Iris.UPred WorldUR} (hφ : φ) (h : P ⊢ Q) :
    P ⊢ iprop(⌜φ⌝ ∗ Q) :=
  pure_sep_intro_l_core hφ h

theorem pure_sep_elim_l {φ : Prop} {Q R : Iris.UPred WorldUR} (h : φ → (Q ⊢ R)) :
    iprop(⌜φ⌝ ∗ Q) ⊢ R :=
  pure_sep_elim_l_core h

theorem assert_pure_l {φ : Prop} {P : Iris.UPred WorldUR} (h : P ⊢ ⌜φ⌝) :
    P ⊢ iprop(⌜φ⌝ ∗ P) :=
  assert_pure_l_core h

private theorem sep_elim_l {P Q : Iris.UPred WorldUR} : iprop(P ∗ Q) ⊢ P :=
  sep_elim_l_core

private theorem sep_elim_r {P Q : Iris.UPred WorldUR} : iprop(P ∗ Q) ⊢ Q :=
  sep_elim_r_core

/-! ## Stepping Properties of `Program.pureMem` & Inductive Demonic Safety (`SafeRun`) -/

theorem step_status_running {prog : Program} {s s' : State} (h : Step prog s s') :
    s.status = .Running := by
  cases h <;> assumption

/-- Every non-`SVC #0` instruction step under `Program.pureMem` is deterministic and equals
    `execInstPure inst s`. -/
theorem step_pureMem_non_svc_eq {s s' : State} {inst : Instr}
    (hfetch : Program.pureMem.fetchMem s.mem s.pc = some inst)
    (h_not_svc : inst ≠ .system false 0#16)
    (hstep : Step Program.pureMem s s') :
    s' = execInstPure inst s := by
  cases hstep with
  | exec _ hf _ =>
    rw [hfetch] at hf
    injection hf with heq
    subst heq
    rfl
  | exec_svc _ hf _ =>
    rw [hfetch] at hf
    injection hf with heq
    exact absurd heq h_not_svc
  | halt_unmapped _ hf =>
    rw [hfetch] at hf
    cases hf

/-- At a running state fetching `SVC #0`, `Step Program.pureMem s s'` holds iff
    `evalSvcRel Syscall.standard s s'`. -/
theorem step_pureMem_svc_iff {s s' : State}
    (hrun : s.status = .Running)
    (hfetch : Program.pureMem.fetchMem s.mem s.pc = some (.system false 0#16)) :
    Step Program.pureMem s s' ↔ evalSvcRel Syscall.standard s s' := by
  constructor
  · intro hstep
    cases hstep with
    | exec _ hf h_not_svc =>
      rw [hfetch] at hf
      injection hf with heq
      exact absurd heq.symm h_not_svc
    | exec_svc _ _ hsvc => exact hsvc
    | halt_unmapped _ hf =>
      rw [hfetch] at hf
      cases hf
  · intro hsvc
    exact Step.exec_svc hrun hfetch hsvc

private theorem syscallRel_ofFn_total (f : State → State) (s : State) :
    ∃ sRaw, SvcRel.ofFn f s sRaw :=
  ⟨f s, rfl⟩

private theorem ite_exists {c : Prop} [inst : Decidable c] {P Q : State → Prop}
    (hp : ∃ s', P s') (hq : ∃ s', Q s') : ∃ s', if c then P s' else Q s' := by
  cases inst
  · exact hq
  · exact hp

private theorem execMmapRel_total (s : State) : ∃ sRaw, execMmapRel s sRaw := by
  unfold execMmapRel AsmCore.execMmapRel
  dsimp only [arm64Abi, arm64Args]
  rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl]
  apply ite_exists; · exact ⟨_, rfl⟩
  apply ite_exists; · exact ⟨_, rfl⟩
  apply ite_exists
  · repeat (first | apply ite_exists | exact ⟨_, rfl⟩)
  · by_cases h : ∃ base, ValidMmapAddr s.mem base (Arm64.pageAlignUp (s.readReg64 Reg.x1).toNat)
    · obtain ⟨base, hbase⟩ := h
      exact ⟨_, Or.inl ⟨base, hbase, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨h, rfl⟩⟩

private theorem execMremapRel_total (s : State) : ∃ sRaw, execMremapRel s sRaw := by
  unfold execMremapRel AsmCore.execMremapRel
  dsimp only [arm64Abi, arm64Args]
  apply ite_exists; · exact ⟨_, rfl⟩
  apply ite_exists; · exact ⟨_, rfl⟩
  apply ite_exists; · exact ⟨_, rfl⟩
  exact ⟨_, Or.inl rfl⟩

private theorem execGetrandomRel_total (s : State) : ∃ sRaw, execGetrandomRel s sRaw := by
  unfold execGetrandomRel AsmCore.execGetrandomRel
  dsimp only [arm64Abi, arm64Args]
  apply ite_exists; · exact ⟨_, rfl⟩
  apply ite_exists; · exact ⟨_, rfl⟩
  apply ite_exists
  · exact ite_exists ⟨_, rfl⟩ ⟨_, rfl⟩
  · apply ite_exists
    · exact ite_exists ⟨_, rfl⟩ ⟨_, rfl⟩
    · exact ⟨_, List.replicate (s.readReg64 Reg.x1).toNat 0#8, List.length_replicate, rfl⟩

private theorem execClockGettimeRel_total (s : State) : ∃ sRaw, execClockGettimeRel s sRaw := by
  unfold execClockGettimeRel AsmCore.execClockGettimeRel
  dsimp only [arm64Abi, arm64Args]
  apply ite_exists; · exact ⟨_, rfl⟩
  apply ite_exists; · exact ⟨_, rfl⟩
  exact ⟨_, ⟨0, 0⟩, rfl⟩

private theorem execSchedGetaffinityRel_total (s : State) :
    ∃ sRaw, execSchedGetaffinityRel s sRaw := by
  unfold execSchedGetaffinityRel AsmCore.execSchedGetaffinityRel
  dsimp only [arm64Abi, arm64Args]
  apply ite_exists; · exact ⟨_, rfl⟩
  by_cases hlt : ((s.readReg64 Reg.x1).truncate 32 * 8#32).toNat < 1
  · exact ⟨_, 1, Nat.le_refl 1, by omega, by simp only [hlt, ↓reduceIte]; rfl⟩
  · exact ⟨_, 1, Nat.le_refl 1, by omega, by simp only [hlt, ↓reduceIte]; exact Or.inl rfl⟩

private theorem syscall_dispatch_total :
    ∀ (table : List (BitVec 64 × Syscall.SyscallRel)),
      (∀ p ∈ table, ∀ s, ∃ sRaw, p.2 s sRaw) →
      ∀ s, ∃ sRaw, Syscall.dispatch table s sRaw
  | [], _, s => ⟨_, rfl⟩
  | (nr, h) :: rest, hall, s => by
    unfold Syscall.dispatch List.find?
    cases nr == s.readReg64 Reg.x8
    · exact syscall_dispatch_total rest (fun p hp => hall p (List.mem_cons_of_mem _ hp)) s
    · exact hall (nr, h) (List.Mem.head _) s

/-- Every state has at least one `Syscall.standard` post-state. -/
theorem syscall_standard_total (s : State) : ∃ sRaw, Syscall.standard s sRaw := by
  refine syscall_dispatch_total Syscall.standardTable (fun p hp => ?_) s
  simp only [Syscall.standardTable, Syscall.stdioTable, Syscall.fileIoOnlyTable,
    Syscall.pollTable, Syscall.allocTable, Syscall.signalsTable, Syscall.timeTable,
    Syscall.randomTable, Syscall.miscTable, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with (((((((hp | hp) | hp) | hp) | hp) | hp) | hp) | hp)
  · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact syscallRel_ofFn_total _
  · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact syscallRel_ofFn_total _
  · rcases hp with rfl; exact syscallRel_ofFn_total _
  · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact syscallRel_ofFn_total _
    · exact syscallRel_ofFn_total _
    · exact execMremapRel_total
    · exact execMmapRel_total
    · exact syscallRel_ofFn_total _
    · exact syscallRel_ofFn_total _
  · rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact syscallRel_ofFn_total _
  · rcases hp with rfl; exact execClockGettimeRel_total
  · rcases hp with rfl; exact execGetrandomRel_total
  · rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact syscallRel_ofFn_total _
    · exact syscallRel_ofFn_total _
    · exact execSchedGetaffinityRel_total
    · exact syscallRel_ofFn_total _
    · exact syscallRel_ofFn_total _

/-- Every `.Running` state can take at least one `Step Program.pureMem` transition. -/
theorem step_pureMem_exists_of_running {s : State} (hrun : s.status = .Running) :
    ∃ s', Step Program.pureMem s s' := by
  cases hfetch : Program.pureMem.fetchMem s.mem s.pc with
  | none =>
    exact ⟨_, Step.halt_unmapped hrun hfetch⟩
  | some inst =>
    by_cases hsvc : inst = .system false 0#16
    · subst hsvc
      obtain ⟨sRaw, hsRaw⟩ := syscall_standard_total s
      exact ⟨{ wrapSvcState s sRaw with sve := s.sve },
        Step.exec_svc hrun hfetch ⟨sRaw, s.sve, hsRaw, rfl, rfl⟩⟩
    · exact ⟨execInstPure inst s, Step.exec hrun hfetch hsvc⟩


/-- `k`-step transition relation for `prog` (`StepsNCore arm64Machine`). -/
abbrev StepsN (prog : Program) : Nat → State → State → Prop :=
  StepsNCore arm64Machine prog

namespace StepsN
abbrev zero {prog : Program} (s : State) : StepsN prog 0 s s :=
  @StepsNCore.zero arm64Machine prog s
abbrev succ {prog : Program} {k : Nat} {s1 s2 s3 : State}
    (h1 : Step prog s1 s2) (h2 : StepsN prog k s2 s3) : StepsN prog (k + 1) s1 s3 :=
  @StepsNCore.succ arm64Machine prog k s1 s2 s3 h1 h2
end StepsN

/-- Extract a concrete step count `k` from `Steps prog s1 s2`. -/
theorem steps_to_stepsN {prog : Program} {s1 s2 : State} (h : Steps prog s1 s2) :
    ∃ k : Nat, StepsN prog k s1 s2 := by
  induction h with
  | refl s => exact ⟨0, StepsN.zero s⟩
  | step h1 _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, StepsN.succ h1 hk⟩

/-- AArch64 small-step / multi-step operational laws instantiating `MachineOpLaws arm64Machine`. -/
def arm64MachineOpLaws : MachineOpLaws arm64Machine where
  stepEffects := Arm64.stepEffects
  step_status_running := step_status_running
  steps_refl := fun s => .refl s
  steps_step := fun h1 h2 => .step h1 h2
  steps_to_stepsN := steps_to_stepsN
  stepsTrace_refl := fun s => .refl s
  stepsTrace_step := fun h1 h2 => .step h1 h2
  stepsTrace_ind := @fun _ P hrefl hstep _ _ _ h =>
    Arm64.StepsTrace.rec (motive := fun a b tr _ => P a b tr)
      hrefl (fun h1 h2 ih => hstep _ _ _ _ h1 h2 ih) h
  stepReachesTrace_here := fun h => .here h
  stepReachesTrace_step := fun hr hp hn => .step hr hp hn
  stepReachesTrace_ind := @fun _ _ P hhere hstep _ _ h =>
    Arm64.StepReachesTrace.rec (motive := fun s tr _ => P s tr)
      (fun hd => hhere _ _ hd) (fun hr hp hn ih => hstep _ _ hr hp hn ih) h

/-- AArch64 instantiation of `LinuxModelArch` connecting `arm64Machine` and `arm64LinuxCpuView`. -/
def arm64ModelArch : LinuxModelArch arm64Machine MachineRegs RegWidth where
  view := arm64LinuxCpuView
  statePc := fun s => s.pc
  stateDit := fun s => s.dit
  opLaws := arm64MachineOpLaws
  step_exists_of_running := step_pureMem_exists_of_running

/-- Inductive demonic total-correctness witness over `Step Program.pureMem`. -/
abbrev SafeRun (onExit : ProcessOutcome → Prop) : State → Prop :=
  SafeRunCore (fun s : State => s.status) (fun s : State => s.os) (Step Program.pureMem) onExit

namespace SafeRun

abbrev exited {onExit : ProcessOutcome → Prop} {s : State} {code : BitVec 64}
    (hst : s.status = .Exited code) (hout : onExit (ProcessOutcome.ofState code s)) :
    SafeRun onExit s := SafeRunCore.exited hst hout

abbrev signaled {onExit : ProcessOutcome → Prop} {s : State} {sig : BitVec 7}
    (hst : s.status = .Signaled sig) (hout : onExit (ProcessOutcome.ofSignal sig s)) :
    SafeRun onExit s := SafeRunCore.signaled hst hout

abbrev step {onExit : ProcessOutcome → Prop} {s : State}
    (hrun : s.status = .Running) (hprog : ∃ s', Step Program.pureMem s s')
    (hnext : ∀ s', Step Program.pureMem s s' → SafeRun onExit s') :
    SafeRun onExit s := SafeRunCore.step hrun hprog hnext

theorem mono {onExit1 onExit2 : ProcessOutcome → Prop}
    (himp : ∀ out, onExit1 out → onExit2 out) {s : State}
    (h : SafeRun onExit1 s) : SafeRun onExit2 s :=
  SafeRunCore.mono himp h

theorem steps_inv {onExit : ProcessOutcome → Prop} {s0 s' : State} {tr : List Effect}
    (h : SafeRun onExit s0) (hsteps : StepsTrace Program.pureMem s0 s' tr) :
    SafeRun onExit s' :=
  SafeRunCore.steps_inv arm64MachineOpLaws h hsteps

theorem to_processPartialRunsTo {onExit : ProcessOutcome → Prop} {s0 : State}
    (h : SafeRun onExit s0) :
    ProcessPartialRunsTo Program.pureMem s0 onExit (fun _ => False) :=
  SafeRunCore.to_processPartialRunsTo arm64MachineOpLaws h

theorem to_processRunsTo {onExit : ProcessOutcome → Prop} {s0 : State}
    (h : SafeRun onExit s0) :
    ProcessRunsTo Program.pureMem s0 onExit (fun _ => False) :=
  SafeRunCore.to_processRunsTo arm64MachineOpLaws h

end SafeRun

/-- Inductive demonic OOM-tolerant safety witness over `Step Program.pureMem`. -/
abbrev SafeRunOom (onExit : ProcessOutcome → Prop) : State → Prop :=
  SafeRunOomCore (fun s : State => s.status) (fun s : State => s.os) (Step Program.pureMem) onExit

/-- Inductive demonic safety witness for `Program.pureMem` up to termination or excused stop. -/
abbrev SafeRunOr (onExit : ProcessOutcome → Prop) (onStop : State → Prop) : State → Prop :=
  SafeRunOrCore (fun s : State => s.status) (fun s : State => s.os) (Step Program.pureMem) onExit onStop

namespace SafeRunOr

abbrev exited {onExit : ProcessOutcome → Prop} {onStop : State → Prop} {s : State} {code : BitVec 64}
    (hst : s.status = .Exited code) (hout : onExit (ProcessOutcome.ofState code s)) :
    SafeRunOr onExit onStop s := SafeRunOrCore.exited hst hout

abbrev signaled {onExit : ProcessOutcome → Prop} {onStop : State → Prop} {s : State} {sig : BitVec 7}
    (hst : s.status = .Signaled sig) (hout : onExit (ProcessOutcome.ofSignal sig s)) :
    SafeRunOr onExit onStop s := SafeRunOrCore.signaled hst hout

abbrev stop {onExit : ProcessOutcome → Prop} {onStop : State → Prop} {s : State}
    (hrun : s.status = .Running) (hstop : onStop s) :
    SafeRunOr onExit onStop s := SafeRunOrCore.stop hrun hstop

abbrev step {onExit : ProcessOutcome → Prop} {onStop : State → Prop} {s : State}
    (hrun : s.status = .Running) (hprog : ∃ s', Step Program.pureMem s s')
    (hnext : ∀ s', Step Program.pureMem s s' → SafeRunOr onExit onStop s') :
    SafeRunOr onExit onStop s := SafeRunOrCore.step hrun hprog hnext

theorem mono {onExit1 onExit2 : ProcessOutcome → Prop} {onStop1 onStop2 : State → Prop}
    (hexit : ∀ out, onExit1 out → onExit2 out)
    (hstop : ∀ s, onStop1 s → onStop2 s)
    {s : State} (h : SafeRunOr onExit1 onStop1 s) :
    SafeRunOr onExit2 onStop2 s :=
  SafeRunOrCore.mono hexit hstop h

theorem mono_exit {onExit1 onExit2 : ProcessOutcome → Prop} {onStop : State → Prop}
    (himp : ∀ out, onExit1 out → onExit2 out) {s : State}
    (h : SafeRunOr onExit1 onStop s) : SafeRunOr onExit2 onStop s :=
  SafeRunOrCore.mono_exit himp h

theorem of_safeRun {onExit : ProcessOutcome → Prop} {onStop : State → Prop} {s : State}
    (h : SafeRun onExit s) : SafeRunOr onExit onStop s :=
  SafeRunOrCore.of_safeRun h

theorem to_safeRun_or_stop {onExit : ProcessOutcome → Prop} {onStop : State → Prop} {s0 : State}
    (h : SafeRunOr onExit onStop s0) :
    SafeRun onExit s0 ∨ (∃ u, Steps Program.pureMem s0 u ∧ u.status = .Running ∧ onStop u) :=
  SafeRunOrCore.to_safeRun_or_stop arm64MachineOpLaws h

theorem iff_safeRun {onExit : ProcessOutcome → Prop} {s : State} :
    SafeRunOr onExit (fun _ => False) s ↔ SafeRun onExit s :=
  SafeRunOrCore.iff_safeRun arm64MachineOpLaws

theorem to_processRunsTo_or_stop {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {s0 : State} (h : SafeRunOr onExit onStop s0) :
    ProcessRunsTo Program.pureMem s0 onExit (fun _ => False) ∨
      (∃ u, Steps Program.pureMem s0 u ∧ u.status = .Running ∧ onStop u) :=
  SafeRunOrCore.to_processRunsTo_or_stop arm64MachineOpLaws h

theorem to_processPartialRunsTo {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {oom : State → Prop} {s0 : State}
    (h : SafeRunOr onExit onStop s0)
    (hstop_part : ∀ u, u.status = .Running → onStop u →
      ProcessPartialRunsTo Program.pureMem u onExit oom) :
    ProcessPartialRunsTo Program.pureMem s0 onExit oom :=
  SafeRunOrCore.to_processPartialRunsTo arm64MachineOpLaws h hstop_part

end SafeRunOr

theorem stepsTrace_to_steps {prog : Program} {s1 s2 : State} {tr : List Effect}
    (h : StepsTrace prog s1 s2 tr) : Steps prog s1 s2 :=
  stepsTrace_to_steps_core arm64MachineOpLaws h

theorem not_processRunsTo_of_steps_diverges {s0 u : State}
    {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (hsteps : Steps Program.pureMem s0 u)
    (hdiv : ∀ sf, Steps Program.pureMem u sf → sf.status = .Running) :
    ¬ ProcessRunsTo Program.pureMem s0 onExit oom tracePost :=
  not_processRunsTo_of_steps_diverges_core arm64MachineOpLaws hsteps hdiv

/-- Trace-indexed demonic safety witness for `ExecAtRaw`. -/
abbrev SafeRunTrace (onExit : ProcessOutcome → Prop) (onStop : StopPred) :
    List State → State → Prop :=
  SafeRunTraceCore (fun s : State => s.status) (fun s : State => s.os) (Step Program.pureMem) onExit onStop

theorem SafeRun.to_safeRunTrace {onExit : ProcessOutcome → Prop} {onStop : StopPred}
    {tr : List State} {s : State} (h : SafeRun onExit s) :
    SafeRunTrace onExit onStop tr s :=
  SafeRunCore.to_safeRunTrace h

theorem SafeRunTrace.exited {onExit : ProcessOutcome → Prop} {onStop : StopPred}
    {tr : List State} {s : State} {code : BitVec 64}
    (hst : s.status = .Exited code) (hout : onExit (ProcessOutcome.ofState code s)) :
    SafeRunTrace onExit onStop tr s :=
  SafeRunTraceCore.exited hst hout

theorem SafeRunTrace.signaled {onExit : ProcessOutcome → Prop} {onStop : StopPred}
    {tr : List State} {s : State} {sig : BitVec 7}
    (hst : s.status = .Signaled sig) (hout : onExit (ProcessOutcome.ofSignal sig s)) :
    SafeRunTrace onExit onStop tr s :=
  SafeRunTraceCore.signaled hst hout

theorem SafeRunTrace.stop {onExit : ProcessOutcome → Prop} {onStop : StopPred}
    {tr : List State} {s : State} (hrun : s.status = .Running) (hstop : onStop tr s) :
    SafeRunTrace onExit onStop tr s :=
  SafeRunTraceCore.stop hrun hstop

theorem SafeRunTrace.step {onExit : ProcessOutcome → Prop} {onStop : StopPred}
    {tr : List State} {s : State}
    (hrun : s.status = .Running) (hprog : ∃ s', Step Program.pureMem s s')
    (hnext : ∀ s', Step Program.pureMem s s' → SafeRunTrace onExit onStop (tr ++ [s']) s') :
    SafeRunTrace onExit onStop tr s :=
  SafeRunTraceCore.step hrun hprog hnext

theorem SafeRunTrace.mono_exit {onExit1 onExit2 : ProcessOutcome → Prop} {onStop : StopPred}
    (himp : ∀ out, onExit1 out → onExit2 out) {tr : List State} {s : State}
    (h : SafeRunTrace onExit1 onStop tr s) :
    SafeRunTrace onExit2 onStop tr s :=
  SafeRunTraceCore.mono_exit himp h

theorem SafeRunTrace.mono_stop {onExit : ProcessOutcome → Prop} {onStop1 onStop2 : StopPred}
    (himp : ∀ tr s, onStop1 tr s → onStop2 tr s) {tr : List State} {s : State}
    (h : SafeRunTrace onExit onStop1 tr s) :
    SafeRunTrace onExit onStop2 tr s :=
  SafeRunTraceCore.mono_stop himp h

theorem stepsN_to_stepsTrace {prog : Program} {k : Nat} {s1 s2 : State}
    (h : StepsN prog k s1 s2) : ∃ tr : List Effect, StepsTrace prog s1 s2 tr :=
  stepsN_to_stepsTrace_core arm64MachineOpLaws h

/-- Combine a stop predicate `onStop` with an optional trace-length cutoff `horizon`. -/
abbrev addHorizon (onStop : StopPred) (horizon : Option Nat) : StopPred :=
  addHorizonCore onStop horizon

theorem safeRunTrace_stepsN_partial {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {tr : List State} {u sf : State} {M k : Nat}
    (hsafe : SafeRunTrace onExit (addHorizon (fun _ st => onStop st) (some M)) tr u)
    (hstop_elim : ∀ st, st.status = .Running → onStop st →
      ProcessPartialRunsTo Program.pureMem st onExit (fun _ => False))
    (hsteps : StepsN Program.pureMem k u sf)
    (hlen : tr.length + k < M) :
    (∃ out, ProcessTerminatedOutcome sf out ∧ onExit out ∧ True) ∨
    (sf.status = .OutOfMemory ∧ False) ∨
    (sf.status = .Running ∧ ∃ sf', Step Program.pureMem sf sf') :=
  safeRunTraceCore_stepsN_partial arm64MachineOpLaws hsafe hstop_elim hsteps hlen

theorem SafeRunTrace.to_safeRunOr {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {tr : List State} {s : State}
    (h : SafeRunTrace onExit (fun _ st => onStop st) tr s) :
    SafeRunOr onExit onStop s :=
  SafeRunTraceCore.to_safeRunOr h

theorem safeRunTrace_stepsN_running {tr : List State} {u sf : State} {M k : Nat}
    (hsafe : SafeRunTrace (fun _ => False) (fun tr' _ => M ≤ tr'.length) tr u)
    (hsteps : StepsN Program.pureMem k u sf)
    (hlen : tr.length + k ≤ M) :
    sf.status = .Running :=
  safeRunTraceCore_stepsN_running hsafe hsteps hlen

theorem safeRunTrace_stepsN_running_step {tr : List State} {u sf : State} {M k : Nat}
    (hsafe : SafeRunTrace (fun _ => False) (fun tr' _ => M ≤ tr'.length) tr u)
    (hsteps : StepsN Program.pureMem k u sf)
    (hlen : tr.length + k < M) :
    sf.status = .Running ∧ ∃ sf', Step Program.pureMem sf sf' :=
  safeRunTraceCore_stepsN_running_step hsafe hsteps hlen

/-! ## Execution Anchor `ExecAtRaw` & Modality Absorption -/

abbrev StateInterpTraceH (onStop : StopPred) (horizon : Option Nat) (tr : List State) (s : State) :
    Iris.UPred WorldUR :=
  StateInterpTraceHCore arm64LinuxCpuView RegWidth onStop horizon tr s

abbrev StateInterpTrace (onStop : StopPred) (tr : List State) (s : State) : Iris.UPred WorldUR :=
  StateInterpTraceCore arm64LinuxCpuView RegWidth onStop tr s

/-- Continuation-passing execution anchor at `pc` in `UPred WorldUR`. -/
abbrev ExecAtRaw (onExit : ProcessOutcome → Prop) (pc : BitVec 64) : Iris.UPred WorldUR :=
  ExecAtRawCore arm64ModelArch onExit pc

theorem bupd_execAtRaw {onExit : ProcessOutcome → Prop} {pc : BitVec 64} :
    (|==> ExecAtRaw onExit pc) ⊢ ExecAtRaw onExit pc :=
  bupd_execAtRawCore arm64ModelArch

theorem execAtRaw_mono {onExit1 onExit2 : ProcessOutcome → Prop}
    (himp : ∀ out, onExit1 out → onExit2 out) (pc : BitVec 64) :
    ExecAtRaw onExit1 pc ⊢ ExecAtRaw onExit2 pc :=
  execAtRawCore_mono arm64ModelArch himp pc

/-! ## Byte-Level `Memory` Lemmas & `MachineRelProp` Correspondence -/

theorem add_one_add_ofNat64 (addr : BitVec 64) (j : Nat) :
    (addr + 1#64) + BitVec.ofNat 64 j = addr + BitVec.ofNat 64 (j + 1) :=
  add_one_add_ofNat64_core addr j

theorem concat_leBytes32 (w : BitVec 32) :
    ((w.extractLsb' 24 8 ++ w.extractLsb' 16 8) ++ w.extractLsb' 8 8) ++ w.extractLsb' 0 8 = w :=
  concat_leBytes32_core w

/-- Executable instruction fetch from `fragCodeAt pc (leBytes32 word)`. -/
theorem fetchMem_of_fragCodeAt_word {s : State} {pc : BitVec 64} {word : BitVec 32}
    {inst : Instr} {bf : MachineFrag}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hrel : MachineRelProp s (fragCodeAt pc (leBytes32 word) • bf)) :
    Program.pureMem.fetchMem s.mem pc = some inst := by
  obtain ⟨hexec, hr32⟩ := canExec_and_read32_of_fragCodeAt_word_core arm64LinuxCpuView hrel
  change s.mem.canExec pc 4 = true at hexec
  change s.mem.read32 pc = word at hr32
  simp [CpuProgram.fetchMem, halign, hexec, hr32, hdec]

theorem allPerm_of_pointwise {m : Memory} {p : Option Perm → Bool} {addr : BitVec 64} {n : Nat}
    (h : ∀ i, i < n → p (m.perm (addr + BitVec.ofNat 64 i)) = true) :
    m.allPerm p addr n = true :=
  allPerm_of_pointwise_core h

theorem metaReadable_eq_not_isLazyFree (m : Memory) (addr : BitVec 64) :
    m.metaReadable addr = !m.isLazyFree addr :=
  metaReadable_eq_not_isLazyFree_core m addr

theorem allNoLazyFree_of_pointwise {m : Memory} {addr : BitVec 64} {n : Nat}
    (h : ∀ i, i < n → m.isLazyFree (addr + BitVec.ofNat 64 i) = false) :
    m.allNoLazyFree addr n = true :=
  allNoLazyFree_of_pointwise_core h

theorem allMetaReadable_of_pointwise {m : Memory} {addr : BitVec 64} {n : Nat}
    (h : ∀ i, i < n → m.isLazyFree (addr + BitVec.ofNat 64 i) = false) :
    m.allMetaReadable addr n = true :=
  allMetaReadable_of_pointwise_core h

theorem readBytes_of_pointwise {m : Memory} {addr : BitVec 64} {bs : List (BitVec 8)}
    (h : ∀ (i : Nat) (hi : i < bs.length), m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    m.readBytes addr bs.length = bs :=
  readBytes_of_pointwise_core h

theorem canRead_and_readBytes_of_fragPtsTo {s : State} {addr : BitVec 64} {dq : Iris.DFrac}
    {bs : List (BitVec 8)} {bf : MachineFrag}
    (hrel : MachineRelProp s (fragPtsTo addr dq bs • bf)) :
    bs.length ≤ 2 ^ 64 ∧
    s.mem.canRead addr bs.length = true ∧
    s.mem.readBytes addr bs.length = bs ∧
    (∀ (i : Nat) (hi : i < bs.length), s.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :=
  canRead_and_readBytes_of_fragPtsToCore arm64LinuxCpuView hrel

@[simp]
theorem perm_write8 (m : Memory) (addr : BitVec 64) (val : BitVec 8) (a : BitVec 64) :
    (m.write8 addr val).perm a = m.perm a :=
  perm_write8_core m addr val a

@[simp]
theorem read8_write8_self (m : Memory) (addr : BitVec 64) (val : BitVec 8) :
    (m.write8 addr val).read8 addr = val :=
  read8_write8_self_core m addr val

theorem read8_write8_ne (m : Memory) {addr a : BitVec 64} (val : BitVec 8) (hne : a ≠ addr) :
    (m.write8 addr val).read8 a = m.read8 a :=
  read8_write8_ne_core m val hne

@[simp]
theorem isLazyFree_write8_self (m : Memory) (addr : BitVec 64) (val : BitVec 8) :
    (m.write8 addr val).isLazyFree addr = false :=
  isLazyFree_write8_self_core m addr val

theorem cells_write8_ne (m : Memory) {addr a : BitVec 64} (val : BitVec 8) (hne : a ≠ addr) :
    (m.write8 addr val).cells a = m.cells a :=
  cells_write8_ne_core m val hne

@[simp]
theorem perm_writeBytes (m : Memory) (base : BitVec 64) (bs : List (BitVec 8)) (a : BitVec 64) :
    (m.writeBytes base bs).perm a = m.perm a :=
  perm_writeBytes_core m base bs a

theorem writeBytes_pointwise (m : Memory) (base : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64) (a : BitVec 64) :
    (if hIdx : (a - base).toNat < bs.length then
      (m.writeBytes base bs).read8 a = bs[(a - base).toNat]'hIdx ∧
      (m.writeBytes base bs).isLazyFree a = false
    else
      (m.writeBytes base bs).cells a = m.cells a) :=
  writeBytes_pointwise_core m base bs hlen a

theorem write16_eq_writeBytes (m : Memory) (addr : BitVec 64) (v : BitVec 16) :
    m.write16 addr v = m.writeBytes addr (leBytes16 v) :=
  write16_eq_writeBytes_core m addr v

theorem write32_eq_writeBytes (m : Memory) (addr : BitVec 64) (v : BitVec 32) :
    m.write32 addr v = m.writeBytes addr (leBytes32 v) :=
  write32_eq_writeBytes_core m addr v

theorem writeBytes_append (m : Memory) (addr : BitVec 64) (bs1 bs2 : List (BitVec 8)) :
    (m.writeBytes addr bs1).writeBytes (addr + BitVec.ofNat 64 bs1.length) bs2 =
      m.writeBytes addr (bs1 ++ bs2) :=
  writeBytes_append_core m addr bs1 bs2

theorem write64_eq_writeBytes (m : Memory) (addr : BitVec 64) (v : BitVec 64) :
    m.write64 addr v = m.writeBytes addr (leBytes64 v) :=
  write64_eq_writeBytes_core m addr v

theorem write128_eq_writeBytes (m : Memory) (addr : BitVec 64) (v : BitVec 128) :
    m.write128 addr v = m.writeBytes addr (leBytes128 v) :=
  write128_eq_writeBytes_core m addr v

theorem isAnon_write8 (m : Memory) (addr : BitVec 64) (val : BitVec 8) (a : BitVec 64) :
    (m.write8 addr val).isAnon a = m.isAnon a :=
  isAnon_write8_core m addr val a

theorem isAnon_writeBytes (m : Memory) (ea : BitVec 64) (bs : List (BitVec 8)) (a : BitVec 64) :
    (m.writeBytes ea bs).isAnon a = m.isAnon a :=
  isAnon_writeBytes_core m ea bs a

theorem canWrite_of_fragPtsToUninit {s : State} {ea : BitVec 64} {len : Nat} {bf : MachineFrag}
    (hrel : MachineRelProp s (fragPtsToUninit ea len • bf)) :
    len ≤ 2 ^ 64 ∧ s.mem.canWrite ea len = true :=
  canWrite_of_fragPtsToUninitCore arm64LinuxCpuView hrel

theorem machineRelProp_setMem_writeBytes_uninit {s : State} {ea : BitVec 64}
    {newBs : List (BitVec 8)} {bf : MachineFrag}
    (hrel : MachineRelProp s (fragPtsToUninit ea newBs.length • bf)) :
    MachineRelProp (s.setMem (s.mem.writeBytes ea newBs)) (fragPtsTo ea (.own 1) newBs • bf) :=
  machineRelPropCore_setMem_writeBytes_uninit arm64LinuxCpuView
    rfl (MachineRegs.ofState_setMem s _) rfl rfl rfl hrel

/-! ### `wrapSvcState` Frozen-Cell Preservation -/

/-- `wrapSvcState s sRaw = sRaw` whenever `sRaw` preserves frozen memory cells and `tpidrEl0`. -/
theorem wrapSvcState_eq_of_preserves_frozen {s sRaw : State}
    (hmem : ∀ a, (s.mem.perm a).frozen = true → sRaw.mem.cells a = s.mem.cells a)
    (htpidr : sRaw.tpidrEl0 = s.tpidrEl0) :
    wrapSvcState s sRaw = sRaw := by
  unfold wrapSvcState
  have hm : (⟨fun a => if (s.mem.perm a).frozen then s.mem.cells a else sRaw.mem.cells a⟩ : Memory) =
      sRaw.mem := by
    apply Mem.ext
    funext a
    by_cases hf : (s.mem.perm a).frozen = true
    · simp [hf, hmem a hf]
    · simp [hf]
  rw [hm, ← htpidr]

theorem writeBytes_preserves_frozen {m : Memory} {ea : BitVec 64} {bs : List (BitVec 8)}
    (hcw : m.canWrite ea bs.length = true) :
    ∀ a, (m.perm a).frozen = true → (m.writeBytes ea bs).cells a = m.cells a :=
  writeBytes_preserves_frozen_core hcw

theorem mapZero_preserves_frozen (m : Memory) (base : BitVec 64) (len : Nat) :
    ∀ a, (m.perm a).frozen = true → (m.mapZero base len).cells a = m.cells a :=
  mapZero_preserves_frozen_core m base len

theorem unmapNonFrozen_preserves_frozen (m : Memory) (base : BitVec 64) (len : Nat) :
    ∀ a, (m.perm a).frozen = true → (m.unmapNonFrozen base len).cells a = m.cells a :=
  unmapNonFrozen_preserves_frozen_core m base len

theorem setPermNonFrozen_preserves_frozen (m : Memory) (base : BitVec 64) (len : Nat)
    (newPerm : Perm) :
    ∀ a, (m.perm a).frozen = true → (m.setPermNonFrozen base len newPerm).cells a = m.cells a :=
  setPermNonFrozen_preserves_frozen_core m base len newPerm

theorem isAnon_setPermNonFrozen (m : Memory) (base : BitVec 64) (len : Nat)
    (newPerm : Perm) (a : BitVec 64) :
    (m.setPermNonFrozen base len newPerm).isAnon a = m.isAnon a :=
  isAnon_setPermNonFrozen_core m base len newPerm a

/-! ## Generic Instruction Step & Primitive ISA Rules (`ExecAtRaw`) -/

instance instFragOomNeutral_fragRegs (rb : MachineRegs) : FragOomNeutral (fragRegs rb) := {}
instance instFragOomNeutral_fragTpidr (dq : Iris.DFrac) (tp : BitVec 64) : FragOomNeutral (fragTpidr dq tp) := {}
instance instFragOomNeutral_fragPtsTo (addr : BitVec 64) (dq : Iris.DFrac) (bs : List (BitVec 8)) :
    FragOomNeutral (fragPtsTo addr dq bs) := {}
instance instFragOomNeutral_fragPtsToUninit (addr : BitVec 64) (len : Nat) :
    FragOomNeutral (fragPtsToUninit addr len) := {}
instance instFragOomNeutral_fragProtNone (addr : BitVec 64) (len : Nat) :
    FragOomNeutral (fragProtNone addr len) := {}
instance instFragOomNeutral_fragLazyFree (addr : BitVec 64) (len : Nat) :
    FragOomNeutral (fragLazyFree addr len) := {}
instance instFragOomNeutral_fragCodeAt (addr : BitVec 64) (bs : List (BitVec 8)) :
    FragOomNeutral (fragCodeAt addr bs) := {}
instance instFragOomNeutral_fragAnonRange (addr : BitVec 64) (len : Nat) :
    FragOomNeutral (fragAnonRange addr len) := {}
instance instFragOomNeutral_fragBrk (brkStart brk : BitVec 64) :
    FragOomNeutral (fragBrk brkStart brk) := {}
instance instFragOomNeutral_fragSigActions (acts : BitVec 32 → SigAction) :
    FragOomNeutral (fragSigActions acts) := {}
instance instFragOomNeutral_fragSigAltStack (sas : SigAltStack) :
    FragOomNeutral (fragSigAltStack sas) := {}
instance instFragOomNeutral_fragExclFuel (k : Nat) :
    FragOomNeutral (fragExclFuel k) := {}
instance instFragOomNeutral_fragFdOwn (fd : BitVec 64) (dq : Iris.DFrac) (entry : FdEntry) :
    FragOomNeutral (fragFdOwn fd dq entry) := {}
instance instFragOomNeutral_fragFdCredit (k : Nat) :
    FragOomNeutral (fragFdCredit k) := {}
instance instFragOomNeutral_fragStdin (bs : List (BitVec 8)) :
    FragOomNeutral (fragStdin bs) := {}
instance instFragOomNeutral_fragStdinInteractive (pos : Nat) (avail : List (BitVec 8))
    (queue : List (List (BitVec 8))) (kIn kOut kErr : StdioKind) (closed : BitVec 3)
    (allBytes : Option (List (BitVec 8))) :
    FragOomNeutral (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes) := {}
instance instFragOomNeutral_fragStdout (bs : List (BitVec 8)) :
    FragOomNeutral (fragStdout bs) := {}
instance instFragOomNeutral_fragStderr (bs : List (BitVec 8)) :
    FragOomNeutral (fragStderr bs) := {}
instance instFragOomNeutral_fragChannelTrace (evs : List StdioChannelEvent) :
    FragOomNeutral (fragChannelTrace evs) := {}
instance instFragOomNeutral_fragFsEntries (dq : Iris.DFrac) (entries : FsPath → Option FsEntry) :
    FragOomNeutral (fragFsEntries dq entries) := {}
instance instFragOomNeutral_fragSigMask (mask : BitVec 64) :
    FragOomNeutral (fragSigMask mask) := {}
instance instFragOomNeutral_fragSigPending (pend : BitVec 64) :
    FragOomNeutral (fragSigPending pend) := {}

instance instNoOomUPredCore_ownFrag_arm64 (b : MachineFrag) [FragOomNeutral b] :
    NoOomUPredCore arm64LinuxCpuView RegWidth (ownFrag b) :=
  instNoOomUPredCore_ownFrag arm64LinuxCpuView RegWidth b

instance instNoOomUPredCore_ownEffFrag_arm64 (f : EffFrag) :
    NoOomUPredCore arm64LinuxCpuView RegWidth (ownEffFrag f) :=
  instNoOomUPredCore_ownEffFrag arm64LinuxCpuView RegWidth f

instance instNoOomUPredCore_emp_arm64 :
    NoOomUPredCore arm64LinuxCpuView RegWidth (iprop(emp) : Iris.UPred WorldUR) where
  strip n w hv _ :=
    (Iris.BI.true_emp (PROP := Iris.UPred WorldUR)).mp n
      ⟨stripOomWorldCore arm64LinuxCpuView RegWidth w, stripOomWorldCore_validN _ _ hv⟩ trivial

theorem execAtRaw_of_safeRun {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred WorldUR} [hP : NoOomUPredCore arm64LinuxCpuView RegWidth P]
    (h : P ⊢ iprop(∀ s : State, ⌜s.status = .Running ∧ s.pc = pc⌝ -∗ StateInterp s -∗ |==> ⌜SafeRun onExit s⌝)) :
    P ⊢ ExecAtRaw onExit pc :=
  @execAtRawCore_of_safeRun _ _ _ arm64ModelArch onExit pc P hP h

theorem execAtRaw_intro_exclFuel {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred WorldUR}
    (h : ∀ k : Nat, iprop(ownFrag (fragExclFuel k) ∗ P) ⊢ ExecAtRaw onExit pc) :
    P ⊢ ExecAtRaw onExit pc :=
  execAtRawCore_intro_exclFuel arm64ModelArch h

theorem execAtRaw_materialize_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred WorldUR} (addr : BitVec 64) (len : Nat)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      iprop(ownFrag (fragPtsTo addr (.own 1) bs) ∗ P) ⊢ ExecAtRaw onExit pc) :
    iprop(ownFrag (fragPtsToUninit addr len) ∗ P) ⊢ ExecAtRaw onExit pc :=
  execAtRawCore_materialize_uninit arm64ModelArch addr len h

/-- Case-split on `.gib64` VA-slot count under `ExecAtRaw`: in strict mode (`allowOom = false`),
    `k ≤ VaGranularity.gib64.numSlots`; in OOM mode (`allowOom = true`), mints persistent
    `ownFrag fragOomAllowed`. -/
theorem execAtRaw_vaSlots_le_or_oom {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {k : Nat} {P : Iris.UPred WorldUR}
    (hStrict : k ≤ VaGranularity.gib64.numSlots →
      iprop(ownFrag (fragVaSlots k) ∗ P) ⊢ ExecAtRaw onExit pc)
    (hOom : iprop(ownFrag fragOomAllowed ∗ ownFrag (fragVaSlots k) ∗ P) ⊢ ExecAtRaw onExit pc) :
    iprop(ownFrag (fragVaSlots k) ∗ P) ⊢ ExecAtRaw onExit pc :=
  execAtRawCore_vaSlots_le_or_oom arm64ModelArch hStrict hOom

/-- OOM-aware generic relational single-step transition rule for any instruction `word` decoding
    to `inst` at 4-byte aligned `pc`, parameterized by `allowOom : Bool`. -/
theorem step_exec_rel_oom_raw {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {word : BitVec 32}
    {inst : Instr} {P : Iris.UPred WorldUR} {Q : BitVec 64 → Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hstep : ∀ (allowOom : Bool) (s : State), s.status = .Running → s.pc = pc →
      Program.pureMem.fetchMem s.mem s.pc = some inst →
      ∀ s' : State, Step Program.pureMem s s' →
        iprop(StateInterpOom allowOom s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
          |==> (iprop(⌜allowOom = true ∧ s'.status = .OutOfMemory⌝) ∨
            ∃ nextPc : BitVec 64,
              iprop(⌜s'.status = .Running ∧ s'.pc = nextPc⌝ ∗
                    StateInterpOom allowOom s' ∗ Q nextPc))) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P ∗
      (∀ nextPc : BitVec 64, Q nextPc -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc :=
  step_exec_rel_oom_raw_core arm64ModelArch fun allowOom s hrun hpc s' hmstep => by
    have hfetch_pre :
        iprop(StateInterpOom allowOom s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
        iprop(⌜Program.pureMem.fetchMem s.mem s.pc = some inst⌝ ∗
          (StateInterpOom allowOom s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P)) := by
      refine assert_pure_l ?_
      refine Iris.BI.sep_assoc.mpr.trans ?_
      refine (Iris.BI.sep_mono (stateInterpOom_ownFrag_rel_va_sig s (fragCodeAt pc (leBytes32 word))) .rfl).trans ?_
      refine pure_sep_elim_l fun ⟨_, _, hrel_code⟩ => ?_
      apply Iris.BI.pure_intro
      change s.pc = pc at hpc
      rw [hpc]
      have hrel_strict : MachineRelProp s (fragCodeAt pc (leBytes32 word)) := by
        have h := machineRelPropOomCore_stripOom arm64LinuxCpuView hrel_code
        rwa [stripOom_of_neutral] at h
      exact fetchMem_of_fragCodeAt_word (bf := Iris.UORA.unit) halign hdec (by
        rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
        exact hrel_strict)
    exact hfetch_pre.trans (pure_sep_elim_l fun hfetch => hstep allowOom s hrun hpc hfetch s' hmstep)

/-- Generic relational single-step transition rule for any instruction `word` decoding to `inst`
    at 4-byte aligned `pc`. -/
theorem step_exec_rel_raw {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {word : BitVec 32}
    {inst : Instr} {P : Iris.UPred WorldUR} {Q : BitVec 64 → Iris.UPred WorldUR}
    [hP : NoOomUPredCore arm64LinuxCpuView RegWidth P]
    [hQ : ∀ nextPc, NoOomUPredCore arm64LinuxCpuView RegWidth (Q nextPc)]
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hstep : ∀ s : State, s.status = .Running → s.pc = pc →
      Program.pureMem.fetchMem s.mem s.pc = some inst →
      ∀ s' : State, Step Program.pureMem s s' →
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
          |==> ∃ nextPc : BitVec 64,
            iprop(⌜s'.status = .Running ∧ s'.pc = nextPc⌝ ∗
                  StateInterp s' ∗ Q nextPc)) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P ∗
      (∀ nextPc : BitVec 64, Q nextPc -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc :=
  @step_exec_rel_raw_core _ _ _ arm64ModelArch onExit pc
    (ownFrag (fragCodeAt pc (leBytes32 word))) P Q
    (instNoOomUPredCore_ownFrag_arm64 _) hP hQ fun s hrun hpc s' hmstep => by
    have hfetch_pre :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
        iprop(⌜Program.pureMem.fetchMem s.mem s.pc = some inst⌝ ∗
          (StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P)) := by
      refine assert_pure_l ?_
      refine Iris.BI.sep_assoc.mpr.trans ?_
      refine (Iris.BI.sep_mono (stateInterp_ownFrag_rel s (fragCodeAt pc (leBytes32 word))) .rfl).trans ?_
      refine pure_sep_elim_l fun hrel_code => ?_
      apply Iris.BI.pure_intro
      change s.pc = pc at hpc
      rw [hpc]
      exact fetchMem_of_fragCodeAt_word (bf := Iris.UORA.unit) halign hdec (by
        rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
        exact hrel_code)
    exact hfetch_pre.trans (pure_sep_elim_l fun hfetch => hstep s hrun hpc hfetch s' hmstep)

/-- Deterministic single-step transition rule for any non-`SVC #0` instruction `word` decoding to
    `inst` at 4-byte aligned `pc`. -/
theorem step_exec_raw {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {word : BitVec 32}
    {inst : Instr} {P : Iris.UPred WorldUR} {Q : BitVec 64 → Iris.UPred WorldUR}
    [NoOomUPredCore arm64LinuxCpuView RegWidth P]
    [∀ nextPc, NoOomUPredCore arm64LinuxCpuView RegWidth (Q nextPc)]
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hstep : ∀ s : State, s.status = .Running → s.pc = pc →
      iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
        |==> ∃ nextPc : BitVec 64,
          iprop(⌜(execInstPure inst s).status = .Running ∧
                 (execInstPure inst s).pc = nextPc⌝ ∗
                StateInterp (execInstPure inst s) ∗ Q nextPc))
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P ∗
      (∀ nextPc : BitVec 64, Q nextPc -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc :=
  step_exec_rel_raw halign hdec fun s hrun hpc hfetch s' hmstep => by
    rw [step_pureMem_non_svc_eq hfetch h_not_svc hmstep]
    exact hstep s hrun hpc

/-- Canonical 32-bit machine encoding of `SVC #0` (`0xd4000001`). -/
def svc0Word : BitVec 32 := 0xd4000001#32

theorem decode_svc0Word : Arm64.decode svc0Word = some (.system false 0#16) := rfl

/-- Update the authoritative `StateInterp` SVE state (untracked by `MachineRelProp`). -/
theorem stateInterp_setSve (s : State) (sve' : SveState) :
    StateInterp s ⊢ |==> StateInterp { s with sve := sve' } := by
  have h0 : StateInterp s ⊢ iprop(StateInterp s ∗ ownFrag ({} : MachineFrag)) := by
    rw [ownFrag_unit]; exact Iris.BI.sep_emp.mpr
  have h1 : iprop(StateInterp s ∗ ownFrag ({} : MachineFrag)) ⊢
      iprop(|==> (StateInterp { s with sve := sve' } ∗ ownFrag ({} : MachineFrag))) :=
    stateInterp_ownFrag_bupd_update (fun _ hrel => hrel) (fun h => h) (fun h => h)
  exact h0.trans (h1.trans (Iris.BIUpdate.mono Iris.BI.sep_elim_left))

/-- Relational `SVC #0` single-step transition rule at 4-byte aligned `pc`, quantifying over every
    post-state `sRaw` satisfying `Syscall.standard s sRaw` (wrapped by `wrapSvcState s sRaw`). -/
theorem step_exec_svc_raw {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred WorldUR} {Q : BitVec 64 → Iris.UPred WorldUR}
    [NoOomUPredCore arm64LinuxCpuView RegWidth P]
    [∀ nextPc, NoOomUPredCore arm64LinuxCpuView RegWidth (Q nextPc)]
    (halign : pc.toNat % 4 = 0)
    (hstep : ∀ s : State, s.status = .Running → s.pc = pc →
      ∀ sRaw : State, Syscall.standard s sRaw →
        let s' := wrapSvcState s sRaw
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗ P) ⊢
          |==> ∃ nextPc : BitVec 64,
            iprop(⌜s'.status = .Running ∧ s'.pc = nextPc⌝ ∗
                  StateInterp s' ∗ Q nextPc)) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗ P ∗
      (∀ nextPc : BitVec 64, Q nextPc -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc :=
  step_exec_rel_raw halign decode_svc0Word fun s hrun hpc hfetch s' hmstep => by
    obtain ⟨sRaw, sve', hsRaw, _, rfl⟩ := (step_pureMem_svc_iff hrun hfetch).mp hmstep
    refine (hstep s hrun hpc sRaw hsRaw).trans ?_
    refine (Iris.BIUpdate.mono (Iris.BI.exists_elim fun nextPc => ?_)).trans Iris.BIUpdate.trans
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono (stateInterp_setSve _ sve') .rfl)).trans ?_
    refine (Iris.BI.sep_mono .rfl Iris.BIUpdate.frame_right).trans ?_
    refine (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm))).trans ?_
    exact Iris.BIUpdate.mono (Iris.BI.exists_intro_trans nextPc .rfl)

/-- Witness `evalSvcRel Syscall.standard s s'` from a deterministic characterization of all
    `Syscall.standard` successors of `s`. -/
theorem evalSvcRel_standard_of_det {s s' : State}
    (hdet : ∀ sRaw, Syscall.standard s sRaw → wrapSvcState s sRaw = s')
    (hvl : s'.sve.vlLen = s.sve.vlLen := by rfl) :
    evalSvcRel Syscall.standard s s' := by
  obtain ⟨sRaw, hsRaw⟩ := syscall_standard_total s
  refine ⟨sRaw, s'.sve, hsRaw, hvl, ?_⟩
  rw [hdet sRaw hsRaw]

/-- Deterministic `SVC #0` single-step transition rule at 4-byte aligned `pc`: collapses
    relational branching to a single concrete post-state `s'` whenever every `Syscall.standard`
    successor wraps to `s'`. -/
theorem step_exec_det_svc_raw {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred WorldUR} {Q : BitVec 64 → Iris.UPred WorldUR}
    [NoOomUPredCore arm64LinuxCpuView RegWidth P]
    [∀ nextPc, NoOomUPredCore arm64LinuxCpuView RegWidth (Q nextPc)]
    (halign : pc.toNat % 4 = 0)
    (hstep : ∀ s : State, s.status = .Running → s.pc = pc →
      iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗ P) ⊢
        ∃ s' : State,
          iprop(⌜∀ sRaw, Syscall.standard s sRaw → wrapSvcState s sRaw = s'⌝ ∗
            |==> ∃ nextPc : BitVec 64,
              iprop(⌜s'.status = .Running ∧ s'.pc = nextPc⌝ ∗
                    StateInterp s' ∗ Q nextPc))) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗ P ∗
      (∀ nextPc : BitVec 64, Q nextPc -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc :=
  step_exec_svc_raw halign fun s hrun hpc sRaw hsRaw => by
    refine (hstep s hrun hpc).trans ?_
    refine Iris.BI.exists_elim fun s' => ?_
    refine pure_sep_elim_l fun hdet => ?_
    rw [hdet sRaw hsRaw]

private structure VaOk (m : Memory) : Prop where
  ok : UserVaMapped m

private def VaMono (f : State → State) : Prop :=
  ∀ s, VaOk s.mem → VaOk (f s).mem

private theorem vaMono_ite {c : Prop} [inst : Decidable c] {a b : State}
    (ha : VaOk a.mem) (hb : VaOk b.mem) :
    VaOk (if c then a else b).mem := by
  cases inst
  · exact hb
  · exact ha

private theorem perm_write16 (m : Memory) (addr : BitVec 64) (val : BitVec 16) (a : BitVec 64) :
    (m.write16 addr val).perm a = m.perm a := by
  simp [Mem.write16]

private theorem perm_write32 (m : Memory) (addr : BitVec 64) (val : BitVec 32) (a : BitVec 64) :
    (m.write32 addr val).perm a = m.perm a := by
  simp [Mem.write32]

private theorem perm_write64 (m : Memory) (addr : BitVec 64) (val : BitVec 64) (a : BitVec 64) :
    (m.write64 addr val).perm a = m.perm a := by
  simp [Mem.write64]

private theorem perm_write128 (m : Memory) (addr : BitVec 64) (val : BitVec 128) (a : BitVec 64) :
    (m.write128 addr val).perm a = m.perm a := by
  simp [Mem.write128, perm_write64]

private theorem perm_writeSized (m : Memory) (sz : MemWidth) (addr : BitVec 64) (val : BitVec 64)
    (a : BitVec 64) :
    (m.writeSized sz addr val).perm a = m.perm a := by
  cases sz <;> simp [Mem.writeSized, perm_write16, perm_write32, perm_write64]

private theorem perm_writeSimdSized (m : Memory) (sz : SimdMemSize) (addr : BitVec 64)
    (val : BitVec 128) (a : BitVec 64) :
    (m.writeSimdSized sz addr val).perm a = m.perm a := by
  cases sz <;> simp [Mem.writeSimdSized, perm_write16, perm_write32, perm_write64, perm_write128]

private theorem perm_simdStoreRegs (sz : SimdMemSize) (rd : BitVec 5 → BitVec 128) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) (m : Memory) (a : BitVec 64),
      (simdStoreRegs sz rd k vt ea m).perm a = m.perm a
  | 0, _, _, _, _ => rfl
  | k + 1, vt, ea, m, a => by
    unfold simdStoreRegs
    rw [perm_simdStoreRegs sz rd k, perm_writeSimdSized]

private theorem vaOk_ite_fst {β : Type} {c : Prop} [inst : Decidable c] {a b : Memory × β}
    (ha : VaOk a.1) (hb : VaOk b.1) :
    VaOk (if c then a else b).1 := by
  cases inst
  · exact hb
  · exact ha

private theorem vaOk_write8 {m : Memory} {addr : BitVec 64} {val : BitVec 8}
    (hva : VaOk m) : VaOk (m.write8 addr val) :=
  ⟨fun a hm => hva.ok a (by rwa [perm_write8] at hm)⟩

private theorem vaOk_write16 {m : Memory} {addr : BitVec 64} {val : BitVec 16}
    (hva : VaOk m) : VaOk (m.write16 addr val) :=
  ⟨fun a hm => hva.ok a (by rwa [perm_write16] at hm)⟩

private theorem vaOk_write32 {m : Memory} {addr : BitVec 64} {val : BitVec 32}
    (hva : VaOk m) : VaOk (m.write32 addr val) :=
  ⟨fun a hm => hva.ok a (by rwa [perm_write32] at hm)⟩

private theorem vaOk_write64 {m : Memory} {addr : BitVec 64} {val : BitVec 64}
    (hva : VaOk m) : VaOk (m.write64 addr val) :=
  ⟨fun a hm => hva.ok a (by rwa [perm_write64] at hm)⟩

private theorem vaOk_writeBytes {m : Memory} {base : BitVec 64} {bs : List (BitVec 8)}
    (hva : VaOk m) : VaOk (m.writeBytes base bs) :=
  ⟨fun a hm => hva.ok a (by rwa [perm_writeBytes] at hm)⟩

private theorem vaOk_writeSized {m : Memory} {sz : MemWidth} {addr val : BitVec 64}
    (hva : VaOk m) : VaOk (m.writeSized sz addr val) :=
  ⟨fun a hm => hva.ok a (by rwa [perm_writeSized] at hm)⟩

private theorem vaOk_writeSimdSized {m : Memory} {sz : SimdMemSize} {addr : BitVec 64}
    {val : BitVec 128} (hva : VaOk m) : VaOk (m.writeSimdSized sz addr val) :=
  ⟨fun a hm => hva.ok a (by rwa [perm_writeSimdSized] at hm)⟩

private theorem vaOk_simdStoreRegs {sz : SimdMemSize} {rd : BitVec 5 → BitVec 128}
    {k : Nat} {vt : BitVec 5} {ea : BitVec 64} {m : Memory}
    (hva : VaOk m) : VaOk (simdStoreRegs sz rd k vt ea m) :=
  ⟨fun a hm => hva.ok a (by rwa [perm_simdStoreRegs] at hm)⟩

private theorem vaOk_zeroNonFrozen {m : Memory} {base : BitVec 64} {len : Nat}
    (hva : VaOk m) : VaOk (m.zeroNonFrozen base len) := ⟨by
  intro a hm; apply hva.ok a
  cases h : ((a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen)
  · have hcells : (m.zeroNonFrozen base len).cells a = m.cells a := by
      unfold Mem.zeroNonFrozen; simp only [h, Bool.false_eq_true, ↓reduceIte]
    simpa [Mem.perm, hcells] using hm
  · simp only [Bool.and_eq_true] at h; exact h.1.2⟩

private theorem vaOk_madvFreeNonFrozen {m : Memory} {base : BitVec 64} {len : Nat}
    (hva : VaOk m) : VaOk (m.madvFreeNonFrozen base len) := ⟨by
  intro a hm; apply hva.ok a
  cases h : ((a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen)
  · have hcells : (m.madvFreeNonFrozen base len).cells a = m.cells a := by
      unfold Mem.madvFreeNonFrozen; simp only [h, Bool.false_eq_true, ↓reduceIte]
    simpa [Mem.perm, hcells] using hm
  · simp only [Bool.and_eq_true] at h; exact h.1.2⟩

private theorem vaOk_setPermNonFrozen {m : Memory} {base : BitVec 64} {len : Nat} {p : Perm}
    (hva : VaOk m) : VaOk (m.setPermNonFrozen base len p) := ⟨by
  intro a hm; apply hva.ok a
  cases h : ((a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen)
  · have hcells : (m.setPermNonFrozen base len p).cells a = m.cells a := by
      unfold Mem.setPermNonFrozen; simp only [h, Bool.false_eq_true, ↓reduceIte]
    simpa [Mem.perm, hcells] using hm
  · simp only [Bool.and_eq_true] at h; exact h.1.2⟩

private theorem vaOk_unmapNonFrozen {m : Memory} {base : BitVec 64} {len : Nat}
    (hva : VaOk m) : VaOk (m.unmapNonFrozen base len) := ⟨by
  intro a hm; apply hva.ok a
  cases h : ((a - base).toNat < len && !(m.perm a).frozen)
  · have hcells : (m.unmapNonFrozen base len).cells a = m.cells a := by
      unfold Mem.unmapNonFrozen; simp only [h, Bool.false_eq_true, ↓reduceIte]
    simpa [Mem.perm, hcells] using hm
  · have hcells : (m.unmapNonFrozen base len).cells a = none := by
      unfold Mem.unmapNonFrozen; simp only [h, ↓reduceIte]
    simp [Mem.perm, hcells] at hm⟩

private theorem va_lt_of_sub_lt {a base : BitVec 64} {len : Nat}
    (hlim : base.toNat + len ≤ USER_VA_LIMIT)
    (hsub : (a - base).toNat < len) :
    a.toNat < USER_VA_LIMIT := by
  have ha : base + (a - base) = a := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have hlim_u64 : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hsum_lt : base.toNat + (a - base).toNat < 2 ^ 64 := by omega
  have htoNat : (base + (a - base)).toNat = base.toNat + (a - base).toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hsum_lt]
  rw [ha] at htoNat
  omega

private theorem vaOk_mapZero {m : Memory} {base : BitVec 64} {len : Nat}
    (hlim : base.toNat + len ≤ USER_VA_LIMIT)
    (hva : VaOk m) : VaOk (m.mapZero base len) := ⟨by
  intro a hm
  cases h : ((a - base).toNat < len && !(m.perm a).mapped)
  · have hcells : (m.mapZero base len).cells a = m.cells a := by
      unfold Mem.mapZero; simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact hva.ok a (by simpa [Mem.perm, hcells] using hm)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact va_lt_of_sub_lt hlim h.1⟩

private theorem vaOk_remapRw {m : Memory} {oldBase : BitVec 64} {oldSize : Nat}
    {newBase : BitVec 64} {newSize : Nat}
    (hlim : newBase.toNat + newSize ≤ USER_VA_LIMIT)
    (hva : VaOk m) : VaOk (m.remapRw oldBase oldSize newBase newSize) := ⟨by
  intro a hm
  by_cases hf : (m.perm a).frozen = true
  · have hmap : (m.perm a).mapped = true := by
      cases hp : m.perm a with
      | none => rw [hp] at hf; cases hf
      | some _ => rfl
    exact hva.ok a hmap
  · by_cases hnew : (a - newBase).toNat < newSize
    · exact va_lt_of_sub_lt hlim hnew
    · by_cases hold : (a - oldBase).toNat < oldSize
      · have hcells : (m.remapRw oldBase oldSize newBase newSize).cells a = none := by
          unfold Mem.remapRw; simp only [hf, hnew, hold, Bool.false_eq_true, ↓reduceIte]
        simp [Mem.perm, hcells] at hm
      · have hcells : (m.remapRw oldBase oldSize newBase newSize).cells a = m.cells a := by
          unfold Mem.remapRw; simp only [hf, hnew, hold, Bool.false_eq_true, ↓reduceIte]
        exact hva.ok a (by simpa [Mem.perm, hcells] using hm)⟩

private structure PureStepOk (s s' : State) : Prop where
  va : VaOk s.mem → VaOk s'.mem
  sigMask : (s'.sigMask, s'.os.rlimits) = (s.sigMask, s.os.rlimits)
  sigPending : s'.sigPending = s.sigPending

private theorem PureStepOk.trans {s s1 s2 : State}
    (h1 : PureStepOk s s1) (h2 : PureStepOk s1 s2) : PureStepOk s s2 :=
  ⟨fun hva => h2.va (h1.va hva), h2.sigMask.trans h1.sigMask, h2.sigPending.trans h1.sigPending⟩

private theorem PureStepOk.ite {c : Prop} [inst : Decidable c] {s a b : State}
    (ha : PureStepOk s a) (hb : PureStepOk s b) :
    PureStepOk s (if c then a else b) := by
  cases inst
  · exact hb
  · exact ha

private theorem PureStepOk.ite_bool {b : Bool} {s t e : State}
    (ht : PureStepOk s t) (he : PureStepOk s e) :
    PureStepOk s (if b = true then t else e) := by
  cases b
  · exact he
  · exact ht

private theorem vaOk_ite {c : Prop} [inst : Decidable c] {m1 m2 : Memory}
    (h1 : VaOk m1) (h2 : VaOk m2) : VaOk (if c then m1 else m2) := by
  cases inst <;> assumption

private theorem PureStepOk.ite_ctx {c : Prop} [inst : Decidable c] {s a b : State}
    (ha : c → PureStepOk s a) (hb : ¬c → PureStepOk s b) :
    PureStepOk s (if c then a else b) := by
  cases inst with
  | isTrue hc => exact ha hc
  | isFalse hc => exact hb hc

private theorem PureStepOk.applySimdResult (s : State) (rd : BitVec 5)
    (r : Except String (BitVec 128)) :
    PureStepOk s (applySimdResult s rd r) := by
  cases r <;> exact ⟨id, rfl, rfl⟩

private theorem PureStepOk.applySimdSatResult (s : State) (rd : BitVec 5)
    (r : Except String (BitVec 128)) (f : Option (BitVec 32)) :
    PureStepOk s (applySimdSatResult s rd r f) := by
  cases r <;> cases f <;> exact ⟨id, rfl, rfl⟩

private theorem PureStepOk.simdLoadRegs (sz : SimdMemSize) (m : Memory) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State),
      PureStepOk s (simdLoadRegs sz m k vt ea s)
  | 0, _, _, _ => ⟨id, rfl, rfl⟩
  | k + 1, vt, ea, s =>
    have h := PureStepOk.simdLoadRegs sz m k (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes)
      (s.writeVReg128 vt (m.readSimdSized sz ea))
    ⟨h.va, h.sigMask, h.sigPending⟩

private theorem PureStepOk.writeReg_advancePC {s s1 : State} {w : Width} {rd : Reg} {v : BitVec 64}
    (h : PureStepOk s s1) : PureStepOk s ((s1.writeReg w rd v).advancePC) :=
  ⟨h.va, h.sigMask, h.sigPending⟩

private theorem PureStepOk.writeReg64_advancePC {s s1 : State} {rd : Reg} {v : BitVec 64}
    (h : PureStepOk s s1) : PureStepOk s ((s1.writeReg64 rd v).advancePC) :=
  ⟨h.va, h.sigMask, h.sigPending⟩

private theorem PureStepOk.advancePC {s s1 : State}
    (h : PureStepOk s s1) : PureStepOk s s1.advancePC :=
  ⟨h.va, h.sigMask, h.sigPending⟩

private theorem PureStepOk.writeVReg128 {s s1 : State} {vt : BitVec 5} {v : BitVec 128}
    (h : PureStepOk s s1) : PureStepOk s (s1.writeVReg128 vt v) :=
  ⟨h.va, h.sigMask, h.sigPending⟩

private theorem PureStepOk.writeReg2_advancePC {s s1 : State} {w : Width}
    {r1 r2 : Reg} {v1 v2 : BitVec 64}
    (h : PureStepOk s s1) : PureStepOk s (((s1.writeReg w r1 v1).writeReg w r2 v2).advancePC) :=
  ⟨h.va, h.sigMask, h.sigPending⟩

private theorem pureStepOk_execLdr (w : Width) (sz : MemWidth) (signed : Bool)
    (rt : Reg) (addr : AddrMode) (s : State) :
    PureStepOk s (execLdr w sz signed rt addr s) := by
  dsimp only [execLdr]
  repeat (first | with_reducible apply PureStepOk.ite | exact ⟨id, rfl, rfl⟩)
  cases (evalAddrMode s addr).2 with
  | none => exact ⟨id, rfl, rfl⟩
  | some p => rcases p with ⟨_, _⟩; exact ⟨id, rfl, rfl⟩

private theorem pureStepOk_execStr (sz : MemWidth) (rt : Reg) (addr : AddrMode) (s : State) :
    PureStepOk s (execStr sz rt addr s) := by
  dsimp only [execStr]
  repeat (first | with_reducible apply PureStepOk.ite | exact ⟨id, rfl, rfl⟩ | exact ⟨vaOk_writeSized, rfl, rfl⟩)
  cases (evalAddrMode s addr).2 with
  | none => exact ⟨vaOk_writeSized, rfl, rfl⟩
  | some p => rcases p with ⟨_, _⟩; exact ⟨vaOk_writeSized, rfl, rfl⟩

private theorem pureStepOk_execLdp (w : Width) (signed : Bool) (rt1 rt2 : Reg)
    (addr : AddrMode) (s : State) :
    PureStepOk s (execLdp w signed rt1 rt2 addr s) := by
  dsimp only [execLdp]
  repeat (first | with_reducible apply PureStepOk.ite | exact ⟨id, rfl, rfl⟩)
  cases (evalAddrMode s addr).2 with
  | none => exact ⟨id, rfl, rfl⟩
  | some p => rcases p with ⟨_, _⟩; exact ⟨id, rfl, rfl⟩

private theorem pureStepOk_execStp (w : Width) (rt1 rt2 : Reg) (addr : AddrMode) (s : State) :
    PureStepOk s (execStp w rt1 rt2 addr s) := by
  dsimp only [execStp]
  repeat (first | with_reducible apply PureStepOk.ite | exact ⟨id, rfl, rfl⟩ | exact ⟨fun hva => vaOk_writeSized (vaOk_writeSized hva), rfl, rfl⟩)
  cases (evalAddrMode s addr).2 with
  | none => exact ⟨fun hva => vaOk_writeSized (vaOk_writeSized hva), rfl, rfl⟩
  | some p => rcases p with ⟨_, _⟩; exact ⟨fun hva => vaOk_writeSized (vaOk_writeSized hva), rfl, rfl⟩

private theorem pureStepOk_execLdrLit (w : Width) (sz : MemWidth) (signed : Bool)
    (rt : Reg) (offset : BitVec 64) (s : State) :
    PureStepOk s (execLdrLit w sz signed rt offset s) := by
  dsimp only [execLdrLit]
  repeat (first | with_reducible apply PureStepOk.ite | exact ⟨id, rfl, rfl⟩)

private theorem pureStepOk_execMoveWide (w : Width) (op : MoveWideOp) (rd : Reg)
    (imm16 : BitVec 16) (hw : Nat) (s : State) :
    PureStepOk s (execMoveWide w op rd imm16 hw s) := by
  dsimp only [execMoveWide]; exact ⟨id, rfl, rfl⟩

private theorem pureStepOk_execBitfield (w : Width) (op : BitfieldOp) (rd rn : Reg)
    (immr imms : Nat) (s : State) :
    PureStepOk s (execBitfield w op rd rn immr imms s) := by
  dsimp only [execBitfield]; exact ⟨id, rfl, rfl⟩

private theorem pureStepOk_execCondSelect (w : Width) (op : CondSelectOp) (rd rn rm : Reg)
    (cond : CondCode) (s : State) :
    PureStepOk s (execCondSelect w op rd rn rm cond s) := by
  dsimp only [execCondSelect]; exact ⟨id, rfl, rfl⟩

private theorem pureStepOk_execDataProc1 (w : Width) (op : DataProc1Op) (rd rn : Reg) (s : State) :
    PureStepOk s (execDataProc1 w op rd rn s) := by
  dsimp only [execDataProc1]; exact ⟨id, rfl, rfl⟩

private theorem pureStepOk_execDataProc2 (w : Width) (op : DataProc2Op) (rd rn rm : Reg) (s : State) :
    PureStepOk s (execDataProc2 w op rd rn rm s) := by
  dsimp only [execDataProc2]; exact ⟨id, rfl, rfl⟩

private theorem pureStepOk_execDataProc3 (w : Width) (op : DataProc3Op) (rd rn rm ra : Reg) (s : State) :
    PureStepOk s (execDataProc3 w op rd rn rm ra s) := by
  dsimp only [execDataProc3]; exact ⟨id, rfl, rfl⟩

private theorem PureStepOk.of_refl (s s' : State)
    (hva : VaOk s.mem → VaOk s'.mem)
    (hsm : s'.sigMask = s.sigMask) (hsp : s'.sigPending = s.sigPending)
    (hrl : s'.os.rlimits = s.os.rlimits) :
    PureStepOk s s' := ⟨hva, Prod.ext hsm hrl, hsp⟩

private meta partial def mkPureStepProof (s e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let mut cur := e.consumeMData.headBeta.consumeMData
  while true do
    match cur with
    | .letE _ _ v b _ => cur := (b.instantiate1 v).consumeMData.headBeta.consumeMData
    | _ =>
      if cur.isAppOfArity ``letFun 4 then
        let args := cur.getAppArgs
        cur := (Lean.mkApp args[3]! args[2]!).consumeMData.headBeta.consumeMData
      else break
  if cur.isAppOfArity ``ite 5 then
    let args := cur.getAppArgs
    let ha ← mkPureStepProof s args[3]!
    let hb ← mkPureStepProof s args[4]!
    return Lean.mkAppN (Lean.mkConst ``PureStepOk.ite) #[args[1]!, args[2]!, s, args[3]!, args[4]!, ha, hb]
  else if cur.isAppOfArity ``Arm64.applySimdResult 5 then
    let args := cur.getAppArgs
    return Lean.mkAppN (Lean.mkConst ``PureStepOk.applySimdResult) #[s, args[3]!, args[4]!]
  else if cur.isAppOfArity ``Arm64.applySimdSatResult 6 then
    let args := cur.getAppArgs
    return Lean.mkAppN (Lean.mkConst ``PureStepOk.applySimdSatResult) #[s, args[3]!, args[4]!, args[5]!]
  else
    let vaTy := Lean.mkApp (Lean.mkConst ``VaOk) (Lean.mkProj ``Arm64.CpuState 5 s)
    let idVa := Lean.mkLambda `h .default vaTy (Lean.mkBVar 0)
    let bv64 := Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 64)
    let sm := Lean.mkApp (Lean.mkConst ``CpuState.sigMask) s
    let sp := Lean.mkApp (Lean.mkConst ``CpuState.sigPending) s
    let rl := Lean.mkApp (Lean.mkConst ``AsmCore.LinuxOsState.rlimits)
      (Lean.mkApp3 (Lean.mkConst ``Arm64.CpuState.os)
        (Lean.mkConst ``AsmCore.LinuxOsState) (Lean.mkConst ``AsmCore.LinuxVmMeta) s)
    let rfl1 := Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) bv64 sm
    let rfl2 := Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) bv64 sp
    let rfl3 := Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``AsmCore.ResourceLimits) rl
    return Lean.mkAppN (Lean.mkConst ``PureStepOk.of_refl) #[s, cur, idVa, rfl1, rfl2, rfl3]

private meta def solvePureStepTac : Lean.Elab.Tactic.TacticM Unit := do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let ty ← Lean.instantiateMVars (← g.getType)
    let args := ty.getAppArgs
    let s := args[0]!
    let e := args[1]!
    let e1 := (← Lean.Meta.unfoldDefinition? e).getD e
    let e2 ← Lean.Meta.reduceMatcher? e1
    let eUnf := match e2 with | .reduced r => r | _ => e1
    let pf ← mkPureStepProof s eUnf
    g.assign pf

private meta def solvePureStepBodyTac : Lean.Elab.Tactic.TacticM Unit := do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let ty ← Lean.instantiateMVars (← g.getType)
    let args := ty.getAppArgs
    let pf ← mkPureStepProof args[0]! args[1]!
    g.assign pf

private theorem vaOk_writeMemElem {m : Memory} {msz : SveElemSize} {addr val : BitVec 64}
    (hva : VaOk m) : VaOk (Sve.writeMemElem m msz addr val) := by
  cases msz with
  | B8 => exact vaOk_write8 hva
  | H16 => exact vaOk_write16 hva
  | S32 => exact vaOk_write32 hva
  | D64 => exact vaOk_write64 hva

private theorem vaOk_writeMemZ_go (zVal : BitVec 2048) :
    ∀ (rem i : Nat) (curAddr : BitVec 64) (curMem : Memory),
      VaOk curMem → VaOk (Sve.writeMemZ.go zVal rem i curAddr curMem)
  | 0, _, _, _, hva => hva
  | k + 1, i, curAddr, _curMem, hva =>
    vaOk_writeMemZ_go zVal k (i + 1) (curAddr + 1#64) _ (vaOk_write8 hva)

private theorem vaOk_writeMemP_go (pVal : BitVec 256) :
    ∀ (rem i : Nat) (curAddr : BitVec 64) (curMem : Memory),
      VaOk curMem → VaOk (Sve.writeMemP.go pVal rem i curAddr curMem)
  | 0, _, _, _, hva => hva
  | k + 1, i, curAddr, _curMem, hva =>
    vaOk_writeMemP_go pVal k (i + 1) (curAddr + 1#64) _ (vaOk_write8 hva)

private theorem sve_ite_eq_ok {ε α : Type _} {c : Prop} [inst : Decidable c] {e : ε}
    {x : Except ε α} {v : α} (h : (if c then Except.error e else x) = .ok v) :
    ¬ c ∧ x = .ok v := by
  cases inst with
  | isTrue hc => simp only [hc, ↓reduceIte] at h; cases h
  | isFalse hc => simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩

private theorem pureStepOk_execLd1Normal (es msz : SveElemSize) (signed : Bool)
    (pg : BitVec 3) (zt : BitVec 5) (addr : BitVec 64) (s : State) :
    PureStepOk s (Sve.execLd1Normal es msz signed pg zt addr s) := by
  dsimp only [Sve.execLd1Normal]
  split <;> exact ⟨id, rfl, rfl⟩

private theorem pureStepOk_execLd1 (kind : SveLoadKind) (es msz : SveElemSize) (signed : Bool)
    (pg : BitVec 3) (zt : BitVec 5) (addr : BitVec 64) (s : State) :
    PureStepOk s (Sve.execLd1 kind es msz signed pg zt addr s) := by
  cases kind with
  | normal | nonTemporal => exact pureStepOk_execLd1Normal es msz signed pg zt addr s
  | firstFault | nonFault => exact ⟨id, rfl, rfl⟩

private theorem vaOk_execSt1_go (es msz : SveElemSize) (pgVal : BitVec 256) (srcVal : BitVec 2048)
    (step : BitVec 64) :
    ∀ (rem e : Nat) (curAddr : BitVec 64) (curMem m' : Memory),
      Sve.execSt1.go es msz pgVal srcVal step rem e curAddr curMem = some m' →
      VaOk curMem → VaOk m'
  | 0, _, _, _, _, h, hva => by cases h; exact hva
  | k + 1, e, curAddr, curMem, m', h, hva => by
    unfold Sve.execSt1.go at h; dsimp only at h
    split at h
    · split at h
      · cases h
      · exact vaOk_execSt1_go es msz pgVal srcVal step k (e + 1) (curAddr + step) _ m' h (vaOk_writeMemElem hva)
    · exact vaOk_execSt1_go es msz pgVal srcVal step k (e + 1) (curAddr + step) curMem m' h hva

private theorem pureStepOk_execSt1 (es msz : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : State) :
    PureStepOk s (Sve.execSt1 es msz pg zt addr s) := by
  dsimp only [Sve.execSt1]
  cases h : Sve.execSt1.go es msz (s.readPReg (pg.zeroExtend 4)) (s.readZReg zt)
      (BitVec.ofNat 64 msz.bytes) (es.lanes s.sve.vlBytes) 0 addr s.mem with
  | none => exact ⟨id, rfl, rfl⟩
  | some m' => exact ⟨vaOk_execSt1_go _ _ _ _ _ _ _ _ _ _ h, rfl, rfl⟩

private theorem pureStepOk_execLd1rq (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : State) :
    PureStepOk s (Sve.execLd1rq es pg zt addr s) := by
  dsimp only [Sve.execLd1rq]
  split <;> exact ⟨id, rfl, rfl⟩

private theorem pureStepOk_execLdN_goRegs (zt : BitVec 5) (loadOneReg : Nat → Option (BitVec 2048)) :
    ∀ (rem r : Nat) (cur s' : State),
      Sve.execLdN.goRegs zt loadOneReg rem r cur = some s' →
      PureStepOk cur s'
  | 0, _, _, _, h => by cases h; exact ⟨id, rfl, rfl⟩
  | k + 1, r, cur, s', h => by
    unfold Sve.execLdN.goRegs at h
    cases hl : loadOneReg r with
    | none => rw [hl] at h; cases h
    | some zVal =>
      rw [hl] at h
      have ih := pureStepOk_execLdN_goRegs zt loadOneReg k (r + 1) (cur.writeZReg (zt + BitVec.ofNat 5 r) zVal) s' h
      exact ⟨ih.va, ih.sigMask, ih.sigPending⟩

private theorem pureStepOk_execLdN (nreg : Nat) (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : State) :
    PureStepOk s (Sve.execLdN nreg es pg zt addr s) := by
  dsimp only [Sve.execLdN]
  cases h : Sve.execLdN.goRegs zt _ nreg 0 s with
  | none => exact ⟨id, rfl, rfl⟩
  | some s' =>
    have ih := pureStepOk_execLdN_goRegs zt _ nreg 0 s s' h
    exact ⟨ih.va, ih.sigMask, ih.sigPending⟩

private theorem vaOk_execStN_goReg (es : SveElemSize) (zt : BitVec 5) (s : State)
    (pgVal : BitVec 256) (step : BitVec 64) :
    ∀ (remR r e : Nat) (curAddr : BitVec 64) (curMem m' : Memory) (nextAddr : BitVec 64),
      Sve.execStN.goReg es zt s pgVal step remR r e curAddr curMem = some (m', nextAddr) →
      VaOk curMem → VaOk m'
  | 0, _, _, _, _, _, _, h, hva => by cases h; exact hva
  | k + 1, r, e, curAddr, curMem, m', nextAddr, h, hva => by
    unfold Sve.execStN.goReg at h; dsimp only at h
    split at h
    · split at h
      · cases h
      · exact vaOk_execStN_goReg es zt s pgVal step k (r + 1) e (curAddr + step) _ m' nextAddr h (vaOk_writeMemElem hva)
    · exact vaOk_execStN_goReg es zt s pgVal step k (r + 1) e (curAddr + step) curMem m' nextAddr h hva

private theorem vaOk_execStN_goLane (nreg : Nat) (es : SveElemSize) (zt : BitVec 5) (s : State)
    (pgVal : BitVec 256) (step : BitVec 64) :
    ∀ (remE e : Nat) (curAddr : BitVec 64) (curMem m' : Memory),
      Sve.execStN.goLane nreg es zt s pgVal step remE e curAddr curMem = some m' →
      VaOk curMem → VaOk m'
  | 0, _, _, _, _, h, hva => by cases h; exact hva
  | k + 1, e, curAddr, curMem, m', h, hva => by
    unfold Sve.execStN.goLane at h
    cases hr : Sve.execStN.goReg es zt s pgVal step nreg 0 e curAddr curMem with
    | none => rw [hr] at h; cases h
    | some p =>
      rw [hr] at h
      exact vaOk_execStN_goLane nreg es zt s pgVal step k (e + 1) p.2 p.1 m' h
        (vaOk_execStN_goReg es zt s pgVal step nreg 0 e curAddr curMem p.1 p.2 hr hva)

private theorem pureStepOk_execStN (nreg : Nat) (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : State) :
    PureStepOk s (Sve.execStN nreg es pg zt addr s) := by
  dsimp only [Sve.execStN]
  cases h : Sve.execStN.goLane nreg es zt s (s.readPReg (pg.zeroExtend 4)) (BitVec.ofNat 64 es.bytes)
      (es.lanes s.sve.vlBytes) 0 addr s.mem with
  | none => exact ⟨id, rfl, rfl⟩
  | some m' => exact ⟨vaOk_execStN_goLane _ _ _ _ _ _ _ _ _ _ _ h, rfl, rfl⟩

private theorem vaOk_goScatterSV (msz : SveElemSize) (offSigned offIs64 : Bool) (es : SveElemSize)
    (pgVal : BitVec 256) (base : BitVec 64) (zmVal ztVal : BitVec 2048) (scale : Nat) :
    ∀ (rem e : Nat) (m m' : Memory),
      Sve.execMemOrCtrl?.goScatterSV msz offSigned offIs64 es pgVal base zmVal ztVal scale rem e m = .ok m' →
      VaOk m → VaOk m'
  | 0, _, _, _, h, hva => by cases h; exact hva
  | k + 1, e, m, m', h, hva => by
    unfold Sve.execMemOrCtrl?.goScatterSV at h
    split at h
    · exact vaOk_goScatterSV msz offSigned offIs64 es pgVal base zmVal ztVal scale k (e + 1) _ m' (sve_ite_eq_ok h).2 (vaOk_writeMemElem hva)
    · exact vaOk_goScatterSV msz offSigned offIs64 es pgVal base zmVal ztVal scale k (e + 1) m m' h hva

private theorem vaOk_goScatterVI (is64 : Bool) (msz : SveElemSize) (es : SveElemSize)
    (pgVal : BitVec 256) (znVal ztVal : BitVec 2048) (immOff : BitVec 64) :
    ∀ (rem e : Nat) (m m' : Memory),
      Sve.execMemOrCtrl?.goScatterVI is64 msz es pgVal znVal ztVal immOff rem e m = .ok m' →
      VaOk m → VaOk m'
  | 0, _, _, _, h, hva => by cases h; exact hva
  | k + 1, e, m, m', h, hva => by
    unfold Sve.execMemOrCtrl?.goScatterVI at h
    split at h
    · exact vaOk_goScatterVI is64 msz es pgVal znVal ztVal immOff k (e + 1) _ m' (sve_ite_eq_ok h).2 (vaOk_writeMemElem hva)
    · exact vaOk_goScatterVI is64 msz es pgVal znVal ztVal immOff k (e + 1) m m' h hva

private theorem pureStepOk_execMemOrCtrl? (op : SveInstr) (s s' : State)
    (h : Sve.execMemOrCtrl? op s = some s') : PureStepOk s s' := by
  cases op with
  | strZ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    split at h
    · cases h; exact ⟨id, rfl, rfl⟩
    · split at h
      · cases h; exact ⟨id, rfl, rfl⟩
      · cases h; exact ⟨vaOk_writeMemZ_go _ _ _ _ _, rfl, rfl⟩
  | strP _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    split at h
    · cases h; exact ⟨id, rfl, rfl⟩
    · split at h
      · cases h; exact ⟨id, rfl, rfl⟩
      · cases h; exact ⟨vaOk_writeMemP_go _ _ _ _ _, rfl, rfl⟩
  | ld1Imm kind _ _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    cases kind with
    | firstFault | nonFault => cases h; exact ⟨id, rfl, rfl⟩
    | normal | nonTemporal =>
      dsimp only at h
      split at h
      · cases h; exact ⟨id, rfl, rfl⟩
      · cases h; exact pureStepOk_execLd1 ..
  | ld1Reg kind _ _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    cases kind with
    | firstFault | nonFault => cases h; exact ⟨id, rfl, rfl⟩
    | normal | nonTemporal =>
      dsimp only at h
      split at h
      · cases h; exact ⟨id, rfl, rfl⟩
      · cases h; exact pureStepOk_execLd1 ..
  | st1Imm _ _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    split at h
    · cases h; exact ⟨id, rfl, rfl⟩
    · cases h; exact pureStepOk_execSt1 ..
  | st1Reg _ _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    split at h
    · cases h; exact ⟨id, rfl, rfl⟩
    · cases h; exact pureStepOk_execSt1 ..
  | ld1rqImm _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    split at h
    · cases h; exact ⟨id, rfl, rfl⟩
    · cases h; exact pureStepOk_execLd1rq ..
  | ld1rqReg _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    split at h
    · cases h; exact ⟨id, rfl, rfl⟩
    · cases h; exact pureStepOk_execLd1rq ..
  | ldNImm _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    split at h
    · cases h; exact ⟨id, rfl, rfl⟩
    · cases h; exact pureStepOk_execLdN ..
  | ldNReg _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    split at h
    · cases h; exact ⟨id, rfl, rfl⟩
    · cases h; exact pureStepOk_execLdN ..
  | stNImm _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    split at h
    · cases h; exact ⟨id, rfl, rfl⟩
    · cases h; exact pureStepOk_execStN ..
  | stNReg _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    split at h
    · cases h; exact ⟨id, rfl, rfl⟩
    · cases h; exact pureStepOk_execStN ..
  | st1ScatterScalarVec _ _ _ _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    split at h
    · cases h; exact ⟨id, rfl, rfl⟩
    · cases hg : Sve.execMemOrCtrl?.goScatterSV _ _ _ _ _ _ _ _ _ _ _ s.mem with
      | error _ => rw [hg] at h; cases h; exact ⟨id, rfl, rfl⟩
      | ok m' => rw [hg] at h; cases h; exact ⟨vaOk_goScatterSV _ _ _ _ _ _ _ _ _ _ _ _ _ hg, rfl, rfl⟩
  | st1ScatterVecImm _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    cases hg : Sve.execMemOrCtrl?.goScatterVI _ _ _ _ _ _ _ _ _ s.mem with
    | error _ => rw [hg] at h; cases h; exact ⟨id, rfl, rfl⟩
    | ok m' => rw [hg] at h; cases h; exact ⟨vaOk_goScatterVI _ _ _ _ _ _ _ _ _ _ _ hg, rfl, rfl⟩
  | _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    repeat (first
      | (cases h; first
          | exact ⟨id, rfl, rfl⟩
          | exact PureStepOk.writeReg64_advancePC ⟨id, rfl, rfl⟩
          | (split <;> exact ⟨id, rfl, rfl⟩)
          | done)
      | split at h)

private theorem pureStepOk_execArith? (op : SveInstr) (s s' : State)
    (h : Sve.execArith? op s = some s') : PureStepOk s s' := by
  cases op <;> (
    dsimp only [Sve.execArith?] at h
    repeat (first
      | (cases h; first
          | exact ⟨id, rfl, rfl⟩
          | exact PureStepOk.writeReg64_advancePC ⟨id, rfl, rfl⟩
          | done)
      | split at h))

private theorem pureStepOk_execFp? (op : SveInstr) (s s' : State)
    (h : Sve.execFp? op s = some s') : PureStepOk s s' := by
  cases op <;> (
    dsimp only [Sve.execFp?] at h
    repeat (first | (cases h; first | exact ⟨id, rfl, rfl⟩ | done) | split at h))

private theorem pureStepOk_execSveInst (op : SveInstr) (s : State) :
    PureStepOk s (execSveInst op s) := by
  unfold execSveInst
  cases h1 : Sve.execMemOrCtrl? op s with
  | some s' => exact pureStepOk_execMemOrCtrl? op s s' h1
  | none =>
    cases h2 : Sve.execArith? op s with
    | some s' => exact pureStepOk_execArith? op s s' h2
    | none =>
      cases h3 : Sve.execFp? op s with
      | some s' => exact pureStepOk_execFp? op s s' h3
      | none => exact ⟨id, rfl, rfl⟩

private theorem pureStepOk_execInst (inst : Instr) (s : State) :
    PureStepOk s (execInstPure inst s) := by
  cases inst with
  | addSubImm w op rd rn imm12 shift12 =>
    dsimp only [execInstPure, execAddSubImm]
    cases (evalAddSub w op (s.readReg w rn) _ none).2 <;> exact ⟨id, rfl, rfl⟩
  | addSubExt w op rd rn rm ext amount =>
    dsimp only [execInstPure, execAddSubExt]
    cases (evalAddSub w op (s.readReg w rn) _ none).2 <;> exact ⟨id, rfl, rfl⟩
  | addSubShift w op rd rn rm shift amount =>
    dsimp only [execInstPure, execAddSubShift]
    cases (evalAddSub w op (s.readReg w rn) _ none).2 <;> exact ⟨id, rfl, rfl⟩
  | addSubCarry w op rd rn rm =>
    dsimp only [execInstPure, execAddSubCarry]
    cases (evalAddSub w op (s.readReg w rn) (s.readReg w rm) (some s.pstate.c)).2 <;> exact ⟨id, rfl, rfl⟩
  | logicalImm w op rd rn mask =>
    dsimp only [execInstPure, execLogicalImm]
    cases (evalLogical w op (s.readReg w rn) mask s.pstate).2 <;> exact ⟨id, rfl, rfl⟩
  | logicalShift w op rd rn rm shift amount =>
    dsimp only [execInstPure, execLogicalShift]
    cases (evalLogical w op (s.readReg w rn) _ s.pstate).2 <;> exact ⟨id, rfl, rfl⟩
  | condCompareReg w isSub rn rm nzcv cond =>
    dsimp only [execInstPure, execCondCompare]
    refine PureStepOk.ite ?_ ⟨id, rfl, rfl⟩
    cases (evalAddSub w _ (s.readReg w rn) _ none).2 <;> exact ⟨id, rfl, rfl⟩
  | condCompareImm w isSub rn imm5 nzcv cond =>
    dsimp only [execInstPure, execCondCompare]
    refine PureStepOk.ite ?_ ⟨id, rfl, rfl⟩
    cases (evalAddSub w _ (s.readReg w rn) _ none).2 <;> exact ⟨id, rfl, rfl⟩
  | ldr w sz signed rt addr => exact pureStepOk_execLdr w sz signed rt addr s
  | ldrLit w signed rt offset => exact pureStepOk_execLdrLit w _ signed rt offset s
  | str sz rt addr => exact pureStepOk_execStr sz rt addr s
  | ldp w signed rt1 rt2 addr => exact pureStepOk_execLdp w signed rt1 rt2 addr s
  | stp w rt1 rt2 addr => exact pureStepOk_execStp w rt1 rt2 addr s
  | ldnp sz rn rt rt2 offset => exact pureStepOk_execLdp _ false rt rt2 (.Offset rn offset) s
  | stnp sz rn rt rt2 offset => exact pureStepOk_execStp _ rt rt2 (.Offset rn offset) s
  | moveWide w op rd imm16 hw => exact pureStepOk_execMoveWide w op rd imm16 hw s
  | bitfield w op rd rn immr imms => exact pureStepOk_execBitfield w op rd rn immr imms s
  | condSelect w op rd rn rm cond => exact pureStepOk_execCondSelect w op rd rn rm cond s
  | dataProc1 w op rd rn => exact pureStepOk_execDataProc1 w op rd rn s
  | dataProc2 w op rd rn rm => exact pureStepOk_execDataProc2 w op rd rn rm s
  | dataProc3 w op rd rn rm ra => exact pureStepOk_execDataProc3 w op rd rn rm ra s
  | ldpSimd sz vt1 vt2 addr =>
    dsimp only [execInstPure]
    repeat (first | with_reducible apply PureStepOk.ite_bool | exact ⟨id, rfl, rfl⟩)
    cases (evalAddrMode s addr).2 with
    | none => exact ⟨id, rfl, rfl⟩
    | some p => rcases p with ⟨_, _⟩; exact ⟨id, rfl, rfl⟩
  | stpSimd sz vt1 vt2 addr =>
    dsimp only [execInstPure]
    repeat (first | with_reducible apply PureStepOk.ite_bool | exact ⟨id, rfl, rfl⟩)
    cases (evalAddrMode s addr).2 with
    | none => exact ⟨fun hva => vaOk_writeSimdSized (vaOk_writeSimdSized hva), rfl, rfl⟩
    | some p => rcases p with ⟨_, _⟩; exact ⟨fun hva => vaOk_writeSimdSized (vaOk_writeSimdSized hva), rfl, rfl⟩
  | ldrSimd sz vt addr =>
    dsimp only [execInstPure]
    repeat (first | with_reducible apply PureStepOk.ite_bool | exact ⟨id, rfl, rfl⟩)
    cases (evalAddrMode s addr).2 with
    | none => exact ⟨id, rfl, rfl⟩
    | some p => rcases p with ⟨_, _⟩; exact ⟨id, rfl, rfl⟩
  | strSimd sz vt addr =>
    dsimp only [execInstPure]
    repeat (first | with_reducible apply PureStepOk.ite_bool | exact ⟨id, rfl, rfl⟩)
    cases (evalAddrMode s addr).2 with
    | none => exact ⟨vaOk_writeSimdSized, rfl, rfl⟩
    | some p => rcases p with ⟨_, _⟩; exact ⟨vaOk_writeSimdSized, rfl, rfl⟩
  | ldarStlr sz isLoad rn rt =>
    dsimp only [execInstPure]
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply PureStepOk.ite_bool
    · exact PureStepOk.ite_bool ⟨id, rfl, rfl⟩ ⟨id, rfl, rfl⟩
    · exact PureStepOk.ite_bool ⟨id, rfl, rfl⟩ ⟨vaOk_writeSized, rfl, rfl⟩
  | stxr sz _rel rs rn rt =>
    dsimp only [execInstPure]
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    exact PureStepOk.ite_bool ⟨id, rfl, rfl⟩ ⟨vaOk_writeSized, rfl, rfl⟩
  | st1SinglePost q rm opcode sBit size rn vt =>
    dsimp only [execInstPure]
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    refine ⟨fun hva => ?_, rfl, rfl⟩
    exact vaOk_ite_fst (vaOk_write8 hva) (vaOk_ite_fst (vaOk_write16 hva)
      (vaOk_ite_fst (vaOk_write32 hva) (vaOk_write64 hva)))
  | stxp sz _rel rs rn rt rt2 =>
    dsimp only [execInstPure]
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    exact PureStepOk.ite_bool ⟨id, rfl, rfl⟩ ⟨fun hva => vaOk_writeSized (vaOk_writeSized hva), rfl, rfl⟩
  | cas sz _ _ rs rn rt =>
    dsimp only [execInstPure]
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    exact PureStepOk.writeReg_advancePC (PureStepOk.ite_bool ⟨vaOk_writeSized, rfl, rfl⟩ ⟨id, rfl, rfl⟩)
  | casp sz _ _ rs rs2 rn rt rt2 =>
    dsimp only [execInstPure]
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    exact PureStepOk.writeReg2_advancePC
      (PureStepOk.ite_bool ⟨fun hva => vaOk_writeSized (vaOk_writeSized hva), rfl, rfl⟩ ⟨id, rfl, rfl⟩)
  | atomicRmw op sz _ _ rs rn rt =>
    dsimp only [execInstPure]
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    exact ⟨vaOk_writeSized, rfl, rfl⟩
  | ldapurStlur sz opc rn rt offset =>
    dsimp only [execInstPure]
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply PureStepOk.ite_bool
    · exact PureStepOk.ite_bool ⟨id, rfl, rfl⟩ ⟨vaOk_writeSized, rfl, rfl⟩
    · exact PureStepOk.ite_bool ⟨id, rfl, rfl⟩
        (PureStepOk.ite_bool ⟨id, rfl, rfl⟩ (PureStepOk.ite_bool ⟨id, rfl, rfl⟩ ⟨id, rfl, rfl⟩))
  | stnpSimd sz vt1 vt2 rn offset =>
    dsimp only [execInstPure]
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    exact ⟨fun hva => vaOk_writeSimdSized (vaOk_writeSimdSized hva), rfl, rfl⟩
  | simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt =>
    dsimp only [execInstPure]
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply PureStepOk.ite_bool
    · exact PureStepOk.ite_bool ⟨id, rfl, rfl⟩ (PureStepOk.ite_bool ⟨id, rfl, rfl⟩ ⟨id, rfl, rfl⟩)
    · exact PureStepOk.ite_bool ⟨id, rfl, rfl⟩ (PureStepOk.ite_bool ⟨vaOk_writeSized, rfl, rfl⟩ ⟨vaOk_writeSized, rfl, rfl⟩)
  | dcZva rt =>
    dsimp only [execInstPure]
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    exact ⟨vaOk_simdStoreRegs, rfl, rfl⟩
  | simdLdSt1Multi isLoad q _ nregs rn postIdx rm vt =>
    dsimp only [execInstPure]
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    cases isLoad
    · simp only [Bool.false_eq_true, ↓reduceIte]
      with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
      cases postIdx <;> exact ⟨vaOk_simdStoreRegs, rfl, rfl⟩
    · simp only [↓reduceIte]
      with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
      have h := PureStepOk.simdLoadRegs (if q then .Q128 else .D64) s.mem nregs vt (s.readReg64 rn) s
      cases postIdx <;> exact ⟨h.va, h.sigMask, h.sigPending⟩
  | simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt =>
    dsimp only [execInstPure]
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply PureStepOk.ite_bool
    · with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
      refine PureStepOk.ite_bool (PureStepOk.writeReg64_advancePC ?_) (PureStepOk.advancePC ?_) <;>
        exact PureStepOk.ite (PureStepOk.writeVReg128 (PureStepOk.ite ⟨id, rfl, rfl⟩ ⟨id, rfl, rfl⟩))
          (PureStepOk.ite ⟨id, rfl, rfl⟩ ⟨id, rfl, rfl⟩)
    · with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
      refine PureStepOk.ite_bool ⟨fun hva => ?_, rfl, rfl⟩ ⟨fun hva => ?_, rfl, rfl⟩ <;>
        exact vaOk_ite
          (vaOk_writeSized (vaOk_ite (vaOk_writeSized (vaOk_writeSized (vaOk_writeSized hva)))
            (vaOk_writeSized (vaOk_writeSized hva))))
          (vaOk_ite (vaOk_writeSized (vaOk_writeSized (vaOk_writeSized hva)))
            (vaOk_writeSized (vaOk_writeSized hva)))
  | simdLdStMulti isLoad q size selem rn postIdx rm vt =>
    dsimp only [execInstPure]
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply PureStepOk.ite_bool
    · with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
      refine PureStepOk.ite_bool (PureStepOk.writeReg64_advancePC ?_) (PureStepOk.advancePC ?_) <;>
        exact PureStepOk.ite (PureStepOk.writeVReg128 (PureStepOk.ite ⟨id, rfl, rfl⟩ ⟨id, rfl, rfl⟩))
          (PureStepOk.ite ⟨id, rfl, rfl⟩ ⟨id, rfl, rfl⟩)
    · with_reducible apply PureStepOk.ite_bool; · exact ⟨id, rfl, rfl⟩
      exact PureStepOk.ite_bool ⟨vaOk_simdStoreRegs, rfl, rfl⟩ ⟨vaOk_simdStoreRegs, rfl, rfl⟩
  | simdThreeSame q u size rm opcode rn rd =>
    dsimp only [execInstPure]
    with_reducible apply PureStepOk.ite_bool
    · cases u
      · rcases size with ⟨⟨_ | _ | _ | _ | _, hlt⟩⟩
        · exact ⟨id, rfl, rfl⟩
        · exact ⟨id, rfl, rfl⟩
        · exact ⟨id, rfl, rfl⟩
        · exact ⟨id, rfl, rfl⟩
        · omega
      · rcases size with ⟨⟨_ | _ | _ | _ | _, hlt⟩⟩
        · exact ⟨id, rfl, rfl⟩
        · exact ⟨id, rfl, rfl⟩
        · exact PureStepOk.applySimdSatResult s rd _ _
        · exact PureStepOk.applySimdSatResult s rd _ _
        · omega
    · run_tac solvePureStepBodyTac
  | simdElem op =>
    dsimp only [execInstPure]
    exact PureStepOk.applySimdSatResult s _ _ _
  | simdScalar op =>
    dsimp only [execInstPure]
    exact PureStepOk.applySimdSatResult s _ _ _
  | sve op =>
    dsimp only [execInstPure]
    exact pureStepOk_execSveInst op s
  | _ => run_tac solvePureStepTac

private theorem ite_elim_prop {c : Prop} [inst : Decidable c] {P Q R : Prop}
    (hp : P → R) (hq : Q → R) (h : if c then P else Q) : R := by
  cases inst
  · exact hq h
  · exact hp h

private theorem ite_elim_prop_ctx {c : Prop} [inst : Decidable c] {P Q R : Prop}
    (hp : c → P → R) (hq : ¬c → Q → R) (h : if c then P else Q) : R := by
  cases inst with
  | isTrue hc => exact hp hc h
  | isFalse hc => exact hq hc h

private structure SrPureOk (mem : Memory) (os : LinuxOsState) (r : SyscallResult) : Prop where
  va : VaOk mem → VaOk r.mem
  sigMask : (r.os.sigMask, r.os.rlimits) = (os.sigMask, os.rlimits)
  sigPending : r.os.sigPending = os.sigPending

private theorem SrPureOk.toPureStepOk {s : State} {r : SyscallResult}
    (h : SrPureOk s.mem s.os r) : PureStepOk s (applySyscallResult s r) :=
  ⟨h.va, h.sigMask, h.sigPending⟩

private theorem SrPureOk.ite {c : Prop} [inst : Decidable c] {mem : Memory} {os : LinuxOsState}
    {a b : SyscallResult} (ha : SrPureOk mem os a) (hb : SrPureOk mem os b) :
    SrPureOk mem os (if c then a else b) := by
  cases inst
  · exact hb
  · exact ha

private theorem SrPureOk.ite_bool {b : Bool} {mem : Memory} {os : LinuxOsState}
    {t e : SyscallResult} (ht : SrPureOk mem os t) (he : SrPureOk mem os e) :
    SrPureOk mem os (if b = true then t else e) := by
  cases b
  · exact he
  · exact ht

private theorem SrPureOk.ite_ctx {c : Prop} [inst : Decidable c] {mem : Memory} {os : LinuxOsState}
    {a b : SyscallResult} (ha : c → SrPureOk mem os a) (hb : ¬c → SrPureOk mem os b) :
    SrPureOk mem os (if c then a else b) := by
  cases inst with
  | isTrue hc => exact ha hc
  | isFalse hc => exact hb hc

private theorem SrPureOk.trans {mem : Memory} {os : LinuxOsState} {r1 r2 : SyscallResult}
    (h1 : SrPureOk mem os r1) (h2 : SrPureOk r1.mem r1.os r2) : SrPureOk mem os r2 :=
  ⟨fun hva => h2.va (h1.va hva), h2.sigMask.trans h1.sigMask, h2.sigPending.trans h1.sigPending⟩

private def PureOkSr (f : SyscallHandler) : Prop :=
  ∀ abi args mem os, SrPureOk mem os (f abi args mem os)

private theorem applyOpenVerdict_srPureOk (mem : Memory) (os : LinuxOsState) (v : OpenVerdict) :
    SrPureOk mem os (AsmCore.applyOpenVerdict mem os v) := by
  cases v with
  | opened _ _ ch => cases ch <;> exact ⟨id, rfl, rfl⟩
  | errno _ => exact ⟨id, rfl, rfl⟩
  | trap _ => exact ⟨id, rfl, rfl⟩

private theorem readIovecs_error_srPureOk (mem : Memory) (os : LinuxOsState) :
    ∀ (k : Nat) (vec : BitVec 64) (e : SyscallResult),
      readIovecs mem os vec k = .error e → SrPureOk mem os e
  | 0, _, _, h => nomatch h
  | k + 1, vec, e, h => by
    unfold readIovecs at h
    try dsimp only at h
    cases h1 : !mem.allPerm (·.r) vec 16
    · rw [h1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases h2 : !mem.canRead vec 16
      · rw [h2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases h3 : (mem.read64 (vec + 8#64)).slt 0#64
        · rw [h3] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases hr : readIovecs mem os (vec + 16#64) k with
          | ok _ => rw [hr] at h; cases h
          | error e' =>
            rw [hr] at h; injection h with he; subst he
            exact readIovecs_error_srPureOk mem os k (vec + 16#64) e' hr
        · rw [h3] at h; simp only [↓reduceIte] at h; injection h with he; subst he
          exact ⟨id, rfl, rfl⟩
      · rw [h2] at h; simp only [↓reduceIte] at h; injection h with he; subst he
        exact ⟨id, rfl, rfl⟩
    · rw [h1] at h; simp only [↓reduceIte] at h; injection h with he; subst he
      exact ⟨id, rfl, rfl⟩

private theorem execIovLoop_srPureOk {step : SyscallHandler} (hstep : PureOkSr step)
    (abi : SyscallAbi) (args : SyscallArgs) :
    ∀ (segs : List (BitVec 64 × BitVec 64)) (mem : Memory) (os : LinuxOsState) (acc : Nat),
      SrPureOk mem os (execIovLoop step abi args mem os acc segs)
  | [], _, _, _ => ⟨id, rfl, rfl⟩
  | (base, len) :: rest, mem, os, acc => by
    unfold execIovLoop
    dsimp only
    have hq : SrPureOk mem os (step abi { args with a1 := base, a2 := len } mem os) :=
      hstep abi { args with a1 := base, a2 := len } mem os
    generalize step abi { args with a1 := base, a2 := len } mem os = r at hq ⊢
    cases r.status
    · dsimp only
      cases r.ret.slt 0#64
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact SrPureOk.ite ⟨hq.va, hq.sigMask, hq.sigPending⟩
          (hq.trans (execIovLoop_srPureOk hstep abi args rest r.mem r.os _))
      · simp only [↓reduceIte]
        exact SrPureOk.ite ⟨hq.va, hq.sigMask, hq.sigPending⟩ ⟨hq.va, hq.sigMask, hq.sigPending⟩
    all_goals exact hq

private theorem evalPpollEntries_vaOk (fs : FsState) (ufds : BitVec 64) :
    ∀ (rem idx count : Nat) (m m' : Memory) (c' : Nat),
      VaOk m → evalPpollEntries fs m ufds rem idx count = some (m', c') → VaOk m'
  | 0, _, _, _, _, _, hva, h => by injection h with hp; injection hp with hm _; exact hm ▸ hva
  | rem + 1, idx, count, m, m', c', hva, h => by
    unfold evalPpollEntries at h
    dsimp only at h
    split at h
    · cases h
    · cases hfd : fs.fds ((m.read32 (ufds + BitVec.ofNat 64 (idx * 8))).zeroExtend 64) with
      | none =>
        rw [hfd] at h
        exact evalPpollEntries_vaOk fs ufds rem (idx + 1) (count + 1) _ m' c' (vaOk_write16 hva) h
      | some desc =>
        rw [hfd] at h; dsimp only at h
        split at h
        · exact evalPpollEntries_vaOk fs ufds rem (idx + 1) count _ m' c' (vaOk_write16 hva) h
        · cases h

private theorem pureOkSr_execReadCommon (b : Bool) :
    PureOkSr (fun abi args mem os => AsmCore.execReadCommon abi args mem os b) := by
  intro abi args mem os; dsimp only [AsmCore.execReadCommon]
  with_reducible apply SrPureOk.ite; · exact ⟨id, rfl, rfl⟩
  with_reducible apply SrPureOk.ite; · exact ⟨id, rfl, rfl⟩
  cases os.fs.fds ((args.a0.truncate 32).zeroExtend 64) with
  | none => exact SrPureOk.ite ⟨id, rfl, rfl⟩ ⟨id, rfl, rfl⟩
  | some _ =>
    dsimp only
    cases b <;> cases os.fs.stdinQueue <;>
      repeat (first | with_reducible apply SrPureOk.ite | exact ⟨id, rfl, rfl⟩ | exact ⟨vaOk_writeBytes, rfl, rfl⟩)

private theorem pureStepOk_execReadCommon (b : Bool) (s : State) :
    PureStepOk s (execReadCommon s b) :=
  (pureOkSr_execReadCommon b arm64Abi (arm64Args s) s.mem s.os).toPureStepOk

private theorem pureOkSr_fsizeExceededResult (mem : Memory) (os : LinuxOsState) :
    SrPureOk mem os (AsmCore.fsizeExceededResult mem os) := by
  unfold AsmCore.fsizeExceededResult
  repeat (first | with_reducible apply SrPureOk.ite | exact ⟨id, rfl, rfl⟩)

private theorem pureOkSr_execWrite : PureOkSr AsmCore.execWrite := by
  intro abi args mem os; dsimp only [AsmCore.execWrite]
  with_reducible apply SrPureOk.ite; · exact ⟨id, rfl, rfl⟩
  cases os.fs.fds ((args.a0.truncate 32).zeroExtend 64) with
  | none => exact SrPureOk.ite ⟨id, rfl, rfl⟩ ⟨id, rfl, rfl⟩
  | some desc =>
    dsimp only
    with_reducible apply SrPureOk.ite
    · repeat (first | with_reducible apply SrPureOk.ite | exact ⟨id, rfl, rfl⟩)
    · with_reducible apply SrPureOk.ite; · exact ⟨id, rfl, rfl⟩
      with_reducible apply SrPureOk.ite; · exact ⟨id, rfl, rfl⟩
      with_reducible apply SrPureOk.ite; · exact ⟨id, rfl, rfl⟩
      with_reducible apply SrPureOk.ite; · exact ⟨id, rfl, rfl⟩
      with_reducible apply SrPureOk.ite; · exact ⟨id, rfl, rfl⟩
      with_reducible apply SrPureOk.ite; · exact ⟨id, rfl, rfl⟩
      cases os.rlimits.rlimFsize with
      | none =>
        dsimp only
        repeat (first | with_reducible apply SrPureOk.ite | exact ⟨id, rfl, rfl⟩)
      | some lim =>
        dsimp only
        by_cases hlim : decide (os.fs.writePos desc ≥ lim) = true
        · simp only [hlim, ↓reduceIte]
          exact pureOkSr_fsizeExceededResult mem os
        · simp only [hlim, Bool.false_eq_true, ↓reduceIte]
          repeat (first | with_reducible apply SrPureOk.ite | exact ⟨id, rfl, rfl⟩)

private theorem pureStepOk_execWrite (s : State) : PureStepOk s (execWrite s) :=
  (pureOkSr_execWrite arm64Abi (arm64Args s) s.mem s.os).toPureStepOk

private theorem pureOkSr_execRwvCommon {step : SyscallHandler} (hstep : PureOkSr step)
    (isRead : Bool) : PureOkSr (execRwvCommon step isRead) := by
  intro abi args mem os; unfold execRwvCommon; dsimp only
  generalize step abi { args with a1 := 0#64, a2 := 0#64 } mem os = probe
  cases probe.status
  · dsimp only
    repeat (first | with_reducible apply SrPureOk.ite | exact ⟨id, rfl, rfl⟩)
    cases hr : readIovecs mem os args.a1 (args.a2.truncate 32).toNat with
    | error e => exact readIovecs_error_srPureOk mem os _ _ e hr
    | ok segs =>
      dsimp only
      repeat (first | with_reducible apply SrPureOk.ite | exact ⟨id, rfl, rfl⟩)
      · cases os.rlimits.rlimFsize with
        | none => exact execIovLoop_srPureOk hstep abi args segs mem os 0
        | some lim =>
          cases os.fs.fds ((args.a0.truncate 32).zeroExtend 64) with
          | none => exact execIovLoop_srPureOk hstep abi args segs mem os 0
          | some desc =>
            dsimp only
            with_reducible apply SrPureOk.ite
            · with_reducible apply SrPureOk.ite
              · exact pureOkSr_fsizeExceededResult mem os
              · exact execIovLoop_srPureOk hstep abi args (AsmCore.truncateIovecs segs (lim - os.fs.writePos desc)) mem os 0
            · exact execIovLoop_srPureOk hstep abi args segs mem os 0
      · exact execIovLoop_srPureOk hstep abi args segs mem os 0
  all_goals exact ⟨id, rfl, rfl⟩

private theorem pureStepOk_execRwvCommon {step : SyscallHandler} (hstep : PureOkSr step)
    (isRead : Bool) (s : State) :
    PureStepOk s (applySyscallResult s (execRwvCommon step isRead arm64Abi (arm64Args s) s.mem s.os)) :=
  (pureOkSr_execRwvCommon hstep isRead arm64Abi (arm64Args s) s.mem s.os).toPureStepOk

private theorem pureStepOk_execLseek (s : State) : PureStepOk s (execLseek s) := by
  unfold execLseek AsmCore.execLseek; apply SrPureOk.toPureStepOk; dsimp only
  with_reducible apply SrPureOk.ite; · exact ⟨id, rfl, rfl⟩
  cases s.os.fs.fds (((s.readReg64 Reg.x0).truncate 32).zeroExtend 64) with
  | none => exact SrPureOk.ite ⟨id, rfl, rfl⟩ ⟨id, rfl, rfl⟩
  | some desc =>
    dsimp only
    cases desc.kind <;> cases s.os.fs.stdioKindOf (((s.readReg64 Reg.x0).truncate 32).zeroExtend 64) desc <;>
      repeat (first | with_reducible apply SrPureOk.ite | split | exact ⟨id, rfl, rfl⟩)

private theorem pureStepOk_execFcntl (s : State) : PureStepOk s (execFcntl s) := by
  unfold execFcntl AsmCore.execFcntl; apply SrPureOk.toPureStepOk; dsimp only
  with_reducible apply SrPureOk.ite; · exact ⟨id, rfl, rfl⟩
  cases s.os.fs.fds (((s.readReg64 Reg.x0).truncate 32).zeroExtend 64) with
  | none => exact SrPureOk.ite ⟨id, rfl, rfl⟩ ⟨id, rfl, rfl⟩
  | some _ =>
    dsimp only
    repeat (first | with_reducible apply SrPureOk.ite | split | exact ⟨id, rfl, rfl⟩)

private theorem pureStepOk_execIoctl (s : State) : PureStepOk s (execIoctl s) := by
  unfold execIoctl AsmCore.execIoctl; apply SrPureOk.toPureStepOk; dsimp only
  with_reducible apply SrPureOk.ite; · exact ⟨id, rfl, rfl⟩
  cases s.os.fs.fds (((s.readReg64 Reg.x0).truncate 32).zeroExtend 64) with
  | none => exact SrPureOk.ite ⟨id, rfl, rfl⟩ ⟨id, rfl, rfl⟩
  | some desc =>
    dsimp only
    generalize s.os.fs.ttyWinsize.toBytes = wb
    generalize s.os.fs.ttyTermios.toBytes = tb
    cases desc.kind <;> cases s.os.fs.stdioKindOf (((s.readReg64 Reg.x0).truncate 32).zeroExtend 64) desc <;>
      repeat (first | with_reducible apply SrPureOk.ite | exact ⟨id, rfl, rfl⟩ | exact ⟨vaOk_writeBytes, rfl, rfl⟩)

private theorem pureStepOk_execOpenat (s : State) : PureStepOk s (execOpenat s) := by
  unfold execOpenat AsmCore.execOpenat; apply SrPureOk.toPureStepOk; dsimp only
  cases AsmCore.checkOpenFlags arm64Abi ((s.readReg64 Reg.x2).truncate 32) with
  | some v => exact applyOpenVerdict_srPureOk s.mem s.os v
  | none =>
    with_reducible apply SrPureOk.ite; · exact ⟨id, rfl, rfl⟩
    cases readCString s.mem (s.readReg64 Reg.x1) with
    | trap _ => exact ⟨id, rfl, rfl⟩
    | errno _ => cases s.os.fs.allocFd <;> exact ⟨id, rfl, rfl⟩
    | ok _ => exact applyOpenVerdict_srPureOk s.mem s.os _

private theorem pureStepOk_execClose (s : State) : PureStepOk s (execClose s) := by
  unfold execClose AsmCore.execClose; apply SrPureOk.toPureStepOk; dsimp only
  with_reducible apply SrPureOk.ite; · exact ⟨id, rfl, rfl⟩
  cases s.os.fs.fds (((s.readReg64 Reg.x0).truncate 32).zeroExtend 64) with
  | none => exact SrPureOk.ite ⟨id, rfl, rfl⟩ ⟨id, rfl, rfl⟩
  | some desc =>
    dsimp only
    cases desc.kind <;> exact ⟨id, rfl, rfl⟩

private theorem pureStepOk_execFstat (s : State) : PureStepOk s (execFstat s) := by
  unfold execFstat AsmCore.execFstat; apply SrPureOk.toPureStepOk; dsimp only
  with_reducible apply SrPureOk.ite; · exact ⟨id, rfl, rfl⟩
  cases s.os.fs.fds (((s.readReg64 Reg.x0).truncate 32).zeroExtend 64) with
  | none => exact SrPureOk.ite ⟨id, rfl, rfl⟩ ⟨id, rfl, rfl⟩
  | some desc =>
    dsimp only
    with_reducible apply SrPureOk.ite
    · generalize (match s.os.fs.stdioKindOf (((s.readReg64 Reg.x0).truncate 32).zeroExtend 64) desc with
        | .regFile => arm64Abi.encodeStat (.file s.os.fs.allStdin)
        | k => AsmCore.encodeGenericStdioStat k) = bs
      exact SrPureOk.ite ⟨id, rfl, rfl⟩ ⟨vaOk_writeBytes, rfl, rfl⟩
    · with_reducible apply SrPureOk.ite
      · exact ⟨id, rfl, rfl⟩
      · generalize arm64Abi.encodeStat _ = bs
        exact SrPureOk.ite ⟨id, rfl, rfl⟩ ⟨vaOk_writeBytes, rfl, rfl⟩

private theorem pureStepOk_execPpoll (s : State) : PureStepOk s (execPpoll s) := by
  unfold execPpoll AsmCore.execPpoll; apply SrPureOk.toPureStepOk; dsimp only
  repeat (first | with_reducible apply SrPureOk.ite_bool | with_reducible apply SrPureOk.ite | exact ⟨id, rfl, rfl⟩)
  cases hp : evalPpollEntries s.os.fs s.mem (s.readReg64 Reg.x0) ((s.readReg64 Reg.x1).truncate 32).toNat 0 0 with
  | none => exact ⟨id, rfl, rfl⟩
  | some p =>
    rcases p with ⟨m', c'⟩; dsimp only
    have hm' : VaOk s.mem → VaOk m' := fun hva =>
      evalPpollEntries_vaOk s.os.fs (s.readReg64 Reg.x0)
        ((s.readReg64 Reg.x1).truncate 32).toNat 0 0 s.mem m' c' hva hp
    repeat (first | with_reducible apply SrPureOk.ite_bool | with_reducible apply SrPureOk.ite | exact ⟨id, rfl, rfl⟩ | exact ⟨hm', rfl, rfl⟩)

private theorem pureStepOk_execBrk (s : State) : PureStepOk s (execBrk s) := by
  unfold execBrk AsmCore.execBrk; apply SrPureOk.toPureStepOk; dsimp only
  have hvalim : (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT := rfl
  with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
  with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
  with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
  refine SrPureOk.ite_ctx (fun _ => ?_) (fun hge => ?_)
  · with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    exact ⟨vaOk_unmapNonFrozen, rfl, rfl⟩
  · rw [hvalim]
    refine SrPureOk.ite_ctx (fun _ => ⟨id, rfl, rfl⟩) (fun hnot => ?_)
    have hlim_nat : Arm64.pageAlignUp (s.readReg64 Reg.x0).toNat + BRK_GUARD_GAP ≤ USER_VA_LIMIT :=
      Classical.byContradiction fun hlt => hnot (by simp [hlt])
    have hlim : (BitVec.ofNat 64 (Arm64.pageAlignUp s.os.brk.toNat)).toNat +
        (Arm64.pageAlignUp (s.readReg64 Reg.x0).toNat - Arm64.pageAlignUp s.os.brk.toNat) ≤ USER_VA_LIMIT := by
      have hu64 : USER_VA_LIMIT < 2 ^ 64 := by decide
      have hold_lt : Arm64.pageAlignUp s.os.brk.toNat < 2 ^ 64 := by omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt]
      omega
    with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    exact ⟨vaOk_mapZero hlim, rfl, rfl⟩

private theorem pureStepOk_execMunmap (s : State) : PureStepOk s (execMunmap s) := by
  unfold execMunmap AsmCore.execMunmap; apply SrPureOk.toPureStepOk; dsimp only
  with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
  with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
  exact ⟨vaOk_unmapNonFrozen, rfl, rfl⟩

private theorem pureStepOk_execMprotect (s : State) : PureStepOk s (execMprotect s) := by
  unfold execMprotect AsmCore.execMprotect; apply SrPureOk.toPureStepOk; dsimp only
  repeat (first | with_reducible apply SrPureOk.ite_bool | exact ⟨id, rfl, rfl⟩ | exact ⟨vaOk_setPermNonFrozen, rfl, rfl⟩)

private theorem pureStepOk_execMadvise (s : State) : PureStepOk s (execMadvise s) := by
  unfold execMadvise AsmCore.execMadvise; apply SrPureOk.toPureStepOk; dsimp only
  repeat (first
    | with_reducible apply SrPureOk.ite_bool
    | exact ⟨id, rfl, rfl⟩
    | exact ⟨vaOk_zeroNonFrozen, rfl, rfl⟩
    | exact ⟨vaOk_madvFreeNonFrozen, rfl, rfl⟩)

private theorem PureStepOk.of_eq {s s' t : State} (h : s' = t)
    (ht : PureStepOk s t := by exact ⟨id, rfl, rfl⟩) : PureStepOk s s' := h ▸ ht

private theorem pureStepOk_execSigaltstack (s : State) : PureStepOk s (execSigaltstack s) := by
  unfold execSigaltstack AsmCore.execSigaltstack; apply SrPureOk.toPureStepOk; dsimp only
  with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
  with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
  with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
  with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
  with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
  have hos1 :
      let t :=
        if s.readReg64 Reg.x0 == 0#64 then s.os
        else if (s.mem.read32 (s.readReg64 Reg.x0 + 8#64) &&& ~~~SS_AUTODISARM) == SS_DISABLE then
          s.os.setSigAltStack { sp := 0#64, size := 0#64, ssFlags := s.mem.read32 (s.readReg64 Reg.x0 + 8#64) }
        else
          s.os.setSigAltStack
            { sp := s.mem.read64 (s.readReg64 Reg.x0)
              size := s.mem.read64 (s.readReg64 Reg.x0 + 16#64)
              ssFlags := s.mem.read32 (s.readReg64 Reg.x0 + 8#64) }
      (t.sigMask, t.rlimits) = (s.os.sigMask, s.os.rlimits) ∧ t.sigPending = s.os.sigPending := by
    dsimp only
    cases s.readReg64 Reg.x0 == 0#64
    · cases (s.mem.read32 (s.readReg64 Reg.x0 + 8#64) &&& ~~~SS_AUTODISARM) == SS_DISABLE <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  generalize _ = os1 at hos1 ⊢
  with_reducible apply SrPureOk.ite_bool
  · exact ⟨id, hos1.1, hos1.2⟩
  · exact SrPureOk.ite_bool ⟨id, hos1.1, hos1.2⟩ ⟨vaOk_writeBytes, hos1.1, hos1.2⟩

private theorem pureStepOk_execFutex (s : State) : PureStepOk s (execFutex s) := by
  unfold execFutex AsmCore.execFutex; apply SrPureOk.toPureStepOk; dsimp only
  repeat (first | with_reducible apply SrPureOk.ite_bool | exact ⟨id, rfl, rfl⟩)

private theorem pureStepOk_execMmapAt {s : State} {base : BitVec 64} {size : Nat} {prot : BitVec 64}
    {baseMem : Memory} {reclaimed oldMapped oldData : Nat}
    (hlim : base.toNat + size ≤ USER_VA_LIMIT)
    (hbase : VaOk s.mem → VaOk baseMem) :
    PureStepOk s (applySyscallResult s (AsmCore.execMmapAt s.mem s.os base size prot baseMem reclaimed oldMapped oldData)) := by
  unfold AsmCore.execMmapAt; apply SrPureOk.toPureStepOk
  with_reducible apply SrPureOk.ite_bool
  · with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro hva
      cases reclaimed == 0 <;> exact vaOk_setPermNonFrozen (vaOk_mapZero hlim (hbase hva))
    · cases reclaimed == 0 <;> rfl
    · cases reclaimed == 0 <;> rfl
  · with_reducible apply SrPureOk.ite_bool; · exact ⟨id, rfl, rfl⟩
    with_reducible apply SrPureOk.ite_bool
    · exact ⟨id, rfl, rfl⟩
    · exact ⟨fun hva => vaOk_mapZero hlim (hbase hva), rfl, rfl⟩

private theorem pureStepOkRel_execMmapRel (s s' : State) (hrel : execMmapRel s s') :
    PureStepOk s s' := by
  unfold execMmapRel AsmCore.execMmapRel at hrel
  dsimp only [arm64Abi, arm64Args] at hrel
  rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl] at hrel
  refine ite_elim_prop (fun h => PureStepOk.of_eq h) (fun hrel => ?_) hrel
  refine ite_elim_prop (fun h => PureStepOk.of_eq h) (fun hrel => ?_) hrel
  refine ite_elim_prop (fun hrel => ?_) (fun hrel => ?_) hrel
  · refine ite_elim_prop_ctx (fun _ h => PureStepOk.of_eq h) (fun hnot hrel => ?_) hrel
    have hlim : (s.readReg64 Reg.x0).toNat + Arm64.pageAlignUp (s.readReg64 Reg.x1).toNat ≤ USER_VA_LIMIT := by
      apply Classical.byContradiction
      intro hlt
      exact hnot (by simp [hlt])
    refine ite_elim_prop (fun h => PureStepOk.of_eq h) (fun h => ?_) hrel
    rw [h]
    exact pureStepOk_execMmapAt hlim vaOk_unmapNonFrozen
  · rcases hrel with ⟨base, hval, rfl⟩ | ⟨_, rfl⟩
    · exact pureStepOk_execMmapAt hval.2.2.2.2.1 id
    · exact ⟨id, rfl, rfl⟩

private theorem pureStepOkRel_execMremapRel (s s' : State) (hrel : execMremapRel s s') :
    PureStepOk s s' := by
  unfold execMremapRel AsmCore.execMremapRel at hrel
  dsimp only [arm64Abi, arm64Args] at hrel
  rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl] at hrel
  refine ite_elim_prop (fun h => PureStepOk.of_eq h) (fun hrel => ?_) hrel
  refine ite_elim_prop (fun h => PureStepOk.of_eq h) (fun hrel => ?_) hrel
  refine ite_elim_prop (fun h => PureStepOk.of_eq h) (fun hrel => ?_) hrel
  rcases hrel with rfl | hrel
  · exact ⟨id, rfl, rfl⟩
  · refine ite_elim_prop_ctx (fun _ hrel => ?_) (fun hnot_old hrel => ?_) hrel
    · refine ite_elim_prop (fun h => PureStepOk.of_eq h) (fun hrel => ?_) hrel
      refine ite_elim_prop (fun h => PureStepOk.of_eq h) (fun hrel => ?_) hrel
      exact ite_elim_prop (fun h => PureStepOk.of_eq h) (fun h => PureStepOk.of_eq h) hrel
    · have hold_lim : (untaggedAddr (s.readReg64 Reg.x0)).toNat +
          Arm64.pageAlignUp (s.readReg64 Reg.x1).toNat ≤ USER_VA_LIMIT :=
        Classical.byContradiction fun hlt => hnot_old (by simp [hlt])
      refine ite_elim_prop (fun h => PureStepOk.of_eq h) (fun hrel => ?_) hrel
      refine ite_elim_prop (fun h => PureStepOk.of_eq h) (fun hrel => ?_) hrel
      refine ite_elim_prop (fun h => PureStepOk.of_eq h) (fun hrel => ?_) hrel
      refine ite_elim_prop (fun h => PureStepOk.of_eq h) (fun hrel => ?_) hrel
      rcases hrel with rfl | hrel
      · exact ⟨id, rfl, rfl⟩
      · refine ite_elim_prop (fun hrel => ?_) (fun hrel => ?_) hrel
        · refine ite_elim_prop_ctx (fun hle h => ?_) (fun _ hrel => ?_) hrel
          · have hle' : Arm64.pageAlignUp (s.readReg64 Reg.x2).toNat ≤
                Arm64.pageAlignUp (s.readReg64 Reg.x1).toNat := of_decide_eq_true hle
            rw [h]; exact ⟨vaOk_remapRw (by omega), rfl, rfl⟩
          · refine ite_elim_prop_ctx (fun _ h => PureStepOk.of_eq h) (fun hnot_new hrel => ?_) hrel
            have hnew_lim : (untaggedAddr (s.readReg64 Reg.x0)).toNat +
                Arm64.pageAlignUp (s.readReg64 Reg.x2).toNat ≤ USER_VA_LIMIT :=
              Classical.byContradiction fun hlt => hnot_new (by simp [hlt])
            refine ite_elim_prop (fun h => PureStepOk.of_eq h) (fun hrel => ?_) hrel
            refine ite_elim_prop (fun h => PureStepOk.of_eq h) (fun h => ?_) hrel
            rw [h]; exact ⟨vaOk_remapRw hnew_lim, rfl, rfl⟩
        · refine ite_elim_prop (fun h => PureStepOk.of_eq h) (fun hrel => ?_) hrel
          rcases hrel with ⟨newBase, hval, rfl⟩ | ⟨_, rfl⟩
          · apply SrPureOk.toPureStepOk
            exact SrPureOk.ite_bool ⟨id, rfl, rfl⟩ ⟨vaOk_remapRw hval.2.2.2.2.1, rfl, rfl⟩
          · exact ⟨id, rfl, rfl⟩

private theorem pureStepOkRel_execClockGettimeRel (s s' : State) (hrel : execClockGettimeRel s s') :
    PureStepOk s s' := by
  unfold execClockGettimeRel AsmCore.execClockGettimeRel at hrel
  dsimp only [arm64Abi, arm64Args] at hrel
  refine ite_elim_prop (fun h => PureStepOk.of_eq h) (fun hrel => ?_) hrel
  refine ite_elim_prop (fun h => PureStepOk.of_eq h) (fun hrel => ?_) hrel
  rcases hrel with ⟨_, rfl⟩
  exact ⟨vaOk_writeBytes, rfl, rfl⟩

private theorem pureStepOkRel_execGetrandomRel (s s' : State) (hrel : execGetrandomRel s s') :
    PureStepOk s s' := by
  unfold execGetrandomRel AsmCore.execGetrandomRel at hrel
  dsimp only [arm64Abi, arm64Args] at hrel
  refine ite_elim_prop (fun h => PureStepOk.of_eq h) (fun hrel => ?_) hrel
  refine ite_elim_prop (fun h => PureStepOk.of_eq h) (fun hrel => ?_) hrel
  refine ite_elim_prop
    (fun hrel => ite_elim_prop (fun h => PureStepOk.of_eq h) (fun h => PureStepOk.of_eq h) hrel)
    (fun hrel => ite_elim_prop
      (fun hrel => ite_elim_prop (fun h => PureStepOk.of_eq h) (fun h => PureStepOk.of_eq h) hrel)
      (fun hrel => by rcases hrel with ⟨_, _, rfl⟩; exact ⟨vaOk_writeBytes, rfl, rfl⟩) hrel) hrel

private theorem pureStepOkRel_execSchedGetaffinityRel (s s' : State)
    (hrel : execSchedGetaffinityRel s s') : PureStepOk s s' := by
  unfold execSchedGetaffinityRel AsmCore.execSchedGetaffinityRel at hrel
  dsimp only [arm64Abi, arm64Args] at hrel
  refine ite_elim_prop (fun h => PureStepOk.of_eq h) (fun hrel => ?_) hrel
  rcases hrel with ⟨_, _, _, hrel⟩
  refine ite_elim_prop (fun h => PureStepOk.of_eq h) (fun hrel => ?_) hrel
  rcases hrel with rfl | hrel
  · exact ⟨id, rfl, rfl⟩
  · refine ite_elim_prop (fun h => PureStepOk.of_eq h) (fun hrel => ?_) hrel
    refine ite_elim_prop (fun h => PureStepOk.of_eq h) (fun hrel => ?_) hrel
    rcases hrel with rfl | hrel
    · exact ⟨id, rfl, rfl⟩
    · refine ite_elim_prop
        (fun hrel => ite_elim_prop (fun h => PureStepOk.of_eq h) (fun h => PureStepOk.of_eq h) hrel)
        (fun hrel => by rcases hrel with ⟨_, rfl⟩; exact ⟨vaOk_writeBytes, rfl, rfl⟩) hrel

private structure SvcStepOk (s s' : State) : Prop where
  va : VaOk s.mem → VaOk s'.mem
  sigInv : s'.status = .Running → SigStateInv s → SigStateInv s'

private structure SrSvcOk (mem : Memory) (os : LinuxOsState) (r : SyscallResult) : Prop where
  va : VaOk mem → VaOk r.mem
  sigInv : r.status = .Running →
    SigStateInvCore os →
    SigStateInvCore r.os

private theorem SrSvcOk.toSvcStepOk {s : State} {r : SyscallResult}
    (h : SrSvcOk s.mem s.os r) : SvcStepOk s (applySyscallResult s r) :=
  ⟨h.va, fun hrun hsig => by
    cases hr : r.status with
    | Running => exact h.sigInv hr hsig
    | _ => rw [applySyscallResult, hr] at hrun; nomatch hrun⟩

private theorem SrSvcOk.ite {c : Prop} [inst : Decidable c] {mem : Memory} {os : LinuxOsState}
    {a b : SyscallResult} (ha : SrSvcOk mem os a) (hb : SrSvcOk mem os b) :
    SrSvcOk mem os (if c then a else b) := by
  cases inst
  · exact hb
  · exact ha

private theorem SrSvcOk.ite_ctx {c : Prop} [inst : Decidable c] {mem : Memory} {os : LinuxOsState}
    {a b : SyscallResult} (ha : c → SrSvcOk mem os a) (hb : ¬c → SrSvcOk mem os b) :
    SrSvcOk mem os (if c then a else b) := by
  cases inst with
  | isTrue hc => exact ha hc
  | isFalse hc => exact hb hc

private theorem SrSvcOk.same {mem : Memory} {os : LinuxOsState} {r : SyscallResult}
    (h : SrPureOk mem os r := by exact ⟨id, rfl, rfl⟩) : SrSvcOk mem os r :=
  ⟨h.va, fun _ hsig =>
    ⟨(Prod.mk.inj h.sigMask).1 ▸ h.sigPending ▸ hsig.1,
     h.sigPending ▸ hsig.2.1,
     (Prod.mk.inj h.sigMask).2 ▸ hsig.2.2⟩⟩

private theorem PureStepOk.toSvcStepOk {s s' : State} (h : PureStepOk s s') : SvcStepOk s s' :=
  ⟨h.va, fun _ hsig =>
    ⟨(Prod.mk.inj h.sigMask).1 ▸ h.sigPending ▸ hsig.1,
     h.sigPending ▸ hsig.2.1,
     (Prod.mk.inj h.sigMask).2 ▸ hsig.2.2⟩⟩

private theorem sigabrt_bit_getElem_ne5 :
    ∀ (i : Nat) (hi : i < 64), i ≠ 5 → SIGABRT_BIT[i] = false := by
  decide

private theorem sigStateInv_set_sigabrt {pend mask : BitVec 64}
    (hsig : (pend &&& ~~~mask) = 0#64 ∧ (pend &&& ~~~SIGABRT_BIT) = 0#64)
    (hblk : (mask &&& SIGABRT_BIT) ≠ 0#64) :
    ((pend ||| SIGABRT_BIT) &&& ~~~mask) = 0#64 ∧
      ((pend ||| SIGABRT_BIT) &&& ~~~SIGABRT_BIT) = 0#64 := by
  have hm5 : mask[5] = true := by
    apply Classical.byContradiction
    intro hm5_f
    apply hblk
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_zero]
    by_cases hi5 : i = 5
    · subst hi5; simp [hm5_f]
    · simp [sigabrt_bit_getElem_ne5 i hi hi5]
  have habrt_mask : SIGABRT_BIT &&& ~~~mask = 0#64 := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
    by_cases hi5 : i = 5
    · subst hi5; simp [hm5]
    · simp [sigabrt_bit_getElem_ne5 i hi hi5]
  refine ⟨?_, ?_⟩
  · rw [BitVec.and_or_distrib_right, hsig.1, habrt_mask]; rfl
  · rw [BitVec.and_or_distrib_right, hsig.2, BitVec.and_not_self]; rfl

private theorem sigStateInv_clear_bit {pend mask clr : BitVec 64}
    (hsig : (pend &&& ~~~mask) = 0#64 ∧ (pend &&& ~~~SIGABRT_BIT) = 0#64) :
    ((pend &&& ~~~clr) &&& ~~~mask) = 0#64 ∧
      ((pend &&& ~~~clr) &&& ~~~SIGABRT_BIT) = 0#64 := by
  refine ⟨?_, ?_⟩
  · rw [BitVec.and_assoc, BitVec.and_comm (~~~clr), ← BitVec.and_assoc, hsig.1, BitVec.zero_and]
  · rw [BitVec.and_assoc, BitVec.and_comm (~~~clr), ← BitVec.and_assoc, hsig.2, BitVec.zero_and]

private theorem svcStepOk_execTkill (s : State) : SvcStepOk s (execTkill s) := by
  unfold execTkill AsmCore.execTkill; apply SrSvcOk.toSvcStepOk; dsimp only
  with_reducible apply SrSvcOk.ite; · exact SrSvcOk.same
  with_reducible apply SrSvcOk.ite; · exact SrSvcOk.ite SrSvcOk.same SrSvcOk.same
  with_reducible apply SrSvcOk.ite; · exact SrSvcOk.same
  with_reducible apply SrSvcOk.ite; · exact SrSvcOk.same
  with_reducible apply SrSvcOk.ite
  · refine SrSvcOk.ite_ctx (fun hne => ⟨id, fun _ hsig =>
        let h := sigStateInv_set_sigabrt (pend := s.os.sigPending) (mask := s.os.sigMask) ⟨hsig.1, hsig.2.1⟩ (bne_iff_ne.mp hne)
        ⟨h.1, h.2, hsig.2.2⟩⟩)
      (fun _ => SrSvcOk.ite SrSvcOk.same (SrSvcOk.ite SrSvcOk.same SrSvcOk.same))
  · exact SrSvcOk.same

private theorem svcStepOk_execTgkill (s : State) : SvcStepOk s (execTgkill s) := by
  unfold execTgkill AsmCore.execTgkill; apply SrSvcOk.toSvcStepOk; dsimp only
  with_reducible apply SrSvcOk.ite; · exact SrSvcOk.same
  with_reducible apply SrSvcOk.ite; · exact SrSvcOk.ite SrSvcOk.same SrSvcOk.same
  with_reducible apply SrSvcOk.ite; · exact SrSvcOk.same
  with_reducible apply SrSvcOk.ite; · exact SrSvcOk.same
  with_reducible apply SrSvcOk.ite; · exact SrSvcOk.same
  with_reducible apply SrSvcOk.ite
  · refine SrSvcOk.ite_ctx (fun hne => ⟨id, fun _ hsig =>
        let h := sigStateInv_set_sigabrt (pend := s.os.sigPending) (mask := s.os.sigMask) ⟨hsig.1, hsig.2.1⟩ (bne_iff_ne.mp hne)
        ⟨h.1, h.2, hsig.2.2⟩⟩)
      (fun _ => SrSvcOk.ite SrSvcOk.same (SrSvcOk.ite SrSvcOk.same SrSvcOk.same))
  · exact SrSvcOk.same

private theorem svcStepOk_execRtSigaction (s : State) : SvcStepOk s (execRtSigaction s) := by
  unfold execRtSigaction AsmCore.execRtSigaction; apply SrSvcOk.toSvcStepOk; dsimp only
  with_reducible apply SrSvcOk.ite; · exact SrSvcOk.same
  with_reducible apply SrSvcOk.ite; · exact SrSvcOk.same
  with_reducible apply SrSvcOk.ite; · exact SrSvcOk.same
  with_reducible apply SrSvcOk.ite; · exact SrSvcOk.same
  with_reducible apply SrSvcOk.ite; · exact SrSvcOk.same
  with_reducible apply SrSvcOk.ite; · exact SrSvcOk.same
  have hos1 :
      let t := if s.readReg64 Reg.x1 == 0#64 then s.os else
        let handler := s.mem.read64 (s.readReg64 Reg.x1)
        let osAct := s.os.setSigAction ((s.readReg64 Reg.x0).truncate 32)
          { handler := handler
            flags := s.mem.read64 (s.readReg64 Reg.x1 + 8#64) &&& UAPI_SA_FLAGS
            restorer := s.mem.read64 (s.readReg64 Reg.x1 + 16#64)
            mask := s.mem.read64 (s.readReg64 Reg.x1 + 24#64) &&& ~~~SIG_UNBLOCKABLE_MASK }
        if (s.readReg64 Reg.x0).truncate 32 == LINUX_SIGABRT && handler == SIG_IGN then
          osAct.setSigPending (osAct.sigPending &&& ~~~SIGABRT_MASK)
        else osAct
      SigStateInvCore s.os → SigStateInvCore t := by
    dsimp only
    cases s.readReg64 Reg.x1 == 0#64
    · cases ((s.readReg64 Reg.x0).truncate 32 == LINUX_SIGABRT && s.mem.read64 (s.readReg64 Reg.x1) == SIG_IGN)
      · exact id
      · exact fun hsig =>
          let h := sigStateInv_clear_bit ⟨hsig.1, hsig.2.1⟩
          ⟨h.1, h.2, hsig.2.2⟩
    · exact id
  generalize _ = os1 at hos1 ⊢
  with_reducible apply SrSvcOk.ite
  · exact ⟨id, fun _ hsig => hos1 hsig⟩
  · exact SrSvcOk.ite ⟨id, fun _ hsig => hos1 hsig⟩
      ⟨vaOk_writeBytes, fun _ hsig => hos1 hsig⟩

private theorem srSvcOk_rtSigprocmask_deliver (mem mem2 : Memory) (os os1 : LinuxOsState)
    (ret2 : BitVec 64) (hmem2_va : VaOk mem → VaOk mem2)
    (hos1_sp : os1.sigPending = os.sigPending) (hos1_rl : os1.rlimits = os.rlimits) :
    SrSvcOk mem os
      (let deliverable := os1.sigPending &&& ~~~os1.sigMask
       if deliverable == 0#64 then
         _root_.AsmCore.SyscallResult.retVal mem2 os1 ret2
       else if deliverable == SIGABRT_MASK then
         let os3 := os1.setSigPending (os1.sigPending &&& ~~~SIGABRT_MASK)
         let disp := (os3.getSigAction LINUX_SIGABRT).handler
         if disp == SIG_DFL then
           { mem := mem2, os := os3, status := .Signaled 6#7, ret := ret2, writeRet := true, advancePc := true }
         else if disp == SIG_IGN then
           _root_.AsmCore.SyscallResult.retVal mem2 os3 ret2
         else
           { mem := mem2, os := os3, status := .Exception "unmodeled signal handler delivery",
             ret := ret2, writeRet := true, advancePc := true }
       else
         { mem := mem2, os := os1, status := .Exception "unmodeled pending signal delivery",
           ret := ret2, writeRet := true, advancePc := true }) := by
  refine SrSvcOk.ite_ctx (fun hd0 => ⟨hmem2_va, fun _ hsig =>
      ⟨beq_iff_eq.mp hd0, hos1_sp ▸ hsig.2.1, hos1_rl ▸ hsig.2.2⟩⟩) (fun _ => ?_)
  with_reducible apply SrSvcOk.ite
  · with_reducible apply SrSvcOk.ite
    · exact ⟨hmem2_va, fun hrun' _ => nomatch (show ExecStatus.Signaled 6#7 = .Running from hrun')⟩
    · with_reducible apply SrSvcOk.ite
      · refine ⟨hmem2_va, fun _ hsig => ?_⟩
        have hs3_sp : (os1.setSigPending (os1.sigPending &&& ~~~SIGABRT_MASK)).sigPending = 0#64 := by
          show os1.sigPending &&& ~~~SIGABRT_MASK = 0#64
          rw [hos1_sp]; exact hsig.2.1
        exact ⟨by dsimp only [_root_.AsmCore.SyscallResult.retVal]; rw [hs3_sp, BitVec.zero_and],
               by dsimp only [_root_.AsmCore.SyscallResult.retVal]; rw [hs3_sp, BitVec.zero_and],
               hos1_rl ▸ hsig.2.2⟩
      · exact ⟨hmem2_va, fun hrun' _ => nomatch (show ExecStatus.Exception _ = .Running from hrun')⟩
  · exact ⟨hmem2_va, fun hrun' _ => nomatch (show ExecStatus.Exception _ = .Running from hrun')⟩

private theorem svcStepOk_execRtSigprocmask (s : State) : SvcStepOk s (execRtSigprocmask s) := by
  unfold execRtSigprocmask AsmCore.execRtSigprocmask; apply SrSvcOk.toSvcStepOk; dsimp only
  with_reducible apply SrSvcOk.ite; · exact SrSvcOk.same
  with_reducible apply SrSvcOk.ite; · exact SrSvcOk.same
  with_reducible apply SrSvcOk.ite; · exact SrSvcOk.same
  with_reducible apply SrSvcOk.ite
  · exact ⟨id, fun hrun' _ => nomatch (show ExecStatus.Exception _ = .Running from hrun')⟩
  with_reducible apply SrSvcOk.ite; · exact SrSvcOk.same
  refine srSvcOk_rtSigprocmask_deliver s.mem _ s.os _ _ ?_ ?_ ?_
  · intro hva
    cases s.readReg64 Reg.x2 == 0#64
    · cases (!decide ((s.readReg64 Reg.x2).toNat + 8 ≤ 2 ^ 64) || !s.mem.canWrite (s.readReg64 Reg.x2) 8)
      · exact vaOk_writeBytes hva
      · exact hva
    · exact hva
  · cases s.readReg64 Reg.x1 == 0#64 <;> rfl
  · cases s.readReg64 Reg.x1 == 0#64 <;> rfl

private def SvcStepOkRel (R : State → State → Prop) : Prop :=
  ∀ s s', R s s' → SvcStepOk s s'

private theorem svcStepOkRel_ofFn {f : State → State} (hf : ∀ s, SvcStepOk s (f s)) :
    SvcStepOkRel (SvcRel.ofFn f) := fun s _ h => h ▸ hf s

private theorem svcStepOkRel_ofPureFn {f : State → State} (hf : ∀ s, PureStepOk s (f s)) :
    SvcStepOkRel (SvcRel.ofFn f) := fun s _ h => h ▸ (hf s).toSvcStepOk

private theorem svcStepOkRel_ofPureRel {R : State → State → Prop}
    (hR : ∀ s s', R s s' → PureStepOk s s') : SvcStepOkRel R :=
  fun s s' h => (hR s s' h).toSvcStepOk

private theorem svcStepOkRel_dispatch :
    ∀ (table : List (BitVec 64 × Syscall.SyscallRel)),
      (∀ p ∈ table, SvcStepOkRel p.2) →
      SvcStepOkRel (Syscall.dispatch table)
  | [], _ => fun _ _ h => ⟨fun hva => h ▸ hva, fun hrun' _ => by rw [h] at hrun'; nomatch hrun'⟩
  | (nr, h) :: rest, hall => fun s s' hrel => by
    unfold Syscall.dispatch List.find? at hrel
    cases hnr : nr == s.readReg64 Reg.x8
    · rw [hnr] at hrel
      exact svcStepOkRel_dispatch rest (fun p hp => hall p (List.mem_cons_of_mem _ hp)) s s' hrel
    · rw [hnr] at hrel
      exact hall (nr, h) (List.Mem.head _) s s' hrel

private theorem svcStepOkRel_nil :
    ∀ p ∈ ([] : List (BitVec 64 × Syscall.SyscallRel)), SvcStepOkRel p.2 :=
  fun _ hp => nomatch hp

private theorem svcStepOkRel_cons {nr : BitVec 64} {R : Syscall.SyscallRel}
    {rest : List (BitVec 64 × Syscall.SyscallRel)}
    (hf : SvcStepOkRel R) (hrest : ∀ p ∈ rest, SvcStepOkRel p.2) :
    ∀ p ∈ (nr, R) :: rest, SvcStepOkRel p.2 := by
  intro p hp
  cases hp with
  | head => exact hf
  | tail _ hm => exact hrest p hm

private theorem svcStepOkRel_append {t1 t2 : List (BitVec 64 × Syscall.SyscallRel)}
    (h1 : ∀ p ∈ t1, SvcStepOkRel p.2) (h2 : ∀ p ∈ t2, SvcStepOkRel p.2) :
    ∀ p ∈ t1 ++ t2, SvcStepOkRel p.2 := by
  intro p hp
  rcases List.mem_append.mp hp with hp1 | hp2
  · exact h1 p hp1
  · exact h2 p hp2

private theorem svcStepOkRel_stdioTable : ∀ p ∈ Syscall.stdioTable, SvcStepOkRel p.2 :=
  svcStepOkRel_cons (svcStepOkRel_ofPureFn (pureStepOk_execReadCommon false)) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execWrite) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn (pureStepOk_execRwvCommon (pureOkSr_execReadCommon false) true)) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn (pureStepOk_execRwvCommon pureOkSr_execWrite false)) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn fun _ => ⟨id, rfl, rfl⟩) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn fun _ => ⟨id, rfl, rfl⟩) svcStepOkRel_nil

private theorem svcStepOkRel_fileIoOnlyTable : ∀ p ∈ Syscall.fileIoOnlyTable, SvcStepOkRel p.2 :=
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execFcntl) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execIoctl) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execOpenat) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execClose) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execLseek) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn (pureStepOk_execReadCommon true)) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execFstat) svcStepOkRel_nil

private theorem svcStepOkRel_pollTable : ∀ p ∈ Syscall.pollTable, SvcStepOkRel p.2 :=
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execPpoll) svcStepOkRel_nil

private theorem svcStepOkRel_allocTable : ∀ p ∈ Syscall.allocTable, SvcStepOkRel p.2 :=
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execBrk) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execMunmap) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureRel pureStepOkRel_execMremapRel) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureRel pureStepOkRel_execMmapRel) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execMprotect) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execMadvise) svcStepOkRel_nil

private theorem svcStepOkRel_signalsTable : ∀ p ∈ Syscall.signalsTable, SvcStepOkRel p.2 :=
  svcStepOkRel_cons (svcStepOkRel_ofFn svcStepOk_execTkill) <|
  svcStepOkRel_cons (svcStepOkRel_ofFn svcStepOk_execTgkill) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execSigaltstack) <|
  svcStepOkRel_cons (svcStepOkRel_ofFn svcStepOk_execRtSigaction) <|
  svcStepOkRel_cons (svcStepOkRel_ofFn svcStepOk_execRtSigprocmask) svcStepOkRel_nil

private theorem svcStepOkRel_timeTable : ∀ p ∈ Syscall.timeTable, SvcStepOkRel p.2 :=
  svcStepOkRel_cons (svcStepOkRel_ofPureRel pureStepOkRel_execClockGettimeRel) svcStepOkRel_nil

private theorem svcStepOkRel_randomTable : ∀ p ∈ Syscall.randomTable, SvcStepOkRel p.2 :=
  svcStepOkRel_cons (svcStepOkRel_ofPureRel pureStepOkRel_execGetrandomRel) svcStepOkRel_nil

private theorem svcStepOkRel_miscTable : ∀ p ∈ Syscall.miscTable, SvcStepOkRel p.2 :=
  svcStepOkRel_cons (svcStepOkRel_ofPureFn fun _ => ⟨id, rfl, rfl⟩) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn pureStepOk_execFutex) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureRel pureStepOkRel_execSchedGetaffinityRel) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn fun _ => ⟨id, rfl, rfl⟩) <|
  svcStepOkRel_cons (svcStepOkRel_ofPureFn fun _ => ⟨id, rfl, rfl⟩) svcStepOkRel_nil

private theorem svcStepOkRel_standard : SvcStepOkRel Syscall.standard :=
  svcStepOkRel_dispatch Syscall.standardTable
    (svcStepOkRel_append
      (svcStepOkRel_append
        (svcStepOkRel_append
          (svcStepOkRel_append
            (svcStepOkRel_append
              (svcStepOkRel_append
                (svcStepOkRel_append svcStepOkRel_stdioTable svcStepOkRel_fileIoOnlyTable)
                svcStepOkRel_pollTable)
              svcStepOkRel_allocTable)
            svcStepOkRel_signalsTable)
          svcStepOkRel_timeTable)
        svcStepOkRel_randomTable)
      svcStepOkRel_miscTable)

private theorem vaMonoRel_evalSvcRel {svc : Syscall.SyscallRel}
    (hsvc : ∀ s s', svc s s' → VaOk s.mem → VaOk s'.mem)
    (s s' : State) (h : evalSvcRel svc s s') (hva : VaOk s.mem) : VaOk s'.mem := by
  rcases h with ⟨sRaw, sve', hsRaw, _, hs'⟩
  subst hs'
  refine ⟨fun a hm => ?_⟩
  by_cases hf : (s.mem.perm a).frozen = true
  · have hmap : (s.mem.perm a).mapped = true := by
      cases hp : s.mem.perm a with
      | none => rw [hp] at hf; cases hf
      | some _ => rfl
    exact hva.ok a hmap
  · have hcells : ((wrapSvcState s sRaw).mem).cells a = sRaw.mem.cells a := by
      unfold wrapSvcState; simp only [hf, Bool.false_eq_true, ↓reduceIte]
    exact (hsvc s sRaw hsRaw hva).ok a (by simpa [Mem.perm, hcells] using hm)

/-- Every non-`SVC #0` `execInstPure` step preserves `UserVaMapped`. -/
theorem execInstPure_userVaMapped (inst : Instr) {s : State}
    (hva : UserVaMapped s.mem) :
    UserVaMapped (execInstPure inst s).mem :=
  ((pureStepOk_execInst inst s).va ⟨hva⟩).ok

/-- Every relational `Syscall.standard` supervisor-call step preserves `UserVaMapped`. -/
theorem evalSvcRel_standard_userVaMapped {s s' : State}
    (hsvc : evalSvcRel Syscall.standard s s')
    (hva : UserVaMapped s.mem) :
    UserVaMapped s'.mem :=
  (vaMonoRel_evalSvcRel (fun s s' h => (svcStepOkRel_standard s s' h).va) s s' hsvc ⟨hva⟩).ok

/-- Every `Step Program.pureMem` transition preserves `UserVaMapped`. -/
theorem step_pureMem_userVaMapped {s s' : State}
    (hstep : Step Program.pureMem s s')
    (hva : UserVaMapped s.mem) :
    UserVaMapped s'.mem := by
  cases hstep with
  | exec _ _ _ => exact execInstPure_userVaMapped _ hva
  | exec_svc _ _ hsvc => exact evalSvcRel_standard_userVaMapped hsvc hva
  | halt_unmapped _ _ => exact hva

/-- Every `.Running`-preserving non-`SVC #0` `execInstPure` step preserves `SigStateInv`. -/
theorem execInstPure_sigStateInv (inst : Instr) {s : State}
    (hrun' : (execInstPure inst s).status = .Running)
    (hsig : SigStateInv s) :
    SigStateInv (execInstPure inst s) :=
  (pureStepOk_execInst inst s).toSvcStepOk.sigInv hrun' hsig

/-- Every `.Running`-preserving relational `Syscall.standard` step preserves `SigStateInv`. -/
theorem evalSvcRel_standard_sigStateInv {s s' : State}
    (hsvc : evalSvcRel Syscall.standard s s')
    (hrun' : s'.status = .Running)
    (hsig : SigStateInv s) :
    SigStateInv s' := by
  rcases hsvc with ⟨sRaw, sve', hsRaw, _, rfl⟩
  have hrun_raw : sRaw.status = .Running := hrun'
  exact (svcStepOkRel_standard s sRaw hsRaw).sigInv hrun_raw hsig

/-- Every `.Running`-preserving `Step Program.pureMem` transition preserves `SigStateInv`. -/
theorem step_pureMem_sigStateInv {s s' : State}
    (hstep : Step Program.pureMem s s')
    (hrun' : s'.status = .Running)
    (hsig : SigStateInv s) :
    SigStateInv s' := by
  cases hstep with
  | exec _ _ _ => exact execInstPure_sigStateInv _ hrun' hsig
  | exec_svc _ _ hsvc => exact evalSvcRel_standard_sigStateInv hsvc hrun' hsig
  | halt_unmapped _ _ => nomatch hrun'


theorem exclOptRel_mono {α : Type} {P Q : α → Prop} (h : ∀ x, P x → Q x)
    {o : Option (Iris.Excl (DiscreteVal α))} (hr : ExclOptRel P o) :
    ExclOptRel Q o :=
  exclOptRel_mono_core h hr

theorem machineRelProp_update_regs {s s' : State} {rb rb' : MachineRegs} {bf : MachineFrag}
    (hrb' : MachineRegs.ofState s' = rb')
    (hmem : s'.mem = s.mem)
    (htpidr : s'.tpidrEl0 = s.tpidrEl0)
    (hbrk : s'.brkStart = s.brkStart ∧ s'.brk = s.brk)
    (hphys : s'.physMemAvail = s.physMemAvail)
    (hfs : s'.fs = s.fs)
    (htrace : s'.trace = s.trace)
    (hsa : s'.sigActions = s.sigActions)
    (hsas : s'.sigAltStack = s.sigAltStack)
    (hexcl : s'.exclFails = s.exclFails)
    (hrel : MachineRelProp s (fragRegs rb • bf))
    (hsm : s'.sigMask = s.sigMask := by rfl)
    (hsp : s'.sigPending = s.sigPending := by rfl) :
    MachineRelProp s' (fragRegs rb' • bf) :=
  machineRelPropCore_update_regs arm64LinuxCpuView
    hrb' hmem htpidr hbrk hphys hfs htrace hsa hsas hexcl hrel hsm hsp

theorem cont_eq_elim {onExit : ProcessOutcome → Prop} {nextPc : BitVec 64}
    {R : Iris.UPred WorldUR} :
    iprop(R -∗ ExecAtRaw onExit nextPc) ⊢
      iprop(∀ pc' : BitVec 64, (⌜pc' = nextPc⌝ ∗ R) -∗ ExecAtRaw onExit pc') :=
  cont_eq_elim_core arm64ModelArch

/-- Lift a fixed-`nextPc` non-`SVC #0` `StateInterp` basic-update step to `ExecAtRaw`. -/
theorem execAtRaw_of_bupd_nextPc {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {word : BitVec 32} {inst : Instr} {P Q : Iris.UPred WorldUR}
    [NoOomUPredCore arm64LinuxCpuView RegWidth P]
    [NoOomUPredCore arm64LinuxCpuView RegWidth Q]
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hstep : ∀ s : State, s.status = .Running → s.pc = pc →
      iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
        |==> ∃ nextPc' : BitVec 64,
          iprop(⌜(execInstPure inst s).status = .Running ∧
                 (execInstPure inst s).pc = nextPc'⌝ ∗
                StateInterp (execInstPure inst s) ∗ (⌜nextPc' = nextPc⌝ ∗ Q)))
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P ∗ (Q -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc := by
  have h := step_exec_raw (onExit := onExit) (pc := pc) (word := word) (inst := inst)
    (P := P) (Q := fun pc' => iprop(⌜pc' = nextPc⌝ ∗ Q)) halign hdec hstep h_not_svc
  exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_eq_elim)).trans h

/-- Pure/branching register-only instruction step (`ADD`, `SUB`, `MOV`, `ADR`, `ADRP`, `CMP`,
    `B`, `B.cond`, `CBZ`, `CBNZ`, `TBZ`, `TBNZ`, `BL`, `BLR`, `BR`, `RET`, SIMD ALU, etc.). -/
theorem step_pure_instr {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownFrag (fragRegs rb) ∗
      (ownFrag (fragRegs rb') -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc := by
  have h := step_exec_raw (onExit := onExit) (pc := pc) (word := word) (inst := inst)
    (P := ownFrag (fragRegs rb))
    (Q := fun pc' => iprop(⌜pc' = nextPc⌝ ∗ ownFrag (fragRegs rb')))
    halign hdec ?_ h_not_svc
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_eq_elim)).trans h
  · intro s hrun hpc
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ ownFrag (fragRegs rb)) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb)) :=
      Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    have hrel_pre :
        iprop(StateInterp s ∗ ownFrag (fragRegs rb)) ⊢
        iprop(⌜MachineRegs.ofState s = rb⌝ ∗ (StateInterp s ∗ ownFrag (fragRegs rb))) := by
      refine assert_pure_l ?_
      refine (stateInterp_ownFrag_rel s (fragRegs rb)).trans ?_
      exact Iris.BI.pure_mono fun hr => hr.1
    refine hrel_pre.trans ?_
    refine pure_sep_elim_l fun hrb => ?_
    obtain ⟨hst', hpc', hrb', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace', hsa', hsas', hsm', hsp', hexcl'⟩ :=
      heval s hrun hpc hrb
    refine (stateInterp_ownFrag_bupd_update (fun bf hrel =>
      machineRelProp_update_regs hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace' hsa' hsas' hexcl' hrel hsm' hsp')
      (fun h => execInstPure_userVaMapped _ h)
      (execInstPure_sigStateInv _ hst')).trans ?_
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans nextPc ?_
    refine pure_sep_intro_l ⟨hst', hpc'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- Memory load instruction step (`LDR`, `LDRB`, `LDRH`, `LDRSW`, `LDRSB`, `LDRSH`, `LDP`,
    `LDAR`, `LDXR`, SIMD `LDR`, `LD1`, etc.) over `fragPtsTo ea dq bs` for ANY `dq : Iris.DFrac`
    (including `.discard`). -/
theorem step_mem_read {onExit : ProcessOutcome → Prop} {pc nextPc ea : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Iris.DFrac} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canRead ea bs.length = true →
      s.mem.readBytes ea bs.length = bs →
      (∀ (i : Nat) (hi : i < bs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi) →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea dq bs)) ∗
      ((ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea dq bs)) -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc := by
  have h := step_exec_raw (onExit := onExit) (pc := pc) (word := word) (inst := inst)
    (P := iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea dq bs)))
    (Q := fun pc' => iprop(⌜pc' = nextPc⌝ ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea dq bs))))
    halign hdec ?_ h_not_svc
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_eq_elim)).trans h
  · intro s hrun hpc
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea dq bs))) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb • fragPtsTo ea dq bs)) := by
      rw [ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    have hrel_pre :
        iprop(StateInterp s ∗ ownFrag (fragRegs rb • fragPtsTo ea dq bs)) ⊢
        iprop(⌜MachineRelProp s (fragRegs rb • fragPtsTo ea dq bs)⌝ ∗
          (StateInterp s ∗ ownFrag (fragRegs rb • fragPtsTo ea dq bs))) :=
      assert_pure_l (stateInterp_ownFrag_rel s _)
    refine hrel_pre.trans ?_
    refine pure_sep_elim_l fun hrel0 => ?_
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hrel_pts : MachineRelProp s (fragPtsTo ea dq bs • fragRegs rb) := by
      rw [Iris.ORA.comm]; exact hrel0
    obtain ⟨_, hcan, hrbytes, hr8⟩ := canRead_and_readBytes_of_fragPtsTo hrel_pts
    obtain ⟨hst', hpc', hrb', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace', hsa', hsas', hsm', hsp', hexcl'⟩ :=
      heval s hrun hpc hrb hcan hrbytes hr8
    refine (stateInterp_ownFrag_bupd_update (b := fragRegs rb • fragPtsTo ea dq bs)
      (b' := fragRegs rb' • fragPtsTo ea dq bs) (fun bf hrel => by
        rw [← Iris.ORA.assoc] at hrel ⊢
        exact machineRelProp_update_regs hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace' hsa' hsas' hexcl' hrel hsm' hsp')
      (fun h => execInstPure_userVaMapped _ h)
      (execInstPure_sigStateInv _ hst')).trans ?_
    rw [ownFrag_op]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans nextPc ?_
    refine pure_sep_intro_l ⟨hst', hpc'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- Memory store instruction step onto uninitialized writable bytes `fragPtsToUninit ea newBs.length`,
    initializing them to `fragPtsTo ea (.own 1) newBs`. -/
theorem step_mem_write_uninit {onExit : ProcessOutcome → Prop} {pc nextPc ea : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {newBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canWrite ea newBs.length = true →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem.writeBytes ea newBs ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea newBs.length)) ∗
      ((ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs)) -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc := by
  have h := step_exec_raw (onExit := onExit) (pc := pc) (word := word) (inst := inst)
    (P := iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea newBs.length)))
    (Q := fun pc' => iprop(⌜pc' = nextPc⌝ ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))))
    halign hdec ?_ h_not_svc
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_eq_elim)).trans h
  · intro s hrun hpc
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea newBs.length))) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb • fragPtsToUninit ea newBs.length)) := by
      rw [ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    have hrel_pre :
        iprop(StateInterp s ∗ ownFrag (fragRegs rb • fragPtsToUninit ea newBs.length)) ⊢
        iprop(⌜MachineRelProp s (fragRegs rb • fragPtsToUninit ea newBs.length)⌝ ∗
          (StateInterp s ∗ ownFrag (fragRegs rb • fragPtsToUninit ea newBs.length))) :=
      assert_pure_l (stateInterp_ownFrag_rel s _)
    refine hrel_pre.trans ?_
    refine pure_sep_elim_l fun hrel0 => ?_
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hrel_uninit : MachineRelProp s (fragPtsToUninit ea newBs.length • fragRegs rb) := by
      rw [Iris.ORA.comm]; exact hrel0
    obtain ⟨_, hcw⟩ := canWrite_of_fragPtsToUninit hrel_uninit
    obtain ⟨hst', hpc', hrb', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace', hsa', hsas', hsm', hsp', hexcl'⟩ :=
      heval s hrun hpc hrb hcw
    refine (stateInterp_ownFrag_bupd_update (b := fragRegs rb • fragPtsToUninit ea newBs.length)
      (b' := fragRegs rb' • fragPtsTo ea (.own 1) newBs) (fun bf hrel => by
        have hrel_comm : MachineRelProp s (fragPtsToUninit ea newBs.length • (fragRegs rb • bf)) := by
          have heq : (fragRegs rb • fragPtsToUninit ea newBs.length) • bf =
              fragPtsToUninit ea newBs.length • (fragRegs rb • bf) := by
            rw [Iris.ORA.comm (x := fragRegs rb) (y := fragPtsToUninit ea newBs.length),
                ← Iris.ORA.assoc]
          rw [← heq]
          exact hrel
        have hstep1 := machineRelProp_setMem_writeBytes_uninit hrel_comm
        have hstep1' : MachineRelProp (s.setMem (s.mem.writeBytes ea newBs))
            (fragRegs rb • (fragPtsTo ea (.own 1) newBs • bf)) := by
          have heq : fragPtsTo ea (.own 1) newBs • (fragRegs rb • bf) =
              fragRegs rb • (fragPtsTo ea (.own 1) newBs • bf) := by
            rw [Iris.ORA.assoc,
                Iris.ORA.comm (x := fragPtsTo ea (.own 1) newBs) (y := fragRegs rb),
                ← Iris.ORA.assoc]
          rw [← heq]
          exact hstep1
        have hstep2 := machineRelProp_update_regs (s := s.setMem (s.mem.writeBytes ea newBs))
          (s' := execInstPure inst s) (rb := rb) (rb' := rb')
          hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace' hsa' hsas' hexcl' hstep1' hsm' hsp'
        rw [← Iris.ORA.assoc]
        exact hstep2)
      (fun h => execInstPure_userVaMapped _ h)
      (execInstPure_sigStateInv _ hst')).trans ?_
    rw [ownFrag_op]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans nextPc ?_
    refine pure_sep_intro_l ⟨hst', hpc'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- Memory store instruction step overwriting initialized writable bytes
    `fragPtsTo ea (.own 1) oldBs` (`oldBs.length = newBs.length`). -/
theorem step_mem_write_ptsTo {onExit : ProcessOutcome → Prop} {pc nextPc ea : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {oldBs newBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hlen : oldBs.length = newBs.length)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canWrite ea newBs.length = true →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem.writeBytes ea newBs ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ∗
      ((ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs)) -∗ ExecAtRaw onExit nextPc)) ⊢
      ExecAtRaw onExit pc := by
  have huninit :
      ownFrag (fragPtsTo ea (.own 1) oldBs) ⊢ |==> ownFrag (fragPtsToUninit ea newBs.length) := by
    rw [← hlen]
    exact ownFrag_fragPtsTo_uninit_of_full ea oldBs
  have h1 :
      iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
        (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ∗
        ((ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs)) -∗ ExecAtRaw onExit nextPc)) ⊢
      iprop(|==> (ownFrag (fragCodeAt pc (leBytes32 word)) ∗
        (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea newBs.length)) ∗
        ((ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs)) -∗ ExecAtRaw onExit nextPc))) := by
    have hinner :
        iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ⊢
        iprop(|==> (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea newBs.length))) :=
      (Iris.BI.sep_mono .rfl huninit).trans
        (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
    have hmid :
        iprop((ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ∗
          ((ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs)) -∗ ExecAtRaw onExit nextPc)) ⊢
        iprop(|==> ((ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea newBs.length)) ∗
          ((ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs)) -∗ ExecAtRaw onExit nextPc))) :=
      (Iris.BI.sep_mono hinner .rfl).trans Iris.BIUpdate.frame_right
    exact (Iris.BI.sep_mono .rfl hmid).trans
      (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
  exact h1.trans ((Iris.BIUpdate.mono (step_mem_write_uninit halign hdec heval h_not_svc)).trans bupd_execAtRaw)

/-- `MRS Xt, TPIDR_EL0` (`Instr.sysReg true 0x5e82#15 rt`) step for ANY `dq : Iris.DFrac`
    (including `.discard`). -/
theorem step_mrs_tpidr {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {word : BitVec 32}
    {rt : Reg} {rb : MachineRegs} {dq : Iris.DFrac} {tp : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.sysReg true 0x5e82#15 rt)) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragTpidr dq tp)) ∗
      ((ownFrag (fragRegs (rb.writeReg64 rt tp)) ∗ ownFrag (fragTpidr dq tp)) -∗
        ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc := by
  have h := step_exec_raw (onExit := onExit) (pc := pc) (word := word)
    (inst := .sysReg true 0x5e82#15 rt)
    (P := iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragTpidr dq tp)))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗
      (ownFrag (fragRegs (rb.writeReg64 rt tp)) ∗ ownFrag (fragTpidr dq tp))))
    halign hdec ?_
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_eq_elim)).trans h
  · intro s hrun hpc
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragTpidr dq tp))) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb • fragTpidr dq tp)) := by
      rw [ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    have hrel_pre :
        iprop(StateInterp s ∗ ownFrag (fragRegs rb • fragTpidr dq tp)) ⊢
        iprop(⌜MachineRelProp s (fragRegs rb • fragTpidr dq tp)⌝ ∗
          (StateInterp s ∗ ownFrag (fragRegs rb • fragTpidr dq tp))) :=
      assert_pure_l (stateInterp_ownFrag_rel s _)
    refine hrel_pre.trans ?_
    refine pure_sep_elim_l fun hrel0 => ?_
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have htp : s.tpidrEl0 = tp := by
      have hr2 : MachineRelProp s (fragTpidr dq tp) :=
        machineRelProp_mono hrel0 ⟨_, Iris.ORA.comm⟩
      have heq : (⟨tp⟩ : DiscreteVal (BitVec 64)) = ⟨s.tpidrEl0⟩ :=
        Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hr2.2.1.2)
      cases heq; rfl
    have heval_eq : execInstPure (.sysReg true 0x5e82#15 rt) s =
        (s.writeReg64 rt tp).advancePC := by
      rw [← htp]
      rfl
    refine (stateInterp_ownFrag_bupd_update
      (s' := execInstPure (.sysReg true 0x5e82#15 rt) s)
      (b := fragRegs rb • fragTpidr dq tp)
      (b' := fragRegs (rb.writeReg64 rt tp) • fragTpidr dq tp) (fun bf hrel => by
        rw [← Iris.ORA.assoc] at hrel ⊢
        refine machineRelProp_update_regs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hrel
          (by rw [heval_eq]; cases rt <;> rfl) (by rw [heval_eq]; cases rt <;> rfl)
        · rw [heval_eq, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64, hrb]
        · rw [heval_eq]; rfl
        · rw [heval_eq]; rfl
        · rw [heval_eq]; exact ⟨rfl, rfl⟩
        · rw [heval_eq]; rfl
        · rw [heval_eq]; rfl
        · rw [heval_eq]; rfl
        · rw [heval_eq]; cases rt <;> rfl
        · rw [heval_eq]; cases rt <;> rfl
        · rw [heval_eq]; cases rt <;> rfl)
      (fun h => execInstPure_userVaMapped _ h)
      (fun h => by rw [heval_eq]; cases rt <;> exact h)).trans ?_
    rw [ownFrag_op]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
    have hst' : (execInstPure (.sysReg true 0x5e82#15 rt) s).status = s.status := by
      rw [heval_eq]; cases rt <;> rfl
    have hpc' : (execInstPure (.sysReg true 0x5e82#15 rt) s).pc = pc + 4#64 := by
      rw [heval_eq]; cases rt <;> simp [CpuState.advancePC, CpuState.writeReg64, hpc]
    refine pure_sep_intro_l ⟨hst'.trans hrun, hpc'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- `MSR TPIDR_EL0, Xt` (`Instr.sysReg false 0x5e82#15 rt`) step over exclusive
    `fragTpidr (.own 1) oldTp`. -/
theorem step_msr_tpidr {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {word : BitVec 32}
    {rt : Reg} {rb : MachineRegs} {oldTp : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.sysReg false 0x5e82#15 rt)) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragTpidr (.own 1) oldTp)) ∗
      ((ownFrag (fragRegs rb) ∗ ownFrag (fragTpidr (.own 1) (rb.readReg64 rt))) -∗
        ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc := by
  have h := step_exec_raw (onExit := onExit) (pc := pc) (word := word)
    (inst := .sysReg false 0x5e82#15 rt)
    (P := iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragTpidr (.own 1) oldTp)))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragTpidr (.own 1) (rb.readReg64 rt)))))
    halign hdec ?_
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_eq_elim)).trans h
  · intro s hrun hpc
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragTpidr (.own 1) oldTp))) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb • fragTpidr (.own 1) oldTp)) := by
      rw [ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    have hrel_pre :
        iprop(StateInterp s ∗ ownFrag (fragRegs rb • fragTpidr (.own 1) oldTp)) ⊢
        iprop(⌜MachineRelProp s (fragRegs rb • fragTpidr (.own 1) oldTp)⌝ ∗
          (StateInterp s ∗ ownFrag (fragRegs rb • fragTpidr (.own 1) oldTp))) :=
      assert_pure_l (stateInterp_ownFrag_rel s _)
    refine hrel_pre.trans ?_
    refine pure_sep_elim_l fun hrel0 => ?_
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hval : s.readReg64 rt = rb.readReg64 rt := by
      rw [← hrb, MachineRegs.readReg64_ofState]
    have heval_eq : execInstPure (.sysReg false 0x5e82#15 rt) s =
        ({ s with tpidrEl0 := rb.readReg64 rt }).advancePC := by
      rw [← hval]; rfl
    refine (stateInterp_ownFrag_bupd_update
      (s' := execInstPure (.sysReg false 0x5e82#15 rt) s)
      (b := fragRegs rb • fragTpidr (.own 1) oldTp)
      (b' := fragRegs rb • fragTpidr (.own 1) (rb.readReg64 rt)) (fun bf hrel => by
        rcases hrel with ⟨hr_regs, hr_tpidr, hr_data, hr_code, hr_anon, hr_brk, hr_phys,
                          hr_fds, hr_fdc, hr_stdin, hr_stdout, hr_stderr, hr_fs,
                          hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
        obtain ⟨hbf_regs, _⟩ := exclOptRel_op_some_frame_none
          (show ExclOptRel (fun r => MachineRegs.ofState s = r) ((fragRegs rb).regs • bf.regs) from hr_regs)
        obtain ⟨hbf_tp, _⟩ := dfracAgreeOptRel_op_own_one_frame_none
          (show DfracAgreeOptRel s.tpidrEl0 ((fragTpidr (.own 1) oldTp).tpidr • bf.tpidr) from hr_tpidr)
        rw [heval_eq]
        refine ⟨?_, ?_, hr_data, hr_code, hr_anon, hr_brk, hr_phys,
                hr_fds, hr_fdc, hr_stdin, hr_stdout, hr_stderr, hr_fs,
                hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
        · show ExclOptRel _ ((fragRegs rb).regs • bf.regs)
          rw [hbf_regs]
          show MachineRegs.ofState ({ s with tpidrEl0 := rb.readReg64 rt }.advancePC) = rb
          exact hrb
        · show DfracAgreeOptRel (rb.readReg64 rt)
            ((fragTpidr (.own 1) (rb.readReg64 rt)).tpidr • bf.tpidr)
          rw [hbf_tp]
          exact ⟨Iris.DFrac.valid_own_one, rfl⟩)
      (fun h => execInstPure_userVaMapped _ h)
      (fun h => by rw [heval_eq]; exact h)).trans ?_
    rw [ownFrag_op]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
    have hst' : (execInstPure (.sysReg false 0x5e82#15 rt) s).status = .Running := by
      rw [heval_eq]; exact hrun
    have hpc' : (execInstPure (.sysReg false 0x5e82#15 rt) s).pc = pc + 4#64 := by
      rw [heval_eq, CpuState.advancePC, hpc]
    refine pure_sep_intro_l ⟨hst', hpc'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)


theorem ownFrag_fragCodeAt_to_fragPtsTo_discard (addr : BitVec 64) (bs : List (BitVec 8)) :
    ownFrag (fragCodeAt addr bs) ⊢ |==> ownFrag (fragPtsTo addr .discard bs) :=
  ownFragCore_fragCodeAt_to_fragPtsTo_discard arm64LinuxCpuView RegWidth addr bs

/-! ## `SVC #0` Linux AArch64 Syscall Step Soundness (`ExecAtRaw`) -/

theorem traceStreamBytes_append (st : OutputStream) (t1 t2 : List TraceEvent) :
    ProcessOutcome.traceStreamBytes st (t1 ++ t2) =
      ProcessOutcome.traceStreamBytes st t1 ++ ProcessOutcome.traceStreamBytes st t2 :=
  traceStreamBytes_append_core st t1 t2

theorem traceStreamBytes_ofBytes_self (st : OutputStream) (bs : List (BitVec 8)) :
    ProcessOutcome.traceStreamBytes st (TraceEvent.ofBytes st bs) = bs :=
  traceStreamBytes_ofBytes_self_core st bs

theorem traceStreamBytes_ofBytes_ne {st1 st2 : OutputStream} (hne : (st2 == st1) = false)
    (bs : List (BitVec 8)) :
    ProcessOutcome.traceStreamBytes st1 (TraceEvent.ofBytes st2 bs) = [] :=
  traceStreamBytes_ofBytes_ne_core hne bs

/-- `SYS_exit` (`93`) and `SYS_exit_group` (`94`) terminate execution immediately with
    `ProcessOutcome.ofState rb.x0 s`. -/
theorem step_sys_exit {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {rb : MachineRegs}
    {outBytes errBytes : List (BitVec 8)} {dq : Iris.DFrac} {entries : FsPath → Option FsEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_EXIT ∨ rb.x8 = SYS_EXIT_GROUP)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := rb.x0 &&& 0xff#64, signal := none, stdout := outBytes, stderr := errBytes, fs := fs }) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
      ownFrag (fragRegs rb) ∗
      ownFrag (fragStdout outBytes) ∗
      ownFrag (fragStderr errBytes) ∗
      ownFrag (fragFsEntries dq entries)) ⊢
      ExecAtRaw onExit pc := by
  apply execAtRaw_of_safeRun
  refine Iris.BI.forall_intro fun s => ?_
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  have hcomb :
      iprop(((ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
        ownFrag (fragRegs rb) ∗
        ownFrag (fragStdout outBytes) ∗
        ownFrag (fragStderr errBytes) ∗
        ownFrag (fragFsEntries dq entries)) ∗
        ⌜s.status = .Running ∧ s.pc = pc⌝) ∗ StateInterp s) ⊢
      iprop(⌜s.status = .Running ∧ s.pc = pc⌝ ∗
        (StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word) •
          (fragRegs rb • (fragStdout outBytes • (fragStderr errBytes • fragFsEntries dq entries)))))) := by
    rw [ownFrag_op, ownFrag_op, ownFrag_op, ownFrag_op]
    refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    exact Iris.BI.sep_mono .rfl Iris.BI.sep_symm
  refine hcomb.trans ?_
  refine pure_sep_elim_l fun ⟨hrun, hpc⟩ => ?_
  refine (stateInterp_ownFrag_rel s _).trans ?_
  refine (Iris.BI.pure_mono (PROP := Iris.UPred WorldUR) ?_).trans Iris.BIUpdate.intro
  intro hrel
  -- Extract fetchMem, rb, outBytes, errBytes, entries
  have hr_code : MachineRelProp s (fragCodeAt pc (leBytes32 svc0Word)) :=
    machineRelProp_mono hrel ⟨_, rfl⟩
  have hrest1 : MachineRelProp s (fragRegs rb • (fragStdout outBytes • (fragStderr errBytes • fragFsEntries dq entries))) :=
    machineRelProp_mono hrel ⟨_, Iris.ORA.comm⟩
  have hrb : MachineRegs.ofState s = rb :=
    (exclOptRel_op_some_frame_none hrest1.1).2
  have hrest2 : MachineRelProp s (fragStdout outBytes • (fragStderr errBytes • fragFsEntries dq entries)) :=
    machineRelProp_mono hrest1 ⟨_, Iris.ORA.comm⟩
  have hout : ProcessOutcome.traceStreamBytes .stdout s.trace = outBytes :=
    (exclOptRel_op_some_frame_none (fragStdout outBytes • (fragStderr errBytes • fragFsEntries dq entries) |> fun _ => hrest2.2.2.2.2.2.2.2.2.2.2.1)).2.2.2
  have hrest3 : MachineRelProp s (fragStderr errBytes • fragFsEntries dq entries) :=
    machineRelProp_mono hrest2 ⟨_, Iris.ORA.comm⟩
  have herr : ProcessOutcome.traceStreamBytes .stderr s.trace = errBytes :=
    (exclOptRel_op_some_frame_none hrest3.2.2.2.2.2.2.2.2.2.2.2.1).2.2.2
  have hrest4 : MachineRelProp s (fragFsEntries dq entries) :=
    machineRelProp_mono hrest3 ⟨_, Iris.ORA.comm⟩
  have hent : s.fs.entries = entries := by
    rcases hrest4 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hr_fs4, _, _, _⟩
    have heq : (⟨entries⟩ : DiscreteVal (FsPath → Option FsEntry)) = ⟨s.fs.entries⟩ :=
      Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hr_fs4.2)
    cases heq; rfl
  have hfetch : Program.pureMem.fetchMem s.mem s.pc = some (.system false 0#16) := by
    rw [hpc]
    exact fetchMem_of_fragCodeAt_word (bf := Iris.UORA.unit) halign decode_svc0Word (by
      rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
      exact hr_code)
  have hx8 : s.readReg64 Reg.x8 = rb.x8 := by rw [← hrb]; rfl
  have hx0 : s.readReg64 Reg.x0 = rb.x0 := by rw [← hrb]; rfl
  have hstd : ∀ sRaw, Syscall.standard s sRaw → sRaw = s.setStatus (.Exited (rb.x0 &&& 0xff#64)) := by
    intro sRaw hrel
    have hd : Syscall.standard s sRaw ↔ sRaw = execExit s := by
      unfold Syscall.standard Syscall.dispatch
      rcases hnr with h | h <;> (rw [hx8, h]; rfl)
    rw [hd.mp hrel, execExit, AsmCore.execExit]; dsimp only; rw [hx0]; rfl
  refine SafeRun.step hrun (step_pureMem_exists_of_running hrun) fun s' hstep => ?_
  obtain ⟨sRaw, sve', hsRaw, _, rfl⟩ := (step_pureMem_svc_iff hrun hfetch).mp hstep
  have hsRaw_eq : sRaw = s.setStatus (.Exited (rb.x0 &&& 0xff#64)) := hstd sRaw hsRaw
  have hwrap : wrapSvcState s sRaw = s.setStatus (.Exited (rb.x0 &&& 0xff#64)) := by
    rw [hsRaw_eq]
    exact wrapSvcState_eq_of_preserves_frozen (fun _ _ => rfl) rfl
  rw [hwrap]
  refine SafeRun.exited rfl ?_
  show onExit (ProcessOutcome.ofState (rb.x0 &&& 0xff#64) { s.setStatus (.Exited (rb.x0 &&& 0xff#64)) with sve := sve' })
  have htr : ({ s.setStatus (.Exited (rb.x0 &&& 0xff#64)) with sve := sve' } : State).trace = s.trace := rfl
  have hfs : ({ s.setStatus (.Exited (rb.x0 &&& 0xff#64)) with sve := sve' } : State).fs = s.fs := rfl
  simp only [ProcessOutcome.ofState, htr, hfs, hout, herr]
  exact hexit s.fs hent

/-- `SYS_tkill` (`130`, `tid = 1, sig = SIGABRT`) or `SYS_tgkill` (`131`, `tgid = 1, tid = 1,
    sig = SIGABRT`) with unblocked `SIGABRT` (`(mask &&& SIGABRT_BIT) = 0#64`) and `SIG_DFL`
    disposition terminates execution immediately with `.Signaled 6#7` (`exitCode = 134#64`,
    `signal = some 6`). -/
theorem step_sys_tkill_sigabrt_deliver {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {acts : BitVec 32 → SigAction} {mask : BitVec 64}
    {outBytes errBytes : List (BitVec 8)} {dq : Iris.DFrac} {entries : FsPath → Option FsEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : (rb.x8 = SYS_TKILL ∧ rb.x0.truncate 32 = 1#32 ∧ rb.x1.truncate 32 = LINUX_SIGABRT) ∨
           (rb.x8 = SYS_TGKILL ∧ rb.x0.truncate 32 = 1#32 ∧ rb.x1.truncate 32 = 1#32 ∧
             rb.x2.truncate 32 = LINUX_SIGABRT))
    (hdfl : (acts LINUX_SIGABRT).handler = SIG_DFL)
    (hunblk : (mask &&& SIGABRT_BIT) = 0#64)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs }) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
      ownFrag (fragRegs rb) ∗
      ownFrag (fragSigActions acts) ∗
      ownFrag (fragSigMask mask) ∗
      ownFrag (fragStdout outBytes) ∗
      ownFrag (fragStderr errBytes) ∗
      ownFrag (fragFsEntries dq entries)) ⊢
      ExecAtRaw onExit pc := by
  apply execAtRaw_of_safeRun
  refine Iris.BI.forall_intro fun s => ?_
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  have hcomb :
      iprop(((ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
        ownFrag (fragRegs rb) ∗
        ownFrag (fragSigActions acts) ∗
        ownFrag (fragSigMask mask) ∗
        ownFrag (fragStdout outBytes) ∗
        ownFrag (fragStderr errBytes) ∗
        ownFrag (fragFsEntries dq entries)) ∗
        ⌜s.status = .Running ∧ s.pc = pc⌝) ∗ StateInterp s) ⊢
      iprop(⌜s.status = .Running ∧ s.pc = pc⌝ ∗
        (StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word) •
          (fragRegs rb • (fragSigActions acts • (fragSigMask mask •
            (fragStdout outBytes • (fragStderr errBytes • fragFsEntries dq entries)))))))) := by
    rw [ownFrag_op, ownFrag_op, ownFrag_op, ownFrag_op, ownFrag_op, ownFrag_op]
    refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    exact Iris.BI.sep_mono .rfl Iris.BI.sep_symm
  refine hcomb.trans ?_
  refine pure_sep_elim_l fun ⟨hrun, hpc⟩ => ?_
  refine (stateInterp_ownFrag_rel s _).trans ?_
  refine (Iris.BI.pure_mono (PROP := Iris.UPred WorldUR) ?_).trans Iris.BIUpdate.intro
  intro hrel
  have hr_code : MachineRelProp s (fragCodeAt pc (leBytes32 svc0Word)) :=
    machineRelProp_mono hrel ⟨_, rfl⟩
  have hrest1 := machineRelProp_mono hrel ⟨_, Iris.ORA.comm⟩
  have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrest1.1).2
  have hrest2 := machineRelProp_mono hrest1 ⟨_, Iris.ORA.comm⟩
  have hr_sa : MachineRelProp s (fragSigActions acts) := machineRelProp_mono hrest2 ⟨_, rfl⟩
  have hacts : s.sigActions = acts := hr_sa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrest3 := machineRelProp_mono hrest2 ⟨_, Iris.ORA.comm⟩
  have hr_sm : MachineRelProp s (fragSigMask mask) := machineRelProp_mono hrest3 ⟨_, rfl⟩
  have hmask : s.sigMask = mask := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsm0, _⟩ := hr_sm
    exact hsm0
  have hrest4 := machineRelProp_mono hrest3 ⟨_, Iris.ORA.comm⟩
  have hr_so : MachineRelProp s (fragStdout outBytes) := machineRelProp_mono hrest4 ⟨_, rfl⟩
  have hout : ProcessOutcome.traceStreamBytes .stdout s.trace = outBytes :=
    hr_so.2.2.2.2.2.2.2.2.2.2.1.2.2
  have hrest5 := machineRelProp_mono hrest4 ⟨_, Iris.ORA.comm⟩
  have hr_se : MachineRelProp s (fragStderr errBytes) := machineRelProp_mono hrest5 ⟨_, rfl⟩
  have herr : ProcessOutcome.traceStreamBytes .stderr s.trace = errBytes :=
    hr_se.2.2.2.2.2.2.2.2.2.2.2.1.2.2
  have hr_fs : MachineRelProp s (fragFsEntries dq entries) := machineRelProp_mono hrest5 ⟨_, Iris.ORA.comm⟩
  have hent : s.fs.entries = entries := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hr_fs4, _⟩ := hr_fs
    have heq : (⟨entries⟩ : DiscreteVal (FsPath → Option FsEntry)) = ⟨s.fs.entries⟩ :=
      Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hr_fs4.2)
    cases heq; rfl
  have hfetch : Program.pureMem.fetchMem s.mem s.pc = some (.system false 0#16) := by
    rw [hpc]
    exact fetchMem_of_fragCodeAt_word (bf := Iris.UORA.unit) halign decode_svc0Word (by
      rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
      exact hr_code)
  have hx8 : s.readReg64 Reg.x8 = rb.x8 := by rw [← hrb]; rfl
  have hx0_32 : s.readReg32 Reg.x0 = rb.x0.truncate 32 := by
    have hx0 : s.readReg64 Reg.x0 = rb.x0 := by rw [← hrb]; rfl
    change (s.readReg64 Reg.x0).truncate 32 = _; rw [hx0]
  have hx1_32 : s.readReg32 Reg.x1 = rb.x1.truncate 32 := by
    have hx1 : s.readReg64 Reg.x1 = rb.x1 := by rw [← hrb]; rfl
    change (s.readReg64 Reg.x1).truncate 32 = _; rw [hx1]
  have hx2_32 : s.readReg32 Reg.x2 = rb.x2.truncate 32 := by
    have hx2 : s.readReg64 Reg.x2 = rb.x2 := by rw [← hrb]; rfl
    change (s.readReg64 Reg.x2).truncate 32 = _; rw [hx2]
  have hdisp : (s.getSigAction LINUX_SIGABRT).handler = SIG_DFL := by
    change (s.sigActions LINUX_SIGABRT).handler = SIG_DFL
    rw [hacts, hdfl]
  have hstd : ∀ sRaw, Syscall.standard s sRaw → sRaw = s.setStatus (.Signaled 6#7) := by
    intro sRaw hrel
    rcases hnr with ⟨hn, htid, hsig⟩ | ⟨hn, htgid, htid, hsig⟩
    · have hd : Syscall.standard s sRaw ↔ sRaw = execTkill s := by
        unfold Syscall.standard Syscall.dispatch
        rw [hx8, hn]; rfl
      rw [hd.mp hrel]
      unfold execTkill AsmCore.execTkill
      dsimp only
      dsimp only [CpuState.readReg32, CpuState.sigMask] at hx0_32 hx1_32 hmask
      have hdisp' : (s.os.getSigAction LINUX_SIGABRT).handler = SIG_DFL := hdisp
      rw [hx0_32, hx1_32, htid, hsig, hmask, show SIGABRT_MASK = SIGABRT_BIT from rfl, hunblk, hdisp']
      rfl
    · have hd : Syscall.standard s sRaw ↔ sRaw = execTgkill s := by
        unfold Syscall.standard Syscall.dispatch
        rw [hx8, hn]; rfl
      rw [hd.mp hrel]
      unfold execTgkill AsmCore.execTgkill
      dsimp only
      dsimp only [CpuState.readReg32, CpuState.sigMask] at hx0_32 hx1_32 hx2_32 hmask
      have hdisp' : (s.os.getSigAction LINUX_SIGABRT).handler = SIG_DFL := hdisp
      rw [hx0_32, hx1_32, hx2_32, htgid, htid, hsig, hmask, show SIGABRT_MASK = SIGABRT_BIT from rfl, hunblk, hdisp']
      rfl
  refine SafeRun.step hrun (step_pureMem_exists_of_running hrun) fun s' hstep => ?_
  obtain ⟨sRaw, sve', hsRaw, _, rfl⟩ := (step_pureMem_svc_iff hrun hfetch).mp hstep
  have hsRaw_eq : sRaw = s.setStatus (.Signaled 6#7) := hstd sRaw hsRaw
  have hwrap : wrapSvcState s sRaw = s.setStatus (.Signaled 6#7) := by
    rw [hsRaw_eq]
    exact wrapSvcState_eq_of_preserves_frozen (fun _ _ => rfl) rfl
  rw [hwrap]
  refine SafeRun.signaled rfl ?_
  show onExit (ProcessOutcome.ofSignal 6#7 { s.setStatus (.Signaled 6#7) with sve := sve' })
  have htr : ({ s.setStatus (.Signaled 6#7) with sve := sve' } : State).trace = s.trace := rfl
  have hfs : ({ s.setStatus (.Signaled 6#7) with sve := sve' } : State).fs = s.fs := rfl
  simp only [ProcessOutcome.ofSignal, htr, hfs, hout, herr]
  exact hexit s.fs hent

/-- `SYS_set_tid_address` (`96`), `SYS_getpid` (`172`), and `SYS_gettid` (`178`) return
    `SIM_TID = 1` in `X0` without touching memory, TLS, or file descriptors. -/
theorem step_sys_tid {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_SET_TID_ADDRESS ∨ rb.x8 = SYS_GETPID ∨ rb.x8 = SYS_GETTID) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
      ownFrag (fragRegs rb) ∗
      (ownFrag (fragRegs { rb with x0 := SIM_TID }) -∗ ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc := by
  have h := step_exec_det_svc_raw (onExit := onExit) (pc := pc)
    (P := ownFrag (fragRegs rb))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗ ownFrag (fragRegs { rb with x0 := SIM_TID })))
    halign ?_
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_eq_elim)).trans h
  · intro s hrun hpc
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗ ownFrag (fragRegs rb)) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb)) :=
      Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_rel s (fragRegs rb))).trans ?_
    refine pure_sep_elim_l fun hrel0 => ?_
    have hrb : MachineRegs.ofState s = rb := hrel0.1
    have hx8 : s.readReg64 Reg.x8 = rb.x8 := by rw [← hrb]; rfl
    let s_post := (s.writeReg64 Reg.x0 SIM_TID).advancePC
    have hdet : ∀ sRaw, Syscall.standard s sRaw → wrapSvcState s sRaw = s_post := by
      intro sRaw hsRaw
      have hsRaw_eq : sRaw = s_post := by
        unfold Syscall.standard Syscall.dispatch at hsRaw
        rcases hnr with h | h | h <;> (rw [hx8, h] at hsRaw; exact hsRaw)
      rw [hsRaw_eq]
      exact wrapSvcState_eq_of_preserves_frozen (fun _ _ => rfl) rfl
    refine Iris.BI.exists_intro_trans s_post (pure_sep_intro_l hdet ?_)
    refine (stateInterp_ownFrag_bupd_update (s := s) (s' := s_post)
      (b := fragRegs rb) (b' := fragRegs { rb with x0 := SIM_TID }) (fun bf hrel => by
        refine machineRelProp_update_regs (s := s) (s' := s_post) ?_ rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl rfl rfl rfl hrel rfl rfl
        simp only [s_post, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64, hrb]; rfl)
      (fun h => h)
      (fun h => h)).trans ?_
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
    refine pure_sep_intro_l ⟨hrun, by simp [s_post, CpuState.advancePC, CpuState.writeReg64, hpc]⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- `SYS_futex` (`98`) with `op = FUTEX_WAKE_PRIVATE` (`129 = FUTEX_WAKE ||| FUTEX_PRIVATE_FLAG`)
    on a 4-byte-aligned user address (`uaddr + 4 ≤ USER_VA_LIMIT`) returns `0` (`0` threads woken
    in single-threaded execution) without touching memory, TLS, or file descriptors. -/
theorem step_sys_futex_wake_private {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FUTEX)
    (hop : rb.x1.truncate 32 = FUTEX_WAKE_PRIVATE)
    (haddr_align : rb.x0.toNat % 4 = 0)
    (haddr_va : rb.x0.toNat + 4 ≤ USER_VA_LIMIT := by omega) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
      ownFrag (fragRegs rb) ∗
      (ownFrag (fragRegs { rb with x0 := 0#64 }) -∗ ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc := by
  have h := step_exec_det_svc_raw (onExit := onExit) (pc := pc)
    (P := ownFrag (fragRegs rb))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗ ownFrag (fragRegs { rb with x0 := 0#64 })))
    halign ?_
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_eq_elim)).trans h
  · intro s hrun hpc
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗ ownFrag (fragRegs rb)) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb)) :=
      Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_rel s (fragRegs rb))).trans ?_
    refine pure_sep_elim_l fun hrel0 => ?_
    have hrb : MachineRegs.ofState s = rb := hrel0.1
    have hx0 : s.readReg64 Reg.x0 = rb.x0 := by rw [← hrb]; rfl
    have hx1 : s.readReg64 Reg.x1 = rb.x1 := by rw [← hrb]; rfl
    have hx8 : s.readReg64 Reg.x8 = rb.x8 := by rw [← hrb]; rfl
    let s_post := (s.writeReg64 Reg.x0 0#64).advancePC
    have hdet : ∀ sRaw, Syscall.standard s sRaw → wrapSvcState s sRaw = s_post := by
      intro sRaw hsRaw
      have hd : Syscall.standard s sRaw ↔ sRaw = execFutex s := by
        unfold Syscall.standard Syscall.dispatch
        rw [hx8, hnr]; rfl
      have hsRaw_eq : sRaw = s_post := by
        rw [hd.mp hsRaw]
        have hva : ¬ (281474976710652 < rb.x0.toNat) := by
          unfold USER_VA_LIMIT at haddr_va; omega
        unfold execFutex AsmCore.execFutex applySyscallResult arm64Abi arm64Args
        simp [s_post, hx0, hx1, hop, FUTEX_WAKE_PRIVATE, FUTEX_WAKE, FUTEX_PRIVATE_FLAG,
          haddr_align, hva, AsmCore.SyscallResult.retVal, USER_VA_LIMIT,
          CpuState.writeReg64, CpuState.advancePC]
      rw [hsRaw_eq]
      exact wrapSvcState_eq_of_preserves_frozen (fun _ _ => rfl) rfl
    refine Iris.BI.exists_intro_trans s_post (pure_sep_intro_l hdet ?_)
    refine (stateInterp_ownFrag_bupd_update (s := s) (s' := s_post)
      (b := fragRegs rb) (b' := fragRegs { rb with x0 := 0#64 }) (fun bf hrel => by
        refine machineRelProp_update_regs (s := s) (s' := s_post) ?_ rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl rfl rfl rfl hrel rfl rfl
        simp only [s_post, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64, hrb]; rfl)
      (fun h => h)
      (fun h => h)).trans ?_
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
    refine pure_sep_intro_l ⟨hrun, by simp [s_post, CpuState.advancePC, CpuState.writeReg64, hpc]⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

private theorem allPerm_prefix {m : Memory} {p : Option Perm → Bool} {addr : BitVec 64} {k n : Nat}
    (hk : k ≤ n) (h : m.allPerm p addr n = true) :
    m.allPerm p addr k = true := by
  induction k generalizing addr n with
  | zero => rfl
  | succ k' ih =>
    cases n with
    | zero => omega
    | succ n' =>
      simp only [Mem.allPerm, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih (by omega) h.2⟩

private theorem allMetaReadable_prefix {m : Memory} {addr : BitVec 64} {k n : Nat}
    (hk : k ≤ n) (h : m.allMetaReadable addr n = true) :
    m.allMetaReadable addr k = true := by
  induction k generalizing addr n with
  | zero => rfl
  | succ k' ih =>
    cases n with
    | zero => omega
    | succ n' =>
      simp only [Mem.allMetaReadable, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih (by omega) h.2⟩

private theorem canRead_prefix {m : Memory} {addr : BitVec 64} {k n : Nat}
    (hk : k ≤ n) (hcr : m.canRead addr n = true) :
    m.canRead addr k = true := by
  simp only [Mem.canRead, Bool.and_eq_true] at hcr ⊢
  exact ⟨allPerm_prefix hk hcr.1, allMetaReadable_prefix hk hcr.2⟩

private theorem readBytes_take_of_le (m : Memory) :
    ∀ (addr : BitVec 64) (k m0 : Nat), k ≤ m0 → m.readBytes addr k = (m.readBytes addr m0).take k
  | _, 0, _, _ => rfl
  | _, _ + 1, 0, h => by omega
  | addr, k + 1, m0 + 1, h =>
    congrArg (m.read8 addr :: ·) (readBytes_take_of_le m (addr + 1#64) k m0 (by omega))

/-- `SYS_write` (`64`) on `stdout` (`W0 = 1`), clamped to `MAX_RW_COUNT`. -/
private theorem appendTrace_nil (s : State) : s.appendTrace [] = s := by
  cases s; simp only [CpuState.appendTrace, List.append_nil]

private theorem execWrite_stdio_eq (s : State) (fd32 : BitVec 32) (stream : OutputStream)
    (bs : List (BitVec 8))
    (hstream : (fd32 = 1#32 ∧ stream = .stdout) ∨ (fd32 = 2#32 ∧ stream = .stderr))
    (hopen : s.fs.isStdioClosed (fd32.zeroExtend 64) = false)
    (hfd12 : ∃ d, s.fs.fds (fd32.zeroExtend 64) = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true)
    (hx0_32 : s.readReg32 Reg.x0 = fd32)
    (hlen : (s.readReg64 Reg.x2).toNat = bs.length)
    (hva_le : (s.readReg64 Reg.x1).toNat + (s.readReg64 Reg.x2).toNat ≤ USER_VA_LIMIT)
    (hcr_n : s.mem.canRead (s.readReg64 Reg.x1) (min bs.length MAX_RW_COUNT) = true)
    (hrb_n : s.mem.readBytes (s.readReg64 Reg.x1) (min bs.length MAX_RW_COUNT) =
      bs.take (min bs.length MAX_RW_COUNT)) :
    let n := min bs.length MAX_RW_COUNT
    execWrite s =
      ((s.appendTrace (TraceEvent.ofBytes stream (bs.take n))).writeReg64
        Reg.x0 (BitVec.ofNat 64 n)).advancePC := by
  intro n
  unfold execWrite AsmCore.execWrite
  dsimp only
  dsimp only [CpuState.readReg32, CpuState.fs] at hx0_32 hopen hfd12
  obtain ⟨d, hfd, hdk, hdw⟩ := hfd12
  rw [hx0_32]
  have hgt : decide ((s.readReg64 Reg.x1).toNat + (s.readReg64 Reg.x2).toNat > (BitVec.ofNat 64 USER_VA_LIMIT).toNat) = false :=
    decide_eq_false (by rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl]; omega)
  have hst : (FdKind.stdio == FdKind.stdio) = true := rfl
  rcases hstream with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [show ((1#32 : BitVec 32).slt 0#32) = false from rfl,
      show ((1#32 : BitVec 32).zeroExtend 64 == 1#64) = true from rfl,
      hfd, hdk, hst, hdw, hopen, Bool.true_or, Bool.and_self, Bool.not_true, hgt,
      Bool.false_eq_true, ↓reduceIte]
    by_cases hc0 : (s.readReg64 Reg.x2 == 0#64) = true
    · have hbs0 : bs.length = 0 := by rw [← hlen, eq_of_beq hc0]; rfl
      have hn0 : n = 0 := by dsimp only [n]; rw [hbs0]; exact Nat.zero_min _
      simp only [hc0, ↓reduceIte, hn0, List.take_zero]
      change ((s.writeReg64 Reg.x0 0#64).advancePC) =
        (((s.appendTrace []).writeReg64 Reg.x0 0#64).advancePC)
      rw [appendTrace_nil]
    · simp only [hc0, Bool.false_eq_true, ↓reduceIte, hlen, hcr_n, hrb_n, OutputStream.ofFd, n,
        AsmCore.SyscallResult.retVal]
      rfl
  · simp only [show ((2#32 : BitVec 32).slt 0#32) = false from rfl,
      show ((2#32 : BitVec 32).zeroExtend 64 == 1#64) = false from rfl,
      show ((2#32 : BitVec 32).zeroExtend 64 == 2#64) = true from rfl,
      hfd, hdk, hst, hdw, hopen, Bool.false_or, Bool.and_self, Bool.not_true, hgt,
      Bool.false_eq_true, ↓reduceIte]
    by_cases hc0 : (s.readReg64 Reg.x2 == 0#64) = true
    · have hbs0 : bs.length = 0 := by rw [← hlen, eq_of_beq hc0]; rfl
      have hn0 : n = 0 := by dsimp only [n]; rw [hbs0]; exact Nat.zero_min _
      simp only [hc0, ↓reduceIte, hn0, List.take_zero]
      change ((s.writeReg64 Reg.x0 0#64).advancePC) =
        (((s.appendTrace []).writeReg64 Reg.x0 0#64).advancePC)
      rw [appendTrace_nil]
    · simp only [hc0, Bool.false_eq_true, ↓reduceIte, hlen, hcr_n, hrb_n, OutputStream.ofFd, n,
        AsmCore.SyscallResult.retVal]
      rfl

private theorem step_sys_write_stdio_clamped {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dq : Iris.DFrac} {bs stBytes : List (BitVec 8)}
    (stream : OutputStream) (fd32 : BitVec 32) (mkF : List (BitVec 8) → MachineFrag)
    (hstream : (fd32 = 1#32 ∧ stream = .stdout ∧ mkF = fragStdout) ∨
      (fd32 = 2#32 ∧ stream = .stderr ∧ mkF = fragStderr))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = fd32)
    (hlen : rb.x2.toNat = bs.length)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT) :
    let n := min bs.length MAX_RW_COUNT
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 dq bs) ∗ ownFrag (mkF stBytes)) ∗
      ((ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 n }) ∗
        ownFrag (fragPtsTo rb.x1 dq bs) ∗
        ownFrag (mkF (stBytes ++ bs.take n))) -∗ ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc := by
  intro n
  haveI : ∀ l, FragOomNeutral (mkF l) := fun l => by
    rcases hstream with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact {}
  have h := step_exec_det_svc_raw (onExit := onExit) (pc := pc)
    (P := iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 dq bs) ∗ ownFrag (mkF stBytes)))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗
      (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 n }) ∗
       ownFrag (fragPtsTo rb.x1 dq bs) ∗
       ownFrag (mkF (stBytes ++ bs.take n)))))
    halign ?_
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_eq_elim)).trans h
  · intro s hrun hpc
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 dq bs) ∗ ownFrag (mkF stBytes))) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb • (fragPtsTo rb.x1 dq bs • mkF stBytes))) := by
      rw [ownFrag_op, ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_rel_va s _)).trans ?_
    refine pure_sep_elim_l fun ⟨hva, hrel0⟩ => ?_
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hr_pts_op : MachineRelProp s (fragPtsTo rb.x1 dq bs • mkF stBytes) :=
      machineRelProp_mono hrel0 ⟨_, Iris.ORA.comm⟩
    obtain ⟨hlen_u64, hcanRead, hreadBytes, _⟩ := canRead_and_readBytes_of_fragPtsTo hr_pts_op
    have hva_le : rb.x1.toNat + rb.x2.toNat ≤ USER_VA_LIMIT := by
      rw [hlen]
      cases bs with
      | nil => have h0 := hzero rfl; simp only [List.length_nil]; omega
      | cons _ _ => exact va_bound_of_canRead hva (Nat.zero_lt_succ _) hlen_u64 hcanRead
    have hn_le : n ≤ bs.length := Nat.min_le_left _ _
    have hcr_n : s.mem.canRead rb.x1 n = true := canRead_prefix hn_le hcanRead
    have hrb_n : s.mem.readBytes rb.x1 n = bs.take n := by
      rw [readBytes_take_of_le s.mem rb.x1 n bs.length hn_le, hreadBytes]
    have hx8 : s.readReg64 Reg.x8 = rb.x8 := by rw [← hrb]; rfl
    have hx0_32 : s.readReg32 Reg.x0 = fd32 := by
      have hx0 : s.readReg64 Reg.x0 = rb.x0 := by rw [← hrb]; rfl
      change (s.readReg64 Reg.x0).truncate 32 = fd32
      rw [hx0]; exact hfd
    have hx1 : s.readReg64 Reg.x1 = rb.x1 := by rw [← hrb]; rfl
    have hx2 : s.readReg64 Reg.x2 = rb.x2 := by rw [← hrb]; rfl
    have hopen : s.fs.isStdioClosed (fd32.zeroExtend 64) = false := by
      have hr_st : MachineRelProp s (mkF stBytes) := machineRelProp_mono hr_pts_op ⟨_, Iris.ORA.comm⟩
      rcases hstream with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact hr_st.2.2.2.2.2.2.2.2.2.2.1.1
      · exact hr_st.2.2.2.2.2.2.2.2.2.2.2.1.1
    have hfd12 : ∃ d, s.fs.fds (fd32.zeroExtend 64) = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      have hr_st : MachineRelProp s (mkF stBytes) := machineRelProp_mono hr_pts_op ⟨_, Iris.ORA.comm⟩
      rcases hstream with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact hr_st.2.2.2.2.2.2.2.2.2.2.1.2.1
      · exact hr_st.2.2.2.2.2.2.2.2.2.2.2.1.2.1
    let s_post := ((s.appendTrace (TraceEvent.ofBytes stream (bs.take n))).writeReg64
      Reg.x0 (BitVec.ofNat 64 n)).advancePC
    have hdet : ∀ sRaw, Syscall.standard s sRaw → wrapSvcState s sRaw = s_post := by
      intro sRaw hsRaw
      have hd : Syscall.standard s sRaw ↔ sRaw = execWrite s := by
        unfold Syscall.standard Syscall.dispatch
        rw [hx8, hnr]; rfl
      have hst2 : (fd32 = 1#32 ∧ stream = .stdout) ∨ (fd32 = 2#32 ∧ stream = .stderr) :=
        hstream.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩)
      rw [hd.mp hsRaw, execWrite_stdio_eq s fd32 stream bs hst2 hopen hfd12 hx0_32
        (by rw [hx2]; exact hlen) (by rw [hx1, hx2]; exact hva_le)
        (by rw [hx1]; exact hcr_n) (by rw [hx1]; exact hrb_n)]
      exact wrapSvcState_eq_of_preserves_frozen (fun _ _ => rfl) rfl
    have hregs_post : MachineRegs.ofState s_post = { rb with x0 := BitVec.ofNat 64 n } := by
      simp only [s_post, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64]
      have htr : MachineRegs.ofState (s.appendTrace (TraceEvent.ofBytes stream (bs.take n))) =
          MachineRegs.ofState s := rfl
      rw [htr, hrb]; rfl
    refine Iris.BI.exists_intro_trans s_post (pure_sep_intro_l hdet ?_)
    refine (stateInterp_ownFrag_bupd_update (s := s) (s' := s_post)
      (b := fragRegs rb • (fragPtsTo rb.x1 dq bs • mkF stBytes))
      (b' := fragRegs { rb with x0 := BitVec.ofNat 64 n } •
        (fragPtsTo rb.x1 dq bs • mkF (stBytes ++ bs.take n))) (fun bf hrel => by
        rcases hstream with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · rcases hrel with ⟨hr_r, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, hr_f, hr_fc, hr_si, hr_so, hr_se, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
          obtain ⟨hbf_r, _⟩ := exclOptRel_op_some_frame_none
            (show ExclOptRel (fun r => MachineRegs.ofState s = r) ((fragRegs rb).regs • bf.regs) from hr_r)
          obtain ⟨hbf_so, hso_open, hso_fd, hso_eq⟩ := exclOptRel_op_some_frame_none
            (show ExclOptRel (StdoutViewRel s.os bf.stderr)
              ((fragStdout stBytes).stdout • bf.stdout) from hr_so)
          refine ⟨?_, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, hr_f, hr_fc, ?_, ?_, ?_, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
          · show ExclOptRel (fun r => MachineRegs.ofState s_post = r)
              ((fragRegs { rb with x0 := BitVec.ofNat 64 n }).regs • bf.regs)
            rw [hbf_r]; exact hregs_post
          · show ExclOptRel (StdinViewRel s_post.os ((fragStdout (stBytes ++ bs.take n)).stdout • bf.stdout)) bf.stdin
            change ExclOptRel (StdinViewRel s.os ((fragStdout stBytes).stdout • bf.stdout)) bf.stdin at hr_si
            cases hbfi : bf.stdin with
            | none => trivial
            | some e =>
              rw [hbfi] at hr_si
              cases e with
              | invalid => exact False.elim hr_si
              | excl w =>
                rcases w with ⟨w⟩
                cases w with
                | interactive _ _ _ _ _ _ => exact hr_si
                | batch _ =>
                  refine ⟨(fun evs hch => by rw [hbf_so] at hch; cases hch), hr_si.2⟩
          · show ExclOptRel (StdoutViewRel s_post.os bf.stderr)
              ((fragStdout (stBytes ++ bs.take n)).stdout • bf.stdout)
            rw [hbf_so]
            refine ⟨hso_open, hso_fd, ?_⟩
            show ProcessOutcome.traceStreamBytes .stdout (s.os.trace ++ TraceEvent.ofBytes .stdout (bs.take n)) =
              stBytes ++ bs.take n
            rw [traceStreamBytes_append, hso_eq, traceStreamBytes_ofBytes_self]
          · show ExclOptRel (StderrViewRel s_post.os) bf.stderr
            change ExclOptRel (StderrViewRel s.os) bf.stderr at hr_se
            cases hbfe : bf.stderr with
            | none => trivial
            | some e =>
              rw [hbfe] at hr_se
              cases e with
              | invalid => exact False.elim hr_se
              | excl w =>
                rcases w with ⟨w⟩
                cases w with
                | inChannel => trivial
                | batch _ =>
                  refine ⟨hr_se.1, hr_se.2.1, ?_⟩
                  show ProcessOutcome.traceStreamBytes .stderr (s.trace ++ TraceEvent.ofBytes .stdout (bs.take n)) = _
                  rw [traceStreamBytes_append, traceStreamBytes_ofBytes_ne rfl, List.append_nil]
                  exact hr_se.2.2
        · rcases hrel with ⟨hr_r, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, hr_f, hr_fc, hr_si, hr_so, hr_se, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
          obtain ⟨hbf_r, _⟩ := exclOptRel_op_some_frame_none
            (show ExclOptRel (fun r => MachineRegs.ofState s = r) ((fragRegs rb).regs • bf.regs) from hr_r)
          obtain ⟨hbf_se, hse_open, hse_fd, hse_eq⟩ := exclOptRel_op_some_frame_none
            (show ExclOptRel (StderrViewRel s.os)
              ((fragStderr stBytes).stderr • bf.stderr) from hr_se)
          refine ⟨?_, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, hr_f, hr_fc, hr_si, ?_, ?_, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
          · show ExclOptRel (fun r => MachineRegs.ofState s_post = r)
              ((fragRegs { rb with x0 := BitVec.ofNat 64 n }).regs • bf.regs)
            rw [hbf_r]; exact hregs_post
          · show ExclOptRel (StdoutViewRel s_post.os ((fragStderr (stBytes ++ bs.take n)).stderr • bf.stderr)) bf.stdout
            change ExclOptRel (StdoutViewRel s.os ((fragStderr stBytes).stderr • bf.stderr)) bf.stdout at hr_so
            cases hbfo : bf.stdout with
            | none => trivial
            | some e =>
              rw [hbfo] at hr_so
              cases e with
              | invalid => exact False.elim hr_so
              | excl w =>
                rcases w with ⟨w⟩
                cases w with
                | batch _ =>
                  refine ⟨hr_so.1, hr_so.2.1, ?_⟩
                  show ProcessOutcome.traceStreamBytes .stdout (s.trace ++ TraceEvent.ofBytes .stderr (bs.take n)) = _
                  rw [traceStreamBytes_append, traceStreamBytes_ofBytes_ne rfl, List.append_nil]
                  exact hr_so.2.2
                | channel evs =>
                  exact False.elim (hr_so.1 stBytes (by rw [hbf_se]; rfl))
          · show ExclOptRel (StderrViewRel s_post.os)
              ((fragStderr (stBytes ++ bs.take n)).stderr • bf.stderr)
            rw [hbf_se]
            refine ⟨hse_open, hse_fd, ?_⟩
            show ProcessOutcome.traceStreamBytes .stderr (s.os.trace ++ TraceEvent.ofBytes .stderr (bs.take n)) =
              stBytes ++ bs.take n
            rw [traceStreamBytes_append, hse_eq, traceStreamBytes_ofBytes_self])
      (fun h => h)
      (fun h => h)).trans ?_
    rw [ownFrag_op, ownFrag_op]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
    refine pure_sep_intro_l ⟨hrun, congrArg (· + 4#64) hpc⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

theorem step_sys_write_stdout_clamped {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dq : Iris.DFrac} {bs outBytes : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 1#32)
    (hlen : rb.x2.toNat = bs.length)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let n := min bs.length MAX_RW_COUNT
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 dq bs) ∗ ownFrag (fragStdout outBytes)) ∗
      ((ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 n }) ∗
        ownFrag (fragPtsTo rb.x1 dq bs) ∗
        ownFrag (fragStdout (outBytes ++ bs.take n))) -∗ ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc :=
  step_sys_write_stdio_clamped .stdout 1#32 fragStdout (Or.inl ⟨rfl, rfl, rfl⟩) halign hnr hfd hlen hzero

/-- `SYS_write` (`64`) on `stdout` (`W0 = 1`) reads `fragPtsTo rb.x1 dq bs` (for ANY fraction `dq`,
    including `.discard`) and appends `bs` to `fragStdout`. -/
theorem step_sys_write_stdout {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dq : Iris.DFrac} {bs outBytes : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 1#32)
    (hlen : rb.x2.toNat = bs.length)
    (hmax : bs.length ≤ MAX_RW_COUNT := by omega)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 dq bs) ∗ ownFrag (fragStdout outBytes)) ∗
      ((ownFrag (fragRegs { rb with x0 := rb.x2 }) ∗
        ownFrag (fragPtsTo rb.x1 dq bs) ∗
        ownFrag (fragStdout (outBytes ++ bs))) -∗ ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc := by
  have hcl := step_sys_write_stdout_clamped (onExit := onExit) (dq := dq) (outBytes := outBytes)
    halign hnr hfd hlen hzero
  dsimp only at hcl
  have hn : min bs.length MAX_RW_COUNT = bs.length := Nat.min_eq_left hmax
  have htake : bs.take (min bs.length MAX_RW_COUNT) = bs := by rw [hn, List.take_length]
  have hx2 : BitVec.ofNat 64 (min bs.length MAX_RW_COUNT) = rb.x2 := by
    rw [hn, ← hlen, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rwa [htake, hx2] at hcl

/-- `SYS_write` (`64`) on `stderr` (`W0 = 2`), clamped to `MAX_RW_COUNT`. -/
theorem step_sys_write_stderr_clamped {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dq : Iris.DFrac} {bs errBytes : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 2#32)
    (hlen : rb.x2.toNat = bs.length)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let n := min bs.length MAX_RW_COUNT
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 dq bs) ∗ ownFrag (fragStderr errBytes)) ∗
      ((ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 n }) ∗
        ownFrag (fragPtsTo rb.x1 dq bs) ∗
        ownFrag (fragStderr (errBytes ++ bs.take n))) -∗ ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc :=
  step_sys_write_stdio_clamped .stderr 2#32 fragStderr (Or.inr ⟨rfl, rfl, rfl⟩) halign hnr hfd hlen hzero

/-- `SYS_write` (`64`) on `stderr` (`W0 = 2`) reads `fragPtsTo rb.x1 dq bs` (for ANY fraction `dq`,
    including `.discard`) and appends `bs` to `fragStderr`. -/
theorem step_sys_write_stderr {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dq : Iris.DFrac} {bs errBytes : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 2#32)
    (hlen : rb.x2.toNat = bs.length)
    (hmax : bs.length ≤ MAX_RW_COUNT := by omega)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 dq bs) ∗ ownFrag (fragStderr errBytes)) ∗
      ((ownFrag (fragRegs { rb with x0 := rb.x2 }) ∗
        ownFrag (fragPtsTo rb.x1 dq bs) ∗
        ownFrag (fragStderr (errBytes ++ bs))) -∗ ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc := by
  have hcl := step_sys_write_stderr_clamped (onExit := onExit) (dq := dq) (errBytes := errBytes)
    halign hnr hfd hlen hzero
  dsimp only at hcl
  have hn : min bs.length MAX_RW_COUNT = bs.length := Nat.min_eq_left hmax
  have htake : bs.take (min bs.length MAX_RW_COUNT) = bs := by rw [hn, List.take_length]
  have hx2 : BitVec.ofNat 64 (min bs.length MAX_RW_COUNT) = rb.x2 := by
    rw [hn, ← hlen, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rwa [htake, hx2] at hcl

private theorem canWrite_prefix {m : Memory} {addr : BitVec 64} {k n : Nat}
    (hk : k ≤ n) (hcw : m.canWrite addr n = true) :
    m.canWrite addr k = true := by
  induction k generalizing addr n with
  | zero => rfl
  | succ k' ih =>
    cases n with
    | zero => omega
    | succ n' =>
      simp only [Mem.canWrite, Mem.allPerm, Bool.and_eq_true] at hcw ⊢
      exact ⟨hcw.1, ih (by omega) hcw.2⟩

private theorem freeDynamicFds_setFd_zero (fs : FsState) (e : Option FdEntry) :
    freeDynamicFds (fs.setFd 0#64 e) = freeDynamicFds fs := by
  unfold freeDynamicFds
  apply List.countP_congr
  intro i hi
  have hlt : i < FsState.maxOpenFds - 3 := List.mem_range.mp hi
  have hne : BitVec.ofNat 64 (i + 3) ≠ 0#64 := by
    intro heq
    have hval : (BitVec.ofNat 64 (i + 3)).toNat = (0#64).toNat :=
      congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, FsState.maxOpenFds] at hlt hval
    omega
  simp [FsState.setFd, hne]

private theorem bupd_frame_left_raw {P Q : Iris.UPred WorldUR} :
    iprop(P ∗ |==> Q) ⊢ |==> iprop(P ∗ Q) :=
  Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm))

private theorem frag_reassoc4 (a b c d e : MachineFrag) :
    (a • ((b • c) • d)) • e = b • (a • (c • (d • e))) := by
  rw [← Iris.ORA.assoc, ← Iris.ORA.assoc, ← Iris.ORA.assoc,
    Iris.ORA.assoc (x := a), Iris.ORA.comm (x := a) (y := b), ← Iris.ORA.assoc]

private theorem frag_reassoc4' (a b c d e : MachineFrag) :
    (a • (b • (c • d))) • e = b • (a • (c • (d • e))) := by
  rw [← Iris.ORA.assoc, ← Iris.ORA.assoc, ← Iris.ORA.assoc,
    Iris.ORA.assoc (x := a), Iris.ORA.comm (x := a) (y := b), ← Iris.ORA.assoc]

private theorem execRead_stdin_eq_nonempty (s : State) (pos : Nat) (rem : List (BitVec 8))
    (hx0_32 : s.readReg32 Reg.x0 = 0#32)
    (hfd0 : s.fs.fds 0#64 = some (stdioStdinFd pos))
    (hposEq : s.fs.stdinPos = pos)
    (hdrop_pos : s.fs.stdin.drop pos = rem)
    (hva_le : (s.readReg64 Reg.x1).toNat + (s.readReg64 Reg.x2).toNat ≤ USER_VA_LIMIT)
    (hnotempty : ¬ (rem.isEmpty && decide (min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT > 0)) = true)
    (hcw_chunk : s.mem.canWrite (s.readReg64 Reg.x1)
      (rem.take (min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT)).length = true) :
    let chunk := rem.take (min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT)
    let s1 := s.setMem (s.mem.writeBytes (s.readReg64 Reg.x1) chunk)
    execRead s =
      ((((s1.setFs ({ s1.fs with stdinPos := pos + chunk.length }.setFd 0#64
        (some (stdioStdinFd (pos + chunk.length))))).appendTrace (TraceEvent.ofStdinBytes chunk)).writeReg64
        Reg.x0 (BitVec.ofNat 64 chunk.length))).advancePC := by
  intro chunk s1
  unfold execRead AsmCore.execRead AsmCore.execReadCommon
  dsimp only
  dsimp only [CpuState.readReg32, CpuState.fs] at hx0_32 hfd0 hposEq hdrop_pos
  rw [hx0_32]
  have hcond2 : ((0#32 : BitVec 32).slt 0#32) = false := rfl
  have hfd_zero : (0#32 : BitVec 32).zeroExtend 64 = 0#64 := rfl
  simp only [hcond2, Bool.false_eq_true, ↓reduceIte, hfd_zero, hfd0]
  have hgt : decide ((s.readReg64 Reg.x1).toNat + (s.readReg64 Reg.x2).toNat > (BitVec.ofNat 64 USER_VA_LIMIT).toNat) = false :=
    decide_eq_false (by rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl]; omega)
  simp only [stdioStdinFd, FdAccessMode.canRead,
    show (FdKind.stdio == FdKind.localDir) = false from rfl,
    show (FdKind.stdio == FdKind.stdio) = true from rfl,
    show (FdKind.stdio == FdKind.localFile) = false from rfl,
    hgt, hposEq, hdrop_pos, Bool.true_and, Bool.or_true, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, hnotempty, hcw_chunk]
  rfl

private theorem execRead_stdin_eq_empty (s : State) (pos : Nat) (rem : List (BitVec 8))
    (hx0_32 : s.readReg32 Reg.x0 = 0#32)
    (hfd0 : s.fs.fds 0#64 = some (stdioStdinFd pos))
    (hposEq : s.fs.stdinPos = pos)
    (hq : s.fs.stdinQueue = [])
    (hdrop_pos : s.fs.stdin.drop pos = rem)
    (hva_le : (s.readReg64 Reg.x1).toNat + (s.readReg64 Reg.x2).toNat ≤ USER_VA_LIMIT)
    (hempty : (rem.isEmpty && decide (min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT > 0)) = true) :
    execRead s = (s.writeReg64 Reg.x0 0#64).advancePC := by
  unfold execRead AsmCore.execRead AsmCore.execReadCommon
  dsimp only
  dsimp only [CpuState.readReg32, CpuState.fs] at hx0_32 hfd0 hposEq hq hdrop_pos
  rw [hx0_32]
  have hcond2 : ((0#32 : BitVec 32).slt 0#32) = false := rfl
  have hfd_zero : (0#32 : BitVec 32).zeroExtend 64 = 0#64 := rfl
  simp only [hcond2, Bool.false_eq_true, ↓reduceIte, hfd_zero, hfd0]
  have hgt : decide ((s.readReg64 Reg.x1).toNat + (s.readReg64 Reg.x2).toNat > (BitVec.ofNat 64 USER_VA_LIMIT).toNat) = false :=
    decide_eq_false (by rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl]; omega)
  have hcw0 : s.mem.canWrite (s.readReg64 Reg.x1) 0 = true := rfl
  simp only [stdioStdinFd, FdAccessMode.canRead,
    show (FdKind.stdio == FdKind.localDir) = false from rfl,
    show (FdKind.stdio == FdKind.stdio) = true from rfl,
    show (FdKind.stdio == FdKind.localFile) = false from rfl,
    hgt, hposEq, hdrop_pos, hq, hempty, hcw0, Bool.true_and, Bool.or_true, Bool.not_false,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- `SYS_read` (`63`) on `stdin` (`W0 = 0`) clamps the requested count to
    `n := min rb.x2.toNat MAX_RW_COUNT`, reads `chunk := rem.take n` bytes into
    `fragPtsToUninit rb.x1 rb.x2.toNat`, producing initialized `fragPtsTo rb.x1 (.own 1) chunk`,
    preserving the unwritten tail `fragPtsToUninit (rb.x1 + chunk.length) (rb.x2.toNat - chunk.length)`,
    advancing `fragStdin` to `rem.drop n`, and returning `chunk.length` in `X0`. -/
theorem step_sys_read_stdin_clamped {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {rem : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let n := min rb.x2.toNat MAX_RW_COUNT
    let chunk := rem.take n
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
      (ownFrag (fragRegs rb) ∗
       ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗
       ownFrag (fragStdin rem)) ∗
      ((ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
        ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
        ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
        ownFrag (fragStdin (rem.drop n))) -∗ ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc := by
  intro n chunk
  have h := step_exec_det_svc_raw (onExit := onExit) (pc := pc)
    (P := iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗ ownFrag (fragStdin rem)))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗
      (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
       ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
       ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
       ownFrag (fragStdin (rem.drop n)))))
    halign ?_
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_eq_elim)).trans h
  · intro s hrun hpc
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗ ownFrag (fragStdin rem))) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb • (fragPtsToUninit rb.x1 rb.x2.toNat • fragStdin rem))) := by
      rw [ownFrag_op, ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_rel_va s _)).trans ?_
    refine pure_sep_elim_l fun ⟨hva, hrel0⟩ => ?_
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hr_uninit_op : MachineRelProp s (fragPtsToUninit rb.x1 rb.x2.toNat • fragStdin rem) :=
      machineRelProp_mono hrel0 ⟨_, Iris.ORA.comm⟩
    obtain ⟨hlen_u64, hcw_full⟩ := canWrite_of_fragPtsToUninit hr_uninit_op
    have hva_le : rb.x1.toNat + rb.x2.toNat ≤ USER_VA_LIMIT := by
      by_cases hc0 : rb.x2 = 0#64
      · have h0 := hzero hc0; rw [hc0]; simp only [BitVec.toNat_ofNat]; omega
      · exact va_bound_of_canWrite hva (Nat.pos_of_ne_zero fun hz => hc0 (BitVec.eq_of_toNat_eq hz))
          hlen_u64 hcw_full
    have hr_stdin : MachineRelProp s (fragStdin rem) :=
      machineRelProp_mono hr_uninit_op ⟨_, Iris.ORA.comm⟩
    obtain ⟨hstd0, pos, hfd0, hposEq, hq, hdrop_pos⟩ :
        s.fs.stdioClosed = 0#3 ∧ ∃ pos : Nat, s.fs.fds 0#64 = some (stdioStdinFd pos) ∧
          s.fs.stdinPos = pos ∧ s.fs.stdinQueue = [] ∧ s.fs.stdin.drop pos = rem :=
      hr_stdin.2.2.2.2.2.2.2.2.2.1.2
    have hchunk_le : chunk.length ≤ rb.x2.toNat := by
      simp only [chunk, n, List.length_take]
      exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
    have hcw_chunk : s.mem.canWrite rb.x1 chunk.length = true :=
      canWrite_prefix hchunk_le hcw_full
    have hx8 : s.readReg64 Reg.x8 = rb.x8 := by rw [← hrb]; rfl
    have hx0_32 : s.readReg32 Reg.x0 = 0#32 := by
      have hx0 : s.readReg64 Reg.x0 = rb.x0 := by rw [← hrb]; rfl
      change (s.readReg64 Reg.x0).truncate 32 = 0#32
      rw [hx0]; exact hfd
    have hx1 : s.readReg64 Reg.x1 = rb.x1 := by rw [← hrb]; rfl
    have hx2 : s.readReg64 Reg.x2 = rb.x2 := by rw [← hrb]; rfl
    have hsplit_uninit :
        fragPtsToUninit rb.x1 rb.x2.toNat =
          fragPtsToUninit rb.x1 chunk.length •
            fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) := by
      have hsum : chunk.length + (rb.x2.toNat - chunk.length) = rb.x2.toNat :=
        Nat.add_sub_of_le hchunk_le
      rw [← fragPtsToUninit_add (by omega), hsum]
    rw [hsplit_uninit]
    let remUninit := fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)
    by_cases hempty : (rem.isEmpty && decide (n > 0)) = true
    · have hremNil : rem = [] := List.isEmpty_iff.mp (Bool.and_eq_true _ _ |>.mp hempty).1
      have hchunkNil : chunk = [] := by simp [chunk, hremNil]
      let s_post := (s.writeReg64 Reg.x0 0#64).advancePC
      have hdet : ∀ sRaw, Syscall.standard s sRaw → wrapSvcState s sRaw = s_post := by
        intro sRaw hsRaw
        have hd : Syscall.standard s sRaw ↔ sRaw = execRead s := by
          unfold Syscall.standard Syscall.dispatch
          rw [hx8, hnr]; rfl
        have hsRaw_eq : sRaw = s_post := by
          rw [hd.mp hsRaw]
          exact execRead_stdin_eq_empty s pos rem hx0_32 hfd0 hposEq hq hdrop_pos
            (by rw [hx1, hx2]; exact hva_le) (by rw [hx2]; exact hempty)
        rw [hsRaw_eq]
        exact wrapSvcState_eq_of_preserves_frozen (fun _ _ => rfl) rfl
      refine Iris.BI.exists_intro_trans s_post (pure_sep_intro_l hdet ?_)
      refine (stateInterp_ownFrag_bupd_update (s := s) (s' := s_post)
        (b := fragRegs rb • ((fragPtsToUninit rb.x1 chunk.length • remUninit) • fragStdin rem))
        (b' := fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length } •
          (fragPtsTo rb.x1 (.own 1) chunk • (remUninit • fragStdin (rem.drop n)))) (fun bf hrel => by
          rw [frag_reassoc4] at hrel
          have hmem_upd := machineRelProp_setMem_writeBytes_uninit (s := s) (ea := rb.x1)
            (newBs := chunk) (bf := fragRegs rb • (remUninit • (fragStdin rem • bf))) hrel
          rw [frag_reassoc4']
          rw [hchunkNil, hremNil] at hmem_upd ⊢
          have hs_mem : s.setMem (s.mem.writeBytes rb.x1 []) = s := by cases s; rfl
          rw [hs_mem] at hmem_upd
          rcases hmem_upd with ⟨hr_r, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, hr_f, hr_fc, hr_si, hr_so, hr_se, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
          obtain ⟨hbf_r, _⟩ := exclOptRel_op_some_frame_none
            (show ExclOptRel (fun r => MachineRegs.ofState s = r) ((fragRegs rb).regs • bf.regs) from hr_r)
          refine ⟨?_, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, hr_f, hr_fc, ?_,
            hr_so, hr_se, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
          · show ExclOptRel (fun r => MachineRegs.ofState s_post = r)
              ((fragRegs { rb with x0 := BitVec.ofNat 64 [].length }).regs • bf.regs)
            rw [hbf_r]
            simp only [s_post, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64, hrb]; rfl
          · rw [List.drop_nil]; exact hr_si)
        (fun h => h)
        (fun h => h)).trans ?_
      rw [ownFrag_op, ownFrag_op, ownFrag_op]
      apply Iris.BIUpdate.mono
      refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
      refine pure_sep_intro_l ⟨hrun, congrArg (· + 4#64) hpc⟩ ?_
      exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)
    · let s1 := s.setMem (s.mem.writeBytes rb.x1 chunk)
      let s_post := ((((s1.setFs ({ s1.fs with stdinPos := pos + chunk.length }.setFd 0#64
        (some (stdioStdinFd (pos + chunk.length))))).appendTrace (TraceEvent.ofStdinBytes chunk)).writeReg64
        Reg.x0 (BitVec.ofNat 64 chunk.length))).advancePC
      have hdet : ∀ sRaw, Syscall.standard s sRaw → wrapSvcState s sRaw = s_post := by
        intro sRaw hsRaw
        have hd : Syscall.standard s sRaw ↔ sRaw = execRead s := by
          unfold Syscall.standard Syscall.dispatch
          rw [hx8, hnr]; rfl
        have hsRaw_eq : sRaw = s_post := by
          rw [hd.mp hsRaw]
          have h := execRead_stdin_eq_nonempty s pos rem hx0_32 hfd0 hposEq hdrop_pos
            (by rw [hx1, hx2]; exact hva_le) (by rw [hx2]; exact hempty) (by rw [hx1, hx2]; exact hcw_chunk)
          rw [hx1, hx2] at h
          exact h
        rw [hsRaw_eq]
        exact wrapSvcState_eq_of_preserves_frozen (fun a hf => writeBytes_preserves_frozen hcw_chunk a hf) rfl
      refine Iris.BI.exists_intro_trans s_post (pure_sep_intro_l hdet ?_)
      refine (stateInterp_ownFrag_bupd_update (s := s) (s' := s_post)
        (b := fragRegs rb • ((fragPtsToUninit rb.x1 chunk.length • remUninit) • fragStdin rem))
        (b' := fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length } •
          (fragPtsTo rb.x1 (.own 1) chunk • (remUninit • fragStdin (rem.drop n)))) (fun bf hrel => by
          rw [frag_reassoc4] at hrel
          have hmem_upd := machineRelProp_setMem_writeBytes_uninit (s := s) (ea := rb.x1)
            (newBs := chunk) (bf := fragRegs rb • (remUninit • (fragStdin rem • bf))) hrel
          rw [frag_reassoc4']
          rcases hmem_upd with ⟨hr_r, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, hr_f, hr_fc, hr_si, hr_so, hr_se, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
          obtain ⟨hbf_r, _⟩ := exclOptRel_op_some_frame_none
            (show ExclOptRel (fun r => MachineRegs.ofState s1 = r) ((fragRegs rb).regs • bf.regs) from hr_r)
          obtain ⟨hbf_si, hnoCh, _⟩ := exclOptRel_op_some_frame_none
            (show ExclOptRel (StdinViewRel s1.os bf.stdout)
              ((fragStdin rem).stdin • bf.stdin) from hr_si)
          have hts : ∀ st : OutputStream,
              ProcessOutcome.traceStreamBytes st (s1.trace ++ TraceEvent.ofStdinBytes chunk) =
                ProcessOutcome.traceStreamBytes st s1.trace := fun st => by
            have hnil : ProcessOutcome.traceStreamBytes st (TraceEvent.ofStdinBytes chunk) = [] := by
              induction chunk with
              | nil => rfl
              | cons _ _ ih => exact ih
            unfold ProcessOutcome.traceStreamBytes at hnil ⊢
            rw [List.filterMap_append, hnil, List.append_nil]
          refine ⟨?_, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, ?_, ?_, ?_, ?_, ?_, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
          · show ExclOptRel (fun r => MachineRegs.ofState s_post = r)
              ((fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }).regs • bf.regs)
            rw [hbf_r]
            show MachineRegs.ofState s_post = { rb with x0 := BitVec.ofNat 64 chunk.length }
            simp only [s_post, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64]
            have hs1_r : MachineRegs.ofState (((s1.setFs ({ s1.fs with stdinPos := pos + chunk.length }.setFd 0#64
                (some (stdioStdinFd (pos + chunk.length))))).appendTrace (TraceEvent.ofStdinBytes chunk))) = MachineRegs.ofState s := rfl
            rw [hs1_r, hrb]; rfl
          · intro fd x hfd_x
            obtain ⟨hne0, hdq_x, entry, hag_x, hsfd⟩ := hr_f fd x hfd_x
            refine ⟨hne0, hdq_x, entry, hag_x, ?_⟩
            have hbeq_f : (fd == 0#64) = false := Bool.eq_false_iff.mpr fun h => hne0 (eq_of_beq h)
            change (if (fd == 0#64) = true then _ else s1.fs.fds fd) = some entry
            simp only [hbeq_f, Bool.false_eq_true, ↓reduceIte]
            exact hsfd
          · exact (freeDynamicFds_setFd_zero { s1.fs with stdinPos := pos + chunk.length }
              (some (stdioStdinFd (pos + chunk.length)))).symm ▸ hr_fc
          · show ExclOptRel (StdinViewRel s_post.os bf.stdout)
              ((fragStdin (rem.drop n)).stdin • bf.stdin)
            rw [hbf_si]
            refine ⟨hnoCh, hstd0, pos + chunk.length, rfl, rfl, hq, ?_⟩
            show s.fs.stdin.drop (pos + chunk.length) = rem.drop n
            rw [← List.drop_drop, hdrop_pos, List.length_take]
            by_cases hle : n ≤ rem.length
            · rw [Nat.min_eq_left hle]
            · rw [Nat.min_eq_right (by omega), List.drop_length, List.drop_of_length_le (by omega)]
          · show ExclOptRel (StdoutViewRel s_post.os bf.stderr) bf.stdout
            change ExclOptRel (StdoutViewRel s1.os bf.stderr) bf.stdout at hr_so
            cases hbfo : bf.stdout with
            | none => trivial
            | some e =>
              rw [hbfo] at hr_so
              cases e with
              | invalid => exact False.elim hr_so
              | excl w =>
                rcases w with ⟨w⟩
                cases w with
                | batch _ =>
                  refine ⟨hr_so.1, hr_so.2.1, ?_⟩
                  show ProcessOutcome.traceStreamBytes .stdout (s1.trace ++ TraceEvent.ofStdinBytes chunk) = _
                  rw [hts .stdout]; exact hr_so.2.2
                | channel evs => exact False.elim (hnoCh evs hbfo)
          · show ExclOptRel (StderrViewRel s_post.os) bf.stderr
            change ExclOptRel (StderrViewRel s1.os) bf.stderr at hr_se
            cases hbfe : bf.stderr with
            | none => trivial
            | some e =>
              rw [hbfe] at hr_se
              cases e with
              | invalid => exact False.elim hr_se
              | excl w =>
                rcases w with ⟨w⟩
                cases w with
                | inChannel => trivial
                | batch _ =>
                  refine ⟨hr_se.1, hr_se.2.1, ?_⟩
                  show ProcessOutcome.traceStreamBytes .stderr (s1.trace ++ TraceEvent.ofStdinBytes chunk) = _
                  rw [hts .stderr]; exact hr_se.2.2)
        (fun h => (vaOk_writeBytes ⟨h⟩).ok)
        (fun h => h)).trans ?_
      rw [ownFrag_op, ownFrag_op, ownFrag_op]
      apply Iris.BIUpdate.mono
      refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
      refine pure_sep_intro_l ⟨hrun, congrArg (· + 4#64) hpc⟩ ?_
      exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- `SYS_read` (`63`) on `stdin` (`W0 = 0`) reads `chunk := rem.take rb.x2.toNat` bytes into
    `fragPtsToUninit rb.x1 rb.x2.toNat`, producing initialized `fragPtsTo rb.x1 (.own 1) chunk`,
    preserving the unwritten tail `fragPtsToUninit (rb.x1 + chunk.length) (rb.x2.toNat - chunk.length)`,
    advancing `fragStdin` to `rem.drop rb.x2.toNat`, and returning `chunk.length` in `X0`. -/
theorem step_sys_read_stdin {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {rem : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := rem.take rb.x2.toNat
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
      (ownFrag (fragRegs rb) ∗
       ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗
       ownFrag (fragStdin rem)) ∗
      ((ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
        ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
        ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
        ownFrag (fragStdin (rem.drop rb.x2.toNat))) -∗ ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc := by
  intro chunk
  have hcl := step_sys_read_stdin_clamped (onExit := onExit) (pc := pc) (rb := rb) (rem := rem)
    halign hnr hfd hzero
  dsimp only at hcl
  rwa [Nat.min_eq_left hmax] at hcl

/-- `SYS_read` (`63`) on `stdin` (`W0 = 0`) over initialized writable buffer
    `fragPtsTo rb.x1 (.own 1) oldBs` (`oldBs.length = rb.x2.toNat`). -/
theorem step_sys_read_stdin_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {oldBs rem : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hlen : oldBs.length = rb.x2.toNat)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := rem.take rb.x2.toNat
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
      (ownFrag (fragRegs rb) ∗
       ownFrag (fragPtsTo rb.x1 (.own 1) oldBs) ∗
       ownFrag (fragStdin rem)) ∗
      ((ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
        ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
        ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
        ownFrag (fragStdin (rem.drop rb.x2.toNat))) -∗ ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc := by
  intro chunk
  have huninit :
      ownFrag (fragPtsTo rb.x1 (.own 1) oldBs) ⊢
        |==> ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) := by
    rw [← hlen]
    exact ownFrag_fragPtsTo_uninit_of_full rb.x1 oldBs
  have hmid :
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 (.own 1) oldBs) ∗ ownFrag (fragStdin rem)) ⊢
      |==> iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗ ownFrag (fragStdin rem)) := by
    refine (Iris.BI.sep_mono .rfl ((Iris.BI.sep_mono huninit .rfl).trans Iris.BIUpdate.frame_right)).trans ?_
    exact bupd_frame_left_raw
  refine ((Iris.BI.sep_mono .rfl (Iris.BI.sep_mono hmid .rfl)).trans ?_).trans bupd_execAtRaw
  refine (Iris.BI.sep_mono .rfl Iris.BIUpdate.frame_right).trans ?_
  refine bupd_frame_left_raw.trans ?_
  exact Iris.BIUpdate.mono (step_sys_read_stdin halign hnr hfd hmax hzero)

/-- `SYS_rt_sigprocmask` (`135`) with `set = 0` and `oldset = 0` (`sigsetsize = 8`). -/
theorem step_sys_rt_sigprocmask_null {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hset : rb.x1 = 0#64)
    (hold : rb.x2 = 0#64)
    (hsz : rb.x3 = 8#64) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
      ownFrag (fragRegs rb) ∗
      (ownFrag (fragRegs { rb with x0 := 0#64 }) -∗ ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc := by
  have h := step_exec_det_svc_raw (onExit := onExit) (pc := pc)
    (P := ownFrag (fragRegs rb))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗ ownFrag (fragRegs { rb with x0 := 0#64 })))
    halign ?_
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_eq_elim)).trans h
  · intro s hrun hpc
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗ ownFrag (fragRegs rb)) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb)) :=
      Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_rel_va_sig s _)).trans ?_
    refine pure_sep_elim_l fun ⟨_, hsig, hrel0⟩ => ?_
    have hrb : MachineRegs.ofState s = rb := hrel0.1
    have hx8 : s.readReg64 Reg.x8 = rb.x8 := by rw [← hrb]; rfl
    have hx1 : s.readReg64 Reg.x1 = 0#64 := by rw [← hset, ← hrb]; rfl
    have hx2 : s.readReg64 Reg.x2 = 0#64 := by rw [← hold, ← hrb]; rfl
    have hx3 : s.readReg64 Reg.x3 = 8#64 := by rw [← hsz, ← hrb]; rfl
    let s_post := (s.writeReg64 Reg.x0 0#64).advancePC
    have hdet : ∀ sRaw, Syscall.standard s sRaw → wrapSvcState s sRaw = s_post := by
      intro sRaw hsRaw
      have hd : Syscall.standard s sRaw ↔ sRaw = execRtSigprocmask s := by
        unfold Syscall.standard Syscall.dispatch
        rw [hx8, hnr]; rfl
      have hsRaw_eq : sRaw = s_post := by
        rw [hd.mp hsRaw]
        unfold execRtSigprocmask AsmCore.execRtSigprocmask
        dsimp only
        rw [hx1, hx2, hx3]
        have hsp : s.os.sigPending &&& ~~~s.os.sigMask = 0#64 := hsig.1
        simp [s_post, hsp, AsmCore.SyscallResult.retVal, CpuState.advancePC, CpuState.writeReg64]
      rw [hsRaw_eq]
      exact wrapSvcState_eq_of_preserves_frozen (fun _ _ => rfl) rfl
    refine Iris.BI.exists_intro_trans s_post (pure_sep_intro_l hdet ?_)
    refine (stateInterp_ownFrag_bupd_update (s := s) (s' := s_post)
      (b := fragRegs rb) (b' := fragRegs { rb with x0 := 0#64 }) (fun bf hrel => by
        refine machineRelProp_update_regs (s := s) (s' := s_post) ?_ rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl rfl rfl rfl hrel rfl rfl
        simp only [s_post, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64, hrb]; rfl)
      (fun h => h)
      (fun h => h)).trans ?_
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
    refine pure_sep_intro_l ⟨hrun, by simp [s_post, CpuState.advancePC, CpuState.writeReg64, hpc]⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

private theorem append32_4x8_eq_sig (hi32 : BitVec 32) (b3 b2 b1 b0 : BitVec 8) :
    (hi32 ++ b3 ++ b2 ++ b1 ++ b0 : BitVec 64) =
      (hi32 ++ (b3 ++ b2 ++ b1 ++ b0 : BitVec 32)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _hi
  simp only [BitVec.getLsbD_append]
  by_cases h32 : i < 32
  · simp only [show i - 8 - 8 - 8 < 8 by omega, h32, ↓reduceIte]
  · simp only [show ¬(i < 8) by omega,
               show ¬(i - 8 < 8) by omega,
               show ¬(i - 8 - 8 < 8) by omega,
               show ¬(i - 8 - 8 - 8 < 8) by omega,
               h32, ↓reduceIte]
    exact congrArg hi32.getLsbD (by omega)

private theorem mem_read64_zero_eq_word64OfBytesLE (m : Memory) (ea : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 8)
    (hread8 : ∀ (i : Nat) (hi : i < bs.length), m.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi) :
    m.read64 ea = word64OfBytesLE bs 0 := by
  have hr (i : Nat) (hi : i < 8) : m.read8 (ea + BitVec.ofNat 64 i) = bs.getD i 0#8 := by
    have hi' : i < bs.length := by omega
    rw [hread8 i hi']
    simp [List.getD, hi']
  simp only [Mem.read64, append32_4x8_eq_sig (_ ++ _ ++ _ ++ _), word64OfBytesLE, word32OfBytesLE]
  have h0 : m.read8 (ea + 0#64) = bs.getD 0 0#8 := hr 0 (by omega)
  have h1 : m.read8 (ea + 1#64) = bs.getD 1 0#8 := hr 1 (by omega)
  have h2 : m.read8 (ea + 2#64) = bs.getD 2 0#8 := hr 2 (by omega)
  have h3 : m.read8 (ea + 3#64) = bs.getD 3 0#8 := hr 3 (by omega)
  have h4 : m.read8 (ea + 4#64) = bs.getD 4 0#8 := hr 4 (by omega)
  have h5 : m.read8 (ea + 5#64) = bs.getD 5 0#8 := hr 5 (by omega)
  have h6 : m.read8 (ea + 6#64) = bs.getD 6 0#8 := hr 6 (by omega)
  have h7 : m.read8 (ea + 7#64) = bs.getD 7 0#8 := hr 7 (by omega)
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

/-- `SYS_rt_sigprocmask` (`135`) with `oldset = 0` (`rb.x2 = 0#64`) unblocking a pending `SIGABRT`
    (`(pend &&& ~~~evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs) = SIGABRT_BIT`) under
    `SIG_DFL` terminates execution immediately with `.Signaled 6#7` (`exitCode = 134#64`,
    `signal = some 6`). -/
private theorem extract_sig_io_fs_tail {s : State} {acts : BitVec 32 → SigAction}
    {mask pend : BitVec 64} {outBytes errBytes : List (BitVec 8)}
    {dqFs : Iris.DFrac} {entries : FsPath → Option FsEntry}
    (hrel : MachineRelProp s
      (fragSigActions acts • (fragSigMask mask • (fragSigPending pend •
        (fragStdout outBytes • (fragStderr errBytes • fragFsEntries dqFs entries)))))) :
    s.sigActions = acts ∧ s.sigMask = mask ∧ s.sigPending = pend ∧
      ProcessOutcome.traceStreamBytes .stdout s.trace = outBytes ∧
      ProcessOutcome.traceStreamBytes .stderr s.trace = errBytes ∧
      s.fs.entries = entries := by
  rcases hrel with ⟨_, _, _, _, _, _, _, _, _, _, hso, hse, hfs, _, hsa, _, _, hsm, hsp, _⟩
  have hent : s.fs.entries = entries := by
    have heq : (⟨entries⟩ : DiscreteVal (FsPath → Option FsEntry)) = ⟨s.fs.entries⟩ :=
      Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hfs.2)
    cases heq; rfl
  exact ⟨hsa, hsm, hsp, hso.2.2, hse.2.2, hent⟩

private theorem deliver_sigabrt_eq (s2 : State)
    (hdeliv : (s2.sigPending &&& ~~~s2.sigMask) = SIGABRT_BIT)
    (hdisp : (s2.sigActions LINUX_SIGABRT).handler = SIG_DFL) :
    (let deliverable := s2.sigPending &&& ~~~s2.sigMask
      if deliverable == 0#64 then s2
      else if deliverable == SIGABRT_MASK then
        let s3 := s2.setSigPending (s2.sigPending &&& ~~~SIGABRT_MASK)
        let disp := (s3.getSigAction LINUX_SIGABRT).handler
        if disp == SIG_DFL then s3.setStatus (.Signaled 6#7)
        else if disp == SIG_IGN then s3
        else s3.setStatus (.Exception "unmodeled signal handler delivery")
      else s2.setStatus (.Exception "unmodeled pending signal delivery")) =
    (s2.setSigPending (s2.sigPending &&& ~~~SIGABRT_MASK)).setStatus (.Signaled 6#7) := by
  dsimp only
  rw [hdeliv]
  change (if (SIGABRT_BIT == 0#64) = true then s2
    else if (SIGABRT_BIT == SIGABRT_MASK) = true then
      let s3 := s2.setSigPending (s2.sigPending &&& ~~~SIGABRT_MASK)
      if (s2.sigActions LINUX_SIGABRT).handler == SIG_DFL then s3.setStatus (.Signaled 6#7)
      else if (s2.sigActions LINUX_SIGABRT).handler == SIG_IGN then s3
      else s3.setStatus (.Exception "unmodeled signal handler delivery")
    else s2.setStatus (.Exception "unmodeled pending signal delivery")) = _
  rw [hdisp]; rfl

private theorem rt_sigprocmask_deliver_sigabrt_core {onExit : ProcessOutcome → Prop}
    {s : State} {rb : MachineRegs} {setBs : List (BitVec 8)}
    {acts : BitVec 32 → SigAction} {mask pend : BitVec 64}
    {outBytes errBytes : List (BitVec 8)} {entries : FsPath → Option FsEntry}
    (hrun : s.status = .Running)
    (hva : UserVaMapped s.mem)
    (hrb : MachineRegs.ofState s = rb)
    (hfetch : Program.pureMem.fetchMem s.mem s.pc = some (.system false 0#16))
    (hcanRead : s.mem.canRead rb.x1 setBs.length = true)
    (hr8 : ∀ (i : Nat) (hi : i < setBs.length), s.mem.read8 (rb.x1 + BitVec.ofNat 64 i) = setBs[i])
    (hacts : s.sigActions = acts) (hmask : s.sigMask = mask) (hpend : s.sigPending = pend)
    (hout : ProcessOutcome.traceStreamBytes .stdout s.trace = outBytes)
    (herr : ProcessOutcome.traceStreamBytes .stderr s.trace = errBytes)
    (hent : s.fs.entries = entries)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hhow : ValidRtSigprocmaskHow (rb.x0.truncate 32))
    (hset_ne : rb.x1 ≠ 0#64) (hset_len : setBs.length = 8)
    (hold_case : rb.x2 = 0#64 ∨ (rb.x2 ≠ 0#64 ∧ s.mem.canWrite rb.x2 8 = true))
    (hsz : rb.x3 = 8#64)
    (hdeliv : (pend &&& ~~~evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs) = SIGABRT_BIT)
    (hdfl : (acts LINUX_SIGABRT).handler = SIG_DFL)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs }) :
    SafeRun onExit s := by
  have hcr8 : s.mem.canRead rb.x1 8 = true := by rwa [← hset_len]
  have hallR : s.mem.allPerm (·.r) rb.x1 8 = true := (Bool.and_eq_true _ _).mp hcr8 |>.1
  have hva_le1 : rb.x1.toNat + 8 ≤ USER_VA_LIMIT := va_bound_of_canRead hva (by decide) (by decide) hcr8
  have hlim_u64 : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
  have hbound1 : decide (rb.x1.toNat + 8 ≤ 2 ^ 64) = true := decide_eq_true (by omega)
  have hr64 : s.mem.read64 rb.x1 = word64OfBytesLE setBs 0 :=
    mem_read64_zero_eq_word64OfBytesLE s.mem rb.x1 setBs hset_len hr8
  have hx8 : s.readReg64 Reg.x8 = rb.x8 := by rw [← hrb]; rfl
  have hx0_32 : s.readReg32 Reg.x0 = rb.x0.truncate 32 := by
    have hx0 : s.readReg64 Reg.x0 = rb.x0 := by rw [← hrb]; rfl
    change (s.readReg64 Reg.x0).truncate 32 = _; rw [hx0]
  have hx1 : s.readReg64 Reg.x1 = rb.x1 := by rw [← hrb]; rfl
  have hx2 : s.readReg64 Reg.x2 = rb.x2 := by rw [← hrb]; rfl
  have hx3 : s.readReg64 Reg.x3 = 8#64 := by rw [← hsz, ← hrb]; rfl
  have hset_bne : (rb.x1 != 0#64) = true := bne_iff_ne.mpr hset_ne
  have hset_beq : (rb.x1 == 0#64) = false := beq_eq_false_iff_ne.mpr hset_ne
  have hhow_guard : (rb.x0.truncate 32 != 0#32 && rb.x0.truncate 32 != 1#32 &&
      rb.x0.truncate 32 != 2#32) = false := by
    rcases hhow with hh | hh | hh <;> (rw [hh]; rfl)
  let newMask := evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs
  have hnm_eq : ((if rb.x0.truncate 32 == 0#32 then mask ||| word64OfBytesLE setBs 0
      else if rb.x0.truncate 32 == 1#32 then mask &&& ~~~word64OfBytesLE setBs 0
      else word64OfBytesLE setBs 0) &&& ~~~SIG_UNBLOCKABLE_MASK) = newMask := rfl
  refine SafeRun.step hrun (step_pureMem_exists_of_running hrun) fun s' hstep => ?_
  obtain ⟨sRaw, sve', hsRaw, _, rfl⟩ := (step_pureMem_svc_iff hrun hfetch).mp hstep
  have hsRaw_eq : sRaw = execRtSigprocmask s := by
    have hd : Syscall.standard s sRaw ↔ sRaw = execRtSigprocmask s := by
      unfold Syscall.standard Syscall.dispatch
      rw [hx8, hnr]; rfl
    exact hd.mp hsRaw
  rw [hsRaw_eq]
  rcases hold_case with hold | ⟨hold_ne, hcw8⟩
  · let s2 := ((s.setSigMask newMask).writeReg64 Reg.x0 0#64).advancePC
    let s3 := s2.setSigPending (s2.sigPending &&& ~~~SIGABRT_MASK)
    have hexec : execRtSigprocmask s = s3.setStatus (.Signaled 6#7) := by
      unfold execRtSigprocmask AsmCore.execRtSigprocmask
      dsimp only
      dsimp only [CpuState.readReg32, CpuState.sigMask] at hx0_32 hmask
      rw [hx0_32, hx1, hx2, hold, hx3]
      have hdisp : ((s.os.setSigMask newMask).setSigPending (pend &&& ~~~SIGABRT_BIT) |>.getSigAction LINUX_SIGABRT).handler = SIG_DFL := by
        change (s.sigActions LINUX_SIGABRT).handler = SIG_DFL
        rw [hacts, hdfl]
      have hsp1 : (s.os.setSigMask newMask).sigPending = pend := hpend
      have hsm1 : (s.os.setSigMask newMask).sigMask = newMask := rfl
      have hdeliv' : pend &&& ~~~newMask = SIGABRT_BIT := hdeliv
      rw [hbound1, hr64, hmask]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hset_bne,
        Bool.not_true, Bool.and_false, hallR, hcr8, hhow_guard, hset_beq, hnm_eq,
        beq_self_eq_true, hsp1, hsm1, show SIGABRT_MASK = SIGABRT_BIT from rfl]
      rw [hdeliv', hdisp]
      have hpend_eq : s2.sigPending = pend := hpend
      dsimp only [s3]
      rw [hpend_eq]
      rfl
    have hwrap : wrapSvcState s (execRtSigprocmask s) = s3.setStatus (.Signaled 6#7) := by
      rw [hexec]
      exact wrapSvcState_eq_of_preserves_frozen (fun _ _ => rfl) rfl
    rw [hwrap]
    refine SafeRun.signaled rfl ?_
    show onExit (ProcessOutcome.ofSignal 6#7 { s3.setStatus (.Signaled 6#7) with sve := sve' })
    have htr3 : ({ s3.setStatus (.Signaled 6#7) with sve := sve' } : State).trace = s.trace := rfl
    have hfs3 : ({ s3.setStatus (.Signaled 6#7) with sve := sve' } : State).fs = s.fs := rfl
    simp only [ProcessOutcome.ofSignal, htr3, hfs3, hout, herr]
    exact hexit s.fs hent
  · have hva_le2 : rb.x2.toNat + 8 ≤ USER_VA_LIMIT := va_bound_of_canWrite hva (by decide) (by decide) hcw8
    have hbound2 : decide (rb.x2.toNat + 8 ≤ 2 ^ 64) = true := decide_eq_true (by omega)
    have hold_beq : (rb.x2 == 0#64) = false := beq_eq_false_iff_ne.mpr hold_ne
    let s1 := s.setSigMask newMask
    let s2 := ((s1.setMem (s.mem.writeBytes rb.x2 (leBytes64 mask))).writeReg64 Reg.x0 0#64).advancePC
    let s3 := s2.setSigPending (s2.sigPending &&& ~~~SIGABRT_MASK)
    have hexec : execRtSigprocmask s = s3.setStatus (.Signaled 6#7) := by
      unfold execRtSigprocmask AsmCore.execRtSigprocmask
      dsimp only
      dsimp only [CpuState.readReg32, CpuState.sigMask] at hx0_32 hmask
      rw [hx0_32, hx1, hx2, hx3]
      have hdisp : ((s.os.setSigMask newMask).setSigPending (pend &&& ~~~SIGABRT_BIT) |>.getSigAction LINUX_SIGABRT).handler = SIG_DFL := by
        change (s.sigActions LINUX_SIGABRT).handler = SIG_DFL
        rw [hacts, hdfl]
      have hsp1 : (s.os.setSigMask newMask).sigPending = pend := hpend
      have hsm1 : (s.os.setSigMask newMask).sigMask = newMask := rfl
      have hdeliv' : pend &&& ~~~newMask = SIGABRT_BIT := hdeliv
      rw [hbound1, hbound2, hr64, hmask]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hset_bne,
        Bool.not_true, Bool.and_false, Bool.or_false, hallR, hcr8, hhow_guard, hset_beq,
        hold_beq, hnm_eq, hcw8, hsp1, hsm1, show SIGABRT_MASK = SIGABRT_BIT from rfl]
      rw [hdeliv', hdisp]
      have hpend_eq : s2.sigPending = pend := hpend
      dsimp only [s3]
      rw [hpend_eq]
      rfl
    have hwrap : wrapSvcState s (execRtSigprocmask s) = s3.setStatus (.Signaled 6#7) := by
      rw [hexec]
      exact wrapSvcState_eq_of_preserves_frozen
        (fun a hf => writeBytes_preserves_frozen (by simp only [leBytes64, List.length_cons, List.length_nil]; exact hcw8) a hf) rfl
    rw [hwrap]
    refine SafeRun.signaled rfl ?_
    show onExit (ProcessOutcome.ofSignal 6#7 { s3.setStatus (.Signaled 6#7) with sve := sve' })
    have htr3 : ({ s3.setStatus (.Signaled 6#7) with sve := sve' } : State).trace = s.trace := rfl
    have hfs3 : ({ s3.setStatus (.Signaled 6#7) with sve := sve' } : State).fs = s.fs := rfl
    simp only [ProcessOutcome.ofSignal, htr3, hfs3, hout, herr]
    exact hexit s.fs hent

theorem step_sys_rt_sigprocmask_deliver_sigabrt {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dqSet dqFs : Iris.DFrac} {setBs : List (BitVec 8)}
    {acts : BitVec 32 → SigAction} {mask pend : BitVec 64}
    {outBytes errBytes : List (BitVec 8)} {entries : FsPath → Option FsEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hhow : ValidRtSigprocmaskHow (rb.x0.truncate 32))
    (hset_ne : rb.x1 ≠ 0#64)
    (hset_len : setBs.length = 8)
    (hold : rb.x2 = 0#64)
    (hsz : rb.x3 = 8#64)
    (hdeliv : (pend &&& ~~~evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs) = SIGABRT_BIT)
    (hdfl : (acts LINUX_SIGABRT).handler = SIG_DFL)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs }) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
      ownFrag (fragRegs rb) ∗
      ownFrag (fragPtsTo rb.x1 dqSet setBs) ∗
      ownFrag (fragSigActions acts) ∗
      ownFrag (fragSigMask mask) ∗
      ownFrag (fragSigPending pend) ∗
      ownFrag (fragStdout outBytes) ∗
      ownFrag (fragStderr errBytes) ∗
      ownFrag (fragFsEntries dqFs entries)) ⊢
      ExecAtRaw onExit pc := by
  apply execAtRaw_of_safeRun
  refine Iris.BI.forall_intro fun s => ?_
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  let tail := fragSigActions acts • (fragSigMask mask • (fragSigPending pend •
    (fragStdout outBytes • (fragStderr errBytes • fragFsEntries dqFs entries))))
  have hcomb :
      iprop(((ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
        ownFrag (fragRegs rb) ∗
        ownFrag (fragPtsTo rb.x1 dqSet setBs) ∗
        ownFrag (fragSigActions acts) ∗
        ownFrag (fragSigMask mask) ∗
        ownFrag (fragSigPending pend) ∗
        ownFrag (fragStdout outBytes) ∗
        ownFrag (fragStderr errBytes) ∗
        ownFrag (fragFsEntries dqFs entries)) ∗
        ⌜s.status = .Running ∧ s.pc = pc⌝) ∗ StateInterp s) ⊢
      iprop(⌜s.status = .Running ∧ s.pc = pc⌝ ∗
        (StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word) •
          (fragRegs rb • (fragPtsTo rb.x1 dqSet setBs • tail))))) := by
    simp only [tail, ownFrag_op]
    exact (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans
      (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_symm))
  refine hcomb.trans ?_
  refine pure_sep_elim_l fun ⟨hrun, hpc⟩ => ?_
  refine (stateInterp_ownFrag_rel_va s _).trans ?_
  refine (Iris.BI.pure_mono (PROP := Iris.UPred WorldUR) ?_).trans Iris.BIUpdate.intro
  rintro ⟨hva, hrel⟩
  have hr_code : MachineRelProp s (fragCodeAt pc (leBytes32 svc0Word)) :=
    machineRelProp_mono hrel ⟨_, rfl⟩
  have hrest1 := machineRelProp_mono hrel ⟨_, Iris.ORA.comm⟩
  have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrest1.1).2
  have hrest2 := machineRelProp_mono hrest1 ⟨_, Iris.ORA.comm⟩
  obtain ⟨_, hcanRead, _, hr8⟩ := canRead_and_readBytes_of_fragPtsTo hrest2
  obtain ⟨hacts, hmask, hpend, hout, herr, hent⟩ :=
    extract_sig_io_fs_tail (machineRelProp_mono hrest2 ⟨_, Iris.ORA.comm⟩)
  have hfetch : Program.pureMem.fetchMem s.mem s.pc = some (.system false 0#16) := by
    rw [hpc]
    exact fetchMem_of_fragCodeAt_word (bf := Iris.UORA.unit) halign decode_svc0Word (by
      rw [Iris.ORA.comm, Iris.UORA.unit_left_id]; exact hr_code)
  exact rt_sigprocmask_deliver_sigabrt_core hrun hva hrb hfetch hcanRead hr8
    hacts hmask hpend hout herr hent hnr hhow hset_ne hset_len (Or.inl hold) hsz hdeliv hdfl hexit

/-- `SYS_rt_sigprocmask` (`135`) with non-null writable `oldset` (`rb.x2 ≠ 0#64`,
    `ptsToUninit rb.x2 8`) unblocking a pending `SIGABRT` under `SIG_DFL` writes `leBytes64 mask`
    and terminates immediately with `.Signaled 6#7` (`exitCode = 134#64`, `signal = some 6`). -/
theorem step_sys_rt_sigprocmask_deliver_sigabrt_old {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dqSet dqFs : Iris.DFrac} {setBs : List (BitVec 8)}
    {acts : BitVec 32 → SigAction} {mask pend : BitVec 64}
    {outBytes errBytes : List (BitVec 8)} {entries : FsPath → Option FsEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hhow : ValidRtSigprocmaskHow (rb.x0.truncate 32))
    (hset_ne : rb.x1 ≠ 0#64)
    (hset_len : setBs.length = 8)
    (hold_ne : rb.x2 ≠ 0#64)
    (hsz : rb.x3 = 8#64)
    (hdeliv : (pend &&& ~~~evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs) = SIGABRT_BIT)
    (hdfl : (acts LINUX_SIGABRT).handler = SIG_DFL)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs }) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
      ownFrag (fragRegs rb) ∗
      ownFrag (fragPtsTo rb.x1 dqSet setBs) ∗
      ownFrag (fragPtsToUninit rb.x2 8) ∗
      ownFrag (fragSigActions acts) ∗
      ownFrag (fragSigMask mask) ∗
      ownFrag (fragSigPending pend) ∗
      ownFrag (fragStdout outBytes) ∗
      ownFrag (fragStderr errBytes) ∗
      ownFrag (fragFsEntries dqFs entries)) ⊢
      ExecAtRaw onExit pc := by
  apply execAtRaw_of_safeRun
  refine Iris.BI.forall_intro fun s => ?_
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  let tail := fragSigActions acts • (fragSigMask mask • (fragSigPending pend •
    (fragStdout outBytes • (fragStderr errBytes • fragFsEntries dqFs entries))))
  have hcomb :
      iprop(((ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
        ownFrag (fragRegs rb) ∗
        ownFrag (fragPtsTo rb.x1 dqSet setBs) ∗
        ownFrag (fragPtsToUninit rb.x2 8) ∗
        ownFrag (fragSigActions acts) ∗
        ownFrag (fragSigMask mask) ∗
        ownFrag (fragSigPending pend) ∗
        ownFrag (fragStdout outBytes) ∗
        ownFrag (fragStderr errBytes) ∗
        ownFrag (fragFsEntries dqFs entries)) ∗
        ⌜s.status = .Running ∧ s.pc = pc⌝) ∗ StateInterp s) ⊢
      iprop(⌜s.status = .Running ∧ s.pc = pc⌝ ∗
        (StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word) •
          (fragRegs rb • (fragPtsTo rb.x1 dqSet setBs • (fragPtsToUninit rb.x2 8 • tail)))))) := by
    simp only [tail, ownFrag_op]
    exact (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans
      (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_symm))
  refine hcomb.trans ?_
  refine pure_sep_elim_l fun ⟨hrun, hpc⟩ => ?_
  refine (stateInterp_ownFrag_rel_va s _).trans ?_
  refine (Iris.BI.pure_mono (PROP := Iris.UPred WorldUR) ?_).trans Iris.BIUpdate.intro
  rintro ⟨hva, hrel⟩
  have hr_code : MachineRelProp s (fragCodeAt pc (leBytes32 svc0Word)) :=
    machineRelProp_mono hrel ⟨_, rfl⟩
  have hrest1 := machineRelProp_mono hrel ⟨_, Iris.ORA.comm⟩
  have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrest1.1).2
  have hrest2 := machineRelProp_mono hrest1 ⟨_, Iris.ORA.comm⟩
  obtain ⟨_, hcanRead, _, hr8⟩ := canRead_and_readBytes_of_fragPtsTo hrest2
  have hrest2b := machineRelProp_mono hrest2 ⟨_, Iris.ORA.comm⟩
  obtain ⟨_, hcw8⟩ := canWrite_of_fragPtsToUninit hrest2b
  obtain ⟨hacts, hmask, hpend, hout, herr, hent⟩ :=
    extract_sig_io_fs_tail (machineRelProp_mono hrest2b ⟨_, Iris.ORA.comm⟩)
  have hfetch : Program.pureMem.fetchMem s.mem s.pc = some (.system false 0#16) := by
    rw [hpc]
    exact fetchMem_of_fragCodeAt_word (bf := Iris.UORA.unit) halign decode_svc0Word (by
      rw [Iris.ORA.comm, Iris.UORA.unit_left_id]; exact hr_code)
  exact rt_sigprocmask_deliver_sigabrt_core hrun hva hrb hfetch hcanRead hr8
    hacts hmask hpend hout herr hent hnr hhow hset_ne hset_len (Or.inr ⟨hold_ne, hcw8⟩) hsz hdeliv hdfl hexit

/-- `SYS_ioctl` (`29`) on an open `.localFile` descriptor (`fragFdOwn fd dq entry` for ANY `dq`)
    with a terminal-only command (`isTtyOnlyIoctl (rb.x1.truncate 32) = true`)
    returns `-ENOTTY` in `X0` without modifying memory or descriptors. -/
theorem step_sys_ioctl_file {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {dq : Iris.DFrac} {entry : FdEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_IOCTL)
    (hnonneg : (rb.x0.truncate 32).slt 0#32 = false)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hkind : entry.kind = .localFile)
    (hcmd : isTtyOnlyIoctl (rb.x1.truncate 32) = true := by decide) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd dq entry)) ∗
      ((ownFrag (fragRegs { rb with x0 := -ENOTTY }) ∗ ownFrag (fragFdOwn fd dq entry)) -∗
        ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc := by
  have h := step_exec_det_svc_raw (onExit := onExit) (pc := pc)
    (P := iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd dq entry)))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗
      (ownFrag (fragRegs { rb with x0 := -ENOTTY }) ∗ ownFrag (fragFdOwn fd dq entry))))
    halign ?_
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_eq_elim)).trans h
  · intro s hrun hpc
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd dq entry))) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb • fragFdOwn fd dq entry)) := by
      rw [ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_rel s _)).trans ?_
    refine pure_sep_elim_l fun hrel0 => ?_
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hr_fd : MachineRelProp s (fragFdOwn fd dq entry) :=
      machineRelProp_mono hrel0 ⟨_, Iris.ORA.comm⟩
    have hsfd : s.fs.fds fd = some entry := by
      by_cases h0 : (fd == 0#64) = true
      · exfalso
        have hf0 : (fragFdOwn fd dq entry).fds 0#64 = some (.discard, badAgreeFd) := by
          simp [fragFdOwn, h0]
        exact (hr_fd.2.2.2.2.2.2.2.1 0#64 _ hf0).1 rfl
      · have hf1 : (fragFdOwn fd dq entry).fds fd = some (dq, Iris.toAgree ⟨entry⟩) := by
          simp [fragFdOwn, h0]
        obtain ⟨_, _, e0, he0, hs0⟩ := hr_fd.2.2.2.2.2.2.2.1 fd _ hf1
        have heq : (⟨entry⟩ : DiscreteVal FdEntry) = ⟨e0⟩ :=
          Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) he0)
        cases heq; exact hs0
    have hx8 : s.readReg64 Reg.x8 = rb.x8 := by rw [← hrb]; rfl
    have hx0_32 : s.readReg32 Reg.x0 = rb.x0.truncate 32 := by
      have hx0 : s.readReg64 Reg.x0 = rb.x0 := by rw [← hrb]; rfl
      change (s.readReg64 Reg.x0).truncate 32 = _; rw [hx0]
    have hx1_32 : s.readReg32 Reg.x1 = rb.x1.truncate 32 := by
      have hx1 : s.readReg64 Reg.x1 = rb.x1 := by rw [← hrb]; rfl
      change (s.readReg64 Reg.x1).truncate 32 = _; rw [hx1]
    have hnot_fioclex : (rb.x1.truncate 32 == FIOCLEX_W32) = false :=
      Bool.eq_false_iff.mpr fun h => by rw [eq_of_beq h] at hcmd; cases hcmd
    have hnot_fionclex : (rb.x1.truncate 32 == FIONCLEX_W32) = false :=
      Bool.eq_false_iff.mpr fun h => by rw [eq_of_beq h] at hcmd; cases hcmd
    have hnot_fionread : (rb.x1.truncate 32 == FIONREAD_W32) = false :=
      Bool.eq_false_iff.mpr fun h => by rw [eq_of_beq h] at hcmd; cases hcmd
    let s_post := (s.writeReg64 Reg.x0 (-ENOTTY)).advancePC
    have hdet : ∀ sRaw, Syscall.standard s sRaw → wrapSvcState s sRaw = s_post := by
      intro sRaw hsRaw
      have hd : Syscall.standard s sRaw ↔ sRaw = execIoctl s := by
        unfold Syscall.standard Syscall.dispatch
        rw [hx8, hnr]; rfl
      have hsRaw_eq : sRaw = s_post := by
        rw [hd.mp hsRaw]
        unfold execIoctl AsmCore.execIoctl
        dsimp only
        dsimp only [CpuState.readReg32, CpuState.fs] at hx0_32 hx1_32 hsfd
        rw [hx0_32, hx1_32]
        rw [hnonneg, hfd, hsfd]
        dsimp only
        rw [hkind, hnot_fioclex, hnot_fionclex, hnot_fionread, hcmd]
        rfl
      rw [hsRaw_eq]
      exact wrapSvcState_eq_of_preserves_frozen (fun _ _ => rfl) rfl
    refine Iris.BI.exists_intro_trans s_post (pure_sep_intro_l hdet ?_)
    refine (stateInterp_ownFrag_bupd_update (s := s) (s' := s_post)
      (b := fragRegs rb • fragFdOwn fd dq entry)
      (b' := fragRegs { rb with x0 := -ENOTTY } • fragFdOwn fd dq entry) (fun bf hrel => by
        rw [← Iris.ORA.assoc] at hrel ⊢
        refine machineRelProp_update_regs (s := s) (s' := s_post) ?_ rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl rfl rfl rfl hrel rfl rfl
        simp only [s_post, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64, hrb]; rfl)
      (fun h => h)
      (fun h => h)).trans ?_
    rw [ownFrag_op]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
    refine pure_sep_intro_l ⟨hrun, by simp [s_post, CpuState.advancePC, CpuState.writeReg64, hpc]⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

private theorem countP_set_true_of_mem {l : List Nat} (hnd : l.Nodup) {p q : Nat → Bool}
    {i0 : Nat} (hmem : i0 ∈ l) (hp0 : p i0 = false) (hq0 : q i0 = true)
    (heq : ∀ i ∈ l, i ≠ i0 → q i = p i) :
    l.countP q = l.countP p + 1 := by
  induction l with
  | nil => nomatch hmem
  | cons a rest ih =>
    obtain ⟨ha_not_mem, hnd_rest⟩ := List.nodup_cons.mp hnd
    by_cases hai : a = i0
    · subst hai
      have hrest_eq : rest.countP q = rest.countP p :=
        List.countP_congr fun i hi => by
          have hne : i ≠ a := fun h => ha_not_mem (h ▸ hi)
          rw [heq i (List.mem_cons_of_mem _ hi) hne]
      simp [hp0, hq0, hrest_eq]
    · have hmem_rest : i0 ∈ rest := by
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact absurd rfl hai
        · exact hr
      have hqa : q a = p a := heq a (List.mem_cons_self ..) hai
      have hih := ih hnd_rest hmem_rest (fun i hi hne => heq i (List.mem_cons_of_mem _ hi) hne)
      simp only [List.countP_cons, hqa, hih]
      omega

/-- `SYS_close` (`57`) on an exclusive open dynamic descriptor `fragFdOwn fd (.own 1) entry`
    (`3 ≤ fd.toNat ∧ fd.toNat < 1024`, `entry.kind = .localFile ∨ entry.kind = .localDir`)
    closes the descriptor, restores `fragFdCredit 1`, and returns `0` in `X0`. -/
private theorem freeDynamicFds_setFd_none (fs : FsState) (fd : BitVec 64) (entry : FdEntry)
    (hrange : 3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds)
    (hsfd : fs.fds fd = some entry) :
    freeDynamicFds (fs.setFd fd none) = freeDynamicFds fs + 1 := by
  unfold freeDynamicFds
  have hi0 : BitVec.ofNat 64 (fd.toNat - 3 + 3) = fd := by
    have hadd : fd.toNat - 3 + 3 = fd.toNat := by omega
    rw [hadd, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine countP_set_true_of_mem (l := List.range (FsState.maxOpenFds - 3))
    List.nodup_range (i0 := fd.toNat - 3)
    (List.mem_range.mpr (by unfold FsState.maxOpenFds at hrange ⊢; omega))
    ?_ ?_ ?_
  · rw [hi0, hsfd]; rfl
  · change ((if (BitVec.ofNat 64 (fd.toNat - 3 + 3) == fd) = true then none else fs.fds _) == none) = true
    rw [hi0, beq_self_eq_true]; rfl
  · intro i hi hne
    have hlt : i < FsState.maxOpenFds - 3 := List.mem_range.mp hi
    have hne_bv : (BitVec.ofNat 64 (i + 3) == fd) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro heq
      have hval : (BitVec.ofNat 64 (i + 3)).toNat = fd.toNat := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat] at hval
      unfold FsState.maxOpenFds at hlt hrange
      omega
    change ((if (BitVec.ofNat 64 (i + 3) == fd) = true then none else fs.fds _) == none) = _
    simp only [hne_bv, Bool.false_eq_true, ↓reduceIte]

theorem step_sys_close {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {entry : FdEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLOSE)
    (hnonneg : (rb.x0.truncate 32).slt 0#32 = false)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hrange : 3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds)
    (hkind : entry.kind = .localFile ∨ entry.kind = .localDir) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd (.own 1) entry)) ∗
      ((ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragFdCredit 1)) -∗
        ExecAtRaw onExit (pc + 4#64))) ⊢
      ExecAtRaw onExit pc := by
  have h := step_exec_det_svc_raw (onExit := onExit) (pc := pc)
    (P := iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd (.own 1) entry)))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗
      (ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragFdCredit 1))))
    halign ?_
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_eq_elim)).trans h
  · intro s hrun hpc
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd (.own 1) entry))) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb • fragFdOwn fd (.own 1) entry)) := by
      rw [ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_rel s _)).trans ?_
    refine pure_sep_elim_l fun hrel0 => ?_
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hr_fd : MachineRelProp s (fragFdOwn fd (.own 1) entry) :=
      machineRelProp_mono hrel0 ⟨_, Iris.ORA.comm⟩
    have hfd_ne0_prop : fd ≠ 0#64 := fun heq => by
      have h0 : fd.toNat = 0 := congrArg BitVec.toNat heq; omega
    have hfd_ne0 : (fd == 0#64) = false := beq_eq_false_iff_ne.mpr hfd_ne0_prop
    have hfrag_fd : (fragFdOwn fd (.own 1) entry).fds fd =
        some (.own 1, Iris.toAgree ⟨entry⟩) := by
      change (if (fd == 0#64) = true then _ else if (fd == fd) = true then _ else _) = _
      simp only [hfd_ne0, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    have hsfd : s.fs.fds fd = some entry := by
      obtain ⟨_, _, e0, he0, hs0⟩ := hr_fd.2.2.2.2.2.2.2.1 fd _ hfrag_fd
      have heq : (⟨entry⟩ : DiscreteVal FdEntry) = ⟨e0⟩ :=
        Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) he0)
      cases heq; exact hs0
    have hx8 : s.readReg64 Reg.x8 = rb.x8 := by rw [← hrb]; rfl
    have hx0_32 : s.readReg32 Reg.x0 = rb.x0.truncate 32 := by
      have hx0 : s.readReg64 Reg.x0 = rb.x0 := by rw [← hrb]; rfl
      change (s.readReg64 Reg.x0).truncate 32 = _; rw [hx0]
    let s_post := ((s.setFs (s.fs.setFd fd none)).writeReg64 Reg.x0 0#64).advancePC
    have hdet : ∀ sRaw, Syscall.standard s sRaw → wrapSvcState s sRaw = s_post := by
      intro sRaw hsRaw
      have hd : Syscall.standard s sRaw ↔ sRaw = execClose s := by
        unfold Syscall.standard Syscall.dispatch
        rw [hx8, hnr]; rfl
      have hsRaw_eq : sRaw = s_post := by
        rw [hd.mp hsRaw]
        unfold execClose AsmCore.execClose
        dsimp only
        dsimp only [CpuState.readReg32, CpuState.fs] at hx0_32 hsfd
        rw [hx0_32]
        rw [hnonneg, hfd, hsfd]
        dsimp only
        rcases hkind with hk | hk <;> (rw [hk]; rfl)
      rw [hsRaw_eq]
      exact wrapSvcState_eq_of_preserves_frozen (fun _ _ => rfl) rfl
    refine Iris.BI.exists_intro_trans s_post (pure_sep_intro_l hdet ?_)
    refine (stateInterp_ownFrag_bupd_update (s := s) (s' := s_post)
      (b := fragRegs rb • fragFdOwn fd (.own 1) entry)
      (b' := fragRegs { rb with x0 := 0#64 } • fragFdCredit 1) (fun bf hrel => by
        rcases hrel with ⟨hr_r, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, hr_f, hr_fc, hr_si, hr_so, hr_se, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
        obtain ⟨hbf_r, _⟩ := exclOptRel_op_some_frame_none
          (show ExclOptRel (fun r => MachineRegs.ofState s = r) ((fragRegs rb).regs • bf.regs) from hr_r)
        have hbf_fd_none : bf.fds fd = none := by
          cases hbff : bf.fds fd with
          | none => rfl
          | some p2 =>
            rcases p2 with ⟨dq2, ag2⟩
            have hl : ((fragRegs rb • fragFdOwn fd (.own 1) entry) • bf).fds fd =
                some (Iris.DFrac.own 1 • dq2, Iris.ORA.op (Iris.toAgree ⟨entry⟩) ag2) := by
              change (fragFdOwn fd (.own 1) entry).fds fd • bf.fds fd = _
              rw [hfrag_fd, hbff]; rfl
            obtain ⟨_, hdq_op, _⟩ := hr_f fd _ hl
            exact False.elim (Iris.DFrac.own_whole_exclusive.exclusive0_l dq2 hdq_op.validN)
        have hfd_ne1 : (1#64 : BitVec 64) ≠ fd := fun h => by subst h; simp at hrange
        have hfd_ne2 : (2#64 : BitVec 64) ≠ fd := fun h => by subst h; simp at hrange
        have hfd1_eq : (s.fs.setFd fd none).fds 1#64 = s.fs.fds 1#64 := by
          simp only [FsState.setFd, beq_eq_false_iff_ne.mpr hfd_ne1, Bool.false_eq_true, ↓reduceIte]
        have hfd2_eq : (s.fs.setFd fd none).fds 2#64 = s.fs.fds 2#64 := by
          simp only [FsState.setFd, beq_eq_false_iff_ne.mpr hfd_ne2, Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, ?_, ?_, ?_, ?_, ?_, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
        · show ExclOptRel (fun r => MachineRegs.ofState s_post = r)
            ((fragRegs { rb with x0 := 0#64 }).regs • bf.regs)
          rw [hbf_r]
          show MachineRegs.ofState s_post = { rb with x0 := 0#64 }
          simp only [s_post, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64]
          have hfs_r : MachineRegs.ofState (s.setFs (s.fs.setFd fd none)) = MachineRegs.ofState s := rfl
          rw [hfs_r, hrb]; rfl
        · intro k x hk_x
          have hne_k : k ≠ fd := fun h => by
            subst h; change bf.fds k = some x at hk_x; rw [hbf_fd_none] at hk_x; cases hk_x
          have hprev : ((fragRegs rb • fragFdOwn fd (.own 1) entry) • bf).fds k = some x := by
            change (fragFdOwn fd (.own 1) entry).fds k • bf.fds k = some x
            have hown_none : (fragFdOwn fd (.own 1) entry).fds k = none := by
              change (if (fd == 0#64) = true then _ else if (k == fd) = true then _ else _) = none
              simp only [hfd_ne0, beq_eq_false_iff_ne.mpr hne_k, Bool.false_eq_true, ↓reduceIte]
            rw [hown_none]; exact hk_x
          obtain ⟨hne0, hdq_x, e0, hag_x, hs0⟩ := hr_f k x hprev
          refine ⟨hne0, hdq_x, e0, hag_x, ?_⟩
          change (if (k == fd) = true then none else s.fs.fds k) = some e0
          simp only [beq_eq_false_iff_ne.mpr hne_k, Bool.false_eq_true, ↓reduceIte]
          exact hs0
        · show 1 + bf.fdCredit.val ≤ freeDynamicFds (s.fs.setFd fd none)
          have hbf_fc : bf.fdCredit.val ≤ freeDynamicFds s.fs := by
            change 0 + bf.fdCredit.val ≤ freeDynamicFds s.fs at hr_fc; omega
          have hinc := freeDynamicFds_setFd_none s.fs fd entry hrange hsfd
          omega
        · show ExclOptRel (StdinViewRel s_post.os bf.stdout) bf.stdin
          change ExclOptRel (StdinViewRel s.os bf.stdout) bf.stdin at hr_si
          cases hsi : bf.stdin with
          | none => trivial
          | some z =>
            rw [hsi] at hr_si
            cases z with
            | invalid => exact hr_si
            | excl v =>
              rcases v with ⟨v⟩
              cases v with
              | batch _ =>
                obtain ⟨hnoCh, hstd0, pos, h0, hposEq, hq, hdp⟩ := hr_si
                refine ⟨hnoCh, hstd0, pos, ?_, hposEq, hq, hdp⟩
                change (if ((0#64 : BitVec 64) == fd) = true then none else s.fs.fds 0#64) = _
                simp only [beq_eq_false_iff_ne.mpr hfd_ne0_prop.symm, Bool.false_eq_true, ↓reduceIte]
                exact h0
              | interactive _ _ _ _ _ _ _ =>
                obtain ⟨hk1, hk2, hk3, hcl, h0, h0_cl, h1, h1_cl, h2, h2_cl, hpos, hplen, hdp, hq⟩ := hr_si
                refine ⟨hk1, hk2, hk3, hcl,
                  (fun ho => by
                    obtain ⟨off0, hoff0, hget0⟩ := h0 ho
                    exact ⟨off0, hoff0, by
                      change (if ((0#64 : BitVec 64) == fd) = true then none else s.fs.fds 0#64) = _
                      simp only [beq_eq_false_iff_ne.mpr hfd_ne0_prop.symm, Bool.false_eq_true, ↓reduceIte]
                      exact hget0⟩),
                  (fun hcl0 => by
                    change (if ((0#64 : BitVec 64) == fd) = true then none else s.fs.fds 0#64) = _
                    simp only [beq_eq_false_iff_ne.mpr hfd_ne0_prop.symm, Bool.false_eq_true, ↓reduceIte]
                    exact h0_cl hcl0),
                  (fun ho1 => hfd1_eq.symm ▸ h1 ho1),
                  (fun hc1 => hfd1_eq.symm ▸ h1_cl hc1),
                  (fun ho2 => hfd2_eq.symm ▸ h2 ho2),
                  (fun hc2 => hfd2_eq.symm ▸ h2_cl hc2),
                  hpos, hplen, hdp, hq⟩
        · show ExclOptRel (StdoutViewRel s_post.os bf.stderr) bf.stdout
          change ExclOptRel (StdoutViewRel s.os bf.stderr) bf.stdout at hr_so
          cases hso : bf.stdout with
          | none => trivial
          | some z =>
            rw [hso] at hr_so
            cases z with
            | invalid => exact hr_so
            | excl v =>
              rcases v with ⟨v⟩
              cases v with
              | channel _ => exact hr_so
              | batch _ => exact ⟨hr_so.1, hfd1_eq.symm ▸ hr_so.2.1, hr_so.2.2⟩
        · show ExclOptRel (StderrViewRel s_post.os) bf.stderr
          change ExclOptRel (StderrViewRel s.os) bf.stderr at hr_se
          cases hse : bf.stderr with
          | none => trivial
          | some z =>
            rw [hse] at hr_se
            cases z with
            | invalid => exact hr_se
            | excl v =>
              rcases v with ⟨v⟩
              cases v with
              | inChannel => trivial
              | batch _ => exact ⟨hr_se.1, hfd2_eq.symm ▸ hr_se.2.1, hr_se.2.2⟩)
      (fun h => h)
      (fun h => h)).trans ?_
    rw [ownFrag_op]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
    refine pure_sep_intro_l ⟨hrun, congrArg (· + 4#64) hpc⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)



/-! ## Initial-World Memory Pool, `MachineViewRel` Initialization, & Process Adequacy -/

def memPoolFrag (m : Memory) (dom : BitVec 64 → Bool) : MachineFrag where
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

abbrev rangeDom (addr : BitVec 64) (len : Nat) : BitVec 64 → Bool :=
  rangeDomCore addr len

theorem memPoolFrag_false (m : Memory) :
    memPoolFrag m (fun _ => false) = Iris.UORA.unit :=
  memPoolFragCore_false m

theorem memPoolFrag_disjoint (m : Memory) {dom1 dom2 : BitVec 64 → Bool}
    (hdisj : ∀ a, !(dom1 a && dom2 a) = true) :
    memPoolFrag m (fun a => dom1 a || dom2 a) = memPoolFrag m dom1 • memPoolFrag m dom2 :=
  memPoolFragCore_disjoint m hdisj

theorem memPoolFrag_carve (m : Memory) {dom sub : BitVec 64 → Bool}
    (hsub : ∀ a, sub a = true → dom a = true) :
    memPoolFrag m dom = memPoolFrag m sub • memPoolFrag m (fun a => dom a && !sub a) :=
  memPoolFragCore_carve m hsub

theorem memPoolFrag_range_rx (m : Memory) (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64)
    (hrx : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.rx ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    memPoolFrag m (rangeDom addr bs.length) =
      fragCodeAt addr bs • fragPtsTo addr .discard bs :=
  memPoolFragCore_range_rx m addr bs hlen hrx

theorem memPoolFrag_range_ro (m : Memory) (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64)
    (hro : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.ro ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    memPoolFrag m (rangeDom addr bs.length) = fragPtsTo addr .discard bs :=
  memPoolFragCore_range_ro m addr bs hlen hro

theorem memPoolFrag_range_rw (m : Memory) (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64)
    (hrw : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.rw ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    memPoolFrag m (rangeDom addr bs.length) = fragPtsTo addr (.own 1) bs :=
  memPoolFragCore_range_rw m addr bs hlen hrw

theorem adequacy_safeRunOr_raw {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {s0 : State} {entryPc : BitVec 64} {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelProp s0 f0)
    (hexec : iprop(ownFrag f0 ∗ ownStopAllowed onStop) ⊢ ExecAtRaw onExit entryPc)
    (hsig : SigStateInv s0 := by decide) :
    SafeRunOr onExit onStop s0 :=
  adequacy_safeRunOr_raw_core arm64ModelArch hrun hpc hva hrel hexec hsig

theorem adequacy_safeRun_raw {onExit : ProcessOutcome → Prop} {s0 : State} {entryPc : BitVec 64}
    {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelProp s0 f0)
    (hexec : ownFrag f0 ⊢ ExecAtRaw onExit entryPc)
    (hsig : SigStateInv s0 := by decide) :
    SafeRun onExit s0 :=
  adequacy_safeRun_raw_core arm64ModelArch hrun hpc hva hrel hexec hsig

theorem processRunsTo_mono_oom {prog : Program} {s0 : State} {post : ProcessOutcome → Prop}
    {oom : State → Prop} {tracePost : ProcessOutcome → List Effect → Prop}
    (h : ProcessRunsTo prog s0 post (fun _ => False) tracePost) :
    ProcessRunsTo prog s0 post oom tracePost :=
  processRunsTo_mono_oom_core arm64MachineOpLaws h

theorem adequacy_processRunsTo_or_stop_raw {onExit : ProcessOutcome → Prop}
    {onStop : State → Prop} {oom : State → Prop} {s0 : State} {entryPc : BitVec 64}
    {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelProp s0 f0)
    (hexec : iprop(ownFrag f0 ∗ ownStopAllowed onStop) ⊢ ExecAtRaw onExit entryPc)
    (hsig : SigStateInv s0 := by decide) :
    ProcessRunsTo Program.pureMem s0 onExit oom ∨
      (∃ u, Steps Program.pureMem s0 u ∧ u.status = .Running ∧ onStop u) :=
  adequacy_processRunsTo_or_stop_raw_core arm64ModelArch hrun hpc hva hrel hexec hsig

theorem adequacy_processPartialRunsTo_or_stop_raw {onExit : ProcessOutcome → Prop}
    {onStop : State → Prop} {oom : State → Prop} {s0 : State} {entryPc : BitVec 64}
    {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelProp s0 f0)
    (hexec : iprop(ownFrag f0 ∗ ownStopAllowed onStop) ⊢ ExecAtRaw onExit entryPc)
    (hstop_part : ∀ u, u.status = .Running → onStop u →
      ProcessPartialRunsTo Program.pureMem u onExit oom)
    (hsig : SigStateInv s0 := by decide) :
    ProcessPartialRunsTo Program.pureMem s0 onExit oom :=
  adequacy_processPartialRunsTo_or_stop_raw_core arm64ModelArch hrun hpc hva hrel hexec hstop_part hsig

theorem adequacy_processRunsTo_raw {onExit : ProcessOutcome → Prop}
    {oom : State → Prop} {s0 : State} {entryPc : BitVec 64} {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelProp s0 f0)
    (hexec : ownFrag f0 ⊢ ExecAtRaw onExit entryPc)
    (hsig : SigStateInv s0 := by decide) :
    ProcessRunsTo Program.pureMem s0 onExit oom :=
  adequacy_processRunsTo_raw_core arm64ModelArch hrun hpc hva hrel hexec hsig

/-- Core OOM-tolerant adequacy theorem for `ExecAtRaw`: initializes the world with
    `allowOom = true` and persistent `ownFrag fragOomAllowed`, deriving
    `SafeRunOom onExit s0` directly without shifting `physMemAvail`. -/
theorem adequacy_safeRunOom_raw {onExit : ProcessOutcome → Prop}
    {s0 : State} {entryPc : BitVec 64} {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelPropOom true s0 f0)
    (hexec : iprop(ownFrag fragOomAllowed ∗ ownFrag f0) ⊢ ExecAtRaw onExit entryPc)
    (hsig : SigStateInv s0 := by decide) :
    SafeRunOom onExit s0 :=
  adequacy_safeRunOom_raw_core arm64ModelArch hrun hpc hva hrel hexec hsig

/-- Direct OOM-tolerant process-level adequacy (`ProcessRunsTo Program.pureMem s0 onExit (fun _ => True)`)
    requiring zero `physMemAvail` shifting and supporting arbitrary initial physical memory. -/
theorem adequacy_processRunsTo_oom_raw {onExit : ProcessOutcome → Prop}
    {s0 : State} {entryPc : BitVec 64} {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelPropOom true s0 f0)
    (hexec : iprop(ownFrag fragOomAllowed ∗ ownFrag f0) ⊢ ExecAtRaw onExit entryPc)
    (hsig : SigStateInv s0 := by decide) :
    ProcessRunsTo Program.pureMem s0 onExit (fun _ => True) :=
  adequacy_processRunsTo_oom_raw_core arm64ModelArch hrun hpc hva hrel hexec hsig

/-- Core OOM-tolerant trace-stop adequacy theorem for `ExecAtRaw`: initializes the world
    with `allowOom = true`, persistent `ownFrag fragOomAllowed`, and `ownStopAllowed onStop`,
    deriving `SafeRunTraceOomCore` with an arbitrary stop predicate `onStop`. -/
theorem adequacy_safeRunTraceOom_raw {onExit : ProcessOutcome → Prop}
    {onStop : State → Prop} {s0 : State} {entryPc : BitVec 64} {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelPropOom true s0 f0)
    (hexec : iprop(ownFrag fragOomAllowed ∗ ownFrag f0 ∗ ownStopAllowed onStop) ⊢
      ExecAtRaw onExit entryPc)
    (hsig : SigStateInv s0 := by decide) :
    SafeRunTraceOomCore (fun u : State => u.status) (fun u : State => u.os)
      (Step Program.pureMem) onExit
      (oomRelaxStopCore (fun u : State => u.status) (fun u : State => u.os)
        (Step Program.pureMem) onExit (fun _ u => onStop u))
      [s0] s0 :=
  adequacy_safeRunTraceOom_raw_core arm64ModelArch hrun hpc hva hrel hexec hsig

/-- Direct OOM-tolerant partial process adequacy (`ProcessPartialRunsTo Program.pureMem s0
    onExit (fun _ => True)`) supporting simultaneous `ownFrag fragOomAllowed` and
    `ownStopAllowed onStop`. -/
theorem adequacy_processPartialRunsTo_oom_or_stop_raw {onExit : ProcessOutcome → Prop}
    {onStop : State → Prop} {s0 : State} {entryPc : BitVec 64} {f0 : MachineFrag}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelPropOom true s0 f0)
    (hexec : iprop(ownFrag fragOomAllowed ∗ ownFrag f0 ∗ ownStopAllowed onStop) ⊢
      ExecAtRaw onExit entryPc)
    (hstop_part : ∀ u, u.status = .Running → onStop u →
      ProcessPartialRunsTo Program.pureMem u onExit (fun _ => True))
    (hsig : SigStateInv s0 := by decide) :
    ProcessPartialRunsTo Program.pureMem s0 onExit (fun _ => True) :=
  adequacy_processPartialRunsTo_oom_or_stop_raw_core arm64ModelArch hrun hpc hva hrel hexec
    hstop_part hsig

theorem memPoolFrag_dataCellRel (m : Memory) (a : BitVec 64) (c : DataCellUR)
    (hc : (memPoolFrag m (fun _ => true)).dataMem a = some c) :
    DataCellRel m a c :=
  memPoolFragCore_dataCellRel (Regs := MachineRegs) m a c hc

theorem memPoolFrag_codeMem_rel (m : Memory) (a : BitVec 64) (ag : CodeCellUR)
    (hc : (memPoolFrag m (fun _ => true)).codeMem a = some ag) :
    ∃ b : BitVec 8, ag = Iris.toAgree ⟨b⟩ ∧ m.perm a = some Perm.rx ∧
      m.isLazyFree a = false ∧ m.read8 a = b :=
  memPoolFragCore_codeMem_rel (Regs := MachineRegs) m a ag hc

local infixr:65 " ⊙ " => Iris.ORA.op

noncomputable abbrev stateBaseFragStructAt (g : VaGranularity) (s : State) : MachineFrag :=
  stateBaseFragStructAtCore arm64LinuxCpuView g s

noncomputable abbrev stateBaseFragStruct (s : State) : MachineFrag :=
  stateBaseFragStructAt .gib64 s

noncomputable def stateBaseFragAt (g : VaGranularity) (s : State) : MachineFrag :=
  fragRegs (MachineRegs.ofState s) ⊙
  fragTpidr (.own 1) s.tpidrEl0 ⊙
  fragBrk s.brkStart s.brk ⊙
  fragPhysMem s.physMemAvail ⊙
  fragFdCredit (freeDynamicFds s.fs) ⊙
  fragVaSlotsAt g (freeVaSlotsAt g s.mem) ⊙
  fragSigActions s.sigActions ⊙
  fragSigAltStack s.sigAltStack ⊙
  fragSigMask s.sigMask ⊙
  fragSigPending s.sigPending ⊙
  fragStdout (ProcessOutcome.traceStreamBytes .stdout s.trace) ⊙
  fragStderr (ProcessOutcome.traceStreamBytes .stderr s.trace) ⊙
  fragFsEntries (.own 1) s.fs.entries ⊙
  memPoolFrag s.mem (fun _ => true)

noncomputable abbrev stateBaseFrag (s : State) : MachineFrag :=
  stateBaseFragAt .gib64 s

theorem stateBaseFragAt_eq_struct (g : VaGranularity) (s : State) :
    stateBaseFragAt g s = stateBaseFragStructAt g s :=
  stateBaseFragAtCore_eq_struct arm64LinuxCpuView g s

theorem stateBaseFrag_eq_struct (s : State) :
    stateBaseFrag s = stateBaseFragStruct s :=
  stateBaseFragAt_eq_struct .gib64 s

theorem machineRelProp_stateBaseFragAt (g : VaGranularity) (s : State)
    (hstd : s.fs.stdioClosed = 0#3 := by rfl)
    (hfd1 : ∃ d, s.fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩)
    (hfd2 : ∃ d, s.fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩) :
    MachineRelProp s (stateBaseFragAt g s) :=
  machineRelPropCore_stateBaseFragAt arm64LinuxCpuView g s hstd hfd1 hfd2

theorem machineRelProp_stateBaseFrag (s : State)
    (hstd : s.fs.stdioClosed = 0#3 := by rfl)
    (hfd1 : ∃ d, s.fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩)
    (hfd2 : ∃ d, s.fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩) :
    MachineRelProp s (stateBaseFrag s) :=
  machineRelProp_stateBaseFragAt .gib64 s hstd hfd1 hfd2

theorem initFsState_fds (inputs : ProcessInputs) (k : BitVec 64) :
    (initFsState inputs).fds k =
      if k == 2#64 then some stdioOutFd
      else if k == 1#64 then some stdioOutFd
      else if k == 0#64 then some (stdioStdinFd 0)
      else none :=
  initFsState_fds_core inputs k

theorem freeDynamicFds_initFsState (inputs : ProcessInputs) :
    freeDynamicFds (initFsState inputs) = FsState.maxOpenFds - 3 :=
  freeDynamicFds_initFsState_core inputs

noncomputable abbrev fullStateFragStructAt (g : VaGranularity) (s : State) : MachineFrag :=
  fullStateFragStructAtCore arm64LinuxCpuView g s

noncomputable abbrev fullStateFragStruct (s : State) : MachineFrag :=
  fullStateFragStructAt .gib64 s

noncomputable def fullStateFragAt (g : VaGranularity) (s : State) : MachineFrag :=
  fragStdin s.fs.stdin ⊙
  fragFdOwn 1#64 (.own 1) stdioOutFd ⊙
  fragFdOwn 2#64 (.own 1) stdioOutFd ⊙
  stateBaseFragAt g s

noncomputable abbrev fullStateFrag (s : State) : MachineFrag :=
  fullStateFragAt .gib64 s

theorem fullStateFragAt_eq_struct (g : VaGranularity) (s : State) :
    fullStateFragAt g s = fullStateFragStructAt g s :=
  fullStateFragAtCore_eq_struct arm64LinuxCpuView g s

theorem fullStateFrag_eq_struct (s : State) :
    fullStateFrag s = fullStateFragStruct s :=
  fullStateFragAt_eq_struct .gib64 s

theorem machineRelProp_fullStateFragAt (g : VaGranularity) {s : State}
    (hfd0 : s.fs.fds 0#64 = some (stdioStdinFd 0))
    (hfd1 : s.fs.fds 1#64 = some stdioOutFd)
    (hfd2 : s.fs.fds 2#64 = some stdioOutFd)
    (hstd : s.fs.stdioClosed = 0#3 := by rfl)
    (hpos : s.fs.stdinPos = 0 := by rfl)
    (hq : s.fs.stdinQueue = [] := by rfl) :
    MachineRelProp s (fullStateFragAt g s) :=
  machineRelPropCore_fullStateFragAt arm64LinuxCpuView g hfd0 hfd1 hfd2 hstd hpos hq

theorem machineRelProp_fullStateFrag {s : State}
    (hfd0 : s.fs.fds 0#64 = some (stdioStdinFd 0))
    (hfd1 : s.fs.fds 1#64 = some stdioOutFd)
    (hfd2 : s.fs.fds 2#64 = some stdioOutFd)
    (hstd : s.fs.stdioClosed = 0#3 := by rfl)
    (hpos : s.fs.stdinPos = 0 := by rfl)
    (hq : s.fs.stdinQueue = [] := by rfl) :
    MachineRelProp s (fullStateFrag s) :=
  machineRelProp_fullStateFragAt .gib64 hfd0 hfd1 hfd2 hstd hpos hq

theorem loadState_status_and_fs {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hload : img.loadState inputs = .ok s0) :
    s0.status = .Running ∧
    s0.pc = img.entry ∧
    s0.fs = initFsState inputs ∧
    s0.trace = [] := by
  unfold ElfImage.loadState at hload
  simp only [Bind.bind, Pure.pure, Except.bind, Except.pure] at hload
  by_cases hwf : (!img.WellFormed) = true
  · simp [hwf] at hload
  · simp only [hwf, Bool.false_eq_true, ↓reduceIte] at hload
    by_cases hdirs : (inputs.dirs.any (fun d => hasLeadingSlash d || hasDotDot d)) = true
    · simp [hdirs] at hload
    · simp only [hdirs, Bool.false_eq_true, ↓reduceIte] at hload
      by_cases hfiles : (inputs.files.any (fun (p, bs) =>
          hasLeadingSlash p || hasDotDot p || !decide (bs.length ≤ MAX_LFS_FILESIZE))) = true
      · simp [hfiles] at hload
      · simp only [hfiles, Bool.false_eq_true, ↓reduceIte] at hload
        cases hb : buildInitialStack img inputs with
        | error _ => rw [hb] at hload; cases hload
        | ok pair =>
          rcases pair with ⟨sp, stackReg⟩
          rw [hb] at hload
          have hite : ∀ {α : Type} {c : Bool} {e : String} {x : Except String α} {y : α},
              (if c = true then Except.error e else x) = Except.ok y → x = Except.ok y := by
            intro _ c _ _ _ h; cases c <;> simp_all
          replace hload := hite (hite hload)
          injection hload with hs0
          subst hs0
          exact ⟨rfl, rfl, rfl, rfl⟩

theorem loadState_sigMask_and_sigPending {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hload : img.loadState inputs = .ok s0) :
    s0.sigMask = 0#64 ∧ s0.sigPending = 0#64 ∧ s0.os.rlimits = inputs.init.rlimits := by
  unfold ElfImage.loadState at hload
  simp only [Bind.bind, Pure.pure, Except.bind, Except.pure] at hload
  by_cases hwf : (!img.WellFormed) = true
  · simp [hwf] at hload
  · simp only [hwf, Bool.false_eq_true, ↓reduceIte] at hload
    by_cases hdirs : (inputs.dirs.any (fun d => hasLeadingSlash d || hasDotDot d)) = true
    · simp [hdirs] at hload
    · simp only [hdirs, Bool.false_eq_true, ↓reduceIte] at hload
      by_cases hfiles : (inputs.files.any (fun (p, bs) =>
          hasLeadingSlash p || hasDotDot p || !decide (bs.length ≤ MAX_LFS_FILESIZE))) = true
      · simp [hfiles] at hload
      · simp only [hfiles, Bool.false_eq_true, ↓reduceIte] at hload
        cases hb : buildInitialStack img inputs with
        | error _ => rw [hb] at hload; cases hload
        | ok pair =>
          rcases pair with ⟨sp, stackReg⟩
          rw [hb] at hload
          have hite : ∀ {α : Type} {c : Bool} {e : String} {x : Except String α} {y : α},
              (if c = true then Except.error e else x) = Except.ok y → x = Except.ok y := by
            intro _ c _ _ _ h; cases c <;> simp_all
          replace hload := hite (hite hload)
          injection hload with hs0
          subst hs0
          exact ⟨rfl, rfl, rfl⟩

theorem loadState_sigStateInv {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs = .ok s0) :
    SigStateInv s0 := by
  obtain ⟨hm, hp, hr⟩ := loadState_sigMask_and_sigPending hload
  exact ⟨by rw [hm, hp]; rfl, by rw [hp]; rfl, by rw [hr, hrlim]⟩


/-- Every initial state produced by `ElfImage.loadState` with `stackTop ≤ USER_VA_LIMIT`
    satisfies `UserVaMapped`. -/
theorem loadState_userVaMapped {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hload : img.loadState inputs = .ok s0) :
    UserVaMapped s0.mem := by
  unfold ElfImage.loadState at hload
  simp only [Bind.bind, Pure.pure, Except.bind, Except.pure] at hload
  by_cases hwf : (!img.WellFormed) = true
  · simp [hwf] at hload
  · simp only [hwf, Bool.false_eq_true, ↓reduceIte] at hload
    by_cases hdirs : (inputs.dirs.any (fun d => hasLeadingSlash d || hasDotDot d)) = true
    · simp [hdirs] at hload
    · simp only [hdirs, Bool.false_eq_true, ↓reduceIte] at hload
      by_cases hfiles : (inputs.files.any (fun (p, bs) =>
          hasLeadingSlash p || hasDotDot p || !decide (bs.length ≤ MAX_LFS_FILESIZE))) = true
      · simp [hfiles] at hload
      · simp only [hfiles, Bool.false_eq_true, ↓reduceIte] at hload
        have hwf_true : img.WellFormed = true := by
          cases h : img.WellFormed with
          | true => rfl
          | false => exact False.elim (hwf (by rw [h]; rfl))
        cases hb : buildInitialStack img inputs with
        | error _ => rw [hb] at hload; cases hload
        | ok pair =>
          rcases pair with ⟨sp, stackRegion⟩
          rw [hb] at hload
          have hite : ∀ {α : Type} {c : Bool} {e : String} {x : Except String α} {y : α},
              (if c = true then Except.error e else x) = Except.ok y → x = Except.ok y := by
            intro _ c _ _ _ h; cases c <;> simp_all
          replace hload := hite (hite hload)
          injection hload with hs0
          subst hs0
          obtain ⟨hsz_le, hbrk_le, hsr_lim⟩ := buildInitialStackFor_bounds htop hb
          have hseg_all : img.segments.all
              (fun r => decide (r.start.toNat + r.bytes.length ≤ img.brkStart.toNat)) = true := by
            unfold ElfImage.WellFormed at hwf_true
            exact ((Bool.and_eq_true _ _).mp hwf_true).2
          have hrs : ∀ r ∈ img.segments ++ [stackRegion],
              r.start.toNat + r.bytes.length ≤ USER_VA_LIMIT := by
            intro r hr
            rcases List.mem_append.mp hr with hseg | hst
            · have hle : r.start.toNat + r.bytes.length ≤ img.brkStart.toNat :=
                of_decide_eq_true (List.all_eq_true.mp hseg_all r hseg)
              omega
            · rcases List.mem_singleton.mp hst with rfl
              exact hsr_lim
          have hlim_u64 : USER_VA_LIMIT < 2 ^ 64 := by decide
          have hmsz_le :
              (if inputs.init.rlimits.rlimAs.isSome = true then
                initialMappedStackBytes inputs sp.toNat
               else inputs.init.stackSize) ≤ inputs.init.stackSize := by
            cases inputs.init.rlimits.rlimAs <;> simp [initialMappedStackBytes, Nat.min_le_left]
          have hstack_lim :
              (BitVec.ofNat 64 (inputs.init.stackTop.toNat -
                (if inputs.init.rlimits.rlimAs.isSome = true then
                  initialMappedStackBytes inputs sp.toNat
                 else inputs.init.stackSize))).toNat +
                (if inputs.init.rlimits.rlimAs.isSome = true then
                  initialMappedStackBytes inputs sp.toNat
                 else inputs.init.stackSize) ≤ USER_VA_LIMIT := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            omega
          exact userVaMappedCore_mapZero (by decide) hstack_lim
            (userVaMappedCore_loadCellAt (by decide) hrs)

theorem elf_loadState_adequacy_raw_at (g : VaGranularity) {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State} {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs = .ok s0)
    (hexec : ownFrag (fullStateFragAt g s0) ⊢ ExecAtRaw onExit img.entry) :
    ProcessRunsTo Program.pureMem s0 onExit oom := by
  obtain ⟨hrun, hpc, hfs, _⟩ := loadState_status_and_fs hload
  refine adequacy_processRunsTo_raw hrun hpc (loadState_userVaMapped htop hload) ?_ hexec
    (loadState_sigStateInv hrlim hload)
  refine machineRelProp_fullStateFragAt g ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs]; rfl
  · rw [hfs]; rfl
  · rw [hfs]; rfl

theorem elf_loadState_adequacy_raw {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs = .ok s0)
    (hexec : ownFrag (fullStateFrag s0) ⊢ ExecAtRaw onExit img.entry) :
    ProcessRunsTo Program.pureMem s0 onExit oom :=
  elf_loadState_adequacy_raw_at .gib64 htop hrlim hload hexec

noncomputable abbrev stateBaseFragBrkStruct (lo hi : Nat) (s : State) : MachineFrag :=
  stateBaseFragBrkStructCore arm64LinuxCpuView lo hi s

noncomputable def stateBaseFragBrk (lo hi : Nat) (s : State) : MachineFrag :=
  fragRegs (MachineRegs.ofState s) ⊙
  fragTpidr (.own 1) s.tpidrEl0 ⊙
  fragBrk s.brkStart s.brk ⊙
  fragPhysMem s.physMemAvail ⊙
  fragFdCredit (freeDynamicFds s.fs) ⊙
  fragBrkUnmapped lo hi ⊙
  fragSigActions s.sigActions ⊙
  fragSigAltStack s.sigAltStack ⊙
  fragSigMask s.sigMask ⊙
  fragSigPending s.sigPending ⊙
  fragStdout (ProcessOutcome.traceStreamBytes .stdout s.trace) ⊙
  fragStderr (ProcessOutcome.traceStreamBytes .stderr s.trace) ⊙
  fragFsEntries (.own 1) s.fs.entries ⊙
  memPoolFrag s.mem (fun _ => true)

theorem stateBaseFragBrk_eq_struct (lo hi : Nat) (s : State) :
    stateBaseFragBrk lo hi s = stateBaseFragBrkStruct lo hi s :=
  stateBaseFragBrkCore_eq_struct arm64LinuxCpuView lo hi s

theorem machineRelProp_stateBaseFragBrk {lo hi : Nat} {s : State}
    (hlo : lo ≤ hi) (hhi : hi ≤ USER_VA_LIMIT)
    (hun : ∀ a : BitVec 64, lo ≤ a.toNat → a.toNat < hi → s.mem.perm a = none)
    (hstd : s.fs.stdioClosed = 0#3 := by rfl)
    (hfd1 : ∃ d, s.fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩)
    (hfd2 : ∃ d, s.fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩) :
    MachineRelProp s (stateBaseFragBrk lo hi s) :=
  machineRelPropCore_stateBaseFragBrk arm64LinuxCpuView hlo hhi hun hstd hfd1 hfd2

noncomputable abbrev fullStateFragBrkStruct (lo hi : Nat) (s : State) : MachineFrag :=
  fullStateFragBrkStructCore arm64LinuxCpuView lo hi s

noncomputable def fullStateFragBrk (lo hi : Nat) (s : State) : MachineFrag :=
  fragStdin s.fs.stdin ⊙
  fragFdOwn 1#64 (.own 1) stdioOutFd ⊙
  fragFdOwn 2#64 (.own 1) stdioOutFd ⊙
  stateBaseFragBrk lo hi s

theorem fullStateFragBrk_eq_struct (lo hi : Nat) (s : State) :
    fullStateFragBrk lo hi s = fullStateFragBrkStruct lo hi s :=
  fullStateFragBrkCore_eq_struct arm64LinuxCpuView lo hi s

theorem machineRelProp_fullStateFragBrk {lo hi : Nat} {s : State}
    (hlo : lo ≤ hi) (hhi : hi ≤ USER_VA_LIMIT)
    (hun : ∀ a : BitVec 64, lo ≤ a.toNat → a.toNat < hi → s.mem.perm a = none)
    (hfd0 : s.fs.fds 0#64 = some (stdioStdinFd 0))
    (hfd1 : s.fs.fds 1#64 = some stdioOutFd)
    (hfd2 : s.fs.fds 2#64 = some stdioOutFd)
    (hstd : s.fs.stdioClosed = 0#3 := by rfl)
    (hpos : s.fs.stdinPos = 0 := by rfl)
    (hq : s.fs.stdinQueue = [] := by rfl) :
    MachineRelProp s (fullStateFragBrk lo hi s) :=
  machineRelPropCore_fullStateFragBrk arm64LinuxCpuView hlo hhi hun hfd0 hfd1 hfd2 hstd hpos hq

theorem elf_loadState_adequacy_raw_brk {lo hi : Nat} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State} {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs = .ok s0)
    (hlo : lo ≤ hi) (hhi : hi ≤ USER_VA_LIMIT)
    (hun : ∀ a : BitVec 64, lo ≤ a.toNat → a.toNat < hi → s0.mem.perm a = none)
    (hexec : ownFrag (fullStateFragBrk lo hi s0) ⊢ ExecAtRaw onExit img.entry) :
    ProcessRunsTo Program.pureMem s0 onExit oom := by
  obtain ⟨hrun, hpc, hfs, _⟩ := loadState_status_and_fs hload
  refine adequacy_processRunsTo_raw hrun hpc (loadState_userVaMapped htop hload) ?_ hexec
    (loadState_sigStateInv hrlim hload)
  refine machineRelProp_fullStateFragBrk hlo hhi hun ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs]; rfl
  · rw [hfs]; rfl
  · rw [hfs]; rfl

/-! ## Excused-Stop Rules, Non-Terminating Loop Divergence, & Stop Adequacy (`ExecAtRaw`) -/

theorem elf_loadState_adequacy_or_stop_raw_at (g : VaGranularity) {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State} {onExit : ProcessOutcome → Prop}
    {onStop : State → Prop} {oom : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs = .ok s0)
    (hexec : iprop(ownFrag (fullStateFragAt g s0) ∗ ownStopAllowed onStop) ⊢
      ExecAtRaw onExit img.entry) :
    ProcessRunsTo Program.pureMem s0 onExit oom ∨
      (∃ u, Steps Program.pureMem s0 u ∧ u.status = .Running ∧ onStop u) := by
  obtain ⟨hrun, hpc, hfs, _⟩ := loadState_status_and_fs hload
  refine adequacy_processRunsTo_or_stop_raw hrun hpc (loadState_userVaMapped htop hload) ?_ hexec
    (loadState_sigStateInv hrlim hload)
  refine machineRelProp_fullStateFragAt g ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs]; rfl
  · rw [hfs]; rfl
  · rw [hfs]; rfl

theorem elf_loadState_adequacy_or_stop_raw {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State} {onExit : ProcessOutcome → Prop}
    {onStop : State → Prop} {oom : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs = .ok s0)
    (hexec : iprop(ownFrag (fullStateFrag s0) ∗ ownStopAllowed onStop) ⊢
      ExecAtRaw onExit img.entry) :
    ProcessRunsTo Program.pureMem s0 onExit oom ∨
      (∃ u, Steps Program.pureMem s0 u ∧ u.status = .Running ∧ onStop u) :=
  elf_loadState_adequacy_or_stop_raw_at .gib64 htop hrlim hload hexec

theorem execAtRaw_stop_of_obs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {onStop : State → Prop} {P : Iris.UPred WorldUR}
    [hP : NoOomUPredCore arm64LinuxCpuView RegWidth P]
    (hobs : ∀ s : State, s.status = .Running → s.pc = pc →
      iprop(StateInterp s ∗ P) ⊢ ⌜onStop s⌝) :
    iprop(ownStopAllowed onStop ∗ P) ⊢ ExecAtRaw onExit pc :=
  @execAtRawCore_stop_of_obs _ _ _ arm64ModelArch onExit pc onStop P hP hobs

theorem execAtRaw_stop_here {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {onStop : State → Prop}
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc → onStop u) :
    ownStopAllowed onStop ⊢ ExecAtRaw onExit pc :=
  execAtRawCore_stop_here arm64ModelArch hstop

theorem execAtRaw_stop_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {onStop : State → Prop} {rb : MachineRegs}
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc →
      MachineRegs.ofState u = rb → onStop u) :
    iprop(ownStopAllowed onStop ∗ ownFrag (fragRegs rb)) ⊢ ExecAtRaw onExit pc :=
  execAtRawCore_stop_regs arm64ModelArch hstop

theorem stateInterp_regs_ptsTo_obs (s : State) (rb : MachineRegs)
    (ptr : BitVec 64) (dq : Iris.DFrac) (bs : List (BitVec 8)) :
    iprop(StateInterp s ∗ ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ptr dq bs)) ⊢
      ⌜MachineRegs.ofState s = rb ∧ s.mem.readBytes ptr bs.length = bs⌝ :=
  stateInterpCore_regs_ptsTo_obs arm64LinuxCpuView RegWidth s rb ptr dq bs

theorem stateInterp_regs_ptsTo2_obs (s : State) (rb : MachineRegs)
    (ptr1 : BitVec 64) (dq1 : Iris.DFrac) (bs1 : List (BitVec 8))
    (ptr2 : BitVec 64) (dq2 : Iris.DFrac) (bs2 : List (BitVec 8)) :
    iprop(StateInterp s ∗ ownFrag (fragRegs rb) ∗
      ownFrag (fragPtsTo ptr1 dq1 bs1) ∗ ownFrag (fragPtsTo ptr2 dq2 bs2)) ⊢
      ⌜MachineRegs.ofState s = rb ∧
        s.mem.readBytes ptr1 bs1.length = bs1 ∧
        s.mem.readBytes ptr2 bs2.length = bs2⌝ :=
  stateInterpCore_regs_ptsTo2_obs arm64LinuxCpuView RegWidth s rb ptr1 dq1 bs1 ptr2 dq2 bs2

theorem execAtRaw_stop_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {onStop : State → Prop} {rb : MachineRegs}
    {ptr : BitVec 64} {dq : Iris.DFrac} {bs : List (BitVec 8)}
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc →
      MachineRegs.ofState u = rb → u.mem.readBytes ptr bs.length = bs → onStop u) :
    iprop(ownStopAllowed onStop ∗ ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ptr dq bs)) ⊢
      ExecAtRaw onExit pc :=
  execAtRawCore_stop_ptsTo arm64ModelArch hstop

theorem execAtRaw_stop_ptsTo2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {onStop : State → Prop} {rb : MachineRegs}
    {ptr1 : BitVec 64} {dq1 : Iris.DFrac} {bs1 : List (BitVec 8)}
    {ptr2 : BitVec 64} {dq2 : Iris.DFrac} {bs2 : List (BitVec 8)}
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc →
      MachineRegs.ofState u = rb →
      u.mem.readBytes ptr1 bs1.length = bs1 →
      u.mem.readBytes ptr2 bs2.length = bs2 → onStop u) :
    iprop(ownStopAllowed onStop ∗ ownFrag (fragRegs rb) ∗
      ownFrag (fragPtsTo ptr1 dq1 bs1) ∗ ownFrag (fragPtsTo ptr2 dq2 bs2)) ⊢
      ExecAtRaw onExit pc :=
  execAtRawCore_stop_ptsTo2 arm64ModelArch hstop

/-- Interactive-mode full-state ownership fragment at VA granularity `g`, owning
    `fragStdinInteractive` and `fragChannelTrace` instead of batch stdio stream fragments. -/
noncomputable def fullStateInteractiveFragAt (g : VaGranularity) (s : State) : MachineFrag :=
  fullStateInteractiveFragAtCore arm64LinuxCpuView g s

/-- Interactive-mode full-state ownership fragment at default `64 GiB` VA granularity. -/
noncomputable abbrev fullStateInteractiveFrag (s : State) : MachineFrag :=
  fullStateInteractiveFragAt .gib64 s

theorem machineRelProp_fullStateInteractiveFragAt (g : VaGranularity) {s : State}
    (hfd0 : s.fs.fds 0#64 = some (stdioStdinFd 0))
    (hfd1 : s.fs.fds 1#64 = some stdioOutFd)
    (hfd2 : s.fs.fds 2#64 = some stdioOutFd)
    (hpos : s.fs.stdinPos = 0 := by rfl)
    (hstd : s.fs.stdioClosed = 0#3 := by rfl) :
    MachineRelProp s (fullStateInteractiveFragAt g s) :=
  machineRelPropCore_fullStateInteractiveFragAt arm64LinuxCpuView g hfd0 hfd1 hfd2 hpos hstd

theorem execAtRaw_stop_interactive_exit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {onStop : State → Prop} {rb : MachineRegs} {word : BitVec 32}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3}
    {evs : List StdioChannelEvent} {dq : Iris.DFrac} {entries : FsPath → Option FsEntry}
    {allBytes : Option (List (BitVec 8))}
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc →
      MachineRegs.ofState u = rb →
      u.mem.canExec pc 4 = true →
      u.mem.read32 pc = word →
      u.fs.unreadStdin = avail ++ queue.flatten →
      stdioChannelTrace u.trace = evs →
      u.fs.entries = entries →
      onStop u) :
    iprop(ownStopAllowed onStop ∗
      ownFrag (fragRegs rb) ∗
      ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes) ∗
      ownFrag (fragChannelTrace evs) ∗
      ownFrag (fragFsEntries dq entries)) ⊢
      ExecAtRaw onExit pc :=
  execAtRawCore_stop_interactive_exit arm64ModelArch hstop

/-- Interactive-mode whole-ELF adequacy with a 1-step terminal continuation from `onStop`:
    for `img.loadState inputs = .ok s0` with queued interactive `stdin` chunks `queue`, derives
    safe termination (`ProcessRunsTo Program.pureMem s0' (fun _ => True) (fun _ => False)`) and
    any whole-state terminal postcondition `P sf out` over all reachable terminated states. -/
theorem elf_loadState_setStdinQueue_adequacy_interactive_stop_raw_at (g : VaGranularity)
    {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    {queue : List (List (BitVec 8))}
    {onStop : State → Prop} {P : State → ProcessOutcome → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs = .ok s0)
    (hexec :
      let s0' : State := { s0 with os := s0.os.setFs { s0.os.fs with stdinQueue := queue } }
      iprop(ownFrag (fullStateInteractiveFragAt g s0') ∗ ownStopAllowed onStop) ⊢
        ExecAtRaw (fun _ => False) img.entry)
    (hstop_step : ∀ u, u.status = .Running → onStop u →
      (∃ s', Step Program.pureMem u s') ∧
      (∀ s', Step Program.pureMem u s' → ∃ out, ProcessTerminatedOutcome s' out ∧ P s' out)) :
    let s0' : State := { s0 with os := s0.os.setFs { s0.os.fs with stdinQueue := queue } }
    ProcessRunsTo Program.pureMem s0' (fun _ => True) (fun _ => False) ∧
      (∀ sf out, Steps Program.pureMem s0' sf → ProcessTerminatedOutcome sf out → P sf out) := by
  intro s0'
  obtain ⟨hrun, hpc, hfs, _⟩ := loadState_status_and_fs hload
  have hrel : MachineRelProp s0' (fullStateInteractiveFragAt g s0') := by
    refine machineRelProp_fullStateInteractiveFragAt g ?_ ?_ ?_ ?_ ?_
    · change s0.fs.fds 0#64 = some (stdioStdinFd 0); rw [hfs, initFsState_fds]; rfl
    · change s0.fs.fds 1#64 = some stdioOutFd; rw [hfs, initFsState_fds]; rfl
    · change s0.fs.fds 2#64 = some stdioOutFd; rw [hfs, initFsState_fds]; rfl
    · change s0.fs.stdinPos = 0; rw [hfs]; rfl
    · change s0.fs.stdioClosed = 0#3; rw [hfs]; rfl
  have hva0 : UserVaMapped s0.mem := loadState_userVaMapped htop hload
  have hsig0 : SigStateInv s0 := loadState_sigStateInv hrlim hload
  have hsafe := adequacy_safeRunOr_raw (s0 := s0') hrun hpc hva0 hrel hexec hsig0
  exact hsafe.to_processRunsTo_and_terminated arm64MachineOpLaws hstop_step

abbrev ReachesRaw (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (P : Iris.UPred WorldUR) (post : BitVec 64 → Iris.UPred WorldUR) : Prop :=
  ReachesRawCore arm64ModelArch onExit pc P post

theorem diverge_loop_step_raw {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : Iris.UPred WorldUR} {Inv Mid : Nat → Iris.UPred WorldUR}
    (hnoStop : NoStopUPred P_entry)
    (hEntry : ReachesRaw (fun _ => False) pc_entry P_entry
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv 0)))
    (hMid : ∀ r, ReachesRaw (fun _ => False) pc_hdr (Inv r)
      (fun pc => iprop(⌜pc = pc_mid r⌝ ∗ Mid r)))
    (hBack : ∀ r, ReachesRaw (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv (r + 1))))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (u : State) :
    iprop(StateInterp u ∗ P_entry) ⊢
      ⌜u.status = .Running → u.pc = pc_entry →
        ∀ sf, Steps Program.pureMem u sf →
          sf.status = .Running ∧ ∃ sf', Step Program.pureMem sf sf'⌝ :=
  diverge_loop_step_raw_core arm64ModelArch hnoStop hEntry hMid hBack hne u

theorem diverge_loop_raw {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : Iris.UPred WorldUR} {Inv Mid : Nat → Iris.UPred WorldUR}
    (hnoStop : NoStopUPred P_entry)
    (hEntry : ReachesRaw (fun _ => False) pc_entry P_entry
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv 0)))
    (hMid : ∀ r, ReachesRaw (fun _ => False) pc_hdr (Inv r)
      (fun pc => iprop(⌜pc = pc_mid r⌝ ∗ Mid r)))
    (hBack : ∀ r, ReachesRaw (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv (r + 1))))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (u : State) :
    iprop(StateInterp u ∗ P_entry) ⊢
      ⌜u.status = .Running → u.pc = pc_entry →
        ∀ sf, Steps Program.pureMem u sf → sf.status = .Running⌝ :=
  diverge_loop_raw_core arm64ModelArch hnoStop hEntry hMid hBack hne u

theorem execAtRaw_stop_diverge_loop_step_of_obs {onExit : ProcessOutcome → Prop}
    {onStop onStopCore : State → Prop}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : Iris.UPred WorldUR} {Inv Mid : Nat → Iris.UPred WorldUR}
    (hnoStop : NoStopUPred P_entry)
    (hobs : ∀ u : State, u.status = .Running → u.pc = pc_entry →
      iprop(StateInterp u ∗ P_entry) ⊢ ⌜onStopCore u⌝)
    (hEntry : ReachesRaw (fun _ => False) pc_entry P_entry
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv 0)))
    (hMid : ∀ r, ReachesRaw (fun _ => False) pc_hdr (Inv r)
      (fun pc => iprop(⌜pc = pc_mid r⌝ ∗ Mid r)))
    (hBack : ∀ r, ReachesRaw (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv (r + 1))))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : State,
      u.status = .Running → u.pc = pc_entry → onStopCore u →
      (∀ sf, Steps Program.pureMem u sf →
        sf.status = .Running ∧ ∃ sf', Step Program.pureMem sf sf') → onStop u) :
    iprop(ownStopAllowed onStop ∗ P_entry) ⊢ ExecAtRaw onExit pc_entry :=
  execAtRawCore_stop_diverge_loop_step_of_obs arm64ModelArch hnoStop hobs hEntry hMid hBack hne hstop

theorem execAtRaw_stop_diverge_loop_of_obs {onExit : ProcessOutcome → Prop}
    {onStop onStopCore : State → Prop}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : Iris.UPred WorldUR} {Inv Mid : Nat → Iris.UPred WorldUR}
    (hnoStop : NoStopUPred P_entry)
    (hobs : ∀ u : State, u.status = .Running → u.pc = pc_entry →
      iprop(StateInterp u ∗ P_entry) ⊢ ⌜onStopCore u⌝)
    (hEntry : ReachesRaw (fun _ => False) pc_entry P_entry
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv 0)))
    (hMid : ∀ r, ReachesRaw (fun _ => False) pc_hdr (Inv r)
      (fun pc => iprop(⌜pc = pc_mid r⌝ ∗ Mid r)))
    (hBack : ∀ r, ReachesRaw (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => iprop(⌜pc = pc_hdr⌝ ∗ Inv (r + 1))))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : State,
      u.status = .Running → u.pc = pc_entry → onStopCore u →
      (∀ sf, Steps Program.pureMem u sf → sf.status = .Running) → onStop u) :
    iprop(ownStopAllowed onStop ∗ P_entry) ⊢ ExecAtRaw onExit pc_entry :=
  execAtRawCore_stop_diverge_loop_of_obs arm64ModelArch hnoStop hobs hEntry hMid hBack hne hstop

theorem reachesRaw_partial_loop_multi
    {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {pc_hdr : BitVec 64}
    {Inv : Iris.UPred WorldUR}
    {Mid post : BitVec 64 → Iris.UPred WorldUR}
    (hMid : ReachesRaw onExit pc_hdr Inv
      (fun pc => iprop((⌜pc ≠ pc_hdr⌝ ∗ Mid pc) ∨ post pc)))
    (hBack : ∀ pc_mid, pc_mid ≠ pc_hdr →
      ReachesRaw onExit pc_mid (Mid pc_mid)
        (fun pc => iprop((⌜pc = pc_hdr⌝ ∗ Inv) ∨ post pc)))
    (hstop_elim : ∀ u : State, u.status = .Running → onStop u →
      ProcessPartialRunsTo Program.pureMem u onExit (fun _ => False))
    (hstop_intro : ∀ u : State, u.status = .Running → u.pc = pc_hdr →
      ProcessPartialRunsTo Program.pureMem u onExit (fun _ => False) → onStop u) :
    ReachesRaw onExit pc_hdr iprop(ownStopAllowed onStop ∗ Inv) post :=
  reachesRawCore_partial_loop_multi arm64ModelArch hMid hBack hstop_elim hstop_intro

theorem reachesRaw_partial_loop_here
    {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {pc_hdr pc_mid : BitVec 64}
    {Inv Mid : Iris.UPred WorldUR}
    {post : BitVec 64 → Iris.UPred WorldUR}
    (hne : pc_mid ≠ pc_hdr)
    (hMid : ReachesRaw onExit pc_hdr Inv
      (fun pc => iprop((⌜pc = pc_mid⌝ ∗ Mid) ∨ post pc)))
    (hBack : ReachesRaw onExit pc_mid Mid
      (fun pc => iprop((⌜pc = pc_hdr⌝ ∗ Inv) ∨ post pc)))
    (hstop_elim : ∀ u : State, u.status = .Running → onStop u →
      ProcessPartialRunsTo Program.pureMem u onExit (fun _ => False))
    (hstop_intro : ∀ u : State, u.status = .Running → u.pc = pc_hdr →
      ProcessPartialRunsTo Program.pureMem u onExit (fun _ => False) → onStop u) :
    ReachesRaw onExit pc_hdr iprop(ownStopAllowed onStop ∗ Inv) post :=
  reachesRawCore_partial_loop_here arm64ModelArch hne hMid hBack hstop_elim hstop_intro

theorem elf_loadState_partial_adequacy_raw_at (g : VaGranularity) {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State} {onExit : ProcessOutcome → Prop}
    {onStop : State → Prop} {oom : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs = .ok s0)
    (hexec : iprop(ownFrag (fullStateFragAt g s0) ∗ ownStopAllowed onStop) ⊢
      ExecAtRaw onExit img.entry)
    (hstop_part : ∀ u, u.status = .Running → onStop u →
      ProcessPartialRunsTo Program.pureMem u onExit oom) :
    ProcessPartialRunsTo Program.pureMem s0 onExit oom := by
  obtain ⟨hrun, hpc, hfs, _⟩ := loadState_status_and_fs hload
  refine adequacy_processPartialRunsTo_or_stop_raw hrun hpc (loadState_userVaMapped htop hload) ?_
    hexec hstop_part (loadState_sigStateInv hrlim hload)
  refine machineRelProp_fullStateFragAt g ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs, initFsState_fds]; rfl
  · rw [hfs]; rfl
  · rw [hfs]; rfl
  · rw [hfs]; rfl

end AtomSep
