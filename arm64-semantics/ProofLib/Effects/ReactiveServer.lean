/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Linux.Effects
public import ProofLib.Effects.Process
import ProofLib.Core.Model
import ProofLib.Core.ModelReactiveServerEff

/-!
# AArch64 Effect-Traced Bridges for Server Specifications (`ProofLib.Effects.ReactiveServer`)

- **Layer / Role**: Untrusted verification infrastructure (`ProofLib:Effects`, `Role::Proof`).
- **Purpose**: AArch64 public specializations of `ProofLib.Core.ModelReactiveServerEff` for
  proving trace-dependent `always`, `tracePost`, and `Responsive` properties in
  `Arm64.Process.ProcessPartialRunsTo` and `ElfPartialRunsTo` (including properties over
  `syscallTrace tr`, such as client hangup logged by `Arm64.linuxSvcEffects`):
  1. Universal `syscallTrace (Arm64.stepEffects prog s s')` lemmas for non-`SVC #0` instructions
     (`= []`), unmapped fetches (`= []`), and `SVC #0` (`= syscallTrace (linuxSvcEffects s s')`),
     plus `read` / `write` / `exit` specializations valid under any `Arm64.Program`.
  2. Process-level traced invariant, prefix-shifted reachability, and `Responsive` bridges
     (`inv_of_stepsTrace_eff`, `processPartialRunsTo_always_and`, `processPartialRunsTo_of_inv_eff`,
     `processPartialRunsTo_and_inv_eff`, `stepReachesTrace_prepend`, `stepReachesTrace_of_delta`,
     `responsive_of_reaches_eff`, `responsive_of_processRunsTo`,
     `processPartialRunsTo_and_responsive_eff`).
  3. Whole-binary AArch64 specializations (`elfPartialRunsTo_of_inv_eff`,
     `elfPartialRunsTo_always_of_inv_eff`, `elfPartialRunsTo_always_and_inv_eff`,
     `elfPartialRunsTo_responsive_of_reaches_eff`).
-/

set_option autoImplicit false

public section

namespace AtomSep.Effects

open Arm64 Arm64.Process

/-! ## 1. `syscallTrace` Projection of `Arm64.stepEffects` & `Arm64.linuxSvcEffects` -/

/-- `syscallTrace tr = []` iff no `.syscall _` event appears in `tr`. -/
theorem syscallTrace_eq_nil_iff {DivW : Type} {tr : List (AsmCore.Effect DivW)} :
    syscallTrace tr = [] ↔ ∀ ev, AsmCore.Effect.syscall ev ∉ tr := by
  unfold syscallTrace
  rw [List.filterMap_eq_nil_iff]
  constructor
  · intro h ev hmem
    have hnone := h (.syscall ev) hmem
    cases hnone
  · intro h e hmem
    cases e with
    | syscall ev => exact absurd hmem (h ev)
    | _ => rfl

private theorem syscallTrace_filterMap_no_syscall {α DivW : Type}
    {xs : List α} {f : α → Option (AsmCore.Effect DivW)}
    (h : ∀ x ∈ xs, ∀ ev, f x ≠ some (.syscall ev)) :
    syscallTrace (xs.filterMap f) = [] := by
  rw [syscallTrace_eq_nil_iff]
  intro ev hmem
  rw [List.mem_filterMap] at hmem
  obtain ⟨x, hx, hfx⟩ := hmem
  exact h x hx ev hfx

private theorem syscallTrace_instEffects_eq_base (s s' : State) (inst : Instr) :
    syscallTrace (instEffects s s' inst) = syscallTrace (instEffectsBase s s' inst) := by
  unfold instEffects
  cases (s.dit && isDitCovered inst)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases nonDitDataVals s s' inst (instEffectsBase s s' inst) with
    | nil => rfl
    | cons v vs =>
      rw [syscallTrace_append]
      simp [syscallTrace]
  · simp only [↓reduceIte]

private theorem syscallTrace_sve_nil (s s' : State) (si : SveInstr) :
    syscallTrace (instEffectsBase s s' (.sve si)) = [] := by
  cases si with
  | ld1GatherScalarVec _ _ _ _ _ _ _ _ _ _ _ =>
    simp only [instEffectsBase]
    split
    · rfl
    · exact syscallTrace_filterMap_no_syscall fun _ _ _ h => by split at h <;> simp at h
  | ld1GatherVecImm _ _ _ _ _ _ _ _ =>
    simp only [instEffectsBase]
    split
    · rfl
    · exact syscallTrace_filterMap_no_syscall fun _ _ _ h => by split at h <;> simp at h
  | st1ScatterScalarVec _ _ _ _ _ _ _ _ _ =>
    simp only [instEffectsBase]
    exact syscallTrace_filterMap_no_syscall fun _ _ _ h => by split at h <;> simp at h
  | st1ScatterVecImm _ _ _ _ _ _ =>
    simp only [instEffectsBase]
    exact syscallTrace_filterMap_no_syscall fun _ _ _ h => by split at h <;> simp at h
  | _ =>
    simp only [instEffectsBase]
    repeat (first | rfl | split)

/-- Every AArch64 instruction other than `SVC #0` (`.system false 0#16`) emits zero external
    syscall events (`syscallTrace (instEffects s s' inst) = []`). -/
theorem syscallTrace_instEffects_nil_of_ne_svc {s s' : State} {inst : Instr}
    (hne : inst ≠ .system false 0#16) :
    syscallTrace (instEffects s s' inst) = [] := by
  rw [syscallTrace_instEffects_eq_base]
  cases inst with
  | system isHalt imm =>
    have hc : (!isHalt && imm == 0#16) = false := by
      cases isHalt with
      | true => rfl
      | false =>
        have himm : imm ≠ 0#16 := fun h => hne (by subst h; rfl)
        simp [himm]
    simp [instEffectsBase, hc, syscallTrace]
  | sve si => exact syscallTrace_sve_nil s s' si
  | dataProc2 _ op _ _ _ => cases op <;> rfl
  | _ =>
    simp only [instEffectsBase]
    repeat (first | rfl | split)

/-- A step executing any fetched instruction other than `SVC #0` emits zero syscall events. -/
theorem syscallTrace_stepEffects_of_fetch_ne_svc {prog : Program} {s s' : State} {inst : Instr}
    (hfetch : prog.fetchMem s.mem s.pc = some inst) (hne : inst ≠ .system false 0#16) :
    syscallTrace (stepEffects prog s s') = [] := by
  unfold stepEffects
  rw [hfetch]
  show syscallTrace (.pc s.pc :: instEffects s s' inst) = []
  rw [show (.pc s.pc :: instEffects s s' inst) = [.pc s.pc] ++ instEffects s s' inst from rfl,
    syscallTrace_append, syscallTrace_instEffects_nil_of_ne_svc hne]
  rfl

/-- An unmapped or undecodable fetch step emits zero syscall events. -/
theorem syscallTrace_stepEffects_of_fetch_none {prog : Program} {s s' : State}
    (hfetch : prog.fetchMem s.mem s.pc = none) :
    syscallTrace (stepEffects prog s s') = [] := by
  unfold stepEffects
  rw [hfetch]
  rfl

/-- An `SVC #0` step emits exactly `syscallTrace (linuxSvcEffects s s')`, for any `Arm64.Program`. -/
theorem syscallTrace_stepEffects_svc {prog : Program} {s s' : State}
    (hfetch : prog.fetchMem s.mem s.pc = some (.system false 0#16)) :
    syscallTrace (stepEffects prog s s') = syscallTrace (linuxSvcEffects s s') := by
  unfold stepEffects
  rw [hfetch]
  show syscallTrace (.pc s.pc :: instEffects s s' (.system false 0#16)) = _
  rw [show (.pc s.pc :: instEffects s s' (.system false 0#16)) =
      [.pc s.pc] ++ instEffects s s' (.system false 0#16) from rfl,
    syscallTrace_append, syscallTrace_instEffects_eq_base]
  rfl

/-- `linuxSvcEffects` for a running `SYS_read` (`63`) transition logs
    `[.read w0 count ret]` in `syscallTrace`. -/
theorem syscallTrace_linuxSvcEffects_read {s s' : State}
    (hrun : s'.status = .Running) (hnr : s.readReg64 Reg.x8 = SYS_READ) :
    syscallTrace (linuxSvcEffects s s') =
      [.read (s.readReg32 Reg.x0) (s.readReg64 Reg.x2).toNat (s'.readReg64 Reg.x0)] := by
  unfold linuxSvcEffects
  rw [hrun, hnr]
  change syscallTrace (Effect.svcObs SYS_READ _ ::
    ((if !(s'.readReg64 Reg.x0).slt 0#64 && (s'.readReg64 Reg.x0).toNat > 0
      then [Effect.memWrite (s.readReg64 Reg.x1) (s'.readReg64 Reg.x0).toNat] else []) ++
     [Effect.syscall (.read (s.readReg32 Reg.x0) (s.readReg64 Reg.x2).toNat (s'.readReg64 Reg.x0))])) = _
  split <;> simp [syscallTrace]

/-- `linuxSvcEffects` for a running `SYS_write` (`64`) transition logs
    `[.write w0 (readLogicalWriteBuf s.mem buf count) ret]` in `syscallTrace`. -/
theorem syscallTrace_linuxSvcEffects_write {s s' : State}
    (hrun : s'.status = .Running) (hnr : s.readReg64 Reg.x8 = SYS_WRITE) :
    syscallTrace (linuxSvcEffects s s') =
      [.write (s.readReg32 Reg.x0)
        (readLogicalWriteBuf s.mem (s.readReg64 Reg.x1) (s.readReg64 Reg.x2))
        (s'.readReg64 Reg.x0)] := by
  unfold linuxSvcEffects
  rw [hrun, hnr]
  change syscallTrace (Effect.svcObs SYS_WRITE _ ::
    ((if !(s'.readReg64 Reg.x0).slt 0#64 && (s'.readReg64 Reg.x0).toNat > 0
      then [Effect.memRead (s.readReg64 Reg.x1) (s'.readReg64 Reg.x0).toNat] else []) ++
     [Effect.syscall (.write (s.readReg32 Reg.x0)
       (readLogicalWriteBuf s.mem (s.readReg64 Reg.x1) (s.readReg64 Reg.x2))
       (s'.readReg64 Reg.x0))])) = _
  split <;> simp [syscallTrace]

/-- `linuxSvcEffects` for any `SVC #0` transition ending in `.Exited code` logs `[.exit code]`. -/
theorem syscallTrace_linuxSvcEffects_exit {s s' : State} {code : BitVec 64}
    (hex : s'.status = .Exited code) :
    syscallTrace (linuxSvcEffects s s') = [.exit code] := by
  unfold linuxSvcEffects
  rw [hex]
  dsimp only
  split <;> first | (split <;> rfl) | rfl

/-! ## 2. Process-Level AArch64 Effect-Traced Server Bridges -/

/-- Every `(s, tr)` reachable via `Arm64.StepsTrace prog s0 s tr` satisfies an inductive traced
    invariant `Inv` holding at `(s0, [])` and preserved by `Step prog`. -/
theorem inv_of_stepsTrace_eff {prog : Program} {Inv : State → List Effect → Prop}
    (hstep : ∀ s tr s', Inv s tr → Step prog s s' → Inv s' (tr ++ stepEffects prog s s'))
    {s0 s : State} {tr : List Effect}
    (hs : StepsTrace prog s0 s tr) (h0 : Inv s0 []) :
    Inv s tr :=
  AtomSep.inv_of_stepsTrace_eff arm64MachineOpLaws hstep hs h0

/-- Conjoin an additional every-step property `always₂` onto an existing AArch64
    `ProcessPartialRunsTo` proof. -/
theorem processPartialRunsTo_always_and {prog : Program} {s0 : State}
    {post : ProcessOutcome → Prop} {oom : State → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    {always₁ always₂ : State → List Effect → Prop}
    (h : ProcessPartialRunsTo prog s0 post oom tracePost always₁)
    (halw : ∀ s tr, StepsTrace prog s0 s tr → always₂ s tr) :
    ProcessPartialRunsTo prog s0 post oom tracePost (fun s tr => always₁ s tr ∧ always₂ s tr) :=
  AtomSep.processPartialRunsTo_always_and (M := arm64Machine) h halw

/-- Prove `ProcessPartialRunsTo prog s0 post oom tracePost always` directly from a traced
    inductive invariant `Inv : State → List Effect → Prop`. -/
theorem processPartialRunsTo_of_inv_eff {prog : Program} {s0 : State}
    {post : ProcessOutcome → Prop} {oom : State → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    {Inv always : State → List Effect → Prop}
    (h0 : Inv s0 [])
    (hstep : ∀ s tr s', Inv s tr → Step prog s s' → Inv s' (tr ++ stepEffects prog s s'))
    (halw : ∀ s tr, Inv s tr → always s tr)
    (hsafe : ∀ s tr, Inv s tr →
      (∃ out, ProcessTerminatedOutcome s out ∧ post out ∧ tracePost out tr) ∨
      (s.status = .OutOfMemory ∧ oom s) ∨
      (s.status = .Running ∧ ∃ s', Step prog s s')) :
    ProcessPartialRunsTo prog s0 post oom tracePost always :=
  AtomSep.processPartialRunsTo_of_inv_eff arm64MachineOpLaws h0 hstep halw hsafe

/-- Add a trace-dependent `always` predicate to an AArch64 `ProcessPartialRunsTo` proof from a
    traced inductive invariant `Inv`. -/
theorem processPartialRunsTo_and_inv_eff {prog : Program} {s0 : State}
    {post : ProcessOutcome → Prop} {oom : State → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    {always₀ Inv always : State → List Effect → Prop}
    (h : ProcessPartialRunsTo prog s0 post oom tracePost always₀)
    (h0 : Inv s0 [])
    (hstep : ∀ s tr s', Inv s tr → Step prog s s' → Inv s' (tr ++ stepEffects prog s s'))
    (himp : ∀ s tr, Inv s tr → always s tr) :
    ProcessPartialRunsTo prog s0 post oom tracePost always :=
  AtomSep.processPartialRunsTo_and_inv_eff arm64MachineOpLaws h h0 hstep himp

/-- Prepend a fixed trace prefix `pfx` to an AArch64 `StepReachesTrace` derivation. -/
theorem stepReachesTrace_prepend {prog : Program} {done : State → List Effect → Prop}
    {s : State} {pfx tr : List Effect}
    (h : StepReachesTrace prog (fun s' tr' => done s' (pfx ++ tr')) s tr) :
    StepReachesTrace prog done s (pfx ++ tr) :=
  AtomSep.stepReachesTrace_prepend arm64MachineOpLaws h

/-- Lift a relative-delta AArch64 `StepReachesTrace` proof starting from `[]` to any accumulated
    trace prefix `pfx`. -/
theorem stepReachesTrace_of_delta {prog : Program} {done : State → List Effect → Prop}
    {s : State} {pfx : List Effect}
    (h : StepReachesTrace prog (fun s' delta => done s' (pfx ++ delta)) s []) :
    StepReachesTrace prog done s pfx :=
  AtomSep.stepReachesTrace_of_delta arm64MachineOpLaws h

/-- Effect-traced AArch64 `Responsive` from relative-delta `StepReachesTrace` starting at `[]`. -/
theorem responsive_of_reaches_eff {prog : Program} {Request : Type}
    {requestReady : State → List Effect → Request → Prop}
    {requestHandled : State → List Effect → Request → State → List Effect → Prop}
    {s : State} {tr : List Effect}
    (hresp : ∀ req, requestReady s tr req →
      StepReachesTrace prog (fun s' delta => requestHandled s tr req s' (tr ++ delta)) s []) :
    Responsive prog requestReady requestHandled s tr :=
  AtomSep.responsive_of_reaches_eff arm64MachineOpLaws hresp

/-- Discharge AArch64 `Responsive` at `(s, tr)` via `ProcessRunsTo` (for example from
    `elf_adequacy_sysc` / `SafeRunEff.to_processRunsTo`), lifting any traced termination proof
    into a hangup-exit or terminating-request obligation. -/
theorem responsive_of_processRunsTo {prog : Program} {Request : Type}
    {requestReady : State → List Effect → Request → Prop}
    {requestHandled : State → List Effect → Request → State → List Effect → Prop}
    {post : Request → ProcessOutcome → Prop}
    {tracePost : Request → ProcessOutcome → List Effect → Prop}
    {s : State} {tr : List Effect}
    (hrun : ∀ req, requestReady s tr req →
      ProcessRunsTo prog s (post req) (fun _ => False) (tracePost req))
    (himp : ∀ req sf out delta, requestReady s tr req →
      ProcessTerminatedOutcome sf out → post req out → tracePost req out delta →
      requestHandled s tr req sf (tr ++ delta)) :
    Responsive prog requestReady requestHandled s tr :=
  responsive_of_reaches_eff fun req hr =>
    stepReachesTrace_mono (hrun req hr) fun sf delta hd => by
      rcases hd with ⟨out, hterm, hp, htp⟩ | ⟨_, hf⟩
      · exact himp req sf out delta hr hterm hp htp
      · exact False.elim hf

/-- Add effect-traced `Responsive` at every reachable `(s, tr)` to an AArch64
    `ProcessPartialRunsTo` proof. -/
theorem processPartialRunsTo_and_responsive_eff {prog : Program} {s0 : State}
    {post : ProcessOutcome → Prop} {oom : State → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    {always₀ Inv : State → List Effect → Prop} {Request : Type}
    {requestReady : State → List Effect → Request → Prop}
    {requestHandled : State → List Effect → Request → State → List Effect → Prop}
    (h : ProcessPartialRunsTo prog s0 post oom tracePost always₀)
    (h0 : Inv s0 [])
    (hstep : ∀ s tr s', Inv s tr → Step prog s s' → Inv s' (tr ++ stepEffects prog s s'))
    (hresp : ∀ s tr, Inv s tr → ∀ req, requestReady s tr req →
      StepReachesTrace prog (fun s' delta => requestHandled s tr req s' (tr ++ delta)) s []) :
    ProcessPartialRunsTo prog s0 post oom tracePost
      (Responsive prog requestReady requestHandled) :=
  AtomSep.processPartialRunsTo_and_responsive_eff arm64MachineOpLaws h h0 hstep hresp

/-! ## 3. Whole-Binary AArch64 Effect-Traced `ElfPartialRunsTo` Bridges -/

/-- Prove AArch64 `ElfPartialRunsTo` directly from `ElfImage.parse`, load existence, and a traced
    inductive invariant `Inv inputs s tr`. -/
theorem elfPartialRunsTo_of_inv_eff {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → State → Prop} {prog : Program}
    {tracePost : ProcessInputs → ProcessOutcome → List Effect → Prop}
    {Inv always : ProcessInputs → State → List Effect → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : ∀ inputs, pre inputs → ∃ s0, img.loadState inputs = .ok s0 ∧ Inv inputs s0 [])
    (hstep : ∀ inputs s tr s', pre inputs → Inv inputs s tr → Step prog s s' →
      Inv inputs s' (tr ++ stepEffects prog s s'))
    (halw : ∀ inputs s tr, pre inputs → Inv inputs s tr → always inputs s tr)
    (hsafe : ∀ inputs s tr, pre inputs → Inv inputs s tr →
      (∃ out, ProcessTerminatedOutcome s out ∧ post inputs out ∧ tracePost inputs out tr) ∨
      (s.status = .OutOfMemory ∧ oom inputs s) ∨
      (s.status = .Running ∧ ∃ s', Step prog s s')) :
    ElfPartialRunsTo elfBytes pre post oom prog tracePost always :=
  AtomSep.elfPartialRunsTo_of_inv_eff arm64MachineOpLaws hparse hload hstep halw hsafe

/-- AArch64 effect-traced mirror of `Process.elfPartialRunsTo_always_of_inv`: add a trace-dependent
    `always` to a whole-binary `ElfPartialRunsTo` proof from a traced inductive invariant. -/
theorem elfPartialRunsTo_always_of_inv_eff {elfBytes : List (BitVec 8)}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → State → Prop} {prog : Program}
    {tracePost : ProcessInputs → ProcessOutcome → List Effect → Prop}
    {always₀ Inv always : ProcessInputs → State → List Effect → Prop}
    (h : ElfPartialRunsTo elfBytes pre post oom prog tracePost always₀)
    (h0 : ∀ img inputs s0, ElfImage.parse elfBytes = .ok img → pre inputs →
      img.loadState inputs = .ok s0 → Inv inputs s0 [])
    (hstep : ∀ inputs s tr s', Inv inputs s tr → Step prog s s' →
      Inv inputs s' (tr ++ stepEffects prog s s'))
    (himp : ∀ inputs s tr, Inv inputs s tr → always inputs s tr) :
    ElfPartialRunsTo elfBytes pre post oom prog tracePost always :=
  AtomSep.elfPartialRunsTo_and_inv_eff arm64MachineOpLaws h h0 hstep himp

/-- Conjoin an additional trace-dependent `always` onto an existing whole-binary
    `ElfPartialRunsTo` proof from a traced inductive invariant without discarding `always₀`. -/
theorem elfPartialRunsTo_always_and_inv_eff {elfBytes : List (BitVec 8)}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → State → Prop} {prog : Program}
    {tracePost : ProcessInputs → ProcessOutcome → List Effect → Prop}
    {always₀ Inv always : ProcessInputs → State → List Effect → Prop}
    (h : ElfPartialRunsTo elfBytes pre post oom prog tracePost always₀)
    (h0 : ∀ img inputs s0, ElfImage.parse elfBytes = .ok img → pre inputs →
      img.loadState inputs = .ok s0 → Inv inputs s0 [])
    (hstep : ∀ inputs s tr s', Inv inputs s tr → Step prog s s' →
      Inv inputs s' (tr ++ stepEffects prog s s'))
    (himp : ∀ inputs s tr, Inv inputs s tr → always inputs s tr) :
    ElfPartialRunsTo elfBytes pre post oom prog tracePost
      (fun inputs s tr => always₀ inputs s tr ∧ always inputs s tr) := by
  obtain ⟨img, hparse, hrun⟩ := h
  refine ⟨img, hparse, fun inputs hpre => ?_⟩
  obtain ⟨s0, hload, hpart⟩ := hrun inputs hpre
  exact ⟨s0, hload, processPartialRunsTo_always_and hpart fun _ _ hs =>
    himp inputs _ _ (inv_of_stepsTrace_eff (hstep inputs) hs (h0 img inputs s0 hparse hpre hload))⟩

/-- AArch64 effect-traced mirror of `Process.elfPartialRunsTo_responsive_of_reaches`: add
    effect-traced `Responsive` at every reachable `(s, tr)` to a whole-binary `ElfPartialRunsTo`
    proof. -/
theorem elfPartialRunsTo_responsive_of_reaches_eff {elfBytes : List (BitVec 8)}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → State → Prop} {prog : Program}
    {tracePost : ProcessInputs → ProcessOutcome → List Effect → Prop}
    {always₀ Inv : ProcessInputs → State → List Effect → Prop} {Request : Type}
    {requestReady : State → List Effect → Request → Prop}
    {requestHandled : State → List Effect → Request → State → List Effect → Prop}
    (h : ElfPartialRunsTo elfBytes pre post oom prog tracePost always₀)
    (h0 : ∀ img inputs s0, ElfImage.parse elfBytes = .ok img → pre inputs →
      img.loadState inputs = .ok s0 → Inv inputs s0 [])
    (hstep : ∀ inputs s tr s', Inv inputs s tr → Step prog s s' →
      Inv inputs s' (tr ++ stepEffects prog s s'))
    (hresp : ∀ inputs s tr, Inv inputs s tr → ∀ req, requestReady s tr req →
      StepReachesTrace prog (fun s' delta => requestHandled s tr req s' (tr ++ delta)) s []) :
    ElfPartialRunsTo elfBytes pre post oom prog tracePost
      (fun _ => Responsive prog requestReady requestHandled) :=
  AtomSep.elfPartialRunsTo_and_responsive_eff arm64MachineOpLaws h h0 hstep hresp

end AtomSep.Effects
