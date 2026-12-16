/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.ModelCore

/-!
# Untraced Bridges for Server Specifications (`ProofLib.Core.ModelReactiveServer`)

- **Layer / Role**: Internal engine model (`ProofLib:Core`, zero ISA-specific imports).
- **Purpose**: Discharges the every-step `always` argument of `AsmCore.Process.ProcessPartialRunsTo`
  / `ElfPartialRunsTo` and per-point `AsmCore.Process.Responsive` for long-running processes,
  on top of an existing safety proof with the default `always := fun _ _ => True`:
  1. `processPartialRunsTo_always_mono` / `processPartialRunsTo_of_always`: weaken `always`, or
     add an `always` that holds at every reachable state to a safety proof.
  2. `processPartialRunsTo_and_inv`: add a trace-independent `always` from an inductive state
     invariant preserved by `M.Step prog` (`inv_of_stepsTrace`).
  3. `stepReachesTrace_untraced` / `responsive_of_reaches`: per-request demonic reachability of a
     trace-independent goal, proved from the empty trace, gives `Responsive` at any trace.
  4. `processPartialRunsTo_and_responsive`: `Responsive` at every reachable point from an
     inductive invariant and per-request reachability.
  5. `elfPartialRunsTo_and_inv` / `elfPartialRunsTo_and_responsive`: whole-binary versions.
- **When to read**: Read when proving a server theorem `ElfPartialRunsTo ... (always := ...)`
  whose `always` / `requestReady` / `requestHandled` read only the state (for example
  `(M.osOf s).trace`), not the effect trace.
-/

set_option autoImplicit false

public section

namespace AtomSep

open AsmCore AsmCore.Process

variable {M : Machine}

/-- Weakening of the `always` predicate of `ProcessPartialRunsTo`. -/
theorem processPartialRunsTo_always_mono {prog : M.Program} {s0 : M.State}
    {post : ProcessOutcome → Prop} {oom : M.State → Prop}
    {tracePost : ProcessOutcome → List M.Effect → Prop}
    {always₁ always₂ : M.State → List M.Effect → Prop}
    (himp : ∀ s tr, M.StepsTrace prog s0 s tr → always₁ s tr → always₂ s tr)
    (h : ProcessPartialRunsTo M prog s0 post oom tracePost always₁) :
    ProcessPartialRunsTo M prog s0 post oom tracePost always₂ :=
  fun s tr hs => ⟨himp s tr hs (h s tr hs).1, (h s tr hs).2⟩

/-- Add an `always` predicate that holds at every reachable state and trace to a
    `ProcessPartialRunsTo` proof (for example one with the default `always`). -/
theorem processPartialRunsTo_of_always {prog : M.Program} {s0 : M.State}
    {post : ProcessOutcome → Prop} {oom : M.State → Prop}
    {tracePost : ProcessOutcome → List M.Effect → Prop}
    {always₀ always : M.State → List M.Effect → Prop}
    (h : ProcessPartialRunsTo M prog s0 post oom tracePost always₀)
    (halw : ∀ s tr, M.StepsTrace prog s0 s tr → always s tr) :
    ProcessPartialRunsTo M prog s0 post oom tracePost always :=
  processPartialRunsTo_always_mono (fun s tr hs _ => halw s tr hs) h

/-- Every state reachable from `s0` satisfies an inductive invariant `Inv` holding at `s0` and
    preserved by `M.Step prog`. -/
theorem inv_of_stepsTrace (L : MachineOpLaws M) {prog : M.Program} {Inv : M.State → Prop}
    (hstep : ∀ s s', Inv s → M.Step prog s s' → Inv s')
    {s0 s : M.State} {tr : List M.Effect} (hs : M.StepsTrace prog s0 s tr) (h0 : Inv s0) :
    Inv s :=
  L.stepsTrace_ind (P := fun a b _ => Inv a → Inv b) (fun _ h => h)
    (fun _ _ _ _ h1 _ ih ha => ih (hstep _ _ ha h1)) hs h0

/-- Add a trace-independent `always` predicate to a `ProcessPartialRunsTo` proof from an
    inductive state invariant `Inv` that holds at `s0`, is preserved by `M.Step prog`, and
    implies `always`. -/
theorem processPartialRunsTo_and_inv (L : MachineOpLaws M) {prog : M.Program} {s0 : M.State}
    {post : ProcessOutcome → Prop} {oom : M.State → Prop}
    {tracePost : ProcessOutcome → List M.Effect → Prop}
    {always₀ : M.State → List M.Effect → Prop} {Inv always : M.State → Prop}
    (h : ProcessPartialRunsTo M prog s0 post oom tracePost always₀)
    (h0 : Inv s0) (hstep : ∀ s s', Inv s → M.Step prog s s' → Inv s')
    (himp : ∀ s, Inv s → always s) :
    ProcessPartialRunsTo M prog s0 post oom tracePost (fun s _ => always s) :=
  processPartialRunsTo_of_always h fun _ _ hs => himp _ (inv_of_stepsTrace L hstep hs h0)

/-- Demonic reachability of a trace-independent goal does not depend on the starting trace. -/
theorem stepReachesTrace_untraced (L : MachineOpLaws M) {prog : M.Program}
    {done : M.State → Prop} {s : M.State} {tr : List M.Effect}
    (h : M.StepReachesTrace prog (fun s' _ => done s') s tr) (tr' : List M.Effect) :
    M.StepReachesTrace prog (fun s' _ => done s') s tr' := by
  refine L.stepReachesTrace_ind
    (P := fun s _ => ∀ tr', M.StepReachesTrace prog (fun s' _ => done s') s tr')
    (fun _ _ hd _ => L.stepReachesTrace_here hd)
    (fun _ _ hrun hprog _ ih _ => L.stepReachesTrace_step hrun hprog fun s' hs' => ih s' hs' _)
    h tr'

/-- Untraced `Responsive`: if every request `req` accepted by `requestReady s req` is handled
    (`requestHandled s req s'`) on every execution branch from `s` (proved from the empty trace),
    then `s` is responsive at every trace `tr`. -/
theorem responsive_of_reaches (L : MachineOpLaws M) {prog : M.Program} {Request : Type}
    {requestReady : M.State → Request → Prop}
    {requestHandled : M.State → Request → M.State → Prop} {s : M.State}
    (hresp : ∀ req, requestReady s req →
      M.StepReachesTrace prog (fun s' _ => requestHandled s req s') s [])
    (tr : List M.Effect) :
    Responsive M prog (fun s _ req => requestReady s req)
      (fun s _ req s' _ => requestHandled s req s') s tr :=
  fun req hr => stepReachesTrace_untraced L (hresp req hr) tr

/-- Add untraced `Responsive` at every reachable point to a `ProcessPartialRunsTo` proof, from
    an inductive state invariant `Inv` and per-request reachability at every `Inv` state. -/
theorem processPartialRunsTo_and_responsive (L : MachineOpLaws M) {prog : M.Program}
    {s0 : M.State} {post : ProcessOutcome → Prop} {oom : M.State → Prop}
    {tracePost : ProcessOutcome → List M.Effect → Prop}
    {always₀ : M.State → List M.Effect → Prop} {Inv : M.State → Prop} {Request : Type}
    {requestReady : M.State → Request → Prop}
    {requestHandled : M.State → Request → M.State → Prop}
    (h : ProcessPartialRunsTo M prog s0 post oom tracePost always₀)
    (h0 : Inv s0) (hstep : ∀ s s', Inv s → M.Step prog s s' → Inv s')
    (hresp : ∀ s, Inv s → ∀ req, requestReady s req →
      M.StepReachesTrace prog (fun s' _ => requestHandled s req s') s []) :
    ProcessPartialRunsTo M prog s0 post oom tracePost
      (Responsive M prog (fun s _ req => requestReady s req)
        (fun s _ req s' _ => requestHandled s req s')) :=
  processPartialRunsTo_of_always h fun _ tr hs =>
    responsive_of_reaches L (hresp _ (inv_of_stepsTrace L hstep hs h0)) tr

/-- Whole-binary `processPartialRunsTo_and_inv`: add a trace-independent `always` to an
    `ElfPartialRunsTo` proof from an inductive invariant `Inv inputs` holding at every loaded
    initial state. -/
theorem elfPartialRunsTo_and_inv (L : MachineOpLaws M) {elfBytes : List (BitVec 8)}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → M.State → Prop} {prog : M.Program}
    {tracePost : ProcessInputs → ProcessOutcome → List M.Effect → Prop}
    {always₀ : ProcessInputs → M.State → List M.Effect → Prop}
    {Inv always : ProcessInputs → M.State → Prop}
    (h : ElfPartialRunsTo M elfBytes pre post oom prog tracePost always₀)
    (h0 : ∀ img inputs s0, M.parseElf elfBytes = .ok img → pre inputs →
      M.loadState img inputs = .ok s0 → Inv inputs s0)
    (hstep : ∀ inputs s s', Inv inputs s → M.Step prog s s' → Inv inputs s')
    (himp : ∀ inputs s, Inv inputs s → always inputs s) :
    ElfPartialRunsTo M elfBytes pre post oom prog tracePost (fun inputs s _ => always inputs s) := by
  obtain ⟨img, hparse, hrun⟩ := h
  refine ⟨img, hparse, fun inputs hpre => ?_⟩
  obtain ⟨s0, hload, hpart⟩ := hrun inputs hpre
  exact ⟨s0, hload, processPartialRunsTo_and_inv L hpart (h0 img inputs s0 hparse hpre hload) (hstep inputs)
    (himp inputs)⟩

/-- Whole-binary `processPartialRunsTo_and_responsive`: add untraced `Responsive` at every
    reachable point to an `ElfPartialRunsTo` proof. -/
theorem elfPartialRunsTo_and_responsive (L : MachineOpLaws M) {elfBytes : List (BitVec 8)}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → M.State → Prop} {prog : M.Program}
    {tracePost : ProcessInputs → ProcessOutcome → List M.Effect → Prop}
    {always₀ : ProcessInputs → M.State → List M.Effect → Prop}
    {Inv : ProcessInputs → M.State → Prop} {Request : Type}
    {requestReady : M.State → Request → Prop}
    {requestHandled : M.State → Request → M.State → Prop}
    (h : ElfPartialRunsTo M elfBytes pre post oom prog tracePost always₀)
    (h0 : ∀ img inputs s0, M.parseElf elfBytes = .ok img → pre inputs →
      M.loadState img inputs = .ok s0 → Inv inputs s0)
    (hstep : ∀ inputs s s', Inv inputs s → M.Step prog s s' → Inv inputs s')
    (hresp : ∀ inputs s, Inv inputs s → ∀ req, requestReady s req →
      M.StepReachesTrace prog (fun s' _ => requestHandled s req s') s []) :
    ElfPartialRunsTo M elfBytes pre post oom prog tracePost
      (fun _ => Responsive M prog (fun s _ req => requestReady s req)
        (fun s _ req s' _ => requestHandled s req s')) := by
  obtain ⟨img, hparse, hrun⟩ := h
  refine ⟨img, hparse, fun inputs hpre => ?_⟩
  obtain ⟨s0, hload, hpart⟩ := hrun inputs hpre
  exact ⟨s0, hload, processPartialRunsTo_and_responsive L hpart (h0 img inputs s0 hparse hpre hload) (hstep inputs)
    (hresp inputs)⟩

end AtomSep
