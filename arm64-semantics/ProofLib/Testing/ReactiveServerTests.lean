/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib

/-!
# Regression Tests for Server Bridges (`always`, `Responsive`)

Covers, over AArch64 `ProcessPartialRunsTo` / `ElfPartialRunsTo`:
1. The default `always` is `True` (existing statements are unchanged) and an explicit `always`
   holds at the initial state (`always_at_start`), so `always := fun _ _ => False` is refutable.
2. Positive uses of `Responsive` and of the whole-binary bridges
   `elfPartialRunsTo_always_of_inv` and `elfPartialRunsTo_responsive_of_reaches`.
3. Negative (`#guard_msgs`): a bare step-safety disjunction no longer typechecks as
   `ProcessPartialRunsTo` without the `always` conjunct.
-/

public section

set_option autoImplicit false

namespace AtomSep.Testing.ReactiveServer

open Arm64 Arm64.Process AtomSep

/-- The default `always` is `True`: omitting it gives the same statement. -/
example (prog : Program) (s0 : State) (post : ProcessOutcome → Prop) (oom : State → Prop) :
    ProcessPartialRunsTo prog s0 post oom =
      ProcessPartialRunsTo prog s0 post oom (fun _ _ => True) (fun _ _ => True) := rfl

/-- `always` is checked at the initial state with the empty trace. -/
theorem always_at_start {prog : Program} {s0 : State} {post : ProcessOutcome → Prop}
    {oom : State → Prop} {tracePost : ProcessOutcome → List Effect → Prop}
    {always : State → List Effect → Prop}
    (h : ProcessPartialRunsTo prog s0 post oom tracePost always) : always s0 [] :=
  (h s0 [] (StepsTrace.refl s0)).1

/-- Non-vacuity of `always`: `always := fun _ _ => False` is never satisfiable. -/
theorem not_processPartialRunsTo_always_false (prog : Program) (s0 : State)
    (post : ProcessOutcome → Prop) (oom : State → Prop)
    (tracePost : ProcessOutcome → List Effect → Prop) :
    ¬ ProcessPartialRunsTo prog s0 post oom tracePost (fun _ _ => False) :=
  fun h => always_at_start h

/-- Positive: requests already handled at the current state make it responsive (zero steps). -/
example {prog : Program} {s : State} {tr : List Effect}
    {requestReady : State → Nat → Prop} {requestHandled : State → Nat → State → Prop}
    (hdone : ∀ req, requestReady s req → requestHandled s req s) :
    Responsive prog (fun s _ req => requestReady s req)
      (fun s _ req s' _ => requestHandled s req s') s tr :=
  fun req hr => StepReachesTrace.here (hdone req hr)

/-- Positive: whole-binary bridges compose. -/
example {elfBytes : List (BitVec 8)} {pre : ProcessInputs → Prop}
    {post : ProcessInputs → ProcessOutcome → Prop} {Inv : ProcessInputs → State → Prop}
    {requestReady : State → Nat → Prop} {requestHandled : State → Nat → State → Prop}
    (h : ElfPartialRunsTo elfBytes pre post)
    (h0 : ∀ img inputs s0, ElfImage.parse elfBytes = .ok img → pre inputs →
      img.loadState inputs = .ok s0 → Inv inputs s0)
    (hstep : ∀ inputs s s', Inv inputs s → Step Program.pureMem s s' → Inv inputs s')
    (hresp : ∀ inputs s, Inv inputs s → ∀ req, requestReady s req →
      StepReachesTrace Program.pureMem (fun s' _ => requestHandled s req s') s []) :
    ElfPartialRunsTo elfBytes pre post
      (always := fun _ => Responsive Program.pureMem (fun s _ req => requestReady s req)
        (fun s _ req s' _ => requestHandled s req s')) ∧
    ElfPartialRunsTo elfBytes pre post (always := fun inputs s _ => Inv inputs s) :=
  ⟨Process.elfPartialRunsTo_responsive_of_reaches h h0 hstep hresp,
   Process.elfPartialRunsTo_always_of_inv h h0 hstep fun _ _ h => h⟩

-- Negative: the step-safety disjunction alone no longer proves `ProcessPartialRunsTo`; the
-- `always` conjunct must be supplied.
/-- error: Type mismatch -/
#guard_msgs (error, substring := true) in
example {prog : Program} {s0 : State} {post : ProcessOutcome → Prop}
    (h : ∀ s' tr, StepsTrace prog s0 s' tr →
      (∃ out, ProcessTerminatedOutcome s' out ∧ post out ∧ True) ∨
      (s'.status = .OutOfMemory ∧ False) ∨
      (s'.status = .Running ∧ ∃ s'', Step prog s' s'')) :
    ProcessPartialRunsTo prog s0 post := h

end AtomSep.Testing.ReactiveServer
