/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean.Elab.Tactic.Basic

/-! # `kernel_rfl` tactic (`LenAIRfl`) -/

public section

namespace Computational.Proofs.WordRAM.Compile.LenAIRfl

open Lean Elab Tactic Meta in
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let some (_, l, _) := (← instantiateMVars (← g.getType)).eq? | throwError "kernel_rfl: not eq"
  g.assign (← mkEqRefl l)
  replaceMainGoal []

/--
error: (kernel) declaration type mismatch, 'Computational.Proofs.WordRAM.Compile.LenAIRfl.kernel_rfl_rejects_false' has type
  2 + 2 = 2 + 2
but it is expected to have type
  2 + 2 = 5
-/
#guard_msgs (error) in
theorem kernel_rfl_rejects_false : (2 : Nat) + 2 = 5 := by kernel_rfl

end Computational.Proofs.WordRAM.Compile.LenAIRfl
