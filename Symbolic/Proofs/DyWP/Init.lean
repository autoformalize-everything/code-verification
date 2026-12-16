/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean

/-!
# Pre-Indexed Opt-In Simp Sets & Lightweight Tactics for DyLean Symbolic Proofs (`DyWP.Init`)

Follows the `cslib-frontier` `Init.lean` discipline:
- Declare opt-in domain simp sets in a lightweight root module with zero proof-library imports so
  every downstream module populates them once at attribute-tag time rather than re-indexing huge
  `simp only [...]` lists on every tactic call.
- Never tag operational step functions (`Step.next`, `runSteps`, `gamma`, `gamma'`) with global
  `@[simp]`; keep all rules strictly opt-in in `dylean_gamma_simps`, `dylean_trace_simps`, and
  `dylean_slot_simps`.
-/

set_option autoImplicit false

public section

namespace Symbolic.Proofs.DyWP.Init

/-- Opt-in simp set for DyLean concretization (`gamma`, `gamma'`, `concretize*`, `litOf`,
`ecKey`, `kyberKey`, `spqrKeyBytes`, `randTerm`) algebraic normal-form rules. -/
register_simp_attr dylean_gamma_simps

/-- Opt-in simp set for `DY.ExecTrace` append, length, `at?`, `EventLoggedAt`, `getMessageSentAt`,
`getLocalState`, `runSteps`, `StepsWF`, and `Traceful.run` bind/pure/mk stepping rules. -/
register_simp_attr dylean_trace_simps

/-- Opt-in simp set for `Keygen` CLI slot turn-state algebra (`CliTurnKg.after`, `sentBodiesKg`,
`finalInitIdsKg`, `activeBobBaseKeyKg`, `nextBundleIdsKg`, `SendsFitKg`, `scrubDir`, `samePath`). -/
register_simp_attr dylean_slot_simps

/-- Simplify using the pre-indexed DyLean trace simp set. -/
macro "dy_trace_simp" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [dylean_trace_simps] $(loc)?)

/-- Simplify using the pre-indexed DyLean trace simp set plus extra lemmas. -/
macro "dy_trace_simp" "[" args:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [dylean_trace_simps, $args,*] $(loc)?)

/-- Simplify using the pre-indexed DyLean concretization (`gamma`/`gamma'`) simp set. -/
macro "dy_gamma_simp" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [dylean_gamma_simps] $(loc)?)

/-- Simplify using the pre-indexed DyLean concretization simp set plus extra lemmas. -/
macro "dy_gamma_simp" "[" args:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [dylean_gamma_simps, $args,*] $(loc)?)

/-- Simplify using the pre-indexed `Keygen` CLI slot simp set. -/
macro "dy_slot_simp" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [dylean_slot_simps] $(loc)?)

/-- Simplify using the pre-indexed `Keygen` CLI slot simp set plus extra lemmas. -/
macro "dy_slot_simp" "[" args:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [dylean_slot_simps, $args,*] $(loc)?)

/-- Close chained `DY.Trace.le` goals built from `DY.Trace.append_le` and `DY.Trace.le_refl`. -/
macro "dy_trace_le" : tactic =>
  `(tactic| repeat (first
    | exact DY.Trace.le_refl _
    | exact DY.Trace.append_le _ _
    | assumption
    | refine DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) ?_
    | refine DY.Trace.le_trans _ _ _ ?_ (DY.Trace.append_le _ _)))

end Symbolic.Proofs.DyWP.Init
