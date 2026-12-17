/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib.Tactic.ToDual
public import Symbolic.Specifications.Model.Instance
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepRatchetDHProvPure -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Prelude

/-!
# Skipped-Key Usage Bounds on Reachable Composed Traces

Re-exports skipped-key usage bounds on reachable composed traces.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.CliPure.TR

cref_open

def TRSkippedUsedLt (tr : ExecTrace) : Prop :=
  ∀ s k i, tr.EventLoggedAt (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyUsed s k) i → k < tr.length

abbrev trSkippedUsedLt_reachable :=
  @Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.trSkippedUsedLt_reachable

/-- On any reachable composed trace `tr`, `skippedKeyUsedB tr k = false` for `tr.length ≤ k`. -/
abbrev skippedKeyUsedB_of_ge_length_tr :=
  @Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.skippedKeyUsedB_of_ge_length_tr

end Symbolic.Swarm.CREF.CliPure.TR
