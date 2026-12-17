/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptRecRelPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecTieSeedEqPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDec -- proof-setup: allow-public-import
public import LibsignalBinary.UntrustedSpecs.Wire.TripleRatchetDefs
public import Symbolic.Proofs.Swarm.CREF.RecvWire.AcceptNewRecTieSeedShapePure -- proof-setup: allow-public-import

/-!
# Skipped-Key Decrypt Step Lemmas at General Traces

Characterizes the post-move trace `decSkippedTr` for a `decryptSkipped` move at an arbitrary
`runTraceMoves r₀ ms`, and establishes `TRNsBound`, singleton `PureTRRecordStateInv`, and
surviving skipped-key invariants across `decSkippedTr`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep

abbrev a2b_runTrace_decryptSkipped := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.a2b_runTrace_decryptSkipped

abbrev a2b_trNsBound_decSkipped := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.a2b_trNsBound_decSkipped

/-- Establishes `PureTRRecordStateInv` for the singleton update assigning `newBytes` to `p`
after a `decSkippedTr` transition. -/
abbrev a2b_trRecordStateInv_decSkipped_single := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.a2b_trRecordStateInv_decSkipped_single

/-- Preserves the skipped-key invariant across `decSkippedTr` for any key distinct from the
consumed `(seed, ctr, rIdx)` triple. -/
abbrev a2b_hsk'_decSkipped := @Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure.a2b_hsk'_decSkipped

end Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep
