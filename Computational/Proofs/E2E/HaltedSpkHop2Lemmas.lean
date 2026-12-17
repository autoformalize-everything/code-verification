/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.HaltedSpkHop2Init -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.HaltedSpkHop2Phase0 -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.HaltedSpkHop2Phase2Last -- proof-setup: allow-public-import

/-!
# Tracker-Halted Hop-2 Hybrid Lemmas

Re-exports the tracker-halted Hop-2 initial bridge, hybrid step `k → k + 1`, and terminal hybrid
bound.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.E2E.HaltedSpkHop2Lemmas

export Computational.Proofs.E2E.HaltedSpkHop2Init (
  evalDist_spkLeakRedTrackHalted_apply_le_hop2PrgRedKTrackHalted_zero)
export Computational.Proofs.E2E.HaltedSpkHop2Phase0 (
  evalDist_hop2PrfRedKTrackHalted_true_le_hop2PrgRedKTrackHalted_succ)
export Computational.Proofs.E2E.HaltedSpkHop2Phase2Last (
  evalDist_hop2PrfRedKTrackHalted_last_le)

end Computational.Proofs.E2E.HaltedSpkHop2Lemmas
