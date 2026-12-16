/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DynSpkRegimeEpoch0Kit  -- proof-setup: allow-public-import compatibility re-export of Epoch-0 step helpers
public import Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach  -- proof-setup: allow-public-import transitive Epoch-0 reachability namespace

public section

namespace Computational.Proofs.WordRAM.Session.SpkEpoch0Step

export Computational.Proofs.WordRAM.Session.DynSpkRegimeEpoch0Kit (e0_qenc_ch e0_qenc_dl e0_qenc_ij
  e0_qenc_tr)

end Computational.Proofs.WordRAM.Session.SpkEpoch0Step
