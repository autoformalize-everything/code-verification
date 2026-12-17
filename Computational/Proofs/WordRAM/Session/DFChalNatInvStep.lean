/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SessRestRegimeChalNatInv  -- proof-setup: allow-public-import compatibility re-export shim for dfExtra and dfExtra_chalNat_init

/-!
# `#52` `Extra := HonestSerLeDF ∧ DFChalNatInv` Init (`DFChalNatInvStep`)

**Not trusted** (`Computational/Proofs/` only). Thin re-export shim over
`SessRestRegimeChalNatInv` exporting `dfExtra` and `dfExtra_chalNat_init`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.DFChalNatInvStep

export SessRestRegimeChalNatInv (dfExtra dfExtra_chalNat_init)

end Computational.Proofs.WordRAM.Session.DFChalNatInvStep
