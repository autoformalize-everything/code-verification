/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`kiSdJ` / `kiPrJ`, `Arm{1,2}PhaseFacts`, reductions in downstream)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves
-- proof-setup: allow-public-import (`AuthDomShort` in downstream)
public import Computational.Proofs.WordRAM.Form1.PqAuthAnsBg

/-!
# `Auth` Re-Sampled Compiler Interfaces (`PqCanonAuthArmLeaves`)

Untrusted, proofs only. Exports the re-sampled `pqPrfMkIface` / `pqPrfHmacIface` compiler
interfaces and `WireSec` wrappers (`auMkJ`, `auMkWS`, `auHmJ`, `auHmWS`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves

open _root_.SignalPqxdh.Costed (pqPrfHmacIface pqPrfMkIface)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (pqPrfHmacWireSecW pqPrfMkWireSecW
  tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)

/-- The re-sampled `Auth` message-key PRF compiler interface at width `w` (`6 ≤ w`). -/
abbrev auMkJ (w : ℕ) (hw6 : 6 ≤ w) := reSampI pqPrfMkIface
  (pqBaseSampFn w (by omega) : SampFn pqPrfMkIface)

/-- The re-sampled message-key PRF `WireSec`. -/
abbrev auMkWS (w : ℕ) (hw6 : 6 ≤ w) :=
  (pqPrfMkWireSecW tightWidths).reSamp (pqBaseSampFn w (by omega) : SampFn pqPrfMkIface)

/-- The re-sampled `Auth` HMAC PRF compiler interface at width `w`. -/
abbrev auHmJ (w : ℕ) (hw : 0 < w) := reSampI pqPrfHmacIface
  (pqBaseSampFn w hw : SampFn pqPrfHmacIface)

/-- The re-sampled HMAC PRF `WireSec`. -/
abbrev auHmWS (w : ℕ) (hw : 0 < w) :=
  (pqPrfHmacWireSecW tightWidths).reSamp (pqBaseSampFn w hw : SampFn pqPrfHmacIface)

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves
