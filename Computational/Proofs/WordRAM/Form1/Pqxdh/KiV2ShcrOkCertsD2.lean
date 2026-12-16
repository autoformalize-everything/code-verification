/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkDef  -- proof-setup: allow-public-import

/-!
# Split Kernel `kiOkMeta` Certificate — `accArmPost` (`KiV2ShcrOkCertsD2`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkCertsD2

open PqCanonKiShcrCerts (accArmPost2G csAccPost kiS0)
open KiV2ShcrOkDef (kiOkMeta)

theorem ok_accPost_meta (opk : Bool) :
    kiOkMeta (csAccPost opk) (accArmPost2G kiS0 0 0 opk) = true := by cases opk <;> decide +kernel

end Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkCertsD2
