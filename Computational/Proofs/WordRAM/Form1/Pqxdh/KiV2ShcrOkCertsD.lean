/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkDef  -- proof-setup: allow-public-import

/-!
# Split Kernel `tryPause` Certificate (`KiV2ShcrOkCertsD`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkCertsD

open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (initQTy)
open SignalPqxdh.AtomicLift (embedTy)
open PqCanonKiShcrArms (tryPauseC)
open PqCanonKiShcrCerts (bytesBot csInitPost csTryPause initArmPost2G kiS0 stShpRaw)
open KiV2ShcrOkDef (kiOkC kiOkMeta)

theorem ok_tp (opk : Bool) :
    kiOkC csTryPause (.cons stShpRaw.1 (.cons (bytesBot ⟨0, 1⟩ (embedTy initQTy)) .nil))
      (tryPauseC kiS0 0 opk) = true := by cases opk <;> decide +kernel

theorem ok_initPost_meta (opk : Bool) :
    kiOkMeta csInitPost (initArmPost2G kiS0 0 0 opk) = true := by cases opk <;> decide +kernel

end Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkCertsD
