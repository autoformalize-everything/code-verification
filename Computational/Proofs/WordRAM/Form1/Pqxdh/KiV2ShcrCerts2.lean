/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts  -- proof-setup: allow-public-import

/-!
# Split Kernel-Reduced `evalCompDXG` Certificates (`KiV2ShcrCerts2`)

Untrusted proof module (`std3` axioms only). Isolates `cert_initPost` and `cert_accPost` so
`PqCanonKiShcrCerts`, `KiV2ShcrCerts2`, and `PqCanonKiShcrArms` each stay strictly `<= 60s`
and `< 4.5 GB` RSS.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrCerts2

open _root_.SignalPqxdh (Setup)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (accQTy initQTy)
open SignalPqxdh.AtomicLift (embedTy)
open PqCanonKiShcrCerts (accArmPost2G bytesBot canonX certPairOK certPairOK_congr_cXP
  csAccPost csInitPost erase_accArmPost2G erase_initArmPost2G initArmPost2G kiS0 polyOn
  rShpHon rShpRaw stShpHon stShpRaw)
open WireIso (pqPrimToAuthC)

theorem cert_initPost (S : Setup) (M K : ℕ) (opk : Bool) :
    certPairOK csInitPost
      (.cons (bytesBot ⟨0, 1⟩ (embedTy initQTy)) (.cons stShpRaw .nil))
      (.cons (bytesBot ⟨0, 1⟩ (embedTy initQTy)) (.cons stShpHon .nil))
      (rShpRaw _, stShpRaw) (rShpHon _, stShpHon) polyOn
      (canonX (pqPrimToAuthC (initArmPost2G S M K opk))) = true := by
  rw [certPairOK_congr_cXP _ _ _ _ _ _ _ _ (erase_initArmPost2G S M K opk)]
  cases opk <;> decide +kernel

theorem cert_accPost (S : Setup) (M K : ℕ) (opk : Bool) :
    certPairOK (csAccPost opk)
      (.cons (bytesBot ⟨0, 1⟩ (embedTy accQTy)) (.cons stShpRaw .nil))
      (.cons (bytesBot ⟨0, 1⟩ (embedTy accQTy)) (.cons stShpHon .nil))
      (rShpRaw _, stShpRaw) (rShpHon _, stShpHon) polyOn
      (canonX (pqPrimToAuthC (accArmPost2G S M K opk))) = true := by
  rw [certPairOK_congr_cXP _ _ _ _ _ _ _ _ (erase_accArmPost2G S M K opk)]
  cases opk <;> decide +kernel

end Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrCerts2
