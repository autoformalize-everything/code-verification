/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSigStepXCore
-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDX

/-!
# `KeyInd.sig` Dynamic Step Seam (`CanonKiSigStepX`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSigStepX

export KiV2SigGdhDXCore (
  kiTComp_gsupp_eq_kiTSupp
  canonKiTSig_init_short_any
)

export KiV2SigGdhDX (
  canonKiTSig_handle_short
)

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSigStepX
