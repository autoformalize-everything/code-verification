/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSigStepX
-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiGdhStepX
-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhClose

/-!
# Unconditional `KeyInd` `sig` & `gdh` Simulation Closure Seam (`CanonKiSimCloseT`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSimCloseT

export KiV2SigGdhDXCore (
  canonKiTGdh_init_short_any
)

export KiV2SigGdhClose (
  kiTSigCloseInv
  kiTGdhCloseInv
  kiTSig_phaseFacts_closed
  kiTGdh_phaseFacts_closed
)

export KiV2SigGdhClose (
  kiTSig_kernelSim1_closed
  kiTGdh_kernelSim1_closed
  keyIndSimHoleHypsT_of_shcr_closed
  canonKiSimCloseT_witness_regimeB_w192_n20_q30
)

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSimCloseT

-- AUTO-BRIDGE BEGIN
namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSimLeavesT
export KiV2SigGdhClose (sigDdhAnsHonest_to_keyIndNativeSigDdhAns)
end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSimLeavesT
-- AUTO-BRIDGE END
