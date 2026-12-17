/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.PqT1TightHalts  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeFuel  -- proof-setup: allow-public-import
public import Computational.Proofs.IntermediateSpecs.Pqxdh.HeadlineRAM  -- proof-setup: allow-public-import

/-!
# Numeric side condition from the trusted form-1 hypotheses (`PqTagCapNumeric`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.PqTagCapNumeric

open _root_.MainSecurity (RAMWordWindow RAMWidthOK ramTime)
open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Security (stepCostBudget)
open _root_.SignalPqxdh.Security.RAM (pqxdhRAMTime)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (time_lt_two_pow_of_ramWidthOK)

/-- `stepCostBudget S b < 2 ^ 192` from the trusted form-1 hypotheses. -/
theorem hB192_of_trusted (S : Setup) (b : QueryBudget) {w n : Nat} (hW : RAMWordWindow w)
    (hO : RAMWidthOK w (2 * pqxdhRAMTime S b n) n) : stepCostBudget S b < 2 ^ 192 := by
  have hT := time_lt_two_pow_of_ramWidthOK hO
  have hw : (2 : Nat) ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by norm_num) hW.2
  have hc : stepCostBudget S b ≤ 2 * pqxdhRAMTime S b n := by
    rw [Computational.Proofs.WordRAM.Form1.PqT1TightHalts.stepCostBudget_eq_RAM]
    unfold pqxdhRAMTime ramTime; simp only [_root_.MainSecurity.RAMBound.ramTimeK]; omega
  omega

end Computational.Proofs.WordRAM.Form1.PqTagCapNumeric
