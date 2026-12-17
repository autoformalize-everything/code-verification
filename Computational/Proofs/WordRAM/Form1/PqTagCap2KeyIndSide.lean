/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.PqT1TightHalts -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindShcrBoundsH

/-! # Hoisted KeyInd `shcr` total-cost bound (`PqTagCap2KeyIndSide`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.PqTagCap2KeyIndSide

open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Security (stepCostBudgetRAM)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (shcrKeyInd1KeyKindAtomicProgH)

/-- `hc` at the trusted cost budget. -/
theorem shcrKH_totalCost_le_RAM (S : Setup) (b : QueryBudget) :
    (shcrKeyInd1KeyKindAtomicProgH S b).totalCost b.q_total ≤ stepCostBudgetRAM S b :=
  Computational.Proofs.WordRAM.Form1.PqT1TightHalts.stepCostBudget_eq_RAM S b ▸
    Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindShcrBoundsH.shcrKeyInd1KeyKindAtomicProgH_totalCost_le
      S b

end Computational.Proofs.WordRAM.Form1.PqTagCap2KeyIndSide
