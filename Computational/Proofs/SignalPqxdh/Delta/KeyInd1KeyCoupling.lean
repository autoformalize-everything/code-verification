/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyDefs

/-!
# Costed `ReductionDsl` Assembly for One-Key PQXDH δ Key Indistinguishability

**Checked by Lean.** Packages the atomic `sig` and `shcr` costed reductions with a parameterized
`GapDhWithSign` reduction into `pqxdhKeyInd1KeyCostedFamily` and assembles `PqxdhKeyIndSecureδ`
from syntactic, semantic, `G0 -> G3`, and `G3` reduction obligations.
-/

public section

set_option autoImplicit false

open _root_.ReductionDsl
open SignalPqxdh
open SignalPqxdh.Costed (pqSigAndDdhIface)
open SignalPqxdh.Security
open Proofs.SignalPqxdh.Security

namespace Proofs.SignalPqxdh.Security.PqxdhDelta

/-- Assembles `PqxdhKeyIndSecureδ S` from an activity-bounded costed reduction family and its
    syntactic, semantic, `G0 -> G3`, and `G3` obligations. -/
theorem pqxdhKeyIndSecureδ_of_activeFamily (S : Setup)
    (R : KeyIndCostedReductionFamily S)
    (hCost : KeyIndCostedReductionBounds S R)
    (hQuery : KeyIndReductionQueryBounds S R.eval)
    (hHop : KI1KeyActiveHopG0G3Stmt S R.eval.sig R.eval.shcr)
    (hG3 : KI1KeyActiveG3BoundStmt S R.eval.gdh) :
    PqxdhKeyIndSecureδ S :=
  ⟨R, hCost, hQuery, pqxdh_1key_key_ind_active_withδ_of_hops S R.eval.sig R.eval.shcr R.eval.gdh hHop hG3⟩

end Proofs.SignalPqxdh.Security.PqxdhDelta
