/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.PqTagCapAuth -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.PqTagCapAuth2Cost -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.PqTagCap2KeyIndSide -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.PqTagCapSig -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.CostAlg.RedHonest -- proof-setup: allow-public-import

/-! # Two-stage handler cost from `totalCost` (`TwoStageFuelsQ0`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.TwoStageFuelsQ0

open OracleSpec
open _root_.ReductionDsl (Sig Ops Ty Iface GameCodec TwoStageCostedReduction)
open Computational.Proofs.ReductionDsl.CostAlg.RedHonest (handlePre_cost_le_totalCost
  handlePost_cost_le_totalCost)

/-- From `totalCost ≤ c` at `1 ≤ q`: the handler costs are `≤ c`. -/
theorem handleCost_le_of_totalCost {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι}
    {I : Iface Sg T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec Sg G}
    {rIn aIn aOut ch rIn2 out : Ty Sg}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) {q c : Nat} (hq : 1 ≤ q)
    (hc : R.totalCost q ≤ c) : max R.handlePre.cost R.handlePost.cost ≤ c :=
  Nat.max_le.mpr ⟨le_trans (handlePre_cost_le_totalCost R hq) hc,
    le_trans (handlePost_cost_le_totalCost R hq) hc⟩

end Computational.Proofs.WordRAM.Form1.TwoStageFuelsQ0
