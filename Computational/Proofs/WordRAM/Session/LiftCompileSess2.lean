/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.LiftCompileSess  -- proof-setup: allow-public-import

/-!
# Two-stage `addRest` DSL simulation equality (SC2)

Untrusted, proofs only. Exports `simulateQ_liftRestRed2_run` reducing a two-stage `liftRestRed2`
run answered through `ans` to the underlying DSL two-stage run.
-/

public section

set_option autoImplicit false

open _root_.ReductionDsl (Sig Ty Ops Iface GameCodec TwoStageCostedReduction)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed OpQTbl SampQTbl AnsOK RestQ
  simulateQ_liftRed2_eval1 simulateQ_liftRed2_eval2 inlRed2_eval1 inlRed2_eval2)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed2)

namespace Computational.Proofs.WordRAM.Session.LiftCompileSess2

open OracleComp OracleSpec

/-- The lifted two-stage run is answered by `ans` as the DSL two-stage run. -/
theorem simulateQ_liftRestRed2_run {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S T} {Emb : TEmbed T T'}
    {tbl : OpQTbl O T'} {stbl : SampQTbl I T'} {Rt : RestQ S T'}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
    {ans : QueryImpl T' (OracleComp T)} (hA : AnsOK I Emb tbl stbl ans)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote)
    (q₁ q₂ : ℕ) (y : rIn2.denote) (dflt : aOut.denote) :
    simulateQ ans ((liftRestRed2 I Emb tbl stbl Rt R).eval1 Adv x q₁ dflt >>= fun o =>
        (liftRestRed2 I Emb tbl stbl Rt R).eval2 o.2 y q₂ dflt) =
      (R.eval1 Adv x q₁ dflt >>= fun o => R.eval2 o.2 y q₂ dflt) := by
  simp only [liftRestRed2, inlRed2_eval1, inlRed2_eval2]
  rw [simulateQ_bind, simulateQ_liftRed2_eval1 hA]
  simp only [simulateQ_liftRed2_eval2 hA]

end Computational.Proofs.WordRAM.Session.LiftCompileSess2
