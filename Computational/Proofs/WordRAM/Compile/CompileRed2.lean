/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompileRed  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.TwoStage  -- proof-setup: allow-public-import

/-! # Compiled two-stage transducer (`CompileRed2`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompileRed2

open _root_.MainSecurity (TwoStageRAMTransducer)
open _root_.ReductionDsl (Sig Ty Ops Iface GameCodec TwoStageCostedReduction)
open ExprCompile (ExtCode)
open CompCompile (ExtCodeC)
open CompileRed (PhaseCode compilePhase phaseFuel)
open TwoStage (mkTwoStage)
open OracleSpec

structure RedCode2 where
  init : PhaseCode
  pre : PhaseCode
  cd : PhaseCode
  res : PhaseCode
  post : PhaseCode
  fin : PhaseCode

@[expose] def compileRed2 {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {κ : Type} {G : OracleSpec κ} {C : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
    (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out) (rc : RedCode2) :
    TwoStageRAMTransducer :=
  mkTwoStage (compilePhase w E EC rc.init R.init) (compilePhase w E EC rc.pre R.handlePre)
    (compilePhase w E EC rc.cd R.chDone) (compilePhase w E EC rc.res R.resume)
    (compilePhase w E EC rc.post R.handlePost) (compilePhase w E EC rc.fin R.finish)
    (phaseFuel 28 rc.init R.init) (phaseFuel 28 rc.pre R.handlePre) (phaseFuel 28 rc.cd R.chDone)
    (phaseFuel 28 rc.res R.resume) (phaseFuel 28 rc.post R.handlePost)
    (phaseFuel 28 rc.fin R.finish)

end Computational.Proofs.WordRAM.Compile.CompileRed2
