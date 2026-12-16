/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.MacroE2E

/-! # Sharp compiled time from a fuel-sum bound (`CompileTimeSharp`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompileTimeSharp

open OracleSpec
open _root_.ReductionDsl (Sig Ty Ops Iface GameCodec CostedReduction)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode codecRC)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRed35 compileRed35_time_le_budget
  codecRC_phaseOverhead_le_budget)
open Computational.Proofs.WordRAM.Compile.MacroE2E (codec_const_le)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {κ' : Type} {G : OracleSpec κ'} {Cd : GameCodec S G}

theorem time_of_sum_sharp {rIn aIn aOut out : Ty S} (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (q xI xS xF X : Nat)
    (hsum : xI + q * xS + xF ≤ X) (cc : CodecCode S) (FB HB dst cC cC0 n : Nat)
    (hcc : cc.tD + cc.tS ≤ cC * (n + 1) + cC0) :
    let P := compileRed35 w E EC R (codecRC w E EC R cc FB HB dst xI xS xF)
    P.tInit + q * P.tStep + P.tFin ≤
      35 * R.totalCost q + X + (2 * cC + 2 * cC0 + 18) * (q + 1) * (n + 1) + 15 := by
  have hx : (q + 2) * cC0 + (xI + q * xS + xF) ≤
      0 * R.totalCost q + (2 * cC0) * (q + 1) * (n + 1) + X := by
    have := codec_const_le q n cC0; omega
  have hover := codecRC_phaseOverhead_le_budget w E EC R cc FB HB dst xI xS xF hcc hx
  have h := compileRed35_time_le_budget w E EC R _ hover (le_refl (R.totalCost q))
  have e : (35 + 0) * R.totalCost q = 35 * R.totalCost q := by ring
  rw [e] at h; dsimp only; omega

end Computational.Proofs.WordRAM.Compile.CompileTimeSharp
