/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompileSim2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompileOn  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWordSpecSum  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompileSimOn

/-! # Tag- and op-relativized two-stage `RedGenOK` (`CompileSim2On`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompileSim2On

open OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros)
open _root_.ReductionDsl (Sig Ty Ops Iface GameCodec TwoStageCostedReduction)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec AnsPred)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (SampCode SampCodeOK QueryCode
  CompMapCfmCode CompMapCfmOK asmExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (asmCompileComp_okOn_on)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (RedGenOK)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

structure RedQueriesIn2 (U : I.Tag → Prop)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) : Prop where
  init : QueriesIn U R.init
  handlePre : QueriesIn U R.handlePre
  chDone : QueriesIn U R.chDone
  resume : QueriesIn U R.resume
  handlePost : QueriesIn U R.handlePost
  finish : QueriesIn U R.finish

theorem gen2_of_asmOn_ops {B w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {P : O.Op → Prop} (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (mc : CompMapCfmCode) (U : I.Tag → Prop)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (hE : ExtOKOn P w M enc B E) (hsc : SampCodeOK (O := O) w M enc A B sc)
    (hqc : QueryCodeOKOn (O := O) w M enc A B U qc) (hmc : CompMapCfmOK (O := O) w M enc A B mc)
    (hO : Red2Ops P R) (hU : RedQueriesIn2 U R) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) :
    RedGenOK B w M enc A E (asmExtCodeC sc qc mc) R where
  init hX := asmCompileComp_okOn_on E sc qc mc U hE hsc hqc hmc hB hw hX hO.1 hU.init
  handlePre hX := asmCompileComp_okOn_on E sc qc mc U hE hsc hqc hmc hB hw hX hO.2.1 hU.handlePre
  chDone hX := asmCompileComp_okOn_on E sc qc mc U hE hsc hqc hmc hB hw hX hO.2.2.1 hU.chDone
  resume hX := asmCompileComp_okOn_on E sc qc mc U hE hsc hqc hmc hB hw hX hO.2.2.2.1 hU.resume
  handlePost hX :=
    asmCompileComp_okOn_on E sc qc mc U hE hsc hqc hmc hB hw hX hO.2.2.2.2.1 hU.handlePost
  finish hX := asmCompileComp_okOn_on E sc qc mc U hE hsc hqc hmc hB hw hX hO.2.2.2.2.2 hU.finish

end Computational.Proofs.WordRAM.Compile.CompileSim2On
