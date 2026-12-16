/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.UnifiedWalker -- proof-setup: allow-public-import

/-!
# Proof-Producing `MetaM` Abstract-Interpretation Walker Facade (`Compile/AutoAbsInt/WalkerTactic`)

Thin compatibility facade delegating `absint_expr` and `absint_comp` directly to
`AutoAbsIntV2.UnifiedWalker.{runAutoExprV2, runAutoCompV2}` in V1 compatibility mode.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.AutoAbsInt.WalkerTactic

open Lean Elab Tactic
open AutoAbsIntV2.UnifiedWalker (runAutoCompV2 runAutoExprV2)

declare_syntax_cat absintHooksArg
syntax "hooks:=" tacticSeq : absintHooksArg
declare_syntax_cat absintJoinArg
syntax "join:=" tacticSeq : absintJoinArg
declare_syntax_cat absintBaseArg
syntax "base:=" tacticSeq : absintBaseArg
declare_syntax_cat absintLemmasArg
syntax "lemmas:=[" term,* "]" : absintLemmasArg
declare_syntax_cat absintLeafArg
syntax "leaf:=" tacticSeq : absintLeafArg

elab (name := absintExprTac)
    "absint_expr " H:term:max hH:term:max
    hArg:optional(absintHooksArg) jArg:optional(absintJoinArg)
    bArg:optional(absintBaseArg) lArg:optional(absintLemmasArg)
    leafArg:optional(absintLeafArg) : tactic =>
  runAutoExprV2 H hH (hArg.map (·.raw)) (jArg.map (·.raw)) (bArg.map (·.raw))
    (lArg.map (·.raw)) (leafArg.map (·.raw)) none none (v1Mode := true)

elab (name := absintCompTac)
    "absint_comp " H:term:max G:term:max hH:term:max hS:term:max hQ:term:max
    hArg:optional(absintHooksArg) jArg:optional(absintJoinArg)
    bArg:optional(absintBaseArg) lArg:optional(absintLemmasArg)
    leafArg:optional(absintLeafArg) : tactic =>
  runAutoCompV2 H G hH hS hQ (hArg.map (·.raw)) (jArg.map (·.raw)) (bArg.map (·.raw))
    (lArg.map (·.raw)) (leafArg.map (·.raw)) none none (v1Mode := true)

end Computational.Proofs.WordRAM.Compile.AutoAbsInt.WalkerTactic
