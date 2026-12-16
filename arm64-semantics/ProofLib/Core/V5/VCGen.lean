/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import ProofLib.Core.V5.MidProg.VCGen
public import ProofLib.Core.V5.Tier1.VCGen
public import ProofLib.Core.V5.CfgCases

/-!
# Unified `Sym.Grind`-Backed `v5_vcgen` Entry Point (`ProofLib.Core.V5.VCGen`)

- **Layer / Role**: ISA-agnostic V5 tactic umbrella (`prooflib-core`, `Role::Proof`, zero target-ISA
  imports, zero extra axioms).
- **Exports**:
  - `v5_vcgen` / `v5_vcgen [h₁, h₂, ...]`: automated basic-block VC generator backed by Lean
    `v4.36.0`'s persistent `Sym.Grind.Goal` E-graph. Automatically dispatches to:
    - **Tier 0 (`MidProg` / `EnvsEntails`)**: `CorePureEval` straight-line stepping, `Sym.Grind`
      dead-branch pruning & branch splitting, E-graph pointer/offset & slice load/store resolution,
      CFG-table `hJump` dispatch, and `Term.ret` reclamation/framing.
    - **Tier 1 (`BufReaches` / `BufFuncMReaches`)**: auto-indexed `BufCell` load/store with
      `Sym.Grind` bounds discharge, dead-branch pruning & splitting, `hJump` dispatch, and pure
      VC closing.
  - `v5_vcgen_block` / `v5_vcgen_block [h₁, ...]`: single-block variant stopping at CFG block
    exits (ideal inside `v5_cfg_cases` cutpoint tables and loops).
-/

set_option autoImplicit false

namespace ProofLib.Core.V5

public section

syntax (name := v5VcgenStx) "v5_vcgen" (" [" term,* "]")? : tactic
syntax (name := v5VcgenBlockStx) "v5_vcgen_block" (" [" term,* "]")? : tactic

end

public meta section

open Lean Meta Elab Tactic

/-- Classify whether the current goal belongs to Tier 1 (`BufReaches` / `BufFuncMReaches`) or
    Tier 0 (`MidProg` / `EnvsEntails`). -/
private partial def isTier1BufGoal (e : Expr) : MetaM Bool := do
  let e := (← instantiateMVars e).consumeMData
  if e.isAppOfArity ``BufReaches 9 || e.isAppOfArity ``BufFuncMReaches 4 then
    return true
  if e.isAppOfArity ``ite 5 then
    if ← isTier1BufGoal (e.getArg! 3) then return true
    return ← isTier1BufGoal (e.getArg! 4)
  return false

private def evalV5VCGenCore (stopAtBr : Bool) (hintStxs : Array (TSyntax `term)) : TacticM Unit :=
  withMainContext do
  let hints ← hintStxs.mapM fun t => elabTerm t none
  let g0 ← getMainGoal
  let ty ← g0.withContext do instantiateMVars (← g0.getType)
  if ← g0.withContext (isTier1BufGoal ty) then
    runBufVCGen stopAtBr hints
  else if (← isIpmGoal g0) || (← g0.withContext (extractProgEntails? ty)).isSome ||
          ty.consumeMData.isAppOfArity ``ite 5 then
    runMidVCGen stopAtBr hints
  else
    -- Pure `Prop` VC fallback: try closing with `Sym.Grind`.
    let closed ← g0.withContext do
      withV5Grind do
        let gg ← v5GrindSync none g0
        v5GrindClosePure? gg 50000
    if closed then
      replaceMainGoal []
    else
      throwError "v5_vcgen: goal is not a V5 Tier-0 (`MidProg`/`EnvsEntails`), Tier-1 (`BufReaches`), or closable pure VC"

@[tactic v5VcgenStx]
public def evalV5Vcgen : Tactic := fun stx => do
  let hints : Array (TSyntax `term) := match stx with
    | `(tactic| v5_vcgen [$ts,*]) => ts.getElems
    | _ => #[]
  evalV5VCGenCore false hints

@[tactic v5VcgenBlockStx]
public def evalV5VcgenBlock : Tactic := fun stx => do
  let hints : Array (TSyntax `term) := match stx with
    | `(tactic| v5_vcgen_block [$ts,*]) => ts.getElems
    | _ => #[]
  evalV5VCGenCore true hints

end

end ProofLib.Core.V5
