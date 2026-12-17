/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public meta import ProofLib.Solvers.BoundSolve
public import ProofLib.Core.V4.Shallow.Origins
public import ProofLib.Core.V4.Shallow.AllocModel
public import ProofLib.Core.V4.Shallow.OriginsBudget
public import ProofLib.Solvers.BoundSolve

/-!
# ProofLib V4 `Origins` & `AllocModel` Budget Solver (`ProofLib.Core.V4.Tactics.Budget`)

- **Layer / Role**: ISA-agnostic V4 shallow heap-budget tactic (`prooflib-core`, `Role::Proof`,
  zero target-ISA imports).
- **Primary tactics**:
  - `origin_budget_norm` / `origin_budget_norm [h₁, ...]`: normalizes `MemState.liveBytes`,
    `MemState.liveCount`, `Origins.liveBytes`, `Origins.liveCount`, `AllocState`, `AllocDelta`,
    and `OriginsAllocSync` using `@[origin_budget_simp]` and live-origin hypotheses in the local
    context, without ever unfolding `interp`, `wpOp`, `wpOps`, `wpTerm`, `wpBlockFuel`, `wpFn`,
    or `V4Fn`.
  - `origin_budget_solve` / `origin_budget_solve [h₁, ...]`: extends `bound_solve`
    (`ProofLib.Solvers.BoundSolve`) with `origin_budget_norm` and `And`-splitting to discharge
    straight-line and loop `malloc`/`realloc`/`free` byte and block-count conservation goals in
    one tactic call.
-/

set_option autoImplicit false

namespace ProofLib.V4.Tactics

public section

open ProofLib.V4.Shallow

-- Register `OriginsBudget` & `AllocState`/`AllocDelta` equations in `origin_budget_simp`.
attribute [origin_budget_simp]
  Origin.slotBytes_some Origin.slotBytes_none
  Origin.slotLive_some Origin.slotLive_none
  Origins.liveBytes_nil Origins.liveBytes_cons Origins.liveBytes_append
  Origins.liveCount_nil Origins.liveCount_cons Origins.liveCount_append
  freshBytes_nil freshBytes_cons freshBytes_append
  MemState.liveBytes_writeOrigin MemState.liveCount_writeOrigin
  MemState.liveBytes_writeSlice MemState.liveCount_writeSlice
  MemState.liveBytes_storeVal MemState.liveCount_storeVal
  MemState.liveBytes_alloc MemState.liveCount_alloc
  MemState.liveBytes_alloc_free_cancel MemState.liveCount_alloc_free_cancel
  MemState.liveBytes_applyWrites MemState.liveCount_applyWrites
  MemState.liveBytes_applyFresh MemState.liveCount_applyFresh
  MemState.liveBytes_applyConsumed_nil MemState.liveCount_applyConsumed_nil
  MemState.liveBytes_applyCall_consumed_nil MemState.liveCount_applyCall_consumed_nil
  AllocState.empty AllocState.WellFormed AllocState.within
  AllocState.recordAlloc AllocState.recordFree AllocState.recordRealloc
  AllocState.recordReallocGrow AllocState.applyDelta
  AllocDelta.zero AllocDelta.ofAlloc AllocDelta.ofFree AllocDelta.ofRealloc
  AllocDelta.seq AllocDelta.WellFormed AllocDelta.Allows
  checkLiveAllocCap OriginsAllocSync

end

public meta section

open Lean Meta Elab Tactic Term
open ProofLib.V4.Shallow AtomSep.Solvers

/-- Check whether `prop` is already syntactically present in the local context. -/
private def hasBudgetHyp (prop : Expr) : MetaM Bool := do
  for d in (← getLCtx) do
    if !d.isImplementationDetail then
      if (← instantiateMVars d.type) == prop then
        return true
  return false

/-- Assert a derived fact unless an identical hypothesis is already present. -/
private def assertBudgetFact (baseName : Name) (prf : Expr) : TacticM Unit := do
  try
    let ty ← withMainContext do instantiateMVars (← inferType prf)
    if ← withMainContext (hasBudgetHyp ty) then return
    let hName ← mkFreshUserName baseName
    let g ← getMainGoal
    let g' ← g.assert hName ty prf
    let (_, g'') ← g'.intro1P
    replaceMainGoal [g'']
  catch _ => pure ()

/-- Harvest live-origin subtraction equations (`Origins.liveBytes_set_none_of_some`,
    `Origins.liveCount_set_none_of_some`) and lower bounds (`Origins.liveBytes_getElem?_le`,
    `Origins.liveCount_getElem?_pos`) from every local hypothesis matching
    `os[i]? = some (some o)`. -/
private def harvestLiveOriginFacts : TacticM (Array Name) := do
  let mut rwNames : Array Name := #[]
  let decls ← withMainContext do
    let lctx ← getLCtx
    let mut out : Array (FVarId × Expr) := #[]
    for d in lctx do
      if !d.isImplementationDetail then
        out := out.push (d.fvarId, ← instantiateMVars d.type)
    return out
  for (fv, ty) in decls do
    -- Try `Origins.liveBytes_getElem?_le h` and `Origins.liveCount_getElem?_pos h`
    let lePrf? ← withMainContext do
      try some <$> mkAppM ``Origins.liveBytes_getElem?_le #[mkFVar fv]
      catch _ => pure none
    if let some lePrf := lePrf? then
      assertBudgetFact `h_orig_bytes_le lePrf
      let cntPrf? ← withMainContext do
        try some <$> mkAppM ``Origins.liveCount_getElem?_pos #[mkFVar fv]
        catch _ => pure none
      if let some cntPrf := cntPrf? then
        assertBudgetFact `h_orig_cnt_pos cntPrf
      -- Also assert `set_none_of_some` rewrite equations so `simp` eliminates `free` directly.
      let setB? ← withMainContext do
        try some <$> mkAppM ``Origins.liveBytes_set_none_of_some #[mkFVar fv]
        catch _ => pure none
      if let some setB := setB? then
        let hName ← mkFreshUserName `h_orig_free_bytes
        let hTy ← withMainContext do instantiateMVars (← inferType setB)
        if !(← withMainContext (hasBudgetHyp hTy)) then
          let g ← getMainGoal
          let g' ← g.assert hName hTy setB
          let (fvNew, g'') ← g'.intro1P
          replaceMainGoal [g'']
          let dNew ← withMainContext (fvNew.getDecl)
          rwNames := rwNames.push dNew.userName
      let setC? ← withMainContext do
        try some <$> mkAppM ``Origins.liveCount_set_none_of_some #[mkFVar fv]
        catch _ => pure none
      if let some setC := setC? then
        let hName ← mkFreshUserName `h_orig_free_cnt
        let hTy ← withMainContext do instantiateMVars (← inferType setC)
        if !(← withMainContext (hasBudgetHyp hTy)) then
          let g ← getMainGoal
          let g' ← g.assert hName hTy setC
          let (fvNew, g'') ← g'.intro1P
          replaceMainGoal [g'']
          let dNew ← withMainContext (fvNew.getDecl)
          rwNames := rwNames.push dNew.userName
    let _ := ty
  return rwNames

/-- Normalize `MemState.liveBytes` / `liveCount`, `Origins.liveBytes` / `liveCount`, `AllocState`,
    `AllocDelta`, and `OriginsAllocSync` across hypotheses and target without unfolding `interp`
    or `wp*`. -/
def originBudgetNormCore (extra : Array (TSyntax `Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  -- Stage 1: Fire high-level `origin_budget_simp` equations (`alloc`, `alloc_free_cancel`,
  -- `write*`, `applyWrites`, `applyFresh`, `AllocState`, `AllocDelta`) BEFORE unfolding `free`.
  -- Keep `extra` applied only to the target so local equality hypotheses in `extra` are preserved.
  try evalTactic (← `(tactic| simp only [origin_budget_simp] at *)) catch _ => pure ()
  if !extra.isEmpty && !(← getGoals).isEmpty then
    try evalTactic (← `(tactic| simp only [origin_budget_simp, $extra,*])) catch _ => pure ()
  if (← getGoals).isEmpty then return
  -- Stage 2: Unfold remaining `MemState.free` / `MemState.liveBytes` / `MemState.liveCount` so
  -- live-origin hypotheses (`st.origins[oid]? = some (some o)`) match `Origins.liveBytes (os.set i none)`.
  try
    evalTactic (← `(tactic| simp only [origin_budget_simp, MemState.liveBytes, MemState.liveCount,
      MemState.free, MemState.writeOrigin, MemState.writeSlice, MemState.storeVal] at *))
  catch _ => pure ()
  if (← getGoals).isEmpty then return
  -- Stage 3: Harvest live-origin bounds & `set_none_of_some` equations from `os[i]? = some (some o)`.
  let rwNames ← harvestLiveOriginFacts
  if !rwNames.isEmpty then
    let rwTerms : Array (TSyntax `Lean.Parser.Tactic.simpLemma) :=
      rwNames.map fun n => Unhygienic.run `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident)
    try evalTactic (← `(tactic| simp only [origin_budget_simp, $rwTerms,*] at *)) catch _ => pure ()
  if (← getGoals).isEmpty then return
  -- Stage 4: Final arithmetic & `extra` pass on the target after harvesting `set_none_of_some`.
  try
    if extra.isEmpty then
      evalTactic (← `(tactic| simp only [origin_budget_simp, Nat.add_zero, Nat.zero_add,
        Nat.sub_zero, Nat.sub_self, Nat.add_sub_cancel, Nat.max_self,
        and_self, true_and, and_true]))
    else
      evalTactic (← `(tactic| simp only [origin_budget_simp, Nat.add_zero, Nat.zero_add,
        Nat.sub_zero, Nat.sub_self, Nat.add_sub_cancel, Nat.max_self,
        and_self, true_and, and_true, $extra,*]))
  catch _ => pure ()

/-- Close a single normalized budget leaf via `trivial` (on `True`), `boundSafeDirectClose`
    (reducible `assumption` / `Eq` `rfl` / O(1) literal-folding `omega` without unary `Nat`
    reduction), or `boundSolveCore`. -/
private def closeBudgetLeaf (extra : Array (TSyntax `Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  if (← getGoals).isEmpty then return
  let tgt ← withMainContext do pure (← instantiateMVars (← getMainTarget)).consumeMData.headBeta
  if tgt.isConstOf ``True then
    evalTactic (← `(tactic| trivial))
    return
  if ← boundSafeDirectClose then return
  boundSolveCore extra

/-- Core closing entry point for `origin_budget_solve`. Splits `And` goals after normalization
    and closes every leaf via `boundSafeDirectClose` / `bound_solve`. -/
partial def originBudgetSolveCore (extra : Array (TSyntax `Lean.Parser.Tactic.simpLemma)) :
    TacticM Unit := focus do
  originBudgetNormCore extra
  if (← getGoals).isEmpty then return
  let rec solveSubgoal (fuel : Nat) : TacticM Unit := do
    if (← getGoals).isEmpty then return
    match fuel with
    | 0 => closeBudgetLeaf extra
    | fuel + 1 =>
        let tgt ← withMainContext do pure (← instantiateMVars (← getMainTarget)).consumeMData.headBeta
        if tgt.isAppOfArity ``And 2 then
          evalTactic (← `(tactic| constructor))
          let gs ← getGoals
          for g in gs do
            setGoals [g]
            solveSubgoal fuel
          setGoals []
        else
          closeBudgetLeaf extra
  solveSubgoal 8

/-- Normalize `Origins.liveBytes`/`liveCount`, `MemState.liveBytes`/`liveCount`, `AllocState`,
    `AllocDelta`, and `OriginsAllocSync` without unfolding `interp` or `wp*`. -/
syntax "origin_budget_norm" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

elab_rules : tactic
  | `(tactic| origin_budget_norm) => originBudgetNormCore #[]
  | `(tactic| origin_budget_norm [ $xs,* ]) => originBudgetNormCore xs.getElems

/-- Discharge `Origins` / `MemState` live-bytes and `AllocModel` (`AllocState` / `AllocDelta`)
    budget conservation goals by normalizing with `origin_budget_simp` and calling `bound_solve` /
    `omega`. Accepts optional `[extra, ...]` simp lemmas. -/
syntax "origin_budget_solve" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

elab_rules : tactic
  | `(tactic| origin_budget_solve) => originBudgetSolveCore #[]
  | `(tactic| origin_budget_solve [ $xs,* ]) => originBudgetSolveCore xs.getElems

end

end ProofLib.V4.Tactics
