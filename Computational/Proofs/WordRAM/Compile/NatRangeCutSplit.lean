/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
-- proof-setup: allow-public-import (`sok_split` runs `sok_walk` and its lemmas at the use site)
public import Computational.Proofs.WordRAM.Compile.NatRangeCutTac
-- proof-setup: allow-public-import (the part store must be initialized wherever `sok_split` runs)
public meta import Computational.Proofs.WordRAM.Compile.NatRangeCutSplitStore

/-!
# `sok_split`: an `SOK` theorem as a tree of ordinary theorems (`NatRangeCutSplit`)

Untrusted proof automation splitting an `sok_walk` proof into top-level `theorem` parts (dry pass
via `sok_dry_part` to record abstracted subgoal statements, then bottom-up theorem emission via
`sok_stmt%` / `sok_part`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.NatRangeCutSplit

open Lean Meta Elab Tactic Command
open Computational.Proofs.WordRAM.Compile.NatRangeCutTac (sokComp? normComp walkWith walk letCuts)
open Computational.Proofs.WordRAM.Compile.NatRangeCutSplitStore (SplitCfg PartData partStore
  cfgStore counterStore)

/-- Whether the program of an `SOK` goal is a split node. -/
meta def isNode (g : MVarId) (ls : Bool := false) : MetaM Bool := g.withContext do
  let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations.headBeta
  let ty ← if (sokComp? ty).isSome then pure ty else whnfR ty
  let some c := sokComp? ty | return false
  let c ← normComp (← instantiateMVars c)
  if ls && c.isAppOf ``ReductionDsl.Comp.ret then return (← letCuts c.appArg!) > 0
  return match c.getAppFn.constName? with
    | some ``ReductionDsl.Comp.bind | some ``ReductionDsl.Comp.ite
    | some ``ReductionDsl.Comp.caseOpt | some ``ReductionDsl.Comp.caseSum
    | some ``ReductionDsl.Comp.findM | some ``ReductionDsl.Comp.anyM
    | some ``ReductionDsl.Comp.mapM | some ``ReductionDsl.Comp.iter
    | some ``ReductionDsl.Comp.foldM => true
    | _ => false

/-- Non-auxiliary local context of `g`, abstracted over by parts. -/
meta def ctxFVars (g : MVarId) : MetaM (Array Expr) := g.withContext do
  let mut fvars := #[]
  for d in (← getLCtx) do
    unless d.isImplementationDetail do
      if d.isLet then throwError "sok_split: `let` in the local context is not supported"
      fvars := fvars.push d.toExpr
  return fvars

/-- Defer a goal to a fresh metavariable during the discarded statement phase. -/
meta def defer (g : MVarId) : MetaM Unit := do g.assign (← mkFreshExprMVar (← g.getType))

/-- Tactic form of `defer` for the statement phase. -/
elab "sok_dry" : tactic => do defer (← getMainGoal)

/-- Statement step for one part: take one walk step with side goals deferred and record children. -/
meta def dryStep (cfg : SplitCfg) (pd : PartData) : TermElabM (Array (Name × PartData)) := do
  let m ← mkFreshExprMVar pd.type
  let (_, g) ← m.mvarId!.introNP pd.nIntro
  let gs ← if pd.depth == 0 then Tactic.run g (evalTactic cfg.pre) else pure [g]
  let kids ← IO.mkRef (#[] : Array (Name × PartData))
  let dry ← `(tactic| sok_dry)
  let child (B N e : Term) (g' : MVarId) : TacticM Unit := do
    if pd.depth < cfg.maxDepth && (← isNode g' cfg.letSplit) then
      let k ← counterStore.modifyGet fun cs =>
        let k := (cs.find? pd.root).getD 0; (k, cs.insert pd.root (k + 1))
      let nm := pd.root.str s!"part{k}"
      let fvars ← ctxFVars g'
      let T' ← g'.withContext do instantiateMVars (← mkForallFVars fvars (← g'.getType))
      if T'.hasMVar || T'.hasLevelParam then
        throwError "sok_split: part statement has metavariables or universe parameters{indentExpr T'}"
      let kd : PartData :=
        { type := T', nIntro := fvars.size, B, N, e, depth := pd.depth + 1,
          root := pd.root, children := #[] }
      kids.modify (·.push (nm, kd))
    defer g'
  for g in gs do
    discard <| Tactic.run g
      (walkWith cfg.H cfg.hH cfg.cap dry dry dry child pd.B pd.N pd.e g cfg.letSplit)
  kids.get

/-- Internal statement step command emitted by `sok_split`. -/
syntax (name := sokDryPartCmd) "sok_dry_part " ident : command

/-- Elaborator for `sok_dry_part`. -/
@[command_elab sokDryPartCmd] meta def elabSokDryPart : CommandElab := fun stx => do
  let nm := stx[1].getId
  let some pd := (← partStore.get).find? nm | throwError "sok_dry_part: unknown part {nm}"
  let some cfg := (← cfgStore.get).find? pd.root | throwError "sok_dry_part: unknown root {pd.root}"
  let kids ← liftTermElabM <| withEnableInfoTree false <| dryStep cfg pd
  partStore.modify fun ps =>
    (kids.foldl (fun ps (k, kd) => ps.insert k kd) ps).insert nm { pd with children := kids.map (·.1) }

/-- `sok_stmt% n`: the recorded statement of part `n`. -/
elab "sok_stmt% " id:ident : term => do
  let some pd := (← partStore.get).find? id.getId
    | throwError "sok_stmt%: unknown part {id.getId}"
  return pd.type

/-- `sok_part n`: prove the recorded statement of part `n`. -/
elab "sok_part " id:ident : tactic => do
  let some pd := (← partStore.get).find? id.getId | throwError "sok_part: unknown part {id.getId}"
  let some cfg := (← cfgStore.get).find? pd.root | throwError "sok_part: unknown root {pd.root}"
  let stage ← IO.mkRef "intro"
  tryCatchRuntimeEx (do
    let (_, g) ← (← getMainGoal).introNP pd.nIntro
    stage.set "pre"
    let gs ← if pd.depth == 0 then g.withContext do setGoals [g]; evalTactic cfg.pre; getGoals
      else pure [g]
    let idx ← IO.mkRef 0
    let child (B N e : Term) (g' : MVarId) : TacticM Unit := do
      stage.set "isNode"
      if pd.depth < cfg.maxDepth && (← isNode g' cfg.letSplit) then
        let i ← idx.modifyGet fun i => (i, i + 1)
        let some cn := pd.children[i]? | throwError "sok_part: more child parts than recorded"
        g'.withContext do
          let c := mkAppN (mkConst cn) (← ctxFVars g')
          stage.set s!"isDefEq {cn}"
          unless ← withReducible (isDefEq (← inferType c) (← g'.getType)) do
            throwError "sok_part: child part {cn} does not match its subgoal:\
              {indentExpr (← inferType c)}\nvs{indentExpr (← g'.getType)}"
          g'.assign c; stage.set s!"after child {cn}"
      else
        stage.set "inline walk"
        walk cfg.H cfg.hH cfg.cap B N e cfg.leaf cfg.cond cfg.caps g' cfg.letSplit
        stage.set "inline walk done"
    for g in gs do
      stage.set "walkWith"
      g.withContext <|
        walkWith cfg.H cfg.hH cfg.cap cfg.leaf cfg.cond cfg.caps child pd.B pd.N pd.e g cfg.letSplit
    stage.set "end"
    unless (← idx.get) == pd.children.size do
      throwError "sok_part: fewer child parts than recorded"
    setGoals []) fun ex => do
    throwError "sok_part {id.getId}: runtime exception at stage {← stage.get}:\n{ex.toMessageData}"

/-- `sok_split name binders : statement sok_pre tac sok_with H hH cap B N e using leaf ; [cond] ;
caps sok_depth D [let_split]`. -/
syntax (name := sokSplitCmd) (docComment)? "sok_split " ident (ppSpace bracketedBinder)*
  " : " term " sok_pre " tactic " sok_with " term:max term:max term:max term:max term:max
  term:max " using " tactic " ; " (tactic)? " ; " tactic " sok_depth " num (" let_split")? : command

/-- The `cond` slot of `sok_split`, or a failing placeholder when empty. -/
meta def condOr (s : Syntax) : CommandElabM (TSyntax `tactic) :=
  if s.isNone then `(tactic| fail "sok_split: a cond side goal arose, but the cond slot is empty")
  else pure ⟨s[0]⟩

/-- Elaborator for `sok_split`. -/
@[command_elab sokSplitCmd] meta def elabSokSplit : CommandElab := fun stx => do
  let doc? := stx[0].getOptional?
  let id := stx[2]; let bs := stx[3].getArgs; let ty : Term := ⟨stx[5]⟩
  let some d := stx[22].isNatLit? | throwError "sok_split: depth must be a numeral"
  let cfg : SplitCfg :=
    { pre := ⟨stx[7]⟩, H := ⟨stx[9]⟩, hH := ⟨stx[10]⟩, cap := ⟨stx[11]⟩,
      leaf := ⟨stx[16]⟩, cond := ← condOr stx[18], caps := ⟨stx[20]⟩, maxDepth := d,
      letSplit := !stx[23].isNone }
  let B : Term := ⟨stx[12]⟩; let N : Term := ⟨stx[13]⟩; let e : Term := ⟨stx[14]⟩
  let root := (← getCurrNamespace) ++ id.getId
  cfgStore.modify (·.insert root cfg)
  counterStore.modify (·.insert root 0)
  let (T, n) ← liftTermElabM <| withEnableInfoTree false do
    Term.elabBinders bs fun xs => do
      let t ← Term.elabType ty
      Term.synthesizeSyntheticMVarsNoPostponing
      let T ← instantiateMVars (← mkForallFVars xs t)
      if T.hasMVar || T.hasLevelParam then
        throwError "sok_split: statement has metavariables or universe parameters"
      return (T, xs.size)
  partStore.modify (·.insert root
    { type := T, nIntro := n, B, N, e, depth := 0, root, children := #[] })
  let mut order : Array Name := #[]
  let mut todo : List Name := [root]
  while !todo.isEmpty do
    let nm := todo.head!; todo := todo.tail!; order := order.push nm
    elabCommand (← `(command| sok_dry_part $(mkIdent nm)))
    let some pd := (← partStore.get).find? nm | throwError "sok_split: lost part {nm}"
    todo := pd.children.toList ++ todo
  for nm in order.reverse do
    let nmId := mkIdent (`_root_ ++ nm); let key := mkIdent nm
    if nm == root then
      match doc? with
      | some doc => elabCommand (← `(command| $(⟨doc⟩):docComment theorem $nmId :
          sok_stmt% $key := by sok_part $key))
      | none => elabCommand (← `(command| theorem $nmId : sok_stmt% $key := by sok_part $key))
    else
      elabCommand (← `(command| theorem $nmId : sok_stmt% $key := by sok_part $key))

end Computational.Proofs.WordRAM.Compile.NatRangeCutSplit
