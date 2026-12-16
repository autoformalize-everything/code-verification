/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Solvers.SupportSolveLemmas
public import ProofLib.Solvers.CondNorm
public import ProofLib.Solvers.BoundSolve
public import ProofLib.Solvers.ListSlice
public import ProofLib.Solvers.ListSum
public import ProofLib.Solvers.EncCursor
public meta import Lean
public meta import ProofLib.Solvers.SupportSolveLemmas
public meta import ProofLib.Solvers.CondNorm
public meta import ProofLib.Solvers.BoundSolve
public meta import ProofLib.Solvers.ListSlice
public meta import ProofLib.Solvers.ListSum
public meta import ProofLib.Solvers.EncCursor

/-!
# Meta-Level Support-Membership & Invariant-Transfer Solver (`ProofLib.Solvers.SupportSolve`)

- **Layer / Role**: Untrusted pure monadic support solver (`ProofLib:Proof`, zero
  Mathlib/ISA/Iris/VCVio imports, zero extra axioms).
- **Purpose**: Exports `supp_norm`, `supp_solve`, and `supp_solve!` (each accepting optional
  `[extra, ...]` unfold/lemma lists plus extensible `@[supp_simp]` and `@[supp_inv]` registries):
  - Works directly on open Lean terms (no closed AST reification required).
  - Iteratively decomposes `bind` / `pure` / `map` / `StateT` / `Option` / `Except` / `List` /
    `Sum` / `Prod` support hypotheses and goals via `@[supp_simp]`.
  - Transfers registered `@[supp_inv]` lemmas and local universal invariants (`∀ y ∈ supp c, P y`)
    automatically across `bind` chains.
  - Prunes dead branches via `cond_norm` and, in `supp_solve!`, performs linear-chain-budgeted
    `ite` / `dite` / `cond` / `match` splitting without exponential blowup.
  - Discharges remaining side conditions via `rfl`, `assumption`, `contradiction`, `omega`,
    `decide`, `solve_by_elim`, `bound_solve`, `list_solve`, `list_sum_solve`, and `enc_cursor_solve`.
-/

set_option autoImplicit false

public section

attribute [supp_simp]
  -- Option support & inversion
  Option.mem_def
  AtomSep.Solvers.option_pure_eq_some
  AtomSep.Solvers.option_bind_some_eq AtomSep.Solvers.option_bind_none_eq
  AtomSep.Solvers.option_bind_eq_some_iff AtomSep.Solvers.option_bind_direct_eq_some_iff
  AtomSep.Solvers.option_map_eq_some_iff AtomSep.Solvers.option_fmap_eq_some_iff
  AtomSep.Solvers.option_mem_pure_iff AtomSep.Solvers.option_mem_bind_iff
  AtomSep.Solvers.option_mem_map_iff
  Option.map_some Option.map_none Option.some.injEq
  AtomSep.Solvers.option_some_ne_none_eq AtomSep.Solvers.option_none_ne_some_eq
  AtomSep.Solvers.ite_some_none_eq_some_iff AtomSep.Solvers.ite_none_some_eq_some_iff
  Option.getD_some Option.getD_none
  Option.isSome_some Option.isSome_none Option.isNone_some Option.isNone_none
  -- Except support & inversion
  AtomSep.Solvers.except_pure_eq_ok
  AtomSep.Solvers.except_bind_ok_eq AtomSep.Solvers.except_bind_error_eq
  AtomSep.Solvers.except_bind_eq_ok_iff AtomSep.Solvers.except_bind_direct_eq_ok_iff
  AtomSep.Solvers.except_map_eq_ok_iff AtomSep.Solvers.except_fmap_eq_ok_iff
  AtomSep.Solvers.except_map_ok_eq AtomSep.Solvers.except_map_error_eq
  AtomSep.Solvers.except_ok_inj_eq AtomSep.Solvers.except_error_inj_eq
  AtomSep.Solvers.except_ok_ne_error_eq AtomSep.Solvers.except_error_ne_ok_eq
  AtomSep.Solvers.ite_ok_error_eq_ok_iff AtomSep.Solvers.ite_error_ok_eq_ok_iff
  -- List support
  AtomSep.Solvers.list_map_mem_iff
  List.mem_nil_iff List.mem_singleton List.mem_cons List.mem_append
  List.mem_map List.mem_flatMap List.mem_filter
  -- StateT & Monad normalization
  AtomSep.Solvers.stateT_run_pure AtomSep.Solvers.stateT_run_bind
  AtomSep.Solvers.stateT_run_map AtomSep.Solvers.stateT_run_get
  AtomSep.Solvers.stateT_run_set AtomSep.Solvers.stateT_run_modify
  AtomSep.Solvers.stateT_run_modifyGet AtomSep.Solvers.stateT_run_mk
  AtomSep.Solvers.stateT_run_lift
  AtomSep.Solvers.seqRight_eq_bind
  pure_bind bind_pure bind_assoc
  -- Sum, Prod, Bool, & Logic
  Prod.mk.injEq Sum.inl.injEq Sum.inr.injEq
  AtomSep.Solvers.sum_inl_ne_inr_eq AtomSep.Solvers.sum_inr_ne_inl_eq
  ite_true ite_false dite_true dite_false Bool.cond_true Bool.cond_false
  Bool.true_and Bool.and_true Bool.false_and Bool.and_false
  Bool.true_or Bool.or_true Bool.false_or Bool.or_false
  Bool.not_true Bool.not_false Bool.not_not
  Bool.true_eq_false Bool.false_eq_true
  AtomSep.Solvers.bool_true_eq_false_eq AtomSep.Solvers.bool_false_eq_true_eq
  and_true true_and false_and and_false or_false false_or
  not_true_eq_false not_false_eq_true eq_self
  exists_eq_left exists_eq_left' exists_eq_right exists_eq_right'
  imp_self true_imp_iff false_imp_iff

end

public meta section

namespace AtomSep.Solvers

open Lean Meta Elab Tactic Term

/-! ## 1. Support Hypothesis Unpacking & Forward Invariant Transfer -/

/-- Run `simp only [supp_simp, extra...]` at `*` without failing. -/
private def runSuppSimp (extra : Array (TSyntax `Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  if (← getGoals).isEmpty then return
  if extra.isEmpty then
    evalTactic (← `(tactic| try simp only [supp_simp] at *))
  else
    evalTactic (← `(tactic| try simp only [supp_simp, $extra,*] at *))

/-- Run `simp_all only [supp_simp, extra...]` without failing. -/
private def runSuppSimpAll (extra : Array (TSyntax `Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  if (← getGoals).isEmpty then return
  if extra.isEmpty then
    evalTactic (← `(tactic| try simp_all only [supp_simp]))
  else
    evalTactic (← `(tactic| try simp_all only [supp_simp, $extra,*]))

/-- Check whether a hypothesis with syntactically equal type is already in the local context. -/
private def hasSuppHypType (prop : Expr) : MetaM Bool := do
  for d in (← getLCtx) do
    if !d.isImplementationDetail then
      if (← instantiateMVars d.type) == prop then
        return true
  return false

/-- Extract the head constant name of a proposition (unwrapping `Eq` if LHS has a constant head). -/
private def propHeadConst? (e : Expr) : Option Name :=
  let e := e.consumeMData
  if let some (_, lhs, _) := e.eq? then
    lhs.getAppFn.constName?
  else
    e.getAppFn.constName?

/-- Check whether an expression mentions `Membership.mem` (to distinguish support-bearing
    pre-existing `∃`/`∧` hypotheses from unrelated user context facts like `∃ k ≤ 512, ...`). -/
private partial def mentionsMembership (e : Expr) : Bool :=
  match e with
  | .const n _ => n == ``Membership.mem
  | .app f a => mentionsMembership f || mentionsMembership a
  | .letE _ t v b _ => mentionsMembership t || mentionsMembership v || mentionsMembership b
  | .mdata _ inner | .proj _ _ inner => mentionsMembership inner
  | .lam _ d b _ | .forallE _ d b _ => mentionsMembership d || mentionsMembership b
  | _ => false

/-- Collect names of pre-existing non-membership `∃`/`∧` hypotheses that `supp_norm` must not
    destructively split or consume from the user's context. -/
private def collectProtectedHyps : TacticM (Array Name) := withMainContext do
  let mut names : Array Name := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail || d.isLet then continue
    let ty ← instantiateMVars d.type
    if (ty.isAppOfArity ``Exists 2 || ty.isAppOfArity ``And 2) && !mentionsMembership ty then
      names := names.push d.userName
  return names

/-- Unpack one `∃`, `∧`, contradictory constructor equality, `Prod` projection equality,
    or safe variable equality `x = e` in the local context (preserving `protectedHyps`). -/
private def unpackOneSuppHyp (protectedHyps : Array Name) : TacticM Bool := do
  if (← getGoals).isEmpty then return false
  withMainContext do
    for decl in (← getLCtx) do
      if decl.isImplementationDetail || decl.isLet then continue
      let ty ← instantiateMVars decl.type
      if !(← isProp ty) then continue
      let idStx := mkIdent decl.userName
      let isProtected := protectedHyps.contains decl.userName
      -- 1. `∃ x, P x` (destructure `Prod` binder immediately when applicable)
      if !isProtected && ty.isAppOfArity ``Exists 2 then
        let dom := ty.getAppArgs[0]!
        let saved ← saveState
        try
          if dom.isAppOfArity ``Prod 2 then
            evalTactic (← `(tactic| rcases $idStx:ident with ⟨⟨_, _⟩, _⟩))
          else
            evalTactic (← `(tactic| rcases $idStx:ident with ⟨_, _⟩))
          return true
        catch _ => restoreState saved
      -- 2. `P ∧ Q`
      if !isProtected && ty.isAppOfArity ``And 2 then
        let saved ← saveState
        try
          evalTactic (← `(tactic| rcases $idStx:ident with ⟨_, _⟩))
          return true
        catch _ => restoreState saved
      -- 3. Equalities: safe `subst`, or `p.1 = ctor` (`Prod` destructuring), or constructor clash
      if let some (_, lhs, rhs) := ty.eq? then
        if lhs.isFVar && !rhs.containsFVar lhs.fvarId! then
          let saved ← saveState
          try
            evalTactic (← `(tactic| subst $idStx:ident))
            return true
          catch _ => restoreState saved
        if rhs.isFVar && !lhs.containsFVar rhs.fvarId! then
          let saved ← saveState
          try
            evalTactic (← `(tactic| subst $idStx:ident))
            return true
          catch _ => restoreState saved
        -- Destructure `p : α × β` when `p.1 = ...` or `p.2 = ...` is an equality hypothesis
        let projFVar? (e : Expr) : Option FVarId :=
          match e with
          | .proj ``Prod _ (.fvar fv) => some fv
          | _ =>
            if e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3 then
              match e.getAppArgs[2]! with
              | .fvar fv => some fv
              | _ => none
            else none
        if let some fv := projFVar? lhs <|> projFVar? rhs then
          if let some pDecl := (← getLCtx).find? fv then
            if !pDecl.isLet && !pDecl.isImplementationDetail then
              let pId := mkIdent pDecl.userName
              let saved ← saveState
              try
                evalTactic (← `(tactic| rcases $pId:ident with ⟨_, _⟩))
                return true
              catch _ => restoreState saved
        -- Contradictory constructor equality (e.g. `some _ = none`, `.inl _ = .inr _`)
        let lFn := lhs.getAppFn
        let rFn := rhs.getAppFn
        if lFn.isConst && rFn.isConst && lFn != rFn then
          let env ← getEnv
          if (env.find? lFn.constName!).any (·.isCtor) &&
             (env.find? rFn.constName!).any (·.isCtor) then
            let saved ← saveState
            try
              evalTactic (← `(tactic| cases $idStx:ident))
              return true
            catch _ => restoreState saved
    return false

/-- Try to instantiate an implication/universal rule `ruleVal : ruleTy` forward using an existing
    local Prop hypothesis `hFVar : hTy`, returning `some (prf, conclTy)` if all premises resolve
    and `conclTy` is a new closed `Prop`. -/
private def tryForwardApplyRule (ruleVal ruleTy : Expr) (hFVar : FVarId) (hTy : Expr) :
    TermElabM (Option (Expr × Expr)) := do
  let saved ← saveState
  try
    let (mvars, bInfos, concl) ← forallMetaTelescopeReducing ruleTy
    let mut matchedIdx : Option Nat := none
    for i in [:mvars.size] do
      let mTy ← instantiateMVars (← inferType mvars[i]!)
      if ← isProp mTy then
        let head := propHeadConst? mTy
        if head == propHeadConst? hTy then
          let ok ←
            if head == some ``LE.le || head == some ``LT.lt then
              withReducible (isDefEq mTy hTy)
            else isDefEq mTy hTy
          if ok then
            if ← isDefEq mvars[i]! (mkFVar hFVar) then
              matchedIdx := some i
              break
    let some _ := matchedIdx | do restoreState saved; return none
    -- Try discharging any remaining Prop/explicit premises from local context or cheap tactics
    let lctx ← getLCtx
    for i in [:mvars.size] do
      let mv := mvars[i]!
      if !(← mv.mvarId!.isAssigned) then
        let mTy ← instantiateMVars (← inferType mv)
        if bInfos[i]!.isInstImplicit then
          if let some inst ← synthInstance? mTy then
            let _ ← isDefEq mv inst
        else if ← isProp mTy then
          -- Try direct local hypothesis match first
          let mut solved := false
          let mHead := propHeadConst? mTy
          for d in lctx do
            if !d.isImplementationDetail then
              let dTy ← instantiateMVars d.type
              if propHeadConst? dTy == mHead then
                let ok ←
                  if mHead == some ``LE.le || mHead == some ``LT.lt then
                    withReducible (isDefEq mTy dTy)
                  else isDefEq mTy dTy
                if ok then
                  if ← isDefEq mv (mkFVar d.fvarId) then
                    solved := true
                    break
          -- Try `rfl` for trivial equalities `x = x`
          if !solved then
            if let some (_, a, b) := mTy.eq? then
              if ← isDefEq a b then
                let _ ← isDefEq mv (← mkEqRefl a)
    let concl' ← instantiateMVars concl
    if concl'.hasExprMVar then
      restoreState saved; return none
    if !(← isProp concl') then
      restoreState saved; return none
    if concl' == hTy || (← hasSuppHypType concl') then
      restoreState saved; return none
    let mut prf := mkAppN ruleVal mvars
    prf ← instantiateMVars prf
    if prf.hasExprMVar then
      restoreState saved; return none
    -- Restore meta-state before returning pure closed Exprs? No, `concl'` and `prf` have no mvars!
    return some (prf, concl')
  catch _ =>
    restoreState saved
    return none

/-- Apply one local universal invariant (`∀ y ∈ supp c, P y`) or registered `@[supp_inv]` rule
    forward to derive a new hypothesis; returns `true` on progress. -/
private def applyOneSuppInv : TacticM Bool := do
  if (← getGoals).isEmpty then return false
  withMainContext do
    let lctx ← getLCtx
    -- Collect candidate fact hypotheses (including local-function equations like `f x = some a`)
    let mut factHyps : Array (FVarId × Expr × Option Name) := #[]
    let mut localRules : Array (FVarId × Expr) := #[]
    for d in lctx do
      if d.isImplementationDetail || d.isLet then continue
      let ty ← instantiateMVars d.type
      if !(← isProp ty) then continue
      if ty.isForall then
        localRules := localRules.push (d.fvarId, ty)
      else
        let head := propHeadConst? ty
        let skip := head == some ``And || head == some ``Or ||
          head == some ``True || head == some ``False
        if !skip then
          factHyps := factHyps.push (d.fvarId, ty, head)
    if factHyps.isEmpty then return false
    -- 1. Try local universal invariant hypotheses (`hInv : ∀ y ∈ supp c, P y`)
    for (rFv, rTy) in localRules do
      for (hFv, hTy, _) in factHyps do
        if let some (prf, concl) ← tryForwardApplyRule (mkFVar rFv) rTy hFv hTy then
          let hName ← mkFreshUserName `hinv
          let g ← getMainGoal
          let g' ← g.assert hName concl prf
          let (_, g'') ← g'.intro1P
          replaceMainGoal [g'']
          return true
    -- 2. Try globally registered `@[supp_inv]` transfer lemmas
    let invDecls := getSuppInvDecls (← getEnv)
    for declName in invDecls do
      try
        let ruleVal ← mkConstWithFreshMVarLevels declName
        let ruleTy ← inferType ruleVal
        for (hFv, hTy, _) in factHyps do
          if let some (prf, concl) ← tryForwardApplyRule ruleVal ruleTy hFv hTy then
            let hName ← mkFreshUserName `hsupp_inv
            let g ← getMainGoal
            let g' ← g.assert hName concl prf
            let (_, g'') ← g'.intro1P
            replaceMainGoal [g'']
            return true
      catch _ => pure ()
    return false

/-- Non-failing support normalizer: applies `@[supp_simp]` + optional `[extra, ...]`, unpacks
    `∃`/`∧`/`Prod`/safe `subst`/contradictions, prunes hypothesis-decidable conditionals via
    `cond_norm`, and transfers `@[supp_inv]` and local invariants forward. Never splits undecided
    branches speculatively. -/
def suppNormCore (extra : Array (TSyntax `Lean.Parser.Tactic.simpLemma)) : TacticM Unit := focus do
  let protectedHyps ← collectProtectedHyps
  for _ in [:24] do
    if (← getGoals).isEmpty then return
    let tgtBefore ← withMainContext do instantiateMVars (← getMainTarget)
    let nHypsBefore ← withMainContext do pure (← getLCtx).numIndices
    runSuppSimp extra
    if (← getGoals).isEmpty then return
    if ← unpackOneSuppHyp protectedHyps then continue
    if ← applyOneSuppInv then continue
    -- Run `condPruneCore` for hypothesis-decidable `ite`/`dite`/`cond` pruning & `Bool`↔`Prop`
    -- reflection without destructuring protected `∧`/`∃` hypotheses.
    let savedCond ← saveState
    try
      condPruneCore
      if (← getGoals).isEmpty then return
      let tgtAfter ← withMainContext do instantiateMVars (← getMainTarget)
      let nHypsAfter ← withMainContext do pure (← getLCtx).numIndices
      if tgtAfter != tgtBefore || nHypsAfter != nHypsBefore then
        continue
      restoreState savedCond
    catch _ => restoreState savedCond
    break

/-! ## 2. Goal-Directed Existential Synthesis & Linear-Chain-Budgeted Branch Splitting -/

/-- Check if an expression contains a splittable branch construct (`ite`, `dite`, `cond`, `match`,
    or `Option`/`Sum`/`Except`/`Bool` `casesOn`). -/
private def hasSplittableBranch (e : Expr) : Bool :=
  (e.find? fun sub =>
    if sub.hasLooseBVars then false
    else
      sub.isAppOfArity ``ite 5 || sub.isAppOfArity ``dite 5 || sub.isAppOfArity ``cond 4 ||
      sub.isAppOf ``Option.casesOn || sub.isAppOf ``Sum.casesOn ||
      sub.isAppOf ``Except.casesOn || sub.isAppOf ``Bool.casesOn ||
      match sub.getAppFn with
      | .const n _ => (n.toString.splitOn "match_").length > 1
      | _ => false).isSome

/-- Find the first `Option`/`Sum`/`Except`/`Bool` `casesOn` or `cond` scrutinee (without loose bvars). -/
private def findCasesScrutinee? (e : Expr) : Option Expr :=
  let rec go (sub : Expr) : Option Expr :=
    if sub.hasLooseBVars then none
    else
      let hit : Option Expr :=
        if sub.isAppOfArity ``cond 4 then some sub.getAppArgs[1]!
        else if sub.isAppOfArity ``Option.casesOn 5 then some sub.getAppArgs[2]!
        else if sub.isAppOfArity ``Sum.casesOn 6 then some sub.getAppArgs[3]!
        else if sub.isAppOfArity ``Except.casesOn 6 then some sub.getAppArgs[3]!
        else if sub.isAppOfArity ``Bool.casesOn 4 then some sub.getAppArgs[1]!
        else none
      match hit with
      | some s => if s.hasLooseBVars then none else some s
      | none =>
        match sub with
        | .app f a => go f <|> go a
        | .letE _ t v b _ => go t <|> go v <|> go b
        | .mdata _ inner | .proj _ _ inner => go inner
        | .lam _ d b _ | .forallE _ d b _ => go d <|> go b
        | _ => none
  go e

/-- Find the first `ite` / `dite` condition (without loose bvars). -/
private def findIteCond? (e : Expr) : Option Expr :=
  let rec go (sub : Expr) : Option Expr :=
    if sub.hasLooseBVars then none
    else if sub.isAppOfArity ``ite 5 || sub.isAppOfArity ``dite 5 then
      let c := sub.getAppArgs[1]!
      if c.hasLooseBVars then none else some c
    else
      match sub with
      | .app f a => go f <|> go a
      | .letE _ t v b _ => go t <|> go v <|> go b
      | .mdata _ inner | .proj _ _ inner => go inner
      | .lam _ d b _ | .forallE _ d b _ => go d <|> go b
      | _ => none
  go e

/-- Attempt one branch split on a splittable hypothesis or the goal target; returns `true` if the
    main goal was replaced by ≥ 2 subgoals. -/
private def tryOneBranchSplit : TacticM Bool := do
  if (← getGoals).isEmpty then return false
  -- 1. Try `split at h` on Prop hypotheses that contain a splittable branch
  let hypCandidates : Array (Name × Expr) ← withMainContext do
    let mut cs : Array (Name × Expr) := #[]
    for d in (← getLCtx) do
      if !d.isImplementationDetail && !d.isLet then
        let ty ← instantiateMVars d.type
        if (← isProp ty) && hasSplittableBranch ty then
          cs := cs.push (d.userName, ty)
    pure cs
  for (hName, hTy) in hypCandidates do
    let idStx := mkIdent hName
    let saved ← saveState
    try
      evalTactic (← `(tactic| split at $idStx:ident))
      if (← getGoals).length ≥ 2 then return true
      restoreState saved
    catch _ => restoreState saved
    -- Fallback for `cond` / raw `casesOn` scrutinee in `hTy`
    if let some scrut := findCasesScrutinee? hTy then
      if scrut.isFVar then
        if let some sDecl ← withMainContext do pure ((← getLCtx).find? scrut.fvarId!) then
          let sId := mkIdent sDecl.userName
          let savedC ← saveState
          try
            evalTactic (← `(tactic| cases $sId:ident))
            if (← getGoals).length ≥ 2 then return true
            restoreState savedC
          catch _ => restoreState savedC
    -- Fallback for `ite` / `dite` condition in `hTy`
    if let some c := findIteCond? hTy then
      let savedI ← saveState
      try
        let gs ← withMainContext do
          let g ← getMainGoal
          let tgt ← instantiateMVars (← g.getType)
          let decInst ← synthInstance (← mkAppM ``Decidable #[c])
          let splitPrf ← mkAppOptM ``AtomSep.Solvers.cond_split_decidable #[some c, some tgt, some decInst]
          let [gPos, gNeg] ← g.apply splitPrf | throwError "unexpected split"
          let hSplit ← mkFreshUserName `hsplit
          let (_, gPos') ← gPos.intro hSplit
          let (_, gNeg') ← gNeg.intro hSplit
          pure [gPos', gNeg']
        replaceMainGoal gs
        return true
      catch _ => restoreState savedI
  -- 2. Try `split` on the goal target if it contains a splittable branch
  let tgt ← withMainContext do instantiateMVars (← getMainTarget)
  if hasSplittableBranch tgt then
    let savedT ← saveState
    try
      evalTactic (← `(tactic| split))
      if (← getGoals).length ≥ 2 then return true
      restoreState savedT
    catch _ => restoreState savedT
    if let some c := findIteCond? tgt then
      let savedI ← saveState
      try
        let gs ← withMainContext do
          let g ← getMainGoal
          let decInst ← synthInstance (← mkAppM ``Decidable #[c])
          let splitPrf ← mkAppOptM ``AtomSep.Solvers.cond_split_decidable #[some c, some tgt, some decInst]
          let [gPos, gNeg] ← g.apply splitPrf | throwError "unexpected split"
          let hSplit ← mkFreshUserName `hsplit
          let (_, gPos') ← gPos.intro hSplit
          let (_, gNeg') ← gNeg.intro hSplit
          pure [gPos', gNeg']
        replaceMainGoal gs
        return true
      catch _ => restoreState savedI
  return false

/-- Search a conjunction tree for an equality pinning bound variable `.bvar idx` to a closed term. -/
private partial def findSuppBVarPin (idx : Nat) (e : Expr) : Option Expr :=
  if let some (_, lhs, rhs) := e.eq? then
    if lhs == Expr.bvar idx && !rhs.hasLooseBVars then some rhs
    else if rhs == Expr.bvar idx && !lhs.hasLooseBVars then some lhs
    else none
  else if e.isAppOfArity ``And 2 then
    findSuppBVarPin idx e.getAppArgs[0]! <|> findSuppBVarPin idx e.getAppArgs[1]!
  else none

/-- Check whether an expression contains large `Nat` multiplication or power expressions that
    could cause default-transparency `isDefEq`/`decide` to hit `maxRecDepth`/`maxHeartbeats`. -/
private partial def hasLargeNatArith (e : Expr) : Bool :=
  if e.isAppOfArity ``HPow.hPow 6 && e.getAppArgs[0]!.isConstOf ``Nat then true
  else if e.isAppOfArity ``Nat.pow 2 then true
  else if e.isAppOfArity ``HMul.hMul 6 && e.getAppArgs[0]!.isConstOf ``Nat then true
  else if e.isAppOfArity ``Nat.mul 2 then true
  else
    match e with
    | .app f a => hasLargeNatArith f || hasLargeNatArith a
    | .letE _ t v b _ => hasLargeNatArith t || hasLargeNatArith v || hasLargeNatArith b
    | .mdata _ inner | .proj _ _ inner => hasLargeNatArith inner
    | .lam _ d b _ | .forallE _ d b _ => hasLargeNatArith d || hasLargeNatArith b
    | _ => false

/-- Try cheap leaf closers safely: `boundSafeDirectClose` (exact/reducible `assumption` & `rfl`,
    O(1) literal-commuted `omega`), `False.elim`, `True.intro`, and (when free of large `Nat`
    mul/pow) `contradiction`, `decide`, `solve_by_elim`. -/
private def tryQuickSuppClose : TacticM Bool := do
  if (← getGoals).isEmpty then return true
  -- 0. `True` goal or `False` hypothesis (O(1), never unfolds)
  let fastClosed ← withMainContext do
    let tgt ← instantiateMVars (← getMainTarget)
    if tgt.isConstOf ``True then
      (← getMainGoal).assign (mkConst ``True.intro)
      return true
    for d in (← getLCtx) do
      if !d.isImplementationDetail then
        if (← instantiateMVars d.type).isConstOf ``False then
          let prf ← mkAppOptM ``False.elim #[some tgt, some (mkFVar d.fvarId)]
          (← getMainGoal).assign prf
          return true
    return false
  if fastClosed then
    replaceMainGoal []
    return true
  -- 1. Safe reducible `assumption` / `rfl` / commuted `omega`
  if ← boundSafeDirectClose then return true
  -- 2. Only run full-transparency `contradiction`/`decide`/`solve_by_elim` when safe
  let hasLarge ← withMainContext do
    if hasLargeNatArith (← instantiateMVars (← getMainTarget)) then return true
    for d in (← getLCtx) do
      if !d.isImplementationDetail then
        let ty ← instantiateMVars d.type
        if (← isProp ty) && hasLargeNatArith ty then return true
    return false
  if hasLarge then return false
  let saved ← saveState
  try
    evalTactic (← `(tactic| first | contradiction | decide | solve_by_elim))
    if (← getGoals).isEmpty then return true
    restoreState saved
    return false
  catch _ =>
    restoreState saved
    return false

/-- Check whether an expression references a constant matching `pred`. -/
private partial def exprContainsConst (e : Expr) (pred : Name → Bool) : Bool :=
  match e with
  | .const n _ => pred n
  | .app f a => exprContainsConst f pred || exprContainsConst a pred
  | .letE _ t v b _ =>
    exprContainsConst t pred || exprContainsConst v pred || exprContainsConst b pred
  | .mdata _ inner | .proj _ _ inner => exprContainsConst inner pred
  | .lam _ d b _ | .forallE _ d b _ => exprContainsConst d pred || exprContainsConst b pred
  | _ => false

/-- Check whether the current goal context contains large `Nat` multiplication/power ops. -/
private def goalHasLargeNatArith : TacticM Bool := withMainContext do
  if hasLargeNatArith (← instantiateMVars (← getMainTarget)) then return true
  for d in (← getLCtx) do
    if !d.isImplementationDetail then
      let ty ← instantiateMVars d.type
      if (← isProp ty) && hasLargeNatArith ty then return true
  return false

/-- Try all integrated `ProofLib` leaf solvers (`bound_solve`, `list_sum_solve`, `list_solve`,
    `enc_cursor_solve`, `cond_solve`, `simp_all`), guarded against unsafe large-Nat unfolding. -/
private def tryLeafSolvers (extra : Array (TSyntax `Lean.Parser.Tactic.simpLemma)) : TacticM Bool := do
  if (← getGoals).isEmpty then return true
  let tgt ← withMainContext do instantiateMVars (← getMainTarget)
  let hasLarge ← goalHasLargeNatArith
  -- 1. `simp_all only [supp_simp, extra...]` + cheap closers
  let savedSimp ← saveState
  try
    runSuppSimpAll extra
    if (← getGoals).isEmpty then return true
    if ← tryQuickSuppClose then return true
    restoreState savedSimp
  catch _ => restoreState savedSimp
  -- 2. `bound_solve` (safe on large `2 ^ K` and `x * 25001`)
  let savedBound ← saveState
  try
    boundSolveCore extra
    if (← getGoals).isEmpty then return true
    restoreState savedBound
  catch _ => restoreState savedBound
  -- 3. `list_sum_solve` (only when `List.sum` appears in goal)
  if exprContainsConst tgt (· == ``List.sum) then
    let savedSum ← saveState
    try
      listSumSolveCore
      if (← getGoals).isEmpty then return true
      restoreState savedSum
    catch _ => restoreState savedSum
  if !hasLarge then
    -- 4. `list_solve` (when `List` or `ByteArray` ops appear)
    if exprContainsConst tgt (fun n => n.getRoot == `List || n.getRoot == `ByteArray) then
      let savedList ← saveState
      try
        listSolveCore
        if (← getGoals).isEmpty then return true
        restoreState savedList
      catch _ => restoreState savedList
    -- 5. `enc_cursor_solve`
    if exprContainsConst tgt (fun n =>
        n.getRoot == `List || n.getRoot == `ByteArray || n.getRoot == `AtomSep) then
      let savedEnc ← saveState
      try
        if extra.isEmpty then
          evalTactic (← `(tactic| enc_cursor_solve))
        else
          evalTactic (← `(tactic| enc_cursor_solve [$extra,*]))
        if (← getGoals).isEmpty then return true
        restoreState savedEnc
      catch _ => restoreState savedEnc
    -- 6. `cond_solve`
    let savedCond ← saveState
    try
      evalTactic (← `(tactic| cond_solve))
      if (← getGoals).isEmpty then return true
      restoreState savedCond
    catch _ => restoreState savedCond
  return false

/-- Core recursive solver for `supp_solve` (`splitBudget = 0`) and `supp_solve!`
    (`splitBudget = 5, linearBudget = 24`). -/
private partial def suppSolveClose
    (extra : Array (TSyntax `Lean.Parser.Tactic.simpLemma))
    (splitBudget linearBudget : Nat) : TacticM Unit := do
  suppNormCore extra
  if (← getGoals).isEmpty then return
  if ← tryQuickSuppClose then return
  -- 1. Introduce top-level `∀` / `→` so output-shape equalities (`res.1 = some ...`) prune dead branches
  let tgt ← withMainContext do pure (← instantiateMVars (← getMainTarget)).headBeta
  if tgt.isForall then
    let savedIntro ← saveState
    try
      evalTactic (← `(tactic| intros))
      suppSolveClose extra splitBudget linearBudget
      if (← getGoals).isEmpty then return
      restoreState savedIntro
    catch _ => restoreState savedIntro
  -- 2. Split top-level `∧` or `↔`
  let tgt ← withMainContext do pure (← instantiateMVars (← getMainTarget)).headBeta
  if tgt.isAppOfArity ``And 2 || tgt.isAppOfArity ``Iff 2 then
    let savedSplit ← saveState
    try
      evalTactic (← `(tactic| constructor))
      let gs ← getGoals
      for _ in [:gs.length] do
        focus (suppSolveClose extra splitBudget linearBudget)
      if (← getGoals).isEmpty then return
      restoreState savedSplit
    catch _ => restoreState savedSplit
  -- 3. Case-split disjunctive hypotheses `h : P ∨ Q` (e.g. from `List.mem_cons` / `List.mem_append`)
  let orHyp? : Option Name ← withMainContext do
    for d in (← getLCtx) do
      if !d.isImplementationDetail && !d.isLet then
        if (← instantiateMVars d.type).isAppOfArity ``Or 2 then
          return some d.userName
    return none
  if let some hOr := orHyp? then
    let savedOr ← saveState
    try
      let idStx := mkIdent hOr
      evalTactic (← `(tactic| rcases $idStx:ident with _ | _))
      let gs ← getGoals
      for _ in [:gs.length] do
        focus (suppSolveClose extra splitBudget linearBudget)
      if (← getGoals).isEmpty then return
      restoreState savedOr
    catch _ => restoreState savedOr
  -- 4. Goal-directed existential witness synthesis (for forward `x ∈ supp (bind c k)` and `∃ k, t = f k` goals)
  if tgt.isAppOfArity ``Exists 2 then
    -- Fast O(1) unification check for `∃ k, lhs = rhs` (e.g. `∃ k, f e = f k`)
    let savedExRfl ← saveState
    try
      evalTactic (← `(tactic| exact ⟨_, rfl⟩))
      if (← getGoals).isEmpty then return
      restoreState savedExRfl
    catch _ => restoreState savedExRfl
    let dom := tgt.getAppArgs[0]!
    let lam := tgt.getAppArgs[1]!
    if let .lam _ _ body _ := lam then
      if let some witness := findSuppBVarPin 0 body then
        let savedPin ← saveState
        try
          let gs ← withMainContext do
            let g ← getMainGoal
            let exPrf ← mkAppOptM ``Exists.intro #[some dom, some lam, some witness]
            g.apply exPrf
          replaceMainGoal gs
          suppSolveClose extra 0 0
          if (← getGoals).isEmpty then return
          restoreState savedPin
        catch _ => restoreState savedPin
      -- Try matching local variables of exact witness type (zero speculative branch budget)
      let cands : Array FVarId ← withMainContext do
        let mut cs : Array FVarId := #[]
        for d in (← getLCtx) do
          if !d.isImplementationDetail then
            let dTy ← instantiateMVars d.type
            if dTy == dom || (← withTransparency .reducible (isDefEq dTy dom)) then
              cs := cs.push d.fvarId
        pure cs
      for fv in cands do
        let savedCand ← saveState
        try
          let gs ← withMainContext do
            let g ← getMainGoal
            let exPrf ← mkAppOptM ``Exists.intro #[some dom, some lam, some (mkFVar fv)]
            g.apply exPrf
          replaceMainGoal gs
          suppSolveClose extra 0 0
          if (← getGoals).isEmpty then return
          restoreState savedCand
        catch _ => restoreState savedCand
  -- 5. Try integrated leaf solvers before splitting any undecided branches
  if ← tryLeafSolvers extra then return
  -- 6. Linear-chain-budgeted branch splitting (`supp_solve!` only: `linearBudget > 0`)
  if linearBudget > 0 then
    let savedBranch ← saveState
    if ← tryOneBranchSplit then
      -- First normalize & quick-close every branch to prune dead `none`/`error`/impossible paths
      let gs ← getGoals
      let mut survivors : List MVarId := []
      for g in gs do
        setGoals [g]
        suppNormCore extra
        if (← getGoals).isEmpty then continue
        if ← tryQuickSuppClose then continue
        survivors := survivors ++ (← getGoals)
      if survivors.isEmpty then
        setGoals []
        return
      if survivors.length == 1 then
        -- Dead-branch-pruned linear step: do not consume branching budget
        setGoals survivors
        try
          suppSolveClose extra splitBudget (linearBudget - 1)
          if (← getGoals).isEmpty then return
        catch _ => pure ()
      else if splitBudget > 0 then
        -- Genuine multi-way split: consume 1 unit of branching budget
        setGoals survivors
        try
          for _ in [:survivors.length] do
            focus (suppSolveClose extra (splitBudget - 1) (linearBudget - 1))
          if (← getGoals).isEmpty then return
        catch _ => pure ()
      restoreState savedBranch
  withMainContext do
    throwError "supp_solve: could not close goal\n  {← instantiateMVars (← getMainTarget)}"

/-- Normalize monadic & relational support hypotheses/goals (`@[supp_simp]`, `@[supp_inv]`,
    `cond_norm`) without failing and without splitting undecided branches. -/
syntax "supp_norm" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

elab_rules : tactic
  | `(tactic| supp_norm) => suppNormCore #[]
  | `(tactic| supp_norm [ $xs,* ]) => suppNormCore xs.getElems

/-- Deterministic support-membership & invariant-propagation solver (no speculative branch
    splitting). Accepts optional `[def1, lem2, ...]` unfold/simp lemmas. -/
syntax "supp_solve" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

elab_rules : tactic
  | `(tactic| supp_solve) => focus (suppSolveClose #[] 0 0)
  | `(tactic| supp_solve [ $xs,* ]) => focus (suppSolveClose xs.getElems 0 0)

/-- Like `supp_solve`, plus linear-chain-budgeted splitting of undecided `ite`/`dite`/`cond`/
    `match` branches (pruning dead branches immediately without exponential blowup). -/
syntax "supp_solve!" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

elab_rules : tactic
  | `(tactic| supp_solve!) => focus (suppSolveClose #[] 5 24)
  | `(tactic| supp_solve! [ $xs,* ]) => focus (suppSolveClose xs.getElems 5 24)

end AtomSep.Solvers
