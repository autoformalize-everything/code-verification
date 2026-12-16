/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean -- shake: keep
public import Computational.Proofs.WordRAM.Compile.CompCompileOn  -- proof-setup: allow-public-import

/-! # Structural tactic for `QueriesIn` (`QueriesInTac`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.QueriesInTac

open OracleSpec
open _root_.ReductionDsl (Sig Ty Ops Expr Comp Iface)
open CompCompileOn (QueriesIn)

section Lemmas
variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {U : I.Tag → Prop}
  {Γ : List (Ty S)} {t u v : Ty S}

theorem qin_ite {c : Prop} [inst : Decidable c] {a b : Comp O I Γ t}
    (ha : QueriesIn U a) (hb : QueriesIn U b) : QueriesIn U (if c then a else b) := by
  cases inst with | isTrue _ => exact ha | isFalse _ => exact hb

theorem qin_dite {c : Prop} [inst : Decidable c] {a : c → Comp O I Γ t} {b : ¬c → Comp O I Γ t}
    (ha : ∀ h, QueriesIn U (a h)) (hb : ∀ h, QueriesIn U (b h)) :
    QueriesIn U (if h : c then a h else b h) := by
  cases inst with | isTrue h => exact ha h | isFalse h => exact hb h

theorem qin_ite_app {α : Sort _} {c : Prop} [inst : Decidable c] {f g : α → Comp O I Γ t} {x : α}
    (ha : QueriesIn U (f x)) (hb : QueriesIn U (g x)) : QueriesIn U ((if c then f else g) x) := by
  cases inst with | isTrue _ => exact ha | isFalse _ => exact hb

theorem qin_ret (e : Expr O Γ t) : QueriesIn U (Comp.ret (I := I) e) := trivial
theorem qin_bind {c : Comp O I Γ t} {k : Comp O I (t :: Γ) u}
    (h1 : QueriesIn U c) (h2 : QueriesIn U k) : QueriesIn U (Comp.bind c k) := ⟨h1, h2⟩
theorem qin_ite' {e : Expr O Γ .bool} {c d : Comp O I Γ t}
    (h1 : QueriesIn U c) (h2 : QueriesIn U d) : QueriesIn U (Comp.ite e c d) := ⟨h1, h2⟩
theorem qin_caseOpt {e : Expr O Γ (.opt t)} {n : Comp O I Γ u} {s : Comp O I (t :: Γ) u}
    (h1 : QueriesIn U n) (h2 : QueriesIn U s) : QueriesIn U (Comp.caseOpt e n s) := ⟨h1, h2⟩
theorem qin_caseSum {e : Expr O Γ (.sum t u)} {l : Comp O I (t :: Γ) v} {r : Comp O I (u :: Γ) v}
    (h1 : QueriesIn U l) (h2 : QueriesIn U r) : QueriesIn U (Comp.caseSum e l r) := ⟨h1, h2⟩
theorem qin_sample {s : I.smp.Samp} {e : Expr O Γ (I.smp.sDom s)} :
    QueriesIn U (Comp.sample (I := I) s e) := trivial
theorem qin_query {g : I.Tag} {e : Expr O Γ (I.dom g)} (h : U g) :
    QueriesIn U (Comp.query g e) := h
theorem qin_iter {n : Nat} {e : Expr O Γ t} {body : Comp O I (t :: Γ) t}
    (h : QueriesIn U body) : QueriesIn U (Comp.iter n e body) := h
theorem qin_findM {K : Nat} {l : Expr O Γ (.list t)} {p : Comp O I (t :: Γ) .bool}
    (h : QueriesIn U p) : QueriesIn U (Comp.findM K l p) := h
theorem qin_anyM {K : Nat} {l : Expr O Γ (.list t)} {p : Comp O I (t :: Γ) .bool}
    (h : QueriesIn U p) : QueriesIn U (Comp.anyM K l p) := h
theorem qin_mapM {K : Nat} {l : Expr O Γ (.list t)} {f : Comp O I (t :: Γ) u}
    (h : QueriesIn U f) : QueriesIn U (Comp.mapM K l f) := h
theorem qin_consumeFirstM {K : Nat} {l : Expr O Γ (.list t)} {p : Comp O I (t :: Γ) .bool}
    {mk : Expr O (t :: Γ) t} (h : QueriesIn U p) : QueriesIn U (Comp.consumeFirstM K l p mk) := h
theorem qin_foldM {K : Nat} {l : Expr O Γ (.list t)} {z : Expr O Γ u}
    {f : Comp O I (t :: u :: Γ) u} (h : QueriesIn U f) : QueriesIn U (Comp.foldM K l z f) := h
end Lemmas

open Lean Meta Elab Tactic

@[expose] meta def isCtorName (n : Name) : MetaM Bool := do
  match (← getEnv).find? n with | some (.ctorInfo _) => return true | _ => return false

/-- Apply a `QueriesIn` lift lemma by argument-wise unification. -/
@[expose] meta def tryLiftLemmas (g : MVarId) (t cm : Expr) (lemmas : List Name) :
    MetaM (Option (List MVarId)) := do
  for l in lemmas do
    let s ← saveState
    try
      let e ← mkConstWithFreshMVarLevels l
      let (mvs, _, concl) ← forallMetaTelescopeReducing (← inferType e)
      unless concl.isAppOf ``QueriesIn do throwError "not QueriesIn"
      let cmL := concl.appArg!
      unless cmL.getAppFn.constName? == cm.getAppFn.constName? &&
          cmL.getAppNumArgs == cm.getAppNumArgs do throwError "head"
      for (a, b) in cmL.getAppArgs.zip cm.getAppArgs do unless ← isDefEq a b do throwError "arg"
      for (a, b) in concl.appFn!.getAppArgs.zip t.appFn!.getAppArgs do
        unless ← isDefEq a b do throwError "qarg"
      g.assign (mkAppN e mvs)
      let mut gs : List MVarId := []
      for mv in mvs do if !(← mv.mvarId!.isAssigned) then gs := gs ++ [mv.mvarId!]
      return some gs
    catch _ => restoreState s
  return none

@[expose] meta def ctorLemmaFor : Name → Option Name
  | ``Comp.ret => some ``qin_ret | ``Comp.bind => some ``qin_bind | ``Comp.ite => some ``qin_ite'
  | ``Comp.caseOpt => some ``qin_caseOpt | ``Comp.caseSum => some ``qin_caseSum
  | ``Comp.sample => some ``qin_sample | ``Comp.query => some ``qin_query
  | ``Comp.iter => some ``qin_iter | ``Comp.findM => some ``qin_findM | ``Comp.anyM => some ``qin_anyM
  | ``Comp.mapM => some ``qin_mapM | ``Comp.consumeFirstM => some ``qin_consumeFirstM
  | ``Comp.foldM => some ``qin_foldM | _ => none

meta structure QinCtx where
  lemmas : List Name
  root : LocalContext
  rootInsts : LocalInstances
  cache : IO.Ref (Std.HashMap Expr MVarId)

@[expose] meta partial def qinGo (cx : QinCtx) (g : MVarId) : MetaM (List MVarId) := do
  let t0 ← instantiateMVars (← g.getType)
  let g ← if t0.hasAnyFVar (fun f => !cx.root.contains f) then pure g else
    match (← cx.cache.get).get? t0 with
    | some m => g.assign (mkMVar m); return []
    | none =>
      let m ← withLCtx cx.root cx.rootInsts (mkFreshExprMVar t0)
      g.assign m; cx.cache.modify (·.insert t0 m.mvarId!); pure m.mvarId!
  let walk (gs : List MVarId) : MetaM (List MVarId) := do
    let mut acc : List MVarId := []
    for g' in gs do if !(← g'.isAssigned) then acc := acc ++ (← qinGo cx g')
    return acc
  let t ← whnfR t0
  if t.isAppOfArity ``True 0 then g.assign (mkConst ``True.intro); return []
  if t.isForall then let (_, g') ← g.intro1; return ← qinGo cx g'
  if t.isAppOfArity ``And 2 then return ← walk (← g.apply (mkConst ``And.intro))
  if t.isAppOf ``QueriesIn then
    let cm := t.appArg!; let cm' ← whnfCore cm
    let g ← if cm' == cm then pure g else g.replaceTargetDefEq (mkApp t.appFn! cm')
    let t := mkApp t.appFn! cm'
    match cm'.getAppFn with
    | .const n _ =>
      if ← isCtorName n then
        let some lem := ctorLemmaFor n | return [g]
        if let some gs ← tryLiftLemmas g t cm' [lem] then return ← walk gs
        let s ← saveState
        try return ← walk (← g.apply (← mkConstWithFreshMVarLevels lem))
        catch _ => restoreState s; return [g]
      if n == ``ite && cm'.getAppNumArgs == 6 then
        return ← walk (← g.apply (← mkConstWithFreshMVarLevels ``qin_ite_app))
      if n == ``ite then return ← walk (← g.apply (← mkConstWithFreshMVarLevels ``qin_ite))
      if n == ``dite then return ← walk (← g.apply (← mkConstWithFreshMVarLevels ``qin_dite))
      if let some gs ← tryLiftLemmas g t cm' cx.lemmas then return ← walk gs
      if (← getEnv).contains (n ++ `_sunfold) || (← getEnv).contains (n ++ `_unary) then return [g]
      match ← unfoldDefinition? cm' with
      | some cm'' => return ← qinGo cx (← g.replaceTargetDefEq (mkApp t.appFn! cm''))
      | none => return [g]
    | _ => return [g]
  return [g]

/-- `qin_tac [l₁, …]`: structural `QueriesIn` walker. -/
syntax (name := qinTac) "qin_tac" ("[" ident,* "]")? : tactic

@[expose, tactic qinTac] meta def evalQinTac : Tactic := fun stx => do
  let o := stx[1]
  let lemmas : List Name ← if o.getNumArgs = 0 then pure [] else
    o[1].getSepArgs.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i
  let g ← getMainGoal
  let gs ← g.withContext do
    qinGo { lemmas, root := ← getLCtx, rootInsts := ← getLocalInstances, cache := ← IO.mkRef {} } g
  let mut out : List MVarId := []
  for g' in gs do if !(← g'.isAssigned) && !out.contains g' then out := out ++ [g']
  replaceMainGoal out

end Computational.Proofs.WordRAM.Compile.QueriesInTac
