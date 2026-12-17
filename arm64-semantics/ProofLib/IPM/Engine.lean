/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import ProofLib.IPM.Core
public import ProofLib.Sep.Tree
public meta import ProofLib.Sep.TacticsCore

/-!
# Deterministic IPM Metaprogramming Engine (`ProofLib.IPM.Engine`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Design**:
  - Multi-logic registry (`IpmOpsNames`, `registerIpmOps`, `findIpmOpsForProp?`) mirroring
    `AtomSep.registerSepOps`, so one shared engine and tactic suite drives `AtomSep.SepProp`
    and any other registered `IpmLogic` carrier with zero duplicated code.
  - `O(log n)` constructive `Env` reflection (`pullEnvBy?`, `splitEnvBy`, `envLeaves`).
  - Iris-style pretty printer (`@[app_delab AtomSep.IPM.EnvsEntails]`) showing named persistent (`□`)
    and spatial hypotheses above `⊢ Q`.
  - Two-tier deterministic framing (`iFrameCore`):
    1. Fast `O(n log n)` named-environment pass matching goal conjuncts against persistent `Δp`
       (duplicating) and spatial `Δs` (consuming) while keeping unmatched named hypotheses intact.
    2. Optional closing / sub-slice carving fallback via `ProofLib.Sep.Tactics.sepFrameCore`
       (inheriting multi-logic `SpatialPlanner`, byte-slice carving/coalescing, and `StackBelow`).
-/

public section

/-- Display syntax categories for clean Iris-style IPM proof states. -/
declare_syntax_cat ipmPersLine
declare_syntax_cat ipmSpatLine
syntax "□ " ident " : " term : ipmPersLine
syntax ident " : " term : ipmSpatLine
syntax (name := ipmGoalView)
  "IPM" (ppLine ipmPersLine)* ppLine "────────────────────────" (ppLine ipmSpatLine)* ppLine "⊢ " term : term

end

public meta section

set_option autoImplicit false

namespace AtomSep.IPM.Engine

open Lean Meta Elab Tactic PrettyPrinter Delaborator SubExpr
open AtomSep.IPM

/-! ## 0. Multi-Logic Registry (`IpmOpsNames` & `IpmCtx`) -/

/-- Constant-name descriptor binding a concrete sealed separation logic (such as `AtomSep.SepProp`
    or another ISA's separation-logic carrier) to the shared deterministic IPM engine and tactic
    language. -/
structure IpmOpsNames where
  propTy             : Name
  ipmInst            : Name
  entails            : Name
  entailsRefl        : Name
  entailsTrans       : Name
  entailsOfEq        : Name
  affineElim         : Name
  emp                : Name
  pure               : Name
  sepConj            : Name
  sepImp             : Name
  sepImpMono         : Name
  sepAnd             : Name
  sepOr              : Name
  pers               : Name
  bupd               : Name
  persistentClass    : Name
  ptsTo              : Name
  ptsToUninit        : Name
  sepExists          : Name
  sepExistsElim      : Name
  sepExistsIntro     : Name
  sepExistsSepConjL  : Name
  sepForall          : Name
  sepForallIntro     : Name
  sepForallElim      : Name
  persEmpSimp        : Name
  persSepConjSimp    : Name
  empSepConjSimp     : Name
  sepConjEmpSimp     : Name
  reaches?           : Option Name := none
  startReaches?      : Option Name := none
  ptsToFocusWand?       : Option Name := none
  ptsToFocusZeroWand?   : Option Name := none
  ptsToFocusRoWand?     : Option Name := none
  ptsToFocusRoZeroWand? : Option Name := none
  ptsToFocusRoPers?     : Option Name := none
  ptsToFocusRoZeroPers? : Option Name := none
  deriving Inhabited

initialize ipmOpsExt : SimplePersistentEnvExtension IpmOpsNames (Array IpmOpsNames) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun as => as.foldl (· ++ ·) #[]
    addEntryFn := fun s e =>
      match s.findIdx? (fun x => x.propTy == e.propTy) with
      | some idx => s.set! idx e
      | none => s.push e
  }

/-- Register an `IpmOpsNames` descriptor for a concrete `IpmLogic` carrier. -/
def registerIpmOps (ops : IpmOpsNames) : CoreM Unit :=
  modifyEnv (ipmOpsExt.addEntry · ops)

/-- Return all registered `IpmOpsNames` descriptors in registration order. -/
def getAllIpmOps : CoreM (Array IpmOpsNames) := do
  return ipmOpsExt.getState (← getEnv)

/-- Look up the `IpmOpsNames` descriptor for a proposition carrier `propTy`. -/
def findIpmOpsForProp? (propTy : Expr) : MetaM (Option IpmOpsNames) := do
  let p := (← instantiateMVars propTy).cleanupAnnotations
  let all ← getAllIpmOps
  for ops in all do
    if p.isConstOf ops.propTy then
      return some ops
  let pWhnf ← withReducible <| whnf p
  if pWhnf != p then
    for ops in all do
      if pWhnf.isConstOf ops.propTy then
        return some ops
  let pFull ← whnf pWhnf
  if pFull != pWhnf then
    for ops in all do
      if pFull.isConstOf ops.propTy then
        return some ops
  return none

/-- Active logic context for a single `EnvsEntails` goal.
    `ops = some o` uses the registered concrete carrier constants; `ops = none` runs in
    polymorphic `[IpmLogic Prop_]` fallback mode directly over `IpmLogic.*` projections. -/
structure IpmCtx where
  propTy : Expr
  inst   : Expr
  ops    : Option IpmOpsNames := none

namespace IpmCtx

def ofOps (ops : IpmOpsNames) : IpmCtx where
  propTy := mkConst ops.propTy
  inst   := mkConst ops.ipmInst
  ops    := some ops

def ofPoly (propTy inst : Expr) : IpmCtx where
  propTy := propTy
  inst   := inst
  ops    := none

def mkEnvEmpty (c : IpmCtx) : Expr :=
  mkApp (mkConst ``Env.empty) c.propTy

def mkEnvLeaf (c : IpmCtx) (nameExpr p : Expr) : Expr :=
  mkApp3 (mkConst ``Env.leaf) c.propTy nameExpr p

def mkEnvNode (c : IpmCtx) (l r : Expr) : Expr :=
  mkApp3 (mkConst ``Env.node) c.propTy l r

def mkEnvMkNode (c : IpmCtx) (l r : Expr) : Expr :=
  mkApp3 (mkConst ``Env.mkNode) c.propTy l r

def mkEnvsEntails (c : IpmCtx) (Δp Δs Q : Expr) : Expr :=
  mkAppN (mkConst ``EnvsEntails) #[c.propTy, c.inst, Δp, Δs, Q]

/-- Apply a generic `Env.*` / `EnvsEntails.*` / `IpmLogic.*` declaration whose first two arguments
    are `{Prop_} [IpmLogic Prop_]`. -/
def mkApp (c : IpmCtx) (nm : Name) (args : Array Expr) (us : List Level := []) : Expr :=
  mkAppN (mkConst nm us) (#[c.propTy, c.inst] ++ args)

def mkEntails (c : IpmCtx) (a b : Expr) : Expr :=
  match c.ops with
  | some o => mkApp2 (mkConst o.entails) a b
  | none => c.mkApp ``IpmLogic.Entails #[a, b]

def mkEntailsRefl (c : IpmCtx) (p : Expr) : Expr :=
  match c.ops with
  | some o => Lean.mkApp (mkConst o.entailsRefl) p
  | none => c.mkApp ``IpmLogic.entails_refl #[p]

def mkEntailsTrans (c : IpmCtx) (a b d hab hbd : Expr) : Expr :=
  match c.ops with
  | some o => mkApp5 (mkConst o.entailsTrans) a b d hab hbd
  | none => c.mkApp ``IpmLogic.entails_trans #[a, b, d, hab, hbd]

def mkEntailsOfEq (c : IpmCtx) (a b h : Expr) : Expr :=
  match c.ops with
  | some o => mkApp3 (mkConst o.entailsOfEq) a b h
  | none => c.mkApp ``IpmLogic.entails_of_eq #[a, b, h]

def mkAffineElim (c : IpmCtx) (p : Expr) : Expr :=
  match c.ops with
  | some o => Lean.mkApp (mkConst o.affineElim) p
  | none => c.mkApp ``IpmLogic.affine_elim #[p]

def mkSepImpMono (c : IpmCtx) (p1 p2 q1 q2 hp hq : Expr) : Expr :=
  match c.ops with
  | some o => mkAppN (mkConst o.sepImpMono) #[p1, p2, q1, q2, hp, hq]
  | none => c.mkApp ``IpmLogic.sepImp_mono #[p1, p2, q1, q2, hp, hq]

def mkEmp (c : IpmCtx) : Expr :=
  match c.ops with
  | some o => mkConst o.emp
  | none => c.mkApp ``IpmLogic.emp #[]

def mkPure (c : IpmCtx) (φ : Expr) : Expr :=
  match c.ops with
  | some o => Lean.mkApp (mkConst o.pure) φ
  | none => c.mkApp ``IpmLogic.pure #[φ]

def mkPers (c : IpmCtx) (p : Expr) : Expr :=
  match c.ops with
  | some o => Lean.mkApp (mkConst o.pers) p
  | none => c.mkApp ``IpmLogic.pers #[p]

def mkBupd (c : IpmCtx) (p : Expr) : Expr :=
  match c.ops with
  | some o => Lean.mkApp (mkConst o.bupd) p
  | none => c.mkApp ``IpmLogic.bupd #[p]

def mkSepConj (c : IpmCtx) (a b : Expr) : Expr :=
  match c.ops with
  | some o => mkApp2 (mkConst o.sepConj) a b
  | none => c.mkApp ``IpmLogic.sepConj #[a, b]

def mkSepImp (c : IpmCtx) (a b : Expr) : Expr :=
  match c.ops with
  | some o => mkApp2 (mkConst o.sepImp) a b
  | none => c.mkApp ``IpmLogic.sepImp #[a, b]

def mkSepAnd (c : IpmCtx) (a b : Expr) : Expr :=
  match c.ops with
  | some o => mkApp2 (mkConst o.sepAnd) a b
  | none => c.mkApp ``IpmLogic.sepAnd #[a, b]

def mkSepOr (c : IpmCtx) (a b : Expr) : Expr :=
  match c.ops with
  | some o => mkApp2 (mkConst o.sepOr) a b
  | none => c.mkApp ``IpmLogic.sepOr #[a, b]

def mkPtsToFn (c : IpmCtx) : Expr :=
  match c.ops with
  | some o => mkConst o.ptsTo
  | none => c.mkApp ``IpmLogic.ptsTo #[]

def mkPtsTo (c : IpmCtx) (a dq bs : Expr) : Expr :=
  match c.ops with
  | some o => mkApp3 (mkConst o.ptsTo) a dq bs
  | none => c.mkApp ``IpmLogic.ptsTo #[a, dq, bs]

def mkPtsToUninit (c : IpmCtx) (a n : Expr) : Expr :=
  match c.ops with
  | some o => mkApp2 (mkConst o.ptsToUninit) a n
  | none => c.mkApp ``IpmLogic.ptsToUninit #[a, n]

def mkSepExistsElimArgs (c : IpmCtx) (u : Level) (α : Expr) : Expr × Expr × Expr :=
  match c.ops with
  | some o =>
    (Lean.mkApp (mkConst o.sepExists [u]) α,
     Lean.mkApp (mkConst o.sepExistsElim [u]) α,
     Lean.mkApp (mkConst o.sepExistsSepConjL [u]) α)
  | none =>
    (c.mkApp ``IpmLogic.sepExistsT #[α],
     c.mkApp ``IpmLogic.sepExistsT_elim #[α],
     c.mkApp ``IpmLogic.sepExistsT_sepConj_left #[α])

def mkSepExistsIntroArgs (c : IpmCtx) (u : Level) (α : Expr) : Expr × Expr :=
  match c.ops with
  | some o =>
    (Lean.mkApp (mkConst o.sepExists [u]) α,
     Lean.mkApp (mkConst o.sepExistsIntro [u]) α)
  | none =>
    (c.mkApp ``IpmLogic.sepExistsT #[α],
     c.mkApp ``IpmLogic.sepExistsT_intro #[α])

def mkSepForallIntroArgs (c : IpmCtx) (u : Level) (α : Expr) : Expr × Expr :=
  match c.ops with
  | some o =>
    (Lean.mkApp (mkConst o.sepForall [u]) α,
     Lean.mkApp (mkConst o.sepForallIntro [u]) α)
  | none =>
    (c.mkApp ``IpmLogic.sepForallT #[α],
     c.mkApp ``IpmLogic.sepForallT_intro #[α])

def mkSepForallElimArgs (c : IpmCtx) (u : Level) (α : Expr) : Expr × Expr :=
  match c.ops with
  | some o =>
    (Lean.mkApp (mkConst o.sepForall [u]) α,
     Lean.mkApp (mkConst o.sepForallElim [u]) α)
  | none =>
    (c.mkApp ``IpmLogic.sepForallT #[α],
     c.mkApp ``IpmLogic.sepForallT_elim #[α])

def mkSepForallElim (c : IpmCtx) (u : Level) (α Φ t : Expr) : Expr :=
  match c.ops with
  | some o => mkAppN (mkConst o.sepForallElim [u]) #[α, Φ, t]
  | none => c.mkApp ``IpmLogic.sepForallT_elim #[α, Φ, t]

private def isIpmProj (e : Expr) (idx : Nat) : Bool :=
  match e.cleanupAnnotations with
  | .proj ``IpmLogic i _ => i == idx
  | _ => false

def isEmp (c : IpmCtx) (e : Expr) : Bool :=
  let e := e.cleanupAnnotations
  (match c.ops with | some o => e.isAppOfArity o.emp 0 | none => false) ||
  e.isAppOfArity ``IpmLogic.emp 2 ||
  isIpmProj e 1

def isPure? (c : IpmCtx) (e : Expr) : Option Expr :=
  let e := e.cleanupAnnotations
  if isIpmProj e.getAppFn 2 && e.getAppNumArgs == 1 then some (e.getArg! 0)
  else match e.getAppFnArgs with
  | (``IpmLogic.pure, #[_, _, φ]) => some φ
  | (nm, #[φ]) => match c.ops with | some o => if nm == o.pure then some φ else none | none => none
  | _ => none

def isPers? (c : IpmCtx) (e : Expr) : Option Expr :=
  let e := e.cleanupAnnotations
  if isIpmProj e.getAppFn 7 && e.getAppNumArgs == 1 then some (e.getArg! 0)
  else match e.getAppFnArgs with
  | (``IpmLogic.pers, #[_, _, p]) => some p
  | (nm, #[p]) => match c.ops with | some o => if nm == o.pers then some p else none | none => none
  | _ => none

def isBupd? (c : IpmCtx) (e : Expr) : Option Expr :=
  let e := e.cleanupAnnotations
  if isIpmProj e.getAppFn 8 && e.getAppNumArgs == 1 then some (e.getArg! 0)
  else match e.getAppFnArgs with
  | (``IpmLogic.bupd, #[_, _, p]) => some p
  | (nm, #[p]) => match c.ops with | some o => if nm == o.bupd then some p else none | none => none
  | _ => none

def isSepConj? (c : IpmCtx) (e : Expr) : Option (Expr × Expr) :=
  let e := e.cleanupAnnotations
  if isIpmProj e.getAppFn 3 && e.getAppNumArgs == 2 then some (e.getArg! 0, e.getArg! 1)
  else match e.getAppFnArgs with
  | (``IpmLogic.sepConj, #[_, _, a, b]) => some (a, b)
  | (nm, #[a, b]) => match c.ops with | some o => if nm == o.sepConj then some (a, b) else none | none => none
  | _ => none

def isSepImp? (c : IpmCtx) (e : Expr) : Option (Expr × Expr) :=
  let e := e.cleanupAnnotations
  if isIpmProj e.getAppFn 4 && e.getAppNumArgs == 2 then some (e.getArg! 0, e.getArg! 1)
  else match e.getAppFnArgs with
  | (``IpmLogic.sepImp, #[_, _, a, b]) => some (a, b)
  | (nm, #[a, b]) => match c.ops with | some o => if nm == o.sepImp then some (a, b) else none | none => none
  | _ => none

def isSepAnd? (c : IpmCtx) (e : Expr) : Option (Expr × Expr) :=
  let e := e.cleanupAnnotations
  if isIpmProj e.getAppFn 5 && e.getAppNumArgs == 2 then some (e.getArg! 0, e.getArg! 1)
  else match e.getAppFnArgs with
  | (``IpmLogic.sepAnd, #[_, _, a, b]) => some (a, b)
  | (nm, #[a, b]) => match c.ops with | some o => if nm == o.sepAnd then some (a, b) else none | none => none
  | _ => none

def isSepOr? (c : IpmCtx) (e : Expr) : Option (Expr × Expr) :=
  let e := e.cleanupAnnotations
  if isIpmProj e.getAppFn 6 && e.getAppNumArgs == 2 then some (e.getArg! 0, e.getArg! 1)
  else match e.getAppFnArgs with
  | (``IpmLogic.sepOr, #[_, _, a, b]) => some (a, b)
  | (nm, #[a, b]) => match c.ops with | some o => if nm == o.sepOr then some (a, b) else none | none => none
  | _ => none

def isPtsTo? (c : IpmCtx) (e : Expr) : Option (Expr × Expr × Expr) :=
  let e := e.cleanupAnnotations
  if isIpmProj e.getAppFn 12 && e.getAppNumArgs == 3 then some (e.getArg! 0, e.getArg! 1, e.getArg! 2)
  else match e.getAppFnArgs with
  | (``IpmLogic.ptsTo, #[_, _, a, dq, bs]) => some (a, dq, bs)
  | (nm, #[a, dq, bs]) => match c.ops with | some o => if nm == o.ptsTo then some (a, dq, bs) else none | none => none
  | _ => none

def isPtsToUninit? (c : IpmCtx) (e : Expr) : Option (Expr × Expr) :=
  let e := e.cleanupAnnotations
  if isIpmProj e.getAppFn 13 && e.getAppNumArgs == 2 then some (e.getArg! 0, e.getArg! 1)
  else match e.getAppFnArgs with
  | (``IpmLogic.ptsToUninit, #[_, _, a, len]) => some (a, len)
  | (nm, #[a, len]) => match c.ops with | some o => if nm == o.ptsToUninit then some (a, len) else none | none => none
  | _ => none

def isSepExists? (c : IpmCtx) (e : Expr) : Option (Level × Expr × Expr) :=
  let e := e.cleanupAnnotations
  if isIpmProj e.getAppFn 9 && e.getAppNumArgs == 2 then some (Level.one, e.getArg! 0, e.getArg! 1)
  else match e.getAppFnArgs with
  | (``IpmLogic.sepExistsT, #[_, _, α, Φ]) => some (Level.one, α, Φ)
  | (nm, #[α, Φ]) =>
    match c.ops with
    | some o =>
      if nm == o.sepExists then
        let u := match e.getAppFn with | .const _ (u :: _) => u | _ => Level.zero
        some (u, α, Φ)
      else none
    | none => none
  | _ => none

def isSepForall? (c : IpmCtx) (e : Expr) : Option (Level × Expr × Expr) :=
  let e := e.cleanupAnnotations
  if isIpmProj e.getAppFn 10 && e.getAppNumArgs == 2 then some (Level.one, e.getArg! 0, e.getArg! 1)
  else match e.getAppFnArgs with
  | (``IpmLogic.sepForallT, #[_, _, α, Φ]) => some (Level.one, α, Φ)
  | (nm, #[α, Φ]) =>
    match c.ops with
    | some o =>
      if nm == o.sepForall then
        let u := match e.getAppFn with | .const _ (u :: _) => u | _ => Level.zero
        some (u, α, Φ)
      else none
    | none => none
  | _ => none

def isEntails? (c : IpmCtx) (e : Expr) : Option (Expr × Expr) :=
  let e := e.cleanupAnnotations
  if isIpmProj e.getAppFn 0 && e.getAppNumArgs == 2 then some (e.getArg! 0, e.getArg! 1)
  else match e.getAppFnArgs with
  | (``IpmLogic.Entails, #[_, _, a, b]) => some (a, b)
  | (nm, #[a, b]) => match c.ops with | some o => if nm == o.entails then some (a, b) else none | none => none
  | _ => none

end IpmCtx

/-! ## 1. `Env` Reflection & `O(log n)` Proof Builders -/

/-- Find an `IpmLogic propTy` instance via typeclass search, local hypotheses, or local
    `V2Arch propTy` / `CAbiArch propTy` architecture descriptors. -/
def findIpmLogicInst? (propTy : Expr) : MetaM (Option Expr) := do
  let instTy := Lean.mkApp (mkConst ``IpmLogic) propTy
  if let some inst ← try synthInstance? instTy catch _ => Pure.pure none then
    return some inst
  let lctx ← getLCtx
  for ldecl in lctx do
    if !ldecl.isImplementationDetail then
      let dty := (← instantiateMVars ldecl.type).cleanupAnnotations
      if ← withReducible <| isDefEq dty instTy then
        return some ldecl.toExpr
      match dty.getAppFnArgs with
      | (`VDec.V2.V2Arch, #[p]) =>
        if ← withReducible <| isDefEq p propTy then
          return some (mkApp2 (mkConst `VDec.V2.V2Arch.logic) propTy ldecl.toExpr)
      | (`AtomSep.ABI.V2.CAbiArch, #[p]) =>
        if ← withReducible <| isDefEq p propTy then
          let v2 := mkApp2 (mkConst `AtomSep.ABI.V2.CAbiArch.toV2Arch) propTy ldecl.toExpr
          return some (mkApp2 (mkConst `VDec.V2.V2Arch.logic) propTy v2)
      | _ => Pure.pure ()
  return none

/-- Infer `IpmCtx` from an `Env Prop_` expression (falling back to polymorphic `[IpmLogic Prop_]`). -/
def ctxOfEnv (env : Expr) : MetaM IpmCtx := do
  let ty ← whnfR (← inferType env)
  match ty.getAppFnArgs with
  | (``Env, #[propTy]) =>
    if let some ops ← findIpmOpsForProp? propTy then
      return { propTy, inst := mkConst ops.ipmInst, ops := some ops }
    let some inst ← findIpmLogicInst? propTy
      | throwError "IPM: no `IpmLogic` instance found for `{propTy}`"
    return { propTy, inst, ops := none }
  | _ => throwError "IPM: expected `Env Prop_`, got `{ty}`"

/-- Collect all `(name, prop)` leaves from an `Env` expression in left-to-right order. -/
partial def envLeaves (env : Expr) : MetaM (Array (String × Expr)) := do
  let env ← whnfR env
  match env.getAppFnArgs with
  | (``Env.empty, #[_]) => return #[]
  | (``Env.leaf, #[_, nameExpr, p]) =>
    let name := match nameExpr with
      | .lit (.strVal s) => s
      | _ => "?"
    return #[(name, p)]
  | (``Env.node, #[_, l, r]) =>
    return (← envLeaves l) ++ (← envLeaves r)
  | (``Env.mkNode, #[_, l, r]) =>
    return (← envLeaves l) ++ (← envLeaves r)
  | _ => return #[]

/-- Generate a fresh hypothesis name not present in `Δp` or `Δs`. -/
def freshName (Δp Δs : Expr) (base : String := "H") : MetaM String := do
  let used := (← envLeaves Δp).map Prod.fst ++ (← envLeaves Δs).map Prod.fst
  if !used.contains base then return base
  for i in [1:2048] do
    let cand := s!"{base}{i}"
    if !used.contains cand then return cand
  return s!"{base}_fresh"

/-- Check if `env` reduces to `Env.empty`. -/
def isEnvEmpty (env : Expr) : MetaM Bool := do
  let env ← whnfR env
  return env.isAppOfArity ``Env.empty 1

/-- Smart `Env.node` builder using an explicit `IpmCtx` and pure syntactic `.empty` checks
    (zero `whnfR` / `ctxOfEnv` / `inferType` calls; expects `whnfR`-normalized children). -/
def mkEnvNodeCtx (ctx : IpmCtx) (l r : Expr) : Expr :=
  if l.isAppOfArity ``Env.empty 1 then r
  else if r.isAppOfArity ``Env.empty 1 then l
  else ctx.mkEnvNode l r

/-- Smart `Env.mkNode` expression builder avoiding redundant `.empty` children. -/
def mkEnvNode (l r : Expr) : MetaM Expr := do
  if ← isEnvEmpty l then return r
  if ← isEnvEmpty r then return l
  let ctx ← ctxOfEnv l
  return ctx.mkEnvNode l r

/-- Rewrite `IpmLogic.*` class projections for `ctx.propTy` back to the concrete carrier constants
    in `ctx.ops` (no-op in polymorphic `ops = none` mode). Preserves definitional equality while
    preventing unfolded `IpmLogic.*` terms from leaking into concrete carrier hypotheses or goals. -/
partial def unfoldIpmProj (ctx : IpmCtx) (e : Expr) : Expr :=
  match ctx.ops with
  | none => e
  | some o =>
    e.replace fun sub =>
      match sub.getAppFnArgs with
      | (``IpmLogic.Entails, #[propTy, _, a, b]) =>
        if propTy == ctx.propTy then
          some (mkApp2 (mkConst o.entails) (unfoldIpmProj ctx a) (unfoldIpmProj ctx b))
        else none
      | (``IpmLogic.emp, #[propTy, _]) =>
        if propTy == ctx.propTy then some ctx.mkEmp else none
      | (``IpmLogic.pure, #[propTy, _, φ]) =>
        if propTy == ctx.propTy then some (ctx.mkPure φ) else none
      | (``IpmLogic.sepConj, #[propTy, _, a, b]) =>
        if propTy == ctx.propTy then
          some (ctx.mkSepConj (unfoldIpmProj ctx a) (unfoldIpmProj ctx b))
        else none
      | (``IpmLogic.sepImp, #[propTy, _, a, b]) =>
        if propTy == ctx.propTy then
          some (ctx.mkSepImp (unfoldIpmProj ctx a) (unfoldIpmProj ctx b))
        else none
      | (``IpmLogic.sepAnd, #[propTy, _, a, b]) =>
        if propTy == ctx.propTy then
          some (mkApp2 (mkConst o.sepAnd) (unfoldIpmProj ctx a) (unfoldIpmProj ctx b))
        else none
      | (``IpmLogic.sepOr, #[propTy, _, a, b]) =>
        if propTy == ctx.propTy then
          some (mkApp2 (mkConst o.sepOr) (unfoldIpmProj ctx a) (unfoldIpmProj ctx b))
        else none
      | (``IpmLogic.pers, #[propTy, _, p]) =>
        if propTy == ctx.propTy then some (ctx.mkPers (unfoldIpmProj ctx p)) else none
      | (``IpmLogic.bupd, #[propTy, _, p]) =>
        if propTy == ctx.propTy then some (ctx.mkBupd (unfoldIpmProj ctx p)) else none
      | (``IpmLogic.ptsTo, #[propTy, _, a, dq, bs]) =>
        if propTy == ctx.propTy then some (mkApp3 (mkConst o.ptsTo) a dq bs) else none
      | (``IpmLogic.ptsToUninit, #[propTy, _, a, n]) =>
        if propTy == ctx.propTy then some (mkApp2 (mkConst o.ptsToUninit) a n) else none
      | _ => none

/-- Normalize any `Env.mkNode` applications and `IpmLogic.*` projections inside an `Env`. -/
partial def normEnvExprCtx (ctx : IpmCtx) (env : Expr) : MetaM Expr := do
  let env ← whnfR env
  match env.getAppFnArgs with
  | (``Env.leaf, #[_, nameExpr, p]) =>
    let p' := unfoldIpmProj ctx p
    if p' == p then return env
    return ctx.mkEnvLeaf nameExpr p'
  | (``Env.mkNode, #[_, l, r]) =>
    let l' ← normEnvExprCtx ctx l
    let r' ← normEnvExprCtx ctx r
    return mkEnvNodeCtx ctx l' r'
  | (``Env.node, #[_, l, r]) =>
    let l' ← normEnvExprCtx ctx l
    let r' ← normEnvExprCtx ctx r
    if l' == l && r' == r &&
        !l'.isAppOfArity ``Env.empty 1 && !r'.isAppOfArity ``Env.empty 1 then
      return env
    return mkEnvNodeCtx ctx l' r'
  | _ => return env

/-- Normalize any `Env.mkNode` applications and `IpmLogic.*` projections at top level of an `Env`. -/
partial def normEnvExpr (env : Expr) : MetaM Expr := do
  let ctx ← ctxOfEnv env
  normEnvExprCtx ctx env

/-- Interpret an `Env` expression directly using the concrete carrier ops in `ctx.ops`
    (definitionally equal to `Env.interp env`, with zero `Env.interp` or `IpmLogic.*` wrappers). -/
partial def interpEnvConcrete (ctx : IpmCtx) (env : Expr) : MetaM Expr := do
  let env ← whnfR env
  match env.getAppFnArgs with
  | (``Env.empty, #[_]) => return ctx.mkEmp
  | (``Env.leaf, #[_, _, p]) => return unfoldIpmProj ctx p
  | (``Env.node, #[_, l, r]) =>
    return ctx.mkSepConj (← interpEnvConcrete ctx l) (← interpEnvConcrete ctx r)
  | (``Env.mkNode, #[_, l, r]) =>
    return ctx.mkSepConj (← interpEnvConcrete ctx l) (← interpEnvConcrete ctx r)
  | _ => return unfoldIpmProj ctx (ctx.mkApp ``Env.interp #[env])

/-- `O(log n)` pull of the first leaf matching `pred (name, P)` under `ctx`.
    Returns `(name, P, env', proof : env.interp = P ∗ env'.interp)`. -/
partial def pullEnvCtxBy? (ctx : IpmCtx) (env : Expr) (pred : String → Expr → MetaM Bool) :
    MetaM (Option (String × Expr × Expr × Expr)) := do
  let env ← whnfR env
  match env.getAppFnArgs with
  | (``Env.empty, #[_]) => return none
  | (``Env.leaf, #[_, nameExpr, p]) =>
    let name := match nameExpr with
      | .lit (.strVal s) => s
      | _ => "?"
    if ← pred name p then
      let empEnv := ctx.mkEnvEmpty
      let prf := ctx.mkApp ``Env.pull_leaf #[nameExpr, p]
      return some (name, p, empEnv, prf)
    else
      return none
  | (``Env.node, #[_, l, r]) =>
    if let some (name, p, l', hl) ← pullEnvCtxBy? ctx l pred then
      if l'.isAppOfArity ``Env.empty 1 then
        let prf := ctx.mkApp ``Env.pull_node_left_empty #[l, r, p, hl]
        return some (name, p, r, prf)
      else
        let env' := ctx.mkEnvNode l' r
        let prf := ctx.mkApp ``Env.pull_node_left #[l, l', r, p, hl]
        return some (name, p, env', prf)
    else if let some (name, p, r', hr) ← pullEnvCtxBy? ctx r pred then
      if r'.isAppOfArity ``Env.empty 1 then
        let prf := ctx.mkApp ``Env.pull_node_right_empty #[l, r, p, hr]
        return some (name, p, l, prf)
      else
        let env' := ctx.mkEnvNode l r'
        let prf := ctx.mkApp ``Env.pull_node_right #[l, r, r', p, hr]
        return some (name, p, env', prf)
    else
      return none
  | _ => return none

/-- `O(log n)` pull of the first leaf matching `pred (name, P)`. -/
def pullEnvBy? (env : Expr) (pred : String → Expr → MetaM Bool) :
    MetaM (Option (String × Expr × Expr × Expr)) := do
  let ctx ← ctxOfEnv env
  pullEnvCtxBy? ctx env pred

/-- Pull a hypothesis by exact name from `env` under explicit `ctx`. -/
def pullEnvNameCtx? (ctx : IpmCtx) (env : Expr) (target : String) :
    MetaM (Option (Expr × Expr × Expr)) := do
  match ← pullEnvCtxBy? ctx env (fun n _ => return (n == target)) with
  | some (_, p, env', prf) => return some (p, env', prf)
  | none => return none

/-- Pull a hypothesis by exact name from `env`. -/
def pullEnvName? (env : Expr) (target : String) :
    MetaM (Option (Expr × Expr × Expr)) := do
  match ← pullEnvBy? env (fun n _ => return (n == target)) with
  | some (_, p, env', prf) => return some (p, env', prf)
  | none => return none

/-- Join two clean `Env` expressions directly into `Env.empty`/`Env.node` without `Env.mkNode`,
    returning `(joinedEnv, proof : joinedEnv.interp = l.interp ∗ r.interp)`. -/
private def joinEnvClean (ctx : IpmCtx) (l r : Expr) : Expr × Expr :=
  if l.isAppOfArity ``Env.empty 1 then
    (r, ctx.mkApp ``Env.join_empty_left #[r])
  else if r.isAppOfArity ``Env.empty 1 then
    (l, ctx.mkApp ``Env.join_empty_right #[l])
  else
    (ctx.mkEnvNode l r, ctx.mkApp ``Env.join_node #[l, r])

/-- Partition `env` into `(env1, env2, proof : env.interp = env1.interp ∗ env2.interp)`
    according to predicate `inLeft name`. Emits concrete `Env.empty`/`Env.node` trees
    (zero `Env.mkNode` terms) so downstream `apply`/`change` never triggers exponential
    `Env.mkNode` reduction. -/
partial def splitEnvCtxBy (ctx : IpmCtx) (env : Expr) (inLeft : String → Bool) :
    MetaM (Expr × Expr × Expr) := do
  let env ← whnfR env
  match env.getAppFnArgs with
  | (``Env.empty, #[_]) =>
    let e := ctx.mkEnvEmpty
    return (e, e, ctx.mkApp ``Env.split_empty #[])
  | (``Env.leaf, #[_, nameExpr, p]) =>
    let name := match nameExpr with
      | .lit (.strVal s) => s
      | _ => "?"
    let e := ctx.mkEnvEmpty
    if inLeft name then
      return (env, e, ctx.mkApp ``Env.split_leaf_left #[nameExpr, p])
    else
      return (e, env, ctx.mkApp ``Env.split_leaf_right #[nameExpr, p])
  | (``Env.node, #[_, l, r]) =>
    let (l1, l2, hl) ← splitEnvCtxBy ctx l inLeft
    let (r1, r2, hr) ← splitEnvCtxBy ctx r inLeft
    let (leftEnv, h1) := joinEnvClean ctx l1 r1
    let (rightEnv, h2) := joinEnvClean ctx l2 r2
    let prf := ctx.mkApp ``Env.split_node_clean
      #[l, l1, l2, r, r1, r2, leftEnv, rightEnv, hl, hr, h1, h2]
    return (leftEnv, rightEnv, prf)
  | _ =>
    let e := ctx.mkEnvEmpty
    return (env, e, ctx.mkApp ``Env.join_empty_right #[env])

/-- Partition `env` into `(env1, env2, proof)` according to `inLeft`. -/
def splitEnvBy (env : Expr) (inLeft : String → Bool) :
    MetaM (Expr × Expr × Expr) := do
  let ctx ← ctxOfEnv env
  splitEnvCtxBy ctx env inLeft

/-! ## 2. Goal Decomposition & Persistent Detection -/

/-- Parse `EnvsEntails Δp Δs Q` together with its `IpmCtx` (falling back to polymorphic
    `[IpmLogic Prop_]` when `propTy` is not a concretely registered carrier). -/
def parseEnvsEntailsCtx? (ty : Expr) : MetaM (Option (IpmCtx × Expr × Expr × Expr)) := do
  let ty := (← instantiateMVars ty).consumeMData
  match ty.getAppFnArgs with
  | (``EnvsEntails, #[propTy, inst, Δp, Δs, Q]) =>
    let ops? ← findIpmOpsForProp? propTy
    return some ({ propTy, inst, ops := ops? }, Δp, Δs, Q)
  | _ => return none

/-- Parse `EnvsEntails Δp Δs Q` from a goal type. -/
def parseEnvsEntails? (ty : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  match ← parseEnvsEntailsCtx? ty with
  | some (_, Δp, Δs, Q) => return some (Δp, Δs, Q)
  | none => return none

/-- Temporarily expose `ctx.inst : IpmLogic ctx.propTy` as a local typeclass instance while
    synthesizing a polymorphic typeclass (`IsPersistent`, `ElimBupd`, `ElimUninit`, `ElimModal`,
    `CombineSepAs`, `HasPersAndSep`) when no `[IpmLogic Prop_]` binder is in scope (e.g., under
    `(A : CAbiArch Prop_)`). Substitutes `ctx.inst` back for the temporary `let` fvar before
    returning so no stray fvars escape. -/
def withCtxIpmLogicExpr (ctx : IpmCtx) (k : MetaM (Option Expr)) : MetaM (Option Expr) := do
  if let some res ← k then
    return some res
  match ctx.ops with
  | some _ => return none
  | none =>
    let instTy := Lean.mkApp (mkConst ``IpmLogic) ctx.propTy
    withLetDecl (← mkFreshUserName `_ipmLogicInst) instTy ctx.inst fun fvar =>
      withNewLocalInstances #[fvar] 0 do
        match ← k with
        | some res => return some ((← instantiateMVars res).replaceFVar fvar ctx.inst)
        | none => return none

/-- Variant of `withCtxIpmLogicExpr` for synthesis helpers returning `(outExpr, instExpr)`. -/
def withCtxIpmLogicPair (ctx : IpmCtx) (k : MetaM (Option (Expr × Expr))) :
    MetaM (Option (Expr × Expr)) := do
  if let some res ← k then
    return some res
  match ctx.ops with
  | some _ => return none
  | none =>
    let instTy := Lean.mkApp (mkConst ``IpmLogic) ctx.propTy
    withLetDecl (← mkFreshUserName `_ipmLogicInst) instTy ctx.inst fun fvar =>
      withNewLocalInstances #[fvar] 0 do
        match ← k with
        | some (a, b) =>
          let a' := (← instantiateMVars a).replaceFVar fvar ctx.inst
          let b' := (← instantiateMVars b).replaceFVar fvar ctx.inst
          return some (a', b')
        | none => return none

/-- Synthesize `L.Persistent P` for the active logic `ctx`.
    In concrete registered mode, synthesizes `o.persistentClass P`; in polymorphic `[IpmLogic Prop_]`
    mode, tries `IsPersistent P`, direct `synthInstance? (L.Persistent P)`, and local hypotheses. -/
def trySynthPersistentCtx? (ctx : IpmCtx) (p : Expr) : MetaM (Option Expr) := do
  match ctx.ops with
  | some o =>
    let goalTy := mkApp (mkConst o.persistentClass) p
    try
      synthInstance? goalTy
    catch _ =>
      return none
  | none =>
    withCtxIpmLogicExpr ctx do
      let isPersTy := ctx.mkApp ``AtomSep.IPM.IsPersistent #[p]
      if let some inst ← try synthInstance? isPersTy catch _ => Pure.pure none then
        return some (ctx.mkApp ``AtomSep.IPM.IsPersistent.persistent #[p, inst])
      let goalTy := ctx.mkApp ``IpmLogic.Persistent #[p]
      if let some prf ← try synthInstance? goalTy catch _ => Pure.pure none then
        return some prf
      let lctx ← getLCtx
      for ldecl in lctx do
        if !ldecl.isImplementationDetail then
          if ← withReducible <| isDefEq ldecl.type goalTy then
            return some ldecl.toExpr
      return none

/-- Synthesize `ElimBupd Q` for the active logic `ctx`. -/
def trySynthElimBupdCtx? (ctx : IpmCtx) (q : Expr) : MetaM (Option Expr) := do
  let goalTy := mkAppN (mkConst ``AtomSep.IPM.ElimBupd) #[ctx.propTy, ctx.inst, q]
  withCtxIpmLogicExpr ctx do
    try
      synthInstance? goalTy
    catch _ =>
      return none

/-- Synthesize `ElimUninit Q` for the active logic `ctx`. -/
def trySynthElimUninitCtx? (ctx : IpmCtx) (q : Expr) : MetaM (Option Expr) := do
  let goalTy := mkAppN (mkConst ``AtomSep.IPM.ElimUninit) #[ctx.propTy, ctx.inst, q]
  withCtxIpmLogicExpr ctx do
    try
      synthInstance? goalTy
    catch _ =>
      return none

/-- Convert a goal `P ⊢ Q` or `Reaches ...` (in any registered or polymorphic `IpmLogic`) into
    `EnvsEntails` if not already in IPM mode. Returns the new `MVarId` and whether a fresh spatial
    hypothesis `"H"` was created. -/
def ensureIpmGoal (mvarId : MVarId) : MetaM (MVarId × Option String) := mvarId.withContext do
  let ty := (← instantiateMVars (← mvarId.getType)).consumeMData
  if (← parseEnvsEntailsCtx? ty).isSome then
    return (mvarId, none)
  let all ← getAllIpmOps
  -- Try direct syntactic match first, then reducible WHNF.
  let tryWithTy (t : Expr) : MetaM (Option (MVarId × Option String)) := do
    -- Generic or concrete `IpmLogic.Entails propTy inst p q`
    match t.getAppFnArgs with
    | (``IpmLogic.Entails, #[propTy, inst, p, q]) =>
      let ops? ← findIpmOpsForProp? propTy
      let ctx : IpmCtx := { propTy, inst, ops := ops? }
      if ctx.isEmp p then
        let [g] ← mvarId.apply (ctx.mkApp ``EnvsEntails.start_entails_emp #[q])
          | throwError "iStart: unexpected subgoals for emp ⊢ Q"
        return some (g, none)
      else
        let hName := "H"
        let lem := ctx.mkApp ``EnvsEntails.start_entails #[p, q, mkStrLit hName]
        let [g] ← mvarId.apply lem
          | throwError "iStart: unexpected subgoals for P ⊢ Q"
        return some (g, some hName)
    | _ => Pure.pure ()
    for ops in all do
      let ctx := IpmCtx.ofOps ops
      match t.getAppFnArgs with
      | (nm, #[p, q]) =>
        if nm == ops.entails then
          if ctx.isEmp p then
            let [g] ← mvarId.apply (ctx.mkApp ``EnvsEntails.start_entails_emp #[q])
              | throwError "iStart: unexpected subgoals for emp ⊢ Q"
            return some (g, none)
          else
            let hName := "H"
            let lem := ctx.mkApp ``EnvsEntails.start_entails #[p, q, mkStrLit hName]
            let [g] ← mvarId.apply lem
              | throwError "iStart: unexpected subgoals for P ⊢ Q"
            return some (g, some hName)
      | (nm, #[a0, a1, p, post]) =>
        match ops.reaches?, ops.startReaches? with
        | some rNm, some startNm =>
          if nm == rNm then
            let hName := "H"
            let lem := mkApp5 (mkConst startNm) a0 a1 p post (mkStrLit hName)
            let [g] ← mvarId.apply lem
              | throwError "iStart: unexpected subgoals for Reaches"
            return some (g, some hName)
        | _, _ => Pure.pure ()
      | _ => Pure.pure ()
    return none
  if let some res ← tryWithTy ty then
    return res
  let tyWhnf ← withReducible <| whnf ty
  if tyWhnf != ty then
    if let some res ← tryWithTy tyWhnf then
      return res
  throwError "iStart: goal is not an `EnvsEntails`, `Entails` (`⊢`), or `Reaches` judgment:\n{ty}"

/-- Normalize `Env.mkNode` applications and `IpmLogic.*` projections inside an `EnvsEntails Δp Δs Q`
    goal (definitionally!). -/
def normIpmGoal (mvarId : MVarId) : MetaM MVarId := mvarId.withContext do
  let ty ← instantiateMVars (← mvarId.getType)
  let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? ty | return mvarId
  let Δp' ← normEnvExprCtx ctx Δp
  let Δs' ← normEnvExprCtx ctx Δs
  let Q' := unfoldIpmProj ctx Q
  if Δp' == Δp && Δs' == Δs && Q' == Q then
    return mvarId
  let newTy := ctx.mkEnvsEntails Δp' Δs' Q'
  mvarId.change newTy

/-- Auto-unpack a newly introduced `Env.leaf hName P` when `P` is a flat `∗`-conjunction or `emp`
    (used by `iStart` to split initial preconditions cleanly into named hypotheses). -/
partial def autoSplitSpatial (mvarId : MVarId) (hName : String) : MetaM MVarId := do
  let mvarId ← normIpmGoal mvarId
  mvarId.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← mvarId.getType) | return mvarId
    let some (p, Δs', hpull) ← pullEnvNameCtx? ctx Δs hName | return mvarId
    let p ← instantiateMVars p
    if ctx.isEmp p then
      let prf := ctx.mkApp ``EnvsEntails.elim_spatial_emp #[Δp, Δs, Δs', Q, hpull]
      let [g] ← mvarId.apply prf | return mvarId
      normIpmGoal g
    else if let some inner := ctx.isPers? p then
      let prf := ctx.mkApp ``EnvsEntails.elim_spatial_box
        #[mkStrLit hName, Δp, Δs, Δs', inner, Q, hpull]
      let [g] ← mvarId.apply prf | return mvarId
      normIpmGoal g
    else if let some (p1, p2) := ctx.isSepConj? p then
      let n1 ← freshName Δp Δs' hName
      let n2 ← freshName Δp (mkEnvNodeCtx ctx Δs' (ctx.mkEnvLeaf (mkStrLit n1) p1)) hName
      let prf := ctx.mkApp ``EnvsEntails.elim_spatial_sepConj
        #[mkStrLit n1, mkStrLit n2, Δp, Δs, Δs', p1, p2, Q, hpull]
      let [g] ← mvarId.apply prf | return mvarId
      let g ← autoSplitSpatial g n1
      autoSplitSpatial g n2
    else
      if let some inst ← trySynthPersistentCtx? ctx p then
        let prf := ctx.mkApp ``EnvsEntails.elim_spatial_persistentG
          #[mkStrLit hName, Δp, Δs, Δs', p, Q, inst, hpull]
        let [g] ← mvarId.apply prf | return mvarId
        normIpmGoal g
      else
        return mvarId

/-! ## 3. Deterministic Framing Engine (`iFrame` / `iFrame!`) -/

/-- Quick syntactic key for `O(1)` bucket matching of `SepProp` atoms before `isDefEq`. -/
def atomBucketKey (e : Expr) : Name :=
  e.getAppFn.constName?.getD Name.anonymous

/-- True when the head of `e` is an `IpmLogic.*` class projection (which may reduce to concrete
    carrier ops under `isDefEq`). -/
private def isIpmLogicProj (e : Expr) : Bool :=
  match e.getAppFn with
  | .proj ``IpmLogic _ _ => true
  | .const nm _ =>
    nm == ``IpmLogic.Entails || nm == ``IpmLogic.emp || nm == ``IpmLogic.pure ||
    nm == ``IpmLogic.sepConj || nm == ``IpmLogic.sepImp || nm == ``IpmLogic.sepAnd ||
    nm == ``IpmLogic.sepOr || nm == ``IpmLogic.pers || nm == ``IpmLogic.bupd ||
    nm == ``IpmLogic.sepExistsT || nm == ``IpmLogic.sepForallT ||
    nm == ``IpmLogic.ptsTo || nm == ``IpmLogic.ptsToUninit
  | _ => false

/-- Check if two `SepProp` atoms match via `isDefEq` (at `reducible` transparency so sealed
    `SepProp` and opaque struct packers are never unfolded). -/
def atomsMatch (a b : Expr) : MetaM Bool := do
  if atomBucketKey a != atomBucketKey b then
    let aR ← whnfR a
    let bR ← whnfR b
    if atomBucketKey aR != atomBucketKey bR then
      -- Allow matching when either side has a metavariable/local fvar head or `IpmLogic.*` projection
      let aFn := aR.getAppFn
      let bFn := bR.getAppFn
      if !aFn.isMVar && !bFn.isMVar && !aFn.isFVar && !bFn.isFVar &&
          !isIpmLogicProj aR && !isIpmLogicProj bR then
        return false
  withTransparency .reducible do
    isDefEq a b

/-- Try to pull a hypothesis matching `target` from `Δp` (persistent) or `Δs` (spatial) under an
    explicit `IpmCtx` (zero `ctxOfEnv`/`inferType` overhead).
    If `onlyNames?` is `some ns`, restricts candidate names to `ns`.
    Returns `(isPers, matchedP, remEnv, pullProof)`. -/
def findMatchingHypCtx? (ctx : IpmCtx) (Δp Δs target : Expr) (onlyNames? : Option (Array String)) :
    MetaM (Option (Bool × Expr × Expr × Expr)) := do
  let allowed (n : String) : Bool :=
    match onlyNames? with
    | none => true
    | some ns => ns.contains n
  -- Check persistent context first (duplicating is free!).
  if let some (_, p, rem, hpull) ← pullEnvCtxBy? ctx Δp (fun n p => do
      if !allowed n then return false
      atomsMatch p target) then
    return some (true, p, rem, hpull)
  -- Check spatial context next.
  if let some (_, p, rem, hpull) ← pullEnvCtxBy? ctx Δs (fun n p => do
      if !allowed n then return false
      atomsMatch p target) then
    return some (false, p, rem, hpull)
  return none

/-- Try to pull a hypothesis matching `target` from `Δp` (persistent) or `Δs` (spatial). -/
def findMatchingHyp? (Δp Δs target : Expr) (onlyNames? : Option (Array String)) :
    MetaM (Option (Bool × Expr × Expr × Expr)) := do
  let ctx ← ctxOfEnv Δs
  findMatchingHypCtx? ctx Δp Δs target onlyNames?

/-- Return `true` iff `env` has at least one leaf whose head could match a `∗`-conjunction
    (an explicit `sepConj` leaf, a reducible alias to `sepConj`, a metavariable/local fvar head,
    or an `IpmLogic.*` projection). Checked once per `iFrameCore` to avoid `O(N^2)` whole-conjunction
    scans when every hypothesis leaf is an atomic predicate. -/
private partial def envMayMatchSepConj (ctx : IpmCtx) (env : Expr) : MetaM Bool := do
  match env.getAppFnArgs with
  | (``Env.empty, #[_]) => return false
  | (``Env.leaf, #[_, _, p]) =>
    let p := (← instantiateMVars p).cleanupAnnotations
    if (ctx.isSepConj? p).isSome then return true
    let pR ← whnfR p
    if (ctx.isSepConj? pR).isSome then return true
    let fn := pR.getAppFn
    return fn.isMVar || fn.isFVar || isIpmLogicProj pR
  | (``Env.node, #[_, l, r]) | (``Env.mkNode, #[_, l, r]) =>
    if ← envMayMatchSepConj ctx l then return true
    envMayMatchSepConj ctx r
  | _ => return true

/-- Try to discharge a pure Lean proposition `φ` quickly (for `iFrame!`, `iFocus`). -/
def trySolvePureGoal (mvarId : MVarId) : TacticM Bool := do
  let saved ← saveState
  try
    let rest ← evalTacticAt
      (← `(tactic|
        first
        | assumption
        | rfl
        | decide
        | omega
        | (simp only [
            List.length_cons, List.length_nil, List.length_singleton,
            List.length_append, List.length_take, List.length_drop,
            List.length_replicate, List.length_map, List.length_set,
            AtomSep.byteLen_leBytes16, AtomSep.byteLen_leBytes32,
            AtomSep.byteLen_leBytes64, AtomSep.byteLen_leBytes128] <;>
           first | assumption | rfl | omega | decide)))
      mvarId
    if rest.isEmpty then
      return true
    else
      restoreState saved
      return false
  catch _ =>
    restoreState saved
    return false

/-- Count right-associated `∗`-conjuncts in `Q` (used to bound rotation passes cleanly). -/
private partial def countSepConj (ctx : IpmCtx) (e : Expr) : Nat :=
  match ctx.isSepConj? e with
  | some (a, b) => countSepConj ctx a + countSepConj ctx b
  | none => 1

/-- Walk a `∗`-tree `Q` left-to-right to pull the first frameable leaf conjunct `T` to the front
    while preserving the exact left-to-right order of all remaining conjuncts `R`, returning
    `(T, R, h : Q = T ∗ R)`. -/
private partial def pullFrameableConjunct? (ctx : IpmCtx) (Q : Expr) (canFrame : Expr → TacticM Bool) :
    TacticM (Option (Expr × Expr × Expr)) := do
  let Q ← instantiateMVars Q
  if let some (a, b) := ctx.isSepConj? Q then
    if ← canFrame a then
      return some (a, b, ctx.mkApp ``EnvsEntails.goal_pull_here_l #[a, b])
    if let some (t, r, h) ← pullFrameableConjunct? ctx a canFrame then
      return some (t, ctx.mkSepConj r b,
        ctx.mkApp ``EnvsEntails.goal_pull_in_l #[a, b, t, r, h])
    if ← canFrame b then
      return some (b, a, ctx.mkApp ``EnvsEntails.goal_pull_here_r #[a, b])
    if let some (t, r, h) ← pullFrameableConjunct? ctx b canFrame then
      return some (t, ctx.mkSepConj a r,
        ctx.mkApp ``EnvsEntails.goal_pull_in_r #[a, b, t, r, h])
    return none
  return none

/-- Recursively flatten a right-associated `∗`-goal and cancel every atom matched in `Δp` or `Δs`.
    `rotBudget` bounds deep pull passes so non-matching goals terminate in `O(k)`
    and hand off cleanly to Tier-2 (`sepFrameCore`).
    Returns `(remainingGoals, madeProgress)`. -/
partial def frameStep (mvarId : MVarId) (onlyNames? : Option (Array String))
    (bang : Bool) (rotBudget : Option Nat := none)
    (mayMatchSepConj : Bool := true) (alreadyNorm : Bool := false) :
    TacticM (List MVarId × Bool) := do
  let mvarId ← if alreadyNorm then pure mvarId else normIpmGoal mvarId
  mvarId.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← mvarId.getType)
      | return ([mvarId], false)
    let Q ← instantiateMVars Q
    let budget := rotBudget.getD (countSepConj ctx Q)
    -- 1. Goal is `emp`: close immediately by affinity!
    if ctx.isEmp Q then
      let _ ← mvarId.apply (ctx.mkApp ``EnvsEntails.emp_intro #[])
      return ([], true)
    -- 2. Goal is `⌜φ⌝`: in `bang` mode, try closing directly.
    if (ctx.isPure? Q).isSome then
      if bang then
        let saved ← saveState
        let [gPure] ← mvarId.apply (ctx.mkApp ``EnvsEntails.pure_intro #[])
          | return ([mvarId], false)
        if ← trySolvePureGoal gPure then
          return ([], true)
        else
          restoreState saved
      return ([mvarId], false)
    -- 3. Exact match of the entire goal `Q` against `Δp` or `Δs`!
    --    Skip scanning all leaves when `Q` is a `∗`-conjunction and no leaf in `Δp`/`Δs` can match `∗`.
    if mayMatchSepConj || (ctx.isSepConj? Q).isNone then
      if let some (isPers, p, rem, hpull) ← findMatchingHypCtx? ctx Δp Δs Q onlyNames? then
        let he := ctx.mkEntailsRefl p
        if isPers then
          let prf := ctx.mkApp ``EnvsEntails.elim_pers_exact #[Δp, rem, Δs, p, Q, hpull, he]
          let _ ← mvarId.apply prf
          return ([], true)
        else
          let prf := ctx.mkApp ``EnvsEntails.elim_spatial_exact #[Δp, Δs, rem, p, Q, hpull, he]
          let _ ← mvarId.apply prf
          return ([], true)
    -- 4. Goal is `□ Q1`: check `Δp` for `Q1` directly!
    if let some q1 := ctx.isPers? Q then
      if let some (_, p, rem, hpull) ← pullEnvCtxBy? ctx Δp (fun n p => do
          match onlyNames? with
          | some ns => if !ns.contains n then return false
          | none => return ← atomsMatch p q1
          atomsMatch p q1) then
        let he := ctx.mkEntailsRefl (ctx.mkPers p)
        let prf := ctx.mkApp ``EnvsEntails.elim_pers_exact_box #[Δp, rem, Δs, p, Q, hpull, he]
        let _ ← mvarId.apply prf
        return ([], true)
    -- 5. Goal is `Q1 ∗ Q2`: normalize left-nested `((A ∗ B) ∗ C)` -> `(A ∗ (B ∗ C))`, then try
    --    framing `Q1` (or `Q2` if `Q1` didn't match)!
    if let some (q1, q2) := ctx.isSepConj? Q then
      -- Re-associate `(A ∗ B) ∗ C` to `A ∗ (B ∗ C)` cleanly.
      if (ctx.isSepConj? q1).isSome then
        let [g] ← mvarId.apply (ctx.mkApp ``EnvsEntails.goal_assoc_r #[])
          | return ([mvarId], false)
        return ← frameStep g onlyNames? bang (some budget) mayMatchSepConj true
      -- Drop `emp ∗ Q2` or `Q1 ∗ emp`.
      if ctx.isEmp q1 then
        let [g] ← mvarId.apply (ctx.mkApp ``EnvsEntails.goal_emp_left #[])
          | return ([mvarId], false)
        let (gs, _) ← frameStep g onlyNames? bang none mayMatchSepConj true
        return (gs, true)
      if ctx.isEmp q2 then
        let [g] ← mvarId.apply (ctx.mkApp ``EnvsEntails.goal_emp_right #[])
          | return ([mvarId], false)
        let (gs, _) ← frameStep g onlyNames? bang none mayMatchSepConj true
        return (gs, true)
      -- Pure conjunct `⌜φ⌝ ∗ Q2` in `bang` mode.
      if bang && (ctx.isPure? q1).isSome then
        let saved ← saveState
        let [gPure, gRest] ← mvarId.apply (ctx.mkApp ``EnvsEntails.pure_sepConj_intro #[])
          | return ([mvarId], false)
        if ← trySolvePureGoal gPure then
          let (gs, _) ← frameStep gRest onlyNames? bang none mayMatchSepConj true
          return (gs, true)
        else
          restoreState saved
      -- Try matching `q1` (or `□ q1'` when `q1 = □ q1'`) against `Δp` / `Δs`.
      if let some q1Inner := ctx.isPers? q1 then
        if let some (_, p, rem, hpull) ← pullEnvCtxBy? ctx Δp (fun n p => do
            match onlyNames? with
            | some ns => if !ns.contains n then return false
            | none => return ← atomsMatch p q1Inner
            atomsMatch p q1Inner) then
          let he := ctx.mkEntailsRefl p
          let prf := ctx.mkApp ``EnvsEntails.frame_pers_box_left
            #[Δp, rem, Δs, p, q1Inner, q2, hpull, he]
          let [gRest] ← mvarId.apply prf | return ([mvarId], false)
          let (gs, _) ← frameStep gRest onlyNames? bang none mayMatchSepConj true
          return (gs, true)
      if let some (isPers, p, rem, hpull) ← findMatchingHypCtx? ctx Δp Δs q1 onlyNames? then
        let he := ctx.mkEntailsRefl p
        let prf :=
          if isPers then
            ctx.mkApp ``EnvsEntails.frame_pers_left #[Δp, rem, Δs, p, q1, q2, hpull, he]
          else
            ctx.mkApp ``EnvsEntails.frame_spatial_left #[Δp, Δs, rem, p, q1, q2, hpull, he]
        let [gRest] ← mvarId.apply prf | return ([mvarId], false)
        let (gs, _) ← frameStep gRest onlyNames? bang none mayMatchSepConj true
        return (gs, true)
      -- If `q1` didn't match, try matching `q2` directly (when `q2` is a leaf or whole match).
      if bang && (ctx.isPure? q2).isSome then
        let saved ← saveState
        let [gRest, gPure] ← mvarId.apply (ctx.mkApp ``EnvsEntails.sepConj_pure_intro #[])
          | return ([mvarId], false)
        if ← trySolvePureGoal gPure then
          let (gs, _) ← frameStep gRest onlyNames? bang none mayMatchSepConj true
          return (gs, true)
        else
          restoreState saved
      if let some q2Inner := ctx.isPers? q2 then
        if let some (_, p, rem, hpull) ← pullEnvCtxBy? ctx Δp (fun n p => do
            match onlyNames? with
            | some ns => if !ns.contains n then return false
            | none => return ← atomsMatch p q2Inner
            atomsMatch p q2Inner) then
          let he := ctx.mkEntailsRefl p
          let prf := ctx.mkApp ``EnvsEntails.frame_pers_box_right
            #[Δp, rem, Δs, p, q1, q2Inner, hpull, he]
          let [gRest] ← mvarId.apply prf | return ([mvarId], false)
          let (gs, _) ← frameStep gRest onlyNames? bang none mayMatchSepConj true
          return (gs, true)
      if mayMatchSepConj || (ctx.isSepConj? q2).isNone then
        if let some (isPers, p, rem, hpull) ← findMatchingHypCtx? ctx Δp Δs q2 onlyNames? then
          let he := ctx.mkEntailsRefl p
          let prf :=
            if isPers then
              ctx.mkApp ``EnvsEntails.frame_pers_right #[Δp, rem, Δs, p, q1, q2, hpull, he]
            else
              ctx.mkApp ``EnvsEntails.frame_spatial_right #[Δp, Δs, rem, p, q1, q2, hpull, he]
          let [gRest] ← mvarId.apply prf | return ([mvarId], false)
          let (gs, _) ← frameStep gRest onlyNames? bang none mayMatchSepConj true
          return (gs, true)
      -- Order-preserving deep pull: find the first frameable leaf inside `q2`, pull only that
      -- leaf to the front (`Q = t ∗ (q1 ∗ r)`), and preserve the exact left-to-right order of
      -- every unframed conjunct (`q1` stays ahead of `r`!).
      if budget > 1 && (ctx.isSepConj? q2).isSome then
        let canFrame (atom : Expr) : TacticM Bool := do
          let atom ← instantiateMVars atom
          if (ctx.isSepConj? atom).isSome then
            return false
          if ctx.isEmp atom then
            return true
          let savedCheck ← saveState
          try
            if bang then
              if let some φ := ctx.isPure? atom then
                let mv ← mkFreshExprMVar φ
                let ok ← trySolvePureGoal mv.mvarId!
                return ok
            if let some inner := ctx.isPers? atom then
              if (← pullEnvCtxBy? ctx Δp (fun n p => do
                  match onlyNames? with
                  | some ns => if !ns.contains n then return false
                  | none => return ← atomsMatch p inner
                  atomsMatch p inner)).isSome then
                return true
            return (← findMatchingHypCtx? ctx Δp Δs atom onlyNames?).isSome
          finally
            restoreState savedCheck
        if let some (t, r, hSub) ← pullFrameableConjunct? ctx q2 canFrame then
          let saved ← saveState
          let hAll := ctx.mkApp ``EnvsEntails.goal_pull_in_r #[q1, q2, t, r, hSub]
          let qNew := ctx.mkSepConj t (ctx.mkSepConj q1 r)
          let prf := ctx.mkApp ``EnvsEntails.conseq_goal_eq #[Δp, Δs, Q, qNew, hAll]
          let gPulled :: _ ← mvarId.apply prf | do
            restoreState saved
            return ([mvarId], false)
          let (gs, prog) ← frameStep gPulled onlyNames? bang (some (budget - 1)) mayMatchSepConj true
          if prog then
            return (gs, true)
          else
            restoreState saved
            return ([mvarId], false)
      return ([mvarId], false)
    return ([mvarId], false)

/-- Full deterministic `iFrame` / `iFrame!` entry point:
    1. Normalizes `mvarId` once up front, then runs fast `O(n log n)` named-environment framing (`frameStep`).
    2. If residual goal remains and `onlyNames? = none`, tries `sepFrameCore` fallback
       (which handles `ptsTo`/`ptsToUninit` sub-slice carving, `SpatialPlanner`, `StackBelow`
       shrinking, and `|==>` updates across all registered `SepOpsNames`). -/
def iFrameCore (mvarId : MVarId) (onlyNames? : Option (Array String)) (bang : Bool) :
    TacticM (List MVarId) := do
  let mvarId ← normIpmGoal mvarId
  let mayMatchSepConj ← mvarId.withContext do
    let some (ctx, Δp, Δs, _) ← parseEnvsEntailsCtx? (← mvarId.getType) | return true
    if ← envMayMatchSepConj ctx Δp then return true
    envMayMatchSepConj ctx Δs
  let (gs, _) ← frameStep mvarId onlyNames? bang none mayMatchSepConj true
  let gs ← gs.mapM fun g => (normIpmGoal g : TacticM MVarId)
  if gs.isEmpty || onlyNames?.isSome then
    return gs
  -- Try Tier-2 `sepFrameCore` fallback on each remaining goal when it can make progress / close.
  let mut outGoals : List MVarId := []
  for g in gs do
    let saved ← saveState
    try
      let some (ctx, _, _, _) ← g.withContext do parseEnvsEntailsCtx? (← g.getType)
        | do restoreState saved; outGoals := outGoals ++ [g]; continue
      let some ops := ctx.ops
        | do restoreState saved; outGoals := outGoals ++ [g]; continue
      let [gEnt0] ← g.apply (ctx.mkApp ``EnvsEntails.stop #[])
        | do restoreState saved; outGoals := outGoals ++ [g]; continue
      let s0 := mkIdent ``AtomSep.IPM.Env.interp
      let s1 := mkIdent ops.persEmpSimp
      let s2 := mkIdent ops.persSepConjSimp
      let s3 := mkIdent ops.empSepConjSimp
      let s4 := mkIdent ops.sepConjEmpSimp
      let sInst := mkIdent ops.ipmInst
      let gsEnt ← evalTacticAt
        (← `(tactic| try simp only [AtomSep.IPM.IpmLogic.Entails, AtomSep.IPM.IpmLogic.sepConj,
            AtomSep.IPM.IpmLogic.pers, AtomSep.IPM.IpmLogic.emp, $sInst:ident,
            $s0:ident, $s1:ident, $s2:ident, $s3:ident, $s4:ident]))
        gEnt0
      let [gEnt] := gsEnt
        | do restoreState saved; outGoals := outGoals ++ [g]; continue
      let rem ← AtomSep.sepFrameCore gEnt
      if rem.isEmpty then
        continue
      else if bang then
        -- Try discharging remaining pure side-conditions with `trySolvePureGoal`!
        let mut leftover : List MVarId := []
        for rg in rem do
          if !(← trySolvePureGoal rg) then
            leftover := leftover ++ [rg]
        if leftover.isEmpty then
          continue
        else
          -- Only keep `sepFrameCore` result if every remaining goal is pure `Prop` (not `Entails`)
          let mut allPure := true
          for rg in leftover do
            let rty ← rg.withContext do instantiateMVars (← rg.getType)
            if (ctx.isEntails? rty).isSome then
              allPure := false
          if allPure then
            outGoals := outGoals ++ leftover
            continue
      restoreState saved
      outGoals := outGoals ++ [g]
    catch _ =>
      restoreState saved
      outGoals := outGoals ++ [g]
  return outGoals

/-! ## 4. Iris-Style Pretty Printer for `EnvsEntails` -/

/-- Delaborate an `Env` expression into an array of `(name, Term)` preserving `SubExpr` info. -/
private partial def delabEnvEntries : DelabM (Array (Name × Term)) := do
  let e ← getExpr
  match e.getAppFnArgs with
  | (``Env.empty, #[_]) => return #[]
  | (``Env.leaf, #[_, n, _]) =>
    let nm := match n with | .lit (.strVal s) => Name.mkSimple s | _ => Name.mkSimple "?"
    let pStx ← withAppArg delab
    return #[(nm, pStx)]
  | (``Env.node, #[_, _, _]) =>
    let l ← withAppFn (withAppArg delabEnvEntries)
    let r ← withAppArg delabEnvEntries
    return l ++ r
  | (``Env.mkNode, #[_, _, _]) =>
    let l ← withAppFn (withAppArg delabEnvEntries)
    let r ← withAppArg delabEnvEntries
    return l ++ r
  | _ =>
    let pStx ← delab
    return #[(Name.mkSimple "?", pStx)]

/-- Pretty-print `EnvsEntails Δp Δs Q` in clean Iris proof-mode format for any `IpmLogic`. -/
@[app_delab AtomSep.IPM.EnvsEntails]
def delabEnvsEntails : Delab := do
  let e ← getExpr
  guard <| e.isAppOfArity ``EnvsEntails 5
  let pers ← withNaryArg 2 delabEnvEntries
  let spat ← withNaryArg 3 delabEnvEntries
  let qStx ← withNaryArg 4 delab
  let mut pLines : Array (TSyntax `ipmPersLine) := #[]
  for (nm, pStx) in pers do
    let id := mkIdent nm
    pLines := pLines.push (← `(ipmPersLine| □ $id:ident : $pStx))
  let mut sLines : Array (TSyntax `ipmSpatLine) := #[]
  for (nm, pStx) in spat do
    let id := mkIdent nm
    sLines := sLines.push (← `(ipmSpatLine| $id:ident : $pStx))
  `(term| IPM $pLines* ──────────────────────── $sLines* ⊢ $qStx)

/-- Replace concrete registered `IpmOpsNames` heads (`sepConj`, `emp`, `pure`, `bupd`, `pers`,
    `ptsTo`, `ptsToUninit`) inside `e` with their polymorphic `@IpmLogic.<op> ctx.propTy ctx.inst`
    projections so expected-type unification against polymorphic `[IpmLogic Prop_]` lemmas
    (e.g. `IPM.Memory`) succeeds structurally before running postponed tactic arguments. -/
private partial def liftPropToIpmLogic (ctx : IpmCtx) (e : Expr) : Expr :=
  match ctx.ops with
  | none => e
  | some o =>
    let mkPoly (proj : Name) (args : Array Expr) : Expr :=
      mkAppN (mkConst proj) (#[ctx.propTy, ctx.inst] ++ args)
    e.replace fun sub =>
      match sub.getAppFnArgs with
      | (fn, args) =>
        if fn == o.sepConj && args.size == 2 then
          some (mkPoly ``IpmLogic.sepConj #[liftPropToIpmLogic ctx args[0]!, liftPropToIpmLogic ctx args[1]!])
        else if fn == o.emp && args.size == 0 then
          some (mkPoly ``IpmLogic.emp #[])
        else if fn == o.pure && args.size == 1 then
          some (mkPoly ``IpmLogic.pure #[args[0]!])
        else if fn == o.bupd && args.size == 1 then
          some (mkPoly ``IpmLogic.bupd #[liftPropToIpmLogic ctx args[0]!])
        else if fn == o.pers && args.size == 1 then
          some (mkPoly ``IpmLogic.pers #[liftPropToIpmLogic ctx args[0]!])
        else if fn == o.ptsTo && args.size == 3 then
          some (mkPoly ``IpmLogic.ptsTo args)
        else if fn == o.ptsToUninit && args.size == 2 then
          some (mkPoly ``IpmLogic.ptsToUninit args)
        else
          none

/-- Try elaborating `e` against `expectedTy` and synthesizing postponed tactics; return `none`
    (restoring state and message log cleanly) if elaboration throws or logs any error. -/
private def tryElabTermNoErrors (e : Term) (expectedTy : Option Expr) : TacticM (Option Expr) := do
  let saved ← saveState
  let oldMsgs ← Core.getMessageLog
  Core.resetMessageLog
  try
    let val ← elabTerm e expectedTy
    Term.synthesizeSyntheticMVarsNoPostponing
    let newMsgs ← Core.getMessageLog
    if newMsgs.hasErrors then
      restoreState saved
      Core.setMessageLog oldMsgs
      return none
    Core.setMessageLog (oldMsgs ++ newMsgs)
    return some val
  catch _ =>
    restoreState saved
    Core.setMessageLog oldMsgs
    return none

/-- Elaborate `e` with premise/conclusion-directed expected type `a ⊢ b`, trying both the
    concrete registered `ctx.mkEntails a b` and the polymorphic `@IpmLogic.Entails ctx.propTy
    ctx.inst (liftPropToIpmLogic ctx a) (liftPropToIpmLogic ctx b)` so polymorphic `[IpmLogic Prop_]`
    lemmas (e.g. `IPM.Memory`) receive full metavariable unification before discharging explicit
    proof arguments (`by omega`, `by bv_omega`). -/
def elabTermWithEntails (ctx : IpmCtx) (e : Term) (a b : Expr) : TacticM Expr := do
  if let some val ← tryElabTermNoErrors e (some (ctx.mkEntails a b)) then
    return val
  let polyTy := mkAppN (mkConst ``IpmLogic.Entails)
    #[ctx.propTy, ctx.inst, liftPropToIpmLogic ctx a, liftPropToIpmLogic ctx b]
  if let some val ← tryElabTermNoErrors e (some polyTy) then
    return val
  elabTerm e none

end AtomSep.IPM.Engine
