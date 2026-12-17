/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Auto.AbsShape -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionEngine -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRange -- proof-setup: allow-public-import

/-!
# Session-Scale Proof-Producing Arithmetic & Projection Tactics (`Compile/AutoAbsInt/SessionWalker`)

Untrusted proof automation (`std3` axioms only): `sess_work_arith` and `sess_sat_proj`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionWalker

open Lean Meta Elab Tactic
open _root_.MainSecurity (Fits)
open Computational.Proofs.WordRAM.Compile.Auto.AstTactic (isNatZero splitNatAdd stripZeroAddLhs
  tryAssumptionHead unfoldToCtorStop)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)

/-! ## §1. Large-Constant-Safe Work & `Fits` Arithmetic Solver (`sess_work_arith`) -/

private meta def gTyC (g : MVarId) : MetaM Expr :=
  g.withContext do return (← instantiateMVars (← g.getType)).cleanupAnnotations

private meta def tryBacktrack (act : TacticM Bool) : TacticM Bool := do
  let saved ← saveState
  if ← (try act catch _ => pure false) then return true
  restoreState saved; return false

private meta def tryTacClose (g : MVarId) (tac : TacticM (TSyntax `tactic)) : TacticM Bool :=
  tryBacktrack do setGoals [g]; evalTactic (← tac); return (← getGoals).isEmpty

private meta def isHeavyConstName (cn : Name) (extra : Bool := false) : Bool :=
  let s := cn.toString
  s.endsWith "SessOK" || s.endsWith "SubstSrcOK" || s.endsWith "QuerySuite" ||
  s.endsWith "FitsW" || s.endsWith "CompQFit" || s.endsWith "GPostOK" ||
  (extra && (s.endsWith "Reach" || s.endsWith "WF" || s.endsWith "StepInv"))

private meta def isArithApp (e : Expr) : Bool :=
  e.isAppOf ``LE.le || e.isAppOf ``LT.lt || e.isAppOf ``Eq || e.isAppOf ``Fits

private meta def flattenAndHypsForOmega (g : MVarId) : TacticM MVarId := do
  let mut cur := g
  let heavyFVars : Array FVarId ← cur.withContext do
    let gTy ← instantiateMVars (← cur.getType); let mut toClear : Array FVarId := #[]
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail || ldecl.isLet then continue
      let hty := (← instantiateMVars ldecl.type).cleanupAnnotations
      if !(← inferType hty).isProp || isArithApp hty || gTy.containsFVar ldecl.fvarId then continue
      if hty.isForall || hty.isAppOf ``Sat ||
          (hty.getAppFn.cleanupAnnotations.constName?.map (isHeavyConstName · true)).getD false then
        toClear := toClear.push ldecl.fvarId
    return toClear
  for fv in heavyFVars.reverse do try cur ← cur.tryClear fv catch _ => pure ()
  for _ in [:6] do
    let found? ← cur.withContext do
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        let hty := (← instantiateMVars ldecl.type).cleanupAnnotations
        if hty.isAppOfArity ``And 2 then
          let a := hty.getAppArgs[0]!.cleanupAnnotations; let b := hty.getAppArgs[1]!.cleanupAnnotations
          if isArithApp a || isArithApp b || a.isAppOf ``And || b.isAppOf ``And then
            return some ldecl.fvarId
      return none
    match found? with
    | some fv =>
        let subgs ← cur.cases fv
        if hsz : subgs.size = 1 then cur := subgs[0].mvarId else break
    | none => break
  return cur

private meta def isMaxApp (e : Expr) : Bool := e.isAppOfArity ``Max.max 4 || e.isAppOfArity ``Nat.max 2
private meta def isMinApp (e : Expr) : Bool := e.isAppOfArity ``Min.min 4 || e.isAppOfArity ``Nat.min 2

private meta def tryBinApply (g : MVarId) (nm : Name) (recSolve : MVarId → TacticM Bool) :
    TacticM Bool :=
  tryBacktrack do
    let [g1, g2] ← g.applyConst nm | return false
    return (← recSolve g1) && (← recSolve g2)

private meta def tryLeTransStep (g : MVarId) (a b : Expr) (mkBridge : MetaM Expr)
    (bridgeFirst : Bool) (recSolve : MVarId → TacticM Bool) : TacticM Bool :=
  tryBacktrack do
    let sub ← g.withContext do mkFreshExprMVar (← mkAppM ``LE.le #[a, b])
    unless ← recSolve sub.mvarId! do return false
    let br ← g.withContext mkBridge
    g.assign (← g.withContext do mkAppM ``Nat.le_trans (if bridgeFirst then #[br, sub] else #[sub, br]))
    return true

private meta def tryOmegaPowFallback (g : MVarId) (unfoldFits : Bool) : TacticM Bool :=
  tryBacktrack do
    setGoals [← flattenAndHypsForOmega g]
    if unfoldFits then evalTactic (← `(tactic| unfold MainSecurity.Fits))
    evalTactic (← `(tactic| (
      try dsimp only [ReductionDsl.Ty.denote] at *
      first
      | omega
      | (norm_num; done)
      | (refine Nat.lt_of_lt_of_le (m := 2 ^ 64) ?_ (Nat.pow_le_pow_right (by decide) ?_)
         swap; omega; first | omega | (norm_num; done)))))
    return (← getGoals).isEmpty

private meta partial def solveWorkArith (g : MVarId) (depth : Nat := 12) : TacticM Bool := do
  if ← g.isAssigned then return true
  if depth == 0 then return false
  let ty ← gTyC g
  if ty.isConstOf ``True then g.assign (mkConst ``True.intro); return true
  if ← tryAssumptionHead g then return true
  if ty.isAppOfArity ``LE.le 4 then
    return ← tryBacktrack do
      let some (g', lhs, rhs) ← stripZeroAddLhs g | return true
      let lhs ← g'.withContext (instantiateMVars lhs); let rhs ← g'.withContext (instantiateMVars rhs)
      if rhs.isMVar then rhs.mvarId!.assign lhs; let _ ← g'.applyConst ``Nat.le_refl; return true
      if ← isNatZero lhs then let _ ← g'.applyConst ``Nat.zero_le; return true
      if lhs == rhs then let _ ← g'.applyConst ``Nat.le_refl; return true
      if ← tryAssumptionHead g' then return true
      let recS := fun sg => solveWorkArith sg (depth - 1)
      let lhsC := lhs.cleanupAnnotations; let rhsC := rhs.cleanupAnnotations
      if isMaxApp lhsC then if ← tryBinApply g' ``Nat.max_le recS then return true
      if isMinApp lhsC then
        let a1 := lhsC.getAppArgs[lhsC.getAppArgs.size - 2]!; let a2 := lhsC.getAppArgs[lhsC.getAppArgs.size - 1]!
        if ← tryLeTransStep g' a1 rhs (mkAppM ``Nat.min_le_left #[a1, a2]) true recS then return true
        if ← tryLeTransStep g' a2 rhs (mkAppM ``Nat.min_le_right #[a1, a2]) true recS then return true
      if isMaxApp rhsC then
        let b1 := rhsC.getAppArgs[rhsC.getAppArgs.size - 2]!; let b2 := rhsC.getAppArgs[rhsC.getAppArgs.size - 1]!
        if ← tryLeTransStep g' lhs b1 (mkAppM ``Nat.le_max_left #[b1, b2]) false recS then return true
        if ← tryLeTransStep g' lhs b2 (mkAppM ``Nat.le_max_right #[b1, b2]) false recS then return true
      if ← tryTacClose (← flattenAndHypsForOmega g') `(tactic| omega) then return true
      if let (some _, some _) := (splitNatAdd lhs, splitNatAdd rhs) then
        if ← tryBinApply g' ``Nat.add_le_add recS then return true
      if lhsC.isAppOf ``HMul.hMul && rhsC.isAppOf ``HMul.hMul then
        if ← tryBinApply g' ``Nat.mul_le_mul recS then return true
      tryTacClose g' `(tactic| norm_num)
  if ty.isAppOfArity ``Fits 2 then
    let wExpr := ty.getAppArgs[0]!.cleanupAnnotations; let kExpr := ty.getAppArgs[1]!.cleanupAnnotations
    let fitHyps ← g.withContext do
      let mut res : Array (Expr × Expr) := #[]
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        let hty := (← instantiateMVars ldecl.type).cleanupAnnotations
        if hty.isAppOfArity ``Fits 2 && hty.getAppArgs[0]!.cleanupAnnotations == wExpr then
          res := res.push (ldecl.toExpr, hty.getAppArgs[1]!)
      return res
    for (hFit, mExpr) in fitHyps do
      if ← tryBacktrack do
          let leG ← g.withContext do mkFreshExprMVar (← mkAppM ``LE.le #[kExpr, mExpr])
          unless ← solveWorkArith leG.mvarId! (depth - 1) do return false
          g.assign (← g.withContext do mkAppM ``Nat.lt_of_le_of_lt #[leG, hFit]); return true
      then return true
    return ← tryOmegaPowFallback g true
  tryOmegaPowFallback g false

/-! ## §2. Environment Peeling & `Sat` Projection Solver (`sess_sat_proj`) -/

private meta def collectRelHypFVars (g : MVarId) : MetaM (Array FVarId) := g.withContext do
  let mut letPreds : Array FVarId := #[]; let mut out : Array FVarId := #[]
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let tyC := (← instantiateMVars ldecl.type).cleanupAnnotations
    if ldecl.isLet then
      if tyC.isForall && tyC.bindingDomain!.cleanupAnnotations.isAppOf ``ReductionDsl.Env then
        letPreds := letPreds.push ldecl.fvarId
      continue
    if !(← inferType tyC).isProp || tyC.isForall then continue
    let hd := tyC.getAppFn.cleanupAnnotations
    if let some cn := hd.constName? then if isHeavyConstName cn then continue
    let isRel := tyC.isAppOf ``And || tyC.isAppOf ``Sat ||
      (hd.isFVar && letPreds.contains hd.fvarId!) ||
      (tyC.find? fun e => e.isConstOf ``ReductionDsl.Env.cons ||
        (e.constName?.map fun c => c.toString.endsWith ".envHd" || c.toString.endsWith ".envTl").getD false).isSome
    if isRel then out := out.push ldecl.fvarId
  return out

private meta def dsimpOnlyOnRel (lemmaStxs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma))
    (g : MVarId) : TacticM MVarId := do
  let relFVars ← collectRelHypFVars g; setGoals [g]
  try
    let stx ← if lemmaStxs.isEmpty then
        `(tactic| dsimp (config := { zetaDelta := true, failIfUnchanged := false }) only)
      else `(tactic| dsimp (config := { zetaDelta := true, failIfUnchanged := false }) only [$lemmaStxs,*])
    let res ← mkSimpContext stx (eraseLocal := false) (kind := .dsimp)
    return (← dsimpGoal g res.ctx res.simprocs (simplifyTarget := true) (fvarIdsToSimp := relFVars)).1.getD g
  catch _ => return g

private meta partial def peelEnvCons (g : MVarId) (envFVar : FVarId) (fuel : Nat := 16) : MetaM MVarId := do
  if fuel == 0 then return g
  let envTy := (← g.withContext do instantiateMVars (← envFVar.getDecl).type).cleanupAnnotations
  unless envTy.isAppOfArity ``ReductionDsl.Env 2 do return g
  let ctxTy ← g.withContext (unfoldToCtorStop {} envTy.getAppArgs[1]! 8)
  unless ctxTy.isAppOf ``List.cons do return g
  let newEnvTy := mkAppN envTy.getAppFn (envTy.getAppArgs.set! 1 ctxTy)
  let g0 ← if newEnvTy != envTy then g.replaceLocalDeclDefEq envFVar newEnvTy else pure g
  let subgoals ← g0.cases envFVar
  if hsz : subgoals.size = 1 then
    let sg := subgoals[0]
    if sg.fields.size ≥ 2 then
      if let .fvar tailId := sg.fields[sg.fields.size - 1]! then
        return ← peelEnvCons sg.mvarId tailId (fuel - 1)
    return sg.mvarId
  return g

private meta def peelEnvAndUnfold (unfoldIds : Array Ident) (g : MVarId) : TacticM MVarId := do
  let mut cur ← if (← gTyC g).isForall then pure (← g.intros).2 else pure g
  let userStxs ← unfoldIds.mapM fun uid => `(Lean.Parser.Tactic.simpLemma| $uid:ident)
  cur ← dsimpOnlyOnRel userStxs cur
  for _ in [:8] do
    let found? ← cur.withContext do
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        let ty := (← instantiateMVars ldecl.type).cleanupAnnotations
        if ty.isAppOfArity ``ReductionDsl.Env 2 && (← unfoldToCtorStop {} ty.getAppArgs[1]! 8).isAppOf ``List.cons then
          return some ldecl.fvarId
      return none
    match found? with | some fv => cur ← peelEnvCons cur fv | none => break
  let relFVars ← collectRelHypFVars cur
  let envConsts ← cur.withContext do
    let addProj (e : Expr) (acc : NameSet) := e.foldConsts acc fun nm s =>
      match nm with | .str _ "envHd" | .str _ "envTl" => s.insert nm | _ => s
    let mut s := addProj (← instantiateMVars (← cur.getType)) {}
    for fv in relFVars do s := addProj (← instantiateMVars (← fv.getDecl).type) s
    return s
  let env ← getEnv
  let mut allNms : Array Name := #[
    ``ReductionDsl.Expr.eval, ``ReductionDsl.Expr.v0, ``ReductionDsl.Expr.v1,
    ``ReductionDsl.Expr.v2, ``ReductionDsl.Expr.v3,
    ``Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionEngine.env_get_cons_zero,
    ``Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionEngine.env_get_cons_succ,
    ``ReductionDsl.Env.get,
    ``Computational.Proofs.WordRAM.Compile.Auto.AbsShape.envHd,
    ``Computational.Proofs.WordRAM.Compile.Auto.AbsShape.envTl]
  for nm in #[`ReductionDsl.Expr.v4, `ReductionDsl.Expr.v5, `ReductionDsl.Expr.v6, `ReductionDsl.Expr.v7,
      `Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envHd,
      `Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envTl,
      `Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envHd_cons,
      `Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envTl_cons] do
    if env.contains nm then allNms := allNms.push nm
  for nm in envConsts do if !allNms.contains nm then allNms := allNms.push nm
  let mut lemmaStxs := userStxs
  for nm in allNms do
    let id := mkIdent nm; lemmaStxs := lemmaStxs.push (← `(Lean.Parser.Tactic.simpLemma| $id:ident))
  dsimpOnlyOnRel lemmaStxs cur

private meta partial def pushFlatHyp (pf ty : Expr) (fuel : Nat) (acc : Array (Expr × Expr)) :
    MetaM (Array (Expr × Expr)) := do
  if fuel == 0 then return acc
  let ty := (← instantiateMVars ty).cleanupAnnotations
  if ty.isAppOfArity ``And 2 then
    let a := ty.getAppArgs[0]!; let b := ty.getAppArgs[1]!
    let acc ← pushFlatHyp (mkApp3 (mkConst ``And.left) a b pf) a (fuel - 1) acc
    pushFlatHyp (mkApp3 (mkConst ``And.right) a b pf) b (fuel - 1) acc
  else return acc.push (pf, ty)

private meta def collectFlatHyps (g : MVarId) : MetaM (Array (Expr × Expr)) := g.withContext do
  let mut out : Array (Expr × Expr) := #[]
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if (← inferType ty).isProp then out ← pushFlatHyp ldecl.toExpr ty 24 out
  return out

private meta partial def solveSatGoal (hyps : Array (Expr × Expr)) (g : MVarId) (depth : Nat := 16) :
    TacticM Bool := do
  if ← g.isAssigned then return true
  if depth == 0 then return false
  let ty ← gTyC g
  if ty.isConstOf ``True then g.assign (mkConst ``True.intro); return true
  if ← tryAssumptionHead g then return true
  if ty.isAppOfArity ``And 2 then return ← tryBinApply g ``And.intro (solveSatGoal hyps · (depth - 1))
  if ty.isAppOf ``LE.le || ty.isAppOf ``LT.lt || ty.isAppOf ``Fits then return ← solveWorkArith g
  for (hpf, hty) in hyps do
    if hty == ty || (← g.withContext (withTransparency .reducible (isDefEq hty ty))) then
      g.assign hpf; return true
  if ty.isAppOfArity ``Sat 5 then
    let encE := ty.getAppArgs[1]!; let tE := ty.getAppArgs[2]!
    let sE := ty.getAppArgs[3]!; let vE := ty.getAppArgs[4]!.cleanupAnnotations
    let tUnf ← g.withContext (unfoldToCtorStop {} tE 12)
    if tUnf.isAppOf ``ReductionDsl.Ty.unit || tUnf.isAppOf ``ReductionDsl.Ty.bool || vE.isAppOf ``Option.none then
      g.assign (mkConst ``True.intro); return true
    if vE.isAppOfArity ``Prod.mk 4 && tUnf.isAppOfArity ``ReductionDsl.Ty.prod 3 then
      return ← tryBacktrack do
        let shpUnf ← g.withContext (unfoldToCtorStop {} sE.cleanupAnnotations 16)
        let (s1, s2) ← if shpUnf.isAppOfArity ``Prod.mk 4 then pure (shpUnf.getAppArgs[2]!, shpUnf.getAppArgs[3]!)
          else g.withContext do pure (← mkAppM ``Prod.fst #[sE], ← mkAppM ``Prod.snd #[sE])
        let tyAnd ← g.withContext do
          mkAppM ``And #[← mkAppM ``Sat #[encE, tUnf.getAppArgs[1]!, s1, vE.getAppArgs[2]!],
                         ← mkAppM ``Sat #[encE, tUnf.getAppArgs[2]!, s2, vE.getAppArgs[3]!]]
        tryBinApply (← g.change tyAnd) ``And.intro (solveSatGoal hyps · (depth - 1))
  return false

/-! ## §3. User-Facing Tactic Commands -/

declare_syntax_cat sessUnfoldArg
syntax "unfold:=[" ident,* "]" : sessUnfoldArg

elab (name := sessWorkArithTac) "sess_work_arith" : tactic => do
  let g ← getMainGoal
  if ← solveWorkArith g then setGoals []
  else throwError "sess_work_arith: failed to close{indentD (MessageData.ofGoal g)}"

elab (name := sessSatProjTac) "sess_sat_proj" uArg:optional(sessUnfoldArg) : tactic => do
  let g ← getMainGoal
  if ← g.isAssigned then return
  let ids := match uArg with | some s => (s.raw.getArg 1).getSepArgs.map (⟨·⟩) | none => #[]
  let cur ← peelEnvAndUnfold ids g
  if ← solveSatGoal (← collectFlatHyps cur) cur then setGoals []
  else setGoals [cur]; throwError "sess_sat_proj: could not close{indentD (MessageData.ofGoal cur)}"

end Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionWalker
