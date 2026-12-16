/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
-- proof-setup: allow-public-import (`sok_walk` emits `sok_bind`/… at the use site)
public import Computational.Proofs.WordRAM.Compile.NatRangeCut
-- proof-setup: allow-public-import (`sok_walk` emits `Shp.unif` at the use site)
public import Computational.Proofs.WordRAM.Compile.NatRangeUnif

/-!
# `sok_walk`: cutting an `SOK` goal at every `bind` (`NatRangeCutTac`)

Untrusted proof automation walking an `SOK ε c U` goal by head constructor (`bind`, `ite`,
`caseOpt`, `caseSum`, `findM`, `anyM`, `mapM`, `iter`, `foldM`, and in `let_split` mode `ret` of
`letE`/`ite`/`pair`), cutting at uniform shapes `Shp.unif cap B N _`. Programs headed by
`compRename`/`mapComp` are unfolded one structural step with explicit congruence proofs.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.NatRangeCutTac

open Lean Meta Elab Tactic
open Computational.Proofs.WordRAM.Compile.NatRangeCut (SOK sok_bind sok_ite sok_caseOpt
  sok_caseSum sok_findM sok_anyM sok_mapM sok_iter sok_foldM sok_cons_le)
open Computational.Proofs.WordRAM.Compile.NatRangeUnif (Shp.unif)

section
open _root_.ReductionDsl (Sig Ty Ops Expr Comp Iface)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv envSat_cons Sat Shp aExpr aExpr_sound OpHooks)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred wireEval gsupp)
variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {w : Nat}
  {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}

private theorem sat_of_ret {Γ : List (Ty S)} {t : Ty S} {ε : AEnv Γ} {e : Expr O Γ t} {U : Shp t}
    {ρ : _root_.ReductionDsl.Env Γ} (h : SOK w enc A ε (.ret e : Comp O I Γ t) U)
    (hρ : NatRange.EnvSat enc ε ρ) :
    Computational.Proofs.WordRAM.Compile.Interface.exprFitsW w enc e ρ ∧ Sat enc t U (e.eval ρ) :=
  let ⟨f, s⟩ := h ρ hρ; ⟨f, s _ (by simp [wireEval, gsupp])⟩

theorem sok_retLetE {Γ : List (Ty S)} {a t : Ty S} {ε : AEnv Γ} {e : Expr O Γ a}
    {b : Expr O (a :: Γ) t} {U : Shp t} (U₁ : Shp a)
    (he : SOK w enc A ε (.ret e : Comp O I Γ a) U₁)
    (hb : SOK w enc A (.cons U₁ ε) (.ret b : Comp O I (a :: Γ) t) U) :
    SOK w enc A ε (.ret (.letE e b) : Comp O I Γ t) U := fun ρ hρ => by
  obtain ⟨fe, hv⟩ := sat_of_ret he hρ; obtain ⟨fb, sb⟩ := hb _ (envSat_cons enc hv hρ)
  exact ⟨⟨fe, fb⟩, fun y hy => sb y (by simpa [wireEval, Expr.eval] using hy)⟩

theorem sok_retIte (H : OpHooks O) (hH : H.Sound enc) {Γ : List (Ty S)} {t : Ty S} {ε : AEnv Γ}
    {c : Expr O Γ .bool} {a b : Expr O Γ t} {U : Shp t} (hc : (aExpr w H ε c).2)
    (ha : SOK w enc A ε (.ret a : Comp O I Γ t) U)
    (hb : SOK w enc A ε (.ret b : Comp O I Γ t) U) :
    SOK w enc A ε (.ret (.ite c a b) : Comp O I Γ t) U := fun ρ hρ => by
  obtain ⟨fc, _⟩ := aExpr_sound w enc H hH c ε ρ hρ hc
  obtain ⟨fa, va⟩ := sat_of_ret ha hρ; obtain ⟨fb, vb⟩ := sat_of_ret hb hρ
  refine ⟨⟨fc, by split <;> assumption⟩, fun y hy => ?_⟩
  simp only [wireEval, gsupp, Expr.eval] at hy; simp at hy; subst hy; split <;> assumption

theorem sok_retPair {Γ : List (Ty S)} {t u : Ty S} {ε : AEnv Γ}
    {a : Expr O Γ t} {b : Expr O Γ u} {U : Shp (.prod t u)}
    (ha : SOK w enc A ε (.ret a : Comp O I Γ t) U.1)
    (hb : SOK w enc A ε (.ret b : Comp O I Γ u) U.2) :
    SOK w enc A ε (.ret (.pair a b) : Comp O I Γ (.prod t u)) U := fun ρ hρ => by
  obtain ⟨fa, va⟩ := sat_of_ret ha hρ; obtain ⟨fb, vb⟩ := sat_of_ret hb hρ
  refine ⟨⟨fa, fb⟩, fun y hy => ?_⟩
  simp only [wireEval, gsupp, Expr.eval] at hy; simp at hy; subst hy; exact ⟨va, vb⟩
end

meta def sokComp? (ty : Expr) : Option Expr :=
  let ty := ty.cleanupAnnotations
  if ty.isAppOf ``SOK && ty.getAppNumArgs ≥ 2 then some (ty.getArg! (ty.getAppNumArgs - 2)) else none

private meta def compHeads : List Name :=
  [``Computational.Proofs.SignalPqxdh.AtomicLift.compRename,
   ``Computational.Proofs.SignalPqxdh.AtomicLift.mapComp]

private meta def exprHeads : List Name :=
  [``Computational.Proofs.SignalPqxdh.AtomicLift.exprRename,
   ``Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr]

private meta def foldProjHead (c : Expr) : MetaM Expr := do
  let .proj sn i s := c.getAppFn | return c
  let some f := (getStructureFields (← getEnv) sn)[i]? | return c
  try return mkAppN (← mkProjection s f) c.getAppArgs catch _ => return c

private meta partial def normWith (heads : List Name) (foldProj : Bool) (c : Expr) : MetaM Expr := do
  let c ← whnfR c
  match c.getAppFn.constName? with
  | some n =>
      if heads.contains n then
        let c' ← whnf c; if c' == c then return c else normWith heads foldProj c'
      else return c
  | none => if foldProj then foldProjHead c else return c

meta def normComp (c : Expr) : MetaM Expr := normWith compHeads true c

private meta def headIsQuery (e : Expr) : MetaM Bool := do
  let mut e := e
  for _ in [:8] do
    e ← whnfCore e
    if e.isAppOf ``ReductionDsl.Comp.query then return true
    let some e' ← unfoldDefinition? e | return false
    e := e'
  return false

private meta def eqnStep (n : Name) (c : Expr) : MetaM (Option (Expr × Expr)) := do
  let some eqns ← getEqnsFor? n | return none
  for eqn in eqns do
    let info ← getConstInfo eqn
    let lvls ← info.levelParams.mapM fun _ => mkFreshLevelMVar
    let (xs, _, ty) ← forallMetaTelescopeReducing (info.type.instantiateLevelParams info.levelParams lvls)
    let some (_, lhs, rhs) := ty.eq? | continue
    let red ← withReducible (isDefEq lhs c)
    if red || (← isDefEq lhs c) then
      let pf ← instantiateMVars (mkAppN (mkConst eqn lvls) xs)
      if pf.hasExprMVar then continue
      let rhs ← instantiateMVars rhs
      if !red && (← headIsQuery rhs) then continue
      return some (rhs, pf)
  return none

private meta partial def normPf (heads : List Name) (pfx : Name) (c : Expr) :
    MetaM (Expr × Option Expr) := do
  let c1 ← whnfR c
  match c1.getAppFn.constName? with
  | some n =>
      unless heads.contains n do return (c1, none)
      let args := c1.getAppArgs
      if args.isEmpty then return (c1, none)
      let f := mkAppN c1.getAppFn args.pop
      let (x', px?) ← normArg args.back!
      let c2 := mkApp f x'; let p2? ← px?.mapM (mkCongrArg f)
      let some (c3, p3) ← eqnStep n c2 | return (c2, p2?)
      let p23 ← match p2? with | some p2 => mkEqTrans p2 p3 | none => pure p3
      let (c4, p4?) ← normPf heads pfx c3
      return (c4, some (← match p4? with | some p4 => mkEqTrans p23 p4 | none => pure p23))
  | none => return (← foldProjHead c1, none)
where
  isCtor (x : Expr) : Bool :=
    match x.getAppFn.constName? with | some (.str p _) => p == pfx | _ => false
  normArg (x : Expr) : MetaM (Expr × Option Expr) := do
    let (x', px?) ← normPf heads pfx x
    if isCtor x' then return (x', px?)
    let x'' ← whnf x'
    if x'' == x' || !(isCtor x'' || heads.contains (x''.getAppFn.constName?.getD .anonymous)) then
      return (x', px?)
    let (x3, p3?) ← normPf heads pfx x''
    let p? ← match px?, p3? with
      | none, q? => pure q? | some p, none => pure (some p)
      | some p, some q => pure (some (← mkEqTrans p q))
    match p? with
    | none => return (x3, none)
    | some p => return (x3, some (← mkExpectedTypeHint p (← mkEq x x3)))

meta partial def letCuts (x : Expr) : MetaM Nat := do
  let x ← normWith exprHeads false x
  if x.isAppOfArity ``ReductionDsl.Expr.letE 7 then
    return (← letCuts x.appFn!.appArg!) + 1 + (← letCuts x.appArg!)
  if x.isAppOfArity ``ReductionDsl.Expr.ite 7 || x.isAppOfArity ``ReductionDsl.Expr.pair 7 then
    return Nat.max (← letCuts x.appFn!.appArg!) (← letCuts x.appArg!)
  return 0

private meta def replaceSokComp (g : MVarId) (ty0 ty c0 c : Expr) (pf? : Option Expr) :
    MetaM MVarId := g.withContext do
  let n := ty.getAppNumArgs; let ty' := mkAppN ty.getAppFn (ty.getAppArgs.set! (n - 2) c)
  match pf? with
  | none => g.replaceTargetDefEq ty'
  | some pf =>
      let g ← if ty == ty0 then pure g else g.replaceTargetDefEq ty
      let motive := mkLambda `c .default (← inferType c0) (mkAppN ty.getAppFn (ty.getAppArgs.set! (n - 2) (.bvar 0)))
      g.replaceTargetEq ty' (← mkCongrArg motive (← mkExpectedTypeHint pf (← mkEq c0 c)))

private meta partial def cuts (cache : IO.Ref (Std.HashMap Expr Nat)) (c : Expr)
    (ls : Bool := false) : MetaM Nat := do
  if let some k := (← cache.get).get? c then return k
  let c' ← normComp c; let as := c'.getAppArgs; let last (i : Nat) := as[as.size - 1 - i]!
  let k ← match c'.getAppFn.constName? with
    | some ``ReductionDsl.Comp.bind => return (← cuts cache (last 1) ls) + 1 + (← cuts cache (last 0) ls)
    | some ``ReductionDsl.Comp.ite | some ``ReductionDsl.Comp.caseOpt
    | some ``ReductionDsl.Comp.caseSum => return Nat.max (← cuts cache (last 1) ls) (← cuts cache (last 0) ls)
    | some ``ReductionDsl.Comp.findM | some ``ReductionDsl.Comp.anyM
    | some ``ReductionDsl.Comp.mapM => return (← cuts cache (last 0) ls) + 1
    | some ``ReductionDsl.Comp.iter | some ``ReductionDsl.Comp.foldM => return 512 * ((← cuts cache (last 0) ls) + 1)
    | some ``ReductionDsl.Comp.ret => if ls then letCuts (last 0) else pure 0
    | _ => pure 0
  cache.modify (·.insert c k); return k

private meta def lvlAdd (B e : Term) (u : Nat) : MacroM Term := do
  if u == 0 then return B
  match e with
  | `($k:num) =>
      let n := u * k.getNat
      match B with
      | `($x + $m:num) => `($x + $(Syntax.mkNumLit (toString (m.getNat + n))))
      | `($m:num) => return Syntax.mkNumLit (toString (m.getNat + n))
      | _ => `($B + $(Syntax.mkNumLit (toString n)))
  | _ => match B, e with
      | `($x + $f:ident * $m:num), `($g:ident) =>
          if f.getId == g.getId then `($x + $f * $(Syntax.mkNumLit (toString (m.getNat + u))))
          else `($B + $e * $(Syntax.mkNumLit (toString u)))
      | _, _ => `($B + $e * $(Syntax.mkNumLit (toString u)))

private meta def runOn (g : MVarId) (tac : TSyntax `tactic) : TacticM Unit := do
  if ← g.isAssigned then return
  setGoals [g]
  tryCatchRuntimeEx (Term.withoutErrToSorry (withoutRecover (evalTactic tac))) fun ex => do
    let gm ← withOptions (fun o => (o.set `pp.deepTerms.threshold (4 : Nat)).set `pp.deepTerms false) do
      addMessageContext (MessageData.ofGoal g)
    throwError "sok_walk: `{tac}` failed on{indentD gm}\n{ex.toMessageData}"
  let gs ← getUnsolvedGoals
  unless gs.isEmpty do
    throwError "sok_walk: tactic left goals:{indentD (MessageData.joinSep (gs.map (m!"{·}")) "\n")}"

private meta def betaGoal (g : MVarId) : TacticM MVarId := g.withContext do
  g.replaceTargetDefEq (← Core.betaReduce (← instantiateMVars (← g.getType)))

private meta def introIdx (g : MVarId) : TacticM (MVarId × Ident) := do
  let nm ← mkFreshUserName `sokJ
  let (_, g) ← g.intro nm; let (_, g) ← g.intro1
  return (← betaGoal g, mkIdent nm)

meta def walkWith (H hH cap : Term) (leaf cond caps : TSyntax `tactic)
    (child : Term → Term → Term → MVarId → TacticM Unit)
    (B N e : Term) (g : MVarId) (ls : Bool := false) : TacticM Unit := do
  if ← g.isAssigned then return
  let norm? ← g.withContext do
    let ty0 ← instantiateMVars (← g.getType); let ty := ty0.cleanupAnnotations.headBeta
    let ty ← if (sokComp? ty).isSome then pure ty else whnfR ty
    let some c0 := sokComp? ty | return none
    let c0 ← instantiateMVars c0
    let (c, pf?) ← normPf compHeads ``ReductionDsl.Comp c0
    let g' ← if c == c0 then pure g else replaceSokComp g ty0 ty c0 c pf?
    return some (g', c)
  let some (g, c) := norm? | throwError "sok_walk: not an SOK goal{indentD (MessageData.ofGoal g)}"
  let refineAt (g' : MVarId) (stx : Term) : TacticM (List MVarId) := do
    setGoals [g']; evalTactic (← `(tactic| refine $stx)); getGoals
  let runLeaf : TacticM Unit := runOn g leaf
  let split2 (rule : Term) : TacticM Unit := do
    let [g0, g1, g2] ← refineAt g rule | throwError "sok_walk: unexpected split2 goals"
    runOn g0 cond; child B N e g1; child B N e g2
  match c.getAppFn.constName? with
  | some ``ReductionDsl.Comp.bind =>
      let off := (← cuts (← IO.mkRef {}) c.getAppArgs.pop.back! ls) + 1
      let B' ← liftMacroM (lvlAdd B e off); let N' ← liftMacroM (lvlAdd N e off)
      let [gc, gcap, gk] ← refineAt g (← `(sok_bind (Shp.unif $cap $B' $N' _) ?_ ?_ ?_)) |
        throwError "sok_walk: unexpected bind goals"
      child B N e gc; runOn gcap caps; child B' N' e gk
  | some ``ReductionDsl.Comp.ite => split2 (← `(sok_ite $H $hH ?_ ?_ ?_))
  | some ``ReductionDsl.Comp.caseOpt => split2 (← `(sok_caseOpt $H $hH ?_ ?_ ?_))
  | some ``ReductionDsl.Comp.caseSum => split2 (← `(sok_caseSum $H $hH ?_ ?_ ?_))
  | some ``ReductionDsl.Comp.findM =>
      let B' ← liftMacroM (lvlAdd B e 1); let N' ← liftMacroM (lvlAdd N e 1)
      let [gK, gl, gcl, gp, gle] ← refineAt g (← `(sok_findM $H $hH ?_ ?_
          (sok_cons_le (s' := Shp.unif $cap $B' $N' _) ?_ ?_) ?_)) | throwError "sok_walk: findM"
      runOn gK caps; runOn gl cond; runOn gcl cond; runOn gle cond; child B' N' e gp
  | some ``ReductionDsl.Comp.anyM =>
      let B' ← liftMacroM (lvlAdd B e 1); let N' ← liftMacroM (lvlAdd N e 1)
      let [gK, gl, gcl, gp] ← refineAt g (← `(sok_anyM $H $hH ?_ ?_
          (sok_cons_le (s' := Shp.unif $cap $B' $N' _) ?_ ?_))) | throwError "sok_walk: anyM"
      runOn gK caps; runOn gl cond; runOn gcl cond; child B' N' e gp
  | some ``ReductionDsl.Comp.mapM =>
      let off := (← cuts (← IO.mkRef {}) c.getAppArgs.back! ls) + 1
      let B' ← liftMacroM (lvlAdd B e off); let N' ← liftMacroM (lvlAdd N e off)
      let [gK, gl, gcl, gf, gle] ← refineAt g (← `(sok_mapM $H $hH (Uf := Shp.unif $cap $B' $N' _) ?_ ?_
          (sok_cons_le (s' := Shp.unif $cap $B $N _) ?_ ?_) ?_)) | throwError "sok_walk: mapM"
      runOn gK caps; runOn gl cond; runOn gcl cond; runOn gle cond; child B N e gf
  | some ``ReductionDsl.Comp.iter | some ``ReductionDsl.Comp.foldM =>
      let isIter := c.getAppFn.constName? == some ``ReductionDsl.Comp.iter
      let u := (← cuts (← IO.mkRef {}) c.getAppArgs.back! ls) + 1
      let dT : Term ← liftMacroM (match e with
        | `($k:num) => pure (Syntax.mkNumLit (toString (u * k.getNat)) : Term)
        | _ => `($e * $(Syntax.mkNumLit (toString u))))
      let sh ← `(fun j => Shp.unif $cap ($B + j * $dT) ($N + j * $dT) _)
      let capsIdx (gc : MVarId) : TacticM Unit := do let (gc, _) ← introIdx gc; runOn gc caps
      if isIter then
        let [gn, ge, g0, gb, gc, go] ← refineAt g (← `(sok_iter $H $hH $sh ?_ ?_ ?_ ?_ ?_ ?_)) |
          throwError "sok_walk: iter"
        runOn gn caps; runOn ge cond; runOn (← betaGoal g0) cond; capsIdx gc; runOn (← betaGoal go) cond
        let (gb, j) ← introIdx gb; child (← `($B + $j * $dT)) (← `($N + $j * $dT)) e gb
      else
        let [gK, gl, gz, g0, gb, gc, go] ← refineAt g (← `(sok_foldM $H $hH $sh ?_ ?_ ?_ ?_ ?_ ?_ ?_)) |
          throwError "sok_walk: foldM"
        runOn gK caps; runOn gl cond; runOn gz cond; runOn (← betaGoal g0) cond
        capsIdx gc; let (go, _) ← introIdx go; runOn go cond
        let (gb, j) ← introIdx gb
        let [gle, gf] ← refineAt gb (← `(sok_cons_le (s' := Shp.unif $cap $B $N _) ?_ ?_)) |
          throwError "sok_walk: foldM cons_le"
        runOn gle cond; child (← `($B + $j * $dT)) (← `($N + $j * $dT)) e gf
  | some ``ReductionDsl.Comp.ret =>
      if ls then
        let (x', px?) ← normPf exprHeads ``ReductionDsl.Expr c.appArg!
        let isLet := x'.isAppOfArity ``ReductionDsl.Expr.letE 7
        let isIte := x'.isAppOfArity ``ReductionDsl.Expr.ite 7
        let isPair := x'.isAppOfArity ``ReductionDsl.Expr.pair 7
        if isLet || ((isIte || isPair) && (← letCuts x') > 0) then
          let ty ← g.withContext do instantiateMVars (← g.getType)
          let pf? ← px?.mapM fun px => mkCongrArg c.appFn! px
          let g ← replaceSokComp g ty ty c (mkApp c.appFn! x') pf?
          if isIte then
            let [gc, ga, gb] ← refineAt g (← `(sok_retIte $H $hH ?_ ?_ ?_)) | throwError "sok_walk: retIte"
            runOn gc cond; child B N e ga; child B N e gb; return
          if isPair then
            let [ga, gb] ← refineAt g (← `(sok_retPair ?_ ?_)) | throwError "sok_walk: retPair"
            child B N e ga; child B N e gb; return
          let off := (← letCuts x'.appFn!.appArg!) + 1
          let B' ← liftMacroM (lvlAdd B e off); let N' ← liftMacroM (lvlAdd N e off)
          let [ge, gb] ← refineAt g (← `(sok_retLetE (Shp.unif $cap $B' $N' _) ?_ ?_)) |
            throwError "sok_walk: retLetE"
          child B N e ge; child B' N' e gb; return
      runLeaf
  | _ => runLeaf

meta partial def walk (H hH cap B N e : Term)
    (leaf cond caps : TSyntax `tactic) (g : MVarId) (ls : Bool := false) : TacticM Unit :=
  walkWith H hH cap leaf cond caps (fun B N e g => walk H hH cap B N e leaf cond caps g ls)
    B N e g ls

syntax "sok_walk " term:max term:max term:max term:max term:max term:max
  " using " tactic " ; " tactic " ; " tactic : tactic

elab_rules : tactic
  | `(tactic| sok_walk $H $hH $cap $B $N $e using $leaf:tactic ; $cond:tactic ; $caps:tactic) => do
    walk H hH cap B N e leaf cond caps (← getMainGoal)
    setGoals []

end Computational.Proofs.WordRAM.Compile.NatRangeCutTac
