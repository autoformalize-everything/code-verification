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
import Computational.Proofs.WordRAM.Compile.GsuppFits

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

/-! ## Uniform-bound direct structural `UEOK` / `USOK` rules -/

section UniformSOK

open _root_.ReductionDsl (Sig Ty Var Env Ops Expr Comp Iface iterM foldML)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Caps EnvSat IfHooks OpHooks Sat Shp
  envSat_cons sat_mono valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (SOK compFitsW_rename exprFitsW_rename
  wireEval_rename)
open Computational.Proofs.WordRAM.Compile.NatRangeUnif (Shp.unif unif_mono zero_le_unif)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred exprFitsW gsupp opFitsK wireEval)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_coins_subset gsupp_findML_mem
  gsupp_foldML_fits gsupp_iterM_fits gsupp_mapML_mem gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename exprRename exprRename_eval)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Every value in `ρ : Env Γ` satisfies the uniform shape `Shp.unif cap B N _`. -/
@[expose] def UEnvSat (enc : (b : S.Base) → S.den b → List Bool)
    (cap : S.Base → Nat → Nat) (B N : Nat) : {Γ : List (Ty S)} → Env Γ → Prop
  | [], .nil => True
  | t :: _, .cons v ρ => Sat enc t (Shp.unif cap B N t) v ∧ UEnvSat enc cap B N ρ

theorem uEnvSat_get {enc : (b : S.Base) → S.den b → List Bool} {cap : S.Base → Nat → Nat}
    {B N : Nat} : ∀ {Γ : List (Ty S)} {t : Ty S} {ρ : Env Γ} (v : Var Γ t),
      UEnvSat enc cap B N ρ → Sat enc t (Shp.unif cap B N t) (ρ.get v)
  | _, _, .cons _ _, .zero, h => h.1
  | _, _, .cons _ _, .succ v, h => uEnvSat_get v h.2

theorem uEnvSat_mono {enc : (b : S.Base) → S.den b → List Bool} {cap : S.Base → Nat → Nat}
    (hm : ∀ b B B', B ≤ B' → cap b B ≤ cap b B') {B N B' N' : Nat}
    (hB : B ≤ B') (hN : N ≤ N') :
    ∀ {Γ : List (Ty S)} {ρ : Env Γ}, UEnvSat enc cap B N ρ → UEnvSat enc cap B' N' ρ
  | [], .nil, _ => trivial
  | t :: _, .cons _ _, h =>
      ⟨sat_mono enc t _ _ _ (unif_mono cap hm hB hN t) h.1, uEnvSat_mono hm hB hN h.2⟩

/-- Direct uniform expression range obligation (zero `aExpr`, zero `Shp.max`). -/
@[expose] def UEOK (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (cap : S.Base → Nat → Nat) (B N : Nat) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) (B' N' : Nat) : Prop :=
  ∀ ρ : Env Γ, UEnvSat enc cap B N ρ →
    exprFitsW w enc e ρ ∧ Sat enc t (Shp.unif cap B' N' t) (e.eval ρ)

/-- Direct uniform computation range obligation (zero `aComp`, zero `AEnv` blowup). -/
@[expose] def USOK (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (cap : S.Base → Nat → Nat) (B N : Nat) {Γ : List (Ty S)} {t : Ty S}
    (c : Comp O I Γ t) (B' N' : Nat) : Prop :=
  ∀ ρ : Env Γ, UEnvSat enc cap B N ρ →
    compFitsW w enc A c ρ ∧ ∀ y ∈ gsupp I A (wireEval c ρ), Sat enc t (Shp.unif cap B' N' t) y

variable {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
  {cap : S.Base → Nat → Nat}

theorem sok_of_usok2 (hm : ∀ b B B', B ≤ B' → cap b B ≤ cap b B')
    {t0 t1 t : Ty S} {Bp Np Bk Nk B' N' : Nat} (hBp : Bp ≤ Bk) (hNp : Np ≤ Nk)
    {c : Comp O I [t0, t1] t} (h : USOK w enc A cap Bk Nk c B' N') :
    SOK w enc A (.cons (Shp.unif cap Bk Nk t0) (.cons (Shp.unif cap Bp Np t1) .nil)) c
      (Shp.unif cap B' N' t) := fun (.cons v0 (.cons v1 .nil)) hρ =>
  h (.cons v0 (.cons v1 .nil))
    ⟨hρ.1, sat_mono enc t1 _ _ v1 (unif_mono cap hm hBp hNp t1) hρ.2.1, trivial⟩

theorem sok_of_usok2_eq {t0 t1 t : Ty S} {Bk Nk B' N' : Nat}
    {c : Comp O I [t0, t1] t} (h : USOK w enc A cap Bk Nk c B' N') :
    SOK w enc A (.cons (Shp.unif cap Bk Nk t0) (.cons (Shp.unif cap Bk Nk t1) .nil)) c
      (Shp.unif cap B' N' t) := fun (.cons v0 (.cons v1 .nil)) hρ =>
  h (.cons v0 (.cons v1 .nil)) ⟨hρ.1, hρ.2.1, trivial⟩

theorem ueok_mono_out (hm : ∀ b B B', B ≤ B' → cap b B ≤ cap b B')
    {Γ : List (Ty S)} {t : Ty S} {B N B₁ N₁ B₂ N₂ : Nat} {e : Expr O Γ t}
    (hB : B₁ ≤ B₂) (hN : N₁ ≤ N₂) (h : UEOK w enc cap B N e B₁ N₁) :
    UEOK w enc cap B N e B₂ N₂ := fun ρ hρ =>
  let ⟨f, s⟩ := h ρ hρ
  ⟨f, sat_mono enc t _ _ _ (unif_mono cap hm hB hN t) s⟩

theorem ueok_mono_in (hm : ∀ b B B', B ≤ B' → cap b B ≤ cap b B')
    {Γ : List (Ty S)} {t : Ty S} {B₁ N₁ B₂ N₂ B' N' : Nat} {e : Expr O Γ t}
    (hB : B₁ ≤ B₂) (hN : N₁ ≤ N₂) (h : UEOK w enc cap B₂ N₂ e B' N') :
    UEOK w enc cap B₁ N₁ e B' N' := fun ρ hρ => h ρ (uEnvSat_mono hm hB hN hρ)

theorem usok_mono_out (hm : ∀ b B B', B ≤ B' → cap b B ≤ cap b B')
    {Γ : List (Ty S)} {t : Ty S} {B N B₁ N₁ B₂ N₂ : Nat} {c : Comp O I Γ t}
    (hB : B₁ ≤ B₂) (hN : N₁ ≤ N₂) (h : USOK w enc A cap B N c B₁ N₁) :
    USOK w enc A cap B N c B₂ N₂ := fun ρ hρ =>
  let ⟨f, s⟩ := h ρ hρ
  ⟨f, fun y hy => sat_mono enc t _ _ y (unif_mono cap hm hB hN t) (s y hy)⟩

theorem usok_mono_in (hm : ∀ b B B', B ≤ B' → cap b B ≤ cap b B')
    {Γ : List (Ty S)} {t : Ty S} {B₁ N₁ B₂ N₂ B' N' : Nat} {c : Comp O I Γ t}
    (hB : B₁ ≤ B₂) (hN : N₁ ≤ N₂) (h : USOK w enc A cap B₂ N₂ c B' N') :
    USOK w enc A cap B₁ N₁ c B' N' := fun ρ hρ => h ρ (uEnvSat_mono hm hB hN hρ)

/-! ### `UEOK` structural rules -/

theorem ueok_var {Γ : List (Ty S)} {t : Ty S} {B N : Nat} (v : Var Γ t) :
    UEOK (O := O) w enc cap B N (.var v) B N := fun _ hρ => ⟨trivial, uEnvSat_get v hρ⟩

theorem ueok_unit {Γ : List (Ty S)} {B N B' N' : Nat} :
    UEOK (O := O) w enc cap B N (.unit : Expr O Γ .unit) B' N' := fun _ _ => ⟨trivial, trivial⟩

theorem ueok_bool {Γ : List (Ty S)} {B N B' N' : Nat} (b : Bool) :
    UEOK (O := O) w enc cap B N (.bool b : Expr O Γ .bool) B' N' := fun _ _ => ⟨trivial, trivial⟩

theorem ueok_nat {Γ : List (Ty S)} {B N B' N' : Nat} (n : Nat)
    (hf : MainSecurity.Fits w n) (hle : n ≤ N') :
    UEOK (O := O) w enc cap B N (.nat n : Expr O Γ .nat) B' N' := fun _ _ => ⟨hf, hle⟩

theorem ueok_nat_self {Γ : List (Ty S)} {B N B' : Nat} (n : Nat) (hf : MainSecurity.Fits w n) :
    UEOK (O := O) w enc cap B N (.nat n : Expr O Γ .nat) B' n := fun _ _ => ⟨hf, Nat.le_refl n⟩

theorem ueok_add {Γ : List (Ty S)} {B N Ba Na Bb Nb B' N' : Nat} {a b : Expr O Γ .nat}
    (ha : UEOK w enc cap B N a Ba Na) (hb : UEOK w enc cap B N b Bb Nb)
    (hf : MainSecurity.Fits w (Na + Nb)) (hle : Na + Nb ≤ N') :
    UEOK w enc cap B N (.add a b) B' N' := fun ρ hρ =>
  let ⟨fa, sa⟩ := ha ρ hρ; let ⟨fb, sb⟩ := hb ρ hρ
  ⟨⟨fa, fb, Nat.lt_of_le_of_lt (Nat.add_le_add sa sb) hf⟩,
   Nat.le_trans (Nat.add_le_add sa sb) hle⟩

theorem ueok_sub {Γ : List (Ty S)} {B N Ba Bb Nb B' N' : Nat} {a b : Expr O Γ .nat}
    (ha : UEOK w enc cap B N a Ba N') (hb : UEOK w enc cap B N b Bb Nb) :
    UEOK w enc cap B N (.sub a b) B' N' := fun ρ hρ =>
  let ⟨fa, sa⟩ := ha ρ hρ; let ⟨fb, _⟩ := hb ρ hρ
  ⟨⟨fa, fb⟩, Nat.le_trans (Nat.sub_le _ _) sa⟩

theorem ueok_mulK {Γ : List (Ty S)} {B N Ba Na B' N' : Nat} (k : Nat) {a : Expr O Γ .nat}
    (hfk : MainSecurity.Fits w k) (ha : UEOK w enc cap B N a Ba Na)
    (hf : MainSecurity.Fits w (k * Na)) (hle : k * Na ≤ N') :
    UEOK w enc cap B N (.mulK k a) B' N' := fun ρ hρ =>
  let ⟨fa, sa⟩ := ha ρ hρ
  ⟨⟨hfk, fa, Nat.lt_of_le_of_lt (Nat.mul_le_mul_left k sa) hf⟩,
   Nat.le_trans (Nat.mul_le_mul_left k sa) hle⟩

theorem ueok_divK {Γ : List (Ty S)} {B N Ba B' N' : Nat} (k : Nat) {a : Expr O Γ .nat}
    (hfk : MainSecurity.Fits w k) (ha : UEOK w enc cap B N a Ba N') :
    UEOK w enc cap B N (.divK k a) B' N' := fun ρ hρ =>
  let ⟨fa, sa⟩ := ha ρ hρ; ⟨⟨hfk, fa⟩, Nat.le_trans (Nat.div_le_self _ _) sa⟩

theorem ueok_modK {Γ : List (Ty S)} {B N Ba B' N' : Nat} (k : Nat) {a : Expr O Γ .nat}
    (hfk : MainSecurity.Fits w k) (ha : UEOK w enc cap B N a Ba N') :
    UEOK w enc cap B N (.modK k a) B' N' := fun ρ hρ =>
  let ⟨fa, sa⟩ := ha ρ hρ; ⟨⟨hfk, fa⟩, Nat.le_trans (Nat.mod_le _ _) sa⟩

theorem ueok_lt {Γ : List (Ty S)} {B N Ba Na Bb Nb B' N' : Nat} {a b : Expr O Γ .nat}
    (ha : UEOK w enc cap B N a Ba Na) (hb : UEOK w enc cap B N b Bb Nb) :
    UEOK w enc cap B N (.lt a b) B' N' := fun ρ hρ =>
  ⟨⟨(ha ρ hρ).1, (hb ρ hρ).1⟩, trivial⟩

theorem ueok_eqN {Γ : List (Ty S)} {B N Ba Na Bb Nb B' N' : Nat} {a b : Expr O Γ .nat}
    (ha : UEOK w enc cap B N a Ba Na) (hb : UEOK w enc cap B N b Bb Nb) :
    UEOK w enc cap B N (.eqN a b) B' N' := fun ρ hρ =>
  ⟨⟨(ha ρ hρ).1, (hb ρ hρ).1⟩, trivial⟩

theorem ueok_and {Γ : List (Ty S)} {B N Ba Na Bb Nb B' N' : Nat} {a b : Expr O Γ .bool}
    (ha : UEOK w enc cap B N a Ba Na) (hb : UEOK w enc cap B N b Bb Nb) :
    UEOK w enc cap B N (.and a b) B' N' := fun ρ hρ =>
  ⟨⟨(ha ρ hρ).1, (hb ρ hρ).1⟩, trivial⟩

theorem ueok_not {Γ : List (Ty S)} {B N Ba Na B' N' : Nat} {a : Expr O Γ .bool}
    (ha : UEOK w enc cap B N a Ba Na) :
    UEOK w enc cap B N (.not a) B' N' := fun ρ hρ => ⟨(ha ρ hρ).1, trivial⟩

theorem ueok_ite {Γ : List (Ty S)} {t : Ty S} {B N Bc Nc B' N' : Nat}
    {c : Expr O Γ .bool} {a b : Expr O Γ t}
    (hc : UEOK w enc cap B N c Bc Nc) (ha : UEOK w enc cap B N a B' N')
    (hb : UEOK w enc cap B N b B' N') : UEOK w enc cap B N (.ite c a b) B' N' := fun ρ hρ => by
  obtain ⟨fc, _⟩ := hc ρ hρ; obtain ⟨fa, sa⟩ := ha ρ hρ; obtain ⟨fb, sb⟩ := hb ρ hρ
  refine ⟨⟨fc, by split <;> assumption⟩, ?_⟩
  simp only [Expr.eval]; split <;> assumption

theorem ueok_pair {Γ : List (Ty S)} {t u : Ty S} {B N B' N' : Nat}
    {a : Expr O Γ t} {b : Expr O Γ u}
    (ha : UEOK w enc cap B N a B' N') (hb : UEOK w enc cap B N b B' N') :
    UEOK w enc cap B N (.pair a b) B' N' := fun ρ hρ =>
  let ⟨fa, sa⟩ := ha ρ hρ; let ⟨fb, sb⟩ := hb ρ hρ; ⟨⟨fa, fb⟩, sa, sb⟩

theorem ueok_fst {Γ : List (Ty S)} {t u : Ty S} {B N B' N' : Nat} {a : Expr O Γ (.prod t u)}
    (ha : UEOK w enc cap B N a B' N') : UEOK w enc cap B N (.fst a) B' N' := fun ρ hρ =>
  let ⟨fa, sa⟩ := ha ρ hρ; ⟨fa, sa.1⟩

theorem ueok_snd {Γ : List (Ty S)} {t u : Ty S} {B N B' N' : Nat} {a : Expr O Γ (.prod t u)}
    (ha : UEOK w enc cap B N a B' N') : UEOK w enc cap B N (.snd a) B' N' := fun ρ hρ =>
  let ⟨fa, sa⟩ := ha ρ hρ; ⟨fa, sa.2⟩

theorem ueok_inl {Γ : List (Ty S)} {t u : Ty S} {B N B' N' : Nat} {a : Expr O Γ t}
    (ha : UEOK w enc cap B N a B' N') : UEOK w enc cap B N (.inl (u := u) a) B' N' :=
  fun ρ hρ => ha ρ hρ

theorem ueok_inr {Γ : List (Ty S)} {t u : Ty S} {B N B' N' : Nat} {a : Expr O Γ u}
    (ha : UEOK w enc cap B N a B' N') : UEOK w enc cap B N (.inr (t := t) a) B' N' :=
  fun ρ hρ => ha ρ hρ

theorem ueok_none {Γ : List (Ty S)} {t : Ty S} {B N B' N' : Nat} :
    UEOK (O := O) w enc cap B N (.none : Expr O Γ (.opt t)) B' N' := fun _ _ => ⟨trivial, trivial⟩

theorem ueok_some {Γ : List (Ty S)} {t : Ty S} {B N B' N' : Nat} {a : Expr O Γ t}
    (ha : UEOK w enc cap B N a B' N') : UEOK w enc cap B N (.some a) B' N' := fun ρ hρ => ha ρ hρ

theorem ueok_caseOpt_same {Γ : List (Ty S)} {t u : Ty S} {B N B' N' : Nat}
    {e : Expr O Γ (.opt t)} {n : Expr O Γ u} {s : Expr O (t :: Γ) u}
    (he : UEOK w enc cap B N e B N) (hn : UEOK w enc cap B N n B' N')
    (hs : UEOK w enc cap B N s B' N') : UEOK w enc cap B N (.caseOpt e n s) B' N' := fun ρ hρ => by
  obtain ⟨fe, se⟩ := he ρ hρ
  refine ⟨⟨fe, ?_⟩, ?_⟩ <;> (try simp only [Expr.eval]) <;> rcases hx : e.eval ρ with _ | x
  · exact (hn ρ hρ).1
  · rw [hx] at se; exact (hs (.cons x ρ) ⟨se, hρ⟩).1
  · exact (hn ρ hρ).2
  · rw [hx] at se; exact (hs (.cons x ρ) ⟨se, hρ⟩).2

theorem ueok_caseOpt (hm : ∀ b B B', B ≤ B' → cap b B ≤ cap b B')
    {Γ : List (Ty S)} {t u : Ty S} {B N B₁ N₁ B' N' : Nat}
    {e : Expr O Γ (.opt t)} {n : Expr O Γ u} {s : Expr O (t :: Γ) u}
    (hB : B ≤ B₁) (hN : N ≤ N₁) (he : UEOK w enc cap B N e B₁ N₁)
    (hn : UEOK w enc cap B N n B' N') (hs : UEOK w enc cap B₁ N₁ s B' N') :
    UEOK w enc cap B N (.caseOpt e n s) B' N' := fun ρ hρ => by
  obtain ⟨fe, se⟩ := he ρ hρ
  have hρ₁ := uEnvSat_mono hm hB hN hρ
  refine ⟨⟨fe, ?_⟩, ?_⟩ <;> (try simp only [Expr.eval]) <;> rcases hx : e.eval ρ with _ | x
  · exact (hn ρ hρ).1
  · rw [hx] at se; exact (hs (.cons x ρ) ⟨se, hρ₁⟩).1
  · exact (hn ρ hρ).2
  · rw [hx] at se; exact (hs (.cons x ρ) ⟨se, hρ₁⟩).2

theorem ueok_caseSum_same {Γ : List (Ty S)} {t u v : Ty S} {B N B' N' : Nat}
    {e : Expr O Γ (.sum t u)} {l : Expr O (t :: Γ) v} {r : Expr O (u :: Γ) v}
    (he : UEOK w enc cap B N e B N) (hl : UEOK w enc cap B N l B' N')
    (hr : UEOK w enc cap B N r B' N') : UEOK w enc cap B N (.caseSum e l r) B' N' := fun ρ hρ => by
  obtain ⟨fe, se⟩ := he ρ hρ
  refine ⟨⟨fe, ?_⟩, ?_⟩ <;> (try simp only [Expr.eval]) <;> rcases hx : e.eval ρ with x | x <;> rw [hx] at se
  · exact (hl (.cons x ρ) ⟨se, hρ⟩).1
  · exact (hr (.cons x ρ) ⟨se, hρ⟩).1
  · exact (hl (.cons x ρ) ⟨se, hρ⟩).2
  · exact (hr (.cons x ρ) ⟨se, hρ⟩).2

theorem ueok_caseSum (hm : ∀ b B B', B ≤ B' → cap b B ≤ cap b B')
    {Γ : List (Ty S)} {t u v : Ty S} {B N B₁ N₁ B' N' : Nat}
    {e : Expr O Γ (.sum t u)} {l : Expr O (t :: Γ) v} {r : Expr O (u :: Γ) v}
    (hB : B ≤ B₁) (hN : N ≤ N₁) (he : UEOK w enc cap B N e B₁ N₁)
    (hl : UEOK w enc cap B₁ N₁ l B' N') (hr : UEOK w enc cap B₁ N₁ r B' N') :
    UEOK w enc cap B N (.caseSum e l r) B' N' := fun ρ hρ => by
  obtain ⟨fe, se⟩ := he ρ hρ
  have hρ₁ := uEnvSat_mono hm hB hN hρ
  refine ⟨⟨fe, ?_⟩, ?_⟩ <;> (try simp only [Expr.eval]) <;> rcases hx : e.eval ρ with x | x <;> rw [hx] at se
  · exact (hl (.cons x ρ) ⟨se, hρ₁⟩).1
  · exact (hr (.cons x ρ) ⟨se, hρ₁⟩).1
  · exact (hl (.cons x ρ) ⟨se, hρ₁⟩).2
  · exact (hr (.cons x ρ) ⟨se, hρ₁⟩).2

theorem ueok_letE_same {Γ : List (Ty S)} {a t : Ty S} {B N B' N' : Nat}
    {e : Expr O Γ a} {b : Expr O (a :: Γ) t}
    (he : UEOK w enc cap B N e B N) (hb : UEOK w enc cap B N b B' N') :
    UEOK w enc cap B N (.letE e b) B' N' := fun ρ hρ =>
  let ⟨fe, se⟩ := he ρ hρ; let ⟨fb, sb⟩ := hb (.cons (e.eval ρ) ρ) ⟨se, hρ⟩; ⟨⟨fe, fb⟩, sb⟩

theorem ueok_letE (hm : ∀ b B B', B ≤ B' → cap b B ≤ cap b B')
    {Γ : List (Ty S)} {a t : Ty S} {B N B₁ N₁ B' N' : Nat}
    {e : Expr O Γ a} {b : Expr O (a :: Γ) t}
    (hB : B ≤ B₁) (hN : N ≤ N₁) (he : UEOK w enc cap B N e B₁ N₁)
    (hb : UEOK w enc cap B₁ N₁ b B' N') :
    UEOK w enc cap B N (.letE e b) B' N' := fun ρ hρ =>
  let ⟨fe, se⟩ := he ρ hρ
  let ⟨fb, sb⟩ := hb (.cons (e.eval ρ) ρ) ⟨se, uEnvSat_mono hm hB hN hρ⟩
  ⟨⟨fe, fb⟩, sb⟩

theorem ueok_op (H : OpHooks O) (hH : H.Sound enc)
    {Γ : List (Ty S)} {B N Ba Na B' N' : Nat} (o : O.Op) {a : Expr O Γ (O.dom o)}
    (ha : UEOK w enc cap B N a Ba Na)
    (hcap : Caps w (O.cod o) (H.opShp o (Shp.unif cap Ba Na (O.dom o))))
    (hio : MainSecurity.Fits w (opFitsK * w * (H.opIo o (Shp.unif cap Ba Na (O.dom o)) + 1)))
    (hle : Shp.Le (O.cod o) (H.opShp o (Shp.unif cap Ba Na (O.dom o))) (Shp.unif cap B' N' (O.cod o))) :
    UEOK w enc cap B N (.op o a) B' N' := fun ρ hρ =>
  let ⟨fa, sa⟩ := ha ρ hρ
  let ⟨so, hio'⟩ := hH o _ _ sa
  ⟨⟨fa, valFitsW_of_sat enc w _ _ _ hcap so,
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_right hio' 1)) hio⟩,
   sat_mono enc _ _ _ _ hle so⟩

theorem ueok_nil {Γ : List (Ty S)} {t : Ty S} {B N B' N' : Nat} :
    UEOK (O := O) w enc cap B N (.nil : Expr O Γ (.list t)) B' N' :=
  fun _ _ => ⟨trivial, Nat.zero_le _, fun _ h => absurd h List.not_mem_nil⟩

theorem ueok_cons {Γ : List (Ty S)} {t : Ty S} {B N B' Nl N' : Nat}
    {x : Expr O Γ t} {l : Expr O Γ (.list t)}
    (hx : UEOK w enc cap B N x B' N') (hl : UEOK w enc cap B N l B' Nl)
    (hf : MainSecurity.Fits w (Nl + 1)) (hle : Nl + 1 ≤ N') (hm : ∀ b B B', B ≤ B' → cap b B ≤ cap b B')
    (hNl : Nl ≤ N') : UEOK w enc cap B N (.cons x l) B' N' := fun ρ hρ =>
  let ⟨fx, sx⟩ := hx ρ hρ; let ⟨fl, sl⟩ := hl ρ hρ
  ⟨⟨fx, fl, Nat.lt_of_le_of_lt (Nat.add_le_add_right sl.1 1) hf⟩,
   Nat.le_trans (Nat.add_le_add_right sl.1 1) hle,
   fun y hy => (List.mem_cons.1 hy).elim (fun h => h ▸ sx)
     (fun hy => sat_mono enc t _ _ y (unif_mono cap hm (Nat.le_refl B') hNl t) (sl.2 y hy))⟩

theorem ueok_len {Γ : List (Ty S)} {t : Ty S} {B N Bl B' N' : Nat} {l : Expr O Γ (.list t)}
    (hl : UEOK w enc cap B N l Bl N') : UEOK w enc cap B N (.len l) B' N' := fun ρ hρ =>
  let ⟨fl, sl⟩ := hl ρ hρ; ⟨fl, sl.1⟩

theorem ueok_take {Γ : List (Ty S)} {t : Ty S} {B N Bn Nn B' N' : Nat}
    {n : Expr O Γ .nat} {l : Expr O Γ (.list t)}
    (hn : UEOK w enc cap B N n Bn Nn) (hl : UEOK w enc cap B N l B' N') :
    UEOK w enc cap B N (.take n l) B' N' := fun ρ hρ =>
  let ⟨fn, _⟩ := hn ρ hρ; let ⟨fl, sl⟩ := hl ρ hρ
  ⟨⟨fn, fl⟩, Nat.le_trans (by simp only [Expr.eval, List.length_take]; exact Nat.min_le_right _ _) sl.1,
   fun y hy => sl.2 y (List.mem_of_mem_take hy)⟩

theorem ueok_appendL {Γ : List (Ty S)} {t : Ty S} {B N Na Nb B' N' : Nat} (K : Nat)
    {a b : Expr O Γ (.list t)} (hK : MainSecurity.Fits w K)
    (ha : UEOK w enc cap B N a B' Na) (hb : UEOK w enc cap B N b B' Nb)
    (hm : ∀ b B B', B ≤ B' → cap b B ≤ cap b B')
    (hNa : Na ≤ N') (hNb : Nb ≤ N') (hlen : min K (Na + Nb) ≤ N') :
    UEOK w enc cap B N (.appendL K a b) B' N' := fun ρ hρ =>
  let ⟨fa, sa⟩ := ha ρ hρ; let ⟨fb, sb⟩ := hb ρ hρ
  ⟨⟨hK, fa, fb⟩,
   Nat.le_trans (by simp only [Expr.eval, List.length_take, List.length_append]
                    exact min_le_min le_rfl (Nat.add_le_add sa.1 sb.1)) hlen,
   fun y hy => (List.mem_append.1 (List.mem_of_mem_take hy)).elim
     (fun h => sat_mono enc t _ _ y (unif_mono cap hm (Nat.le_refl B') hNa t) (sa.2 y h))
     (fun h => sat_mono enc t _ _ y (unif_mono cap hm (Nat.le_refl B') hNb t) (sb.2 y h))⟩

theorem ueok_findB_same {Γ : List (Ty S)} {t : Ty S} {B N Bp Np : Nat} (K : Nat)
    {l : Expr O Γ (.list t)} {p : Expr O (t :: Γ) .bool}
    (hK : MainSecurity.Fits w K) (hl : UEOK w enc cap B N l B N)
    (hp : UEOK w enc cap B N p Bp Np) : UEOK w enc cap B N (.findB K l p) B N := fun ρ hρ => by
  obtain ⟨fl, sl⟩ := hl ρ hρ
  refine ⟨⟨hK, fl, fun x hx => (hp (.cons x ρ) ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩).1⟩, ?_⟩
  simp only [Expr.eval]; rcases hf : ((l.eval ρ).take K).find? (fun x => p.eval (.cons x ρ)) with _ | v
  · trivial
  · exact sl.2 v (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))

theorem ueok_findB (hm : ∀ b B B', B ≤ B' → cap b B ≤ cap b B')
    {Γ : List (Ty S)} {t : Ty S} {B N B₁ N₁ Bp Np : Nat} (K : Nat)
    {l : Expr O Γ (.list t)} {p : Expr O (t :: Γ) .bool}
    (hB : B ≤ B₁) (hN : N ≤ N₁) (hK : MainSecurity.Fits w K)
    (hl : UEOK w enc cap B N l B₁ N₁) (hp : UEOK w enc cap B₁ N₁ p Bp Np) :
    UEOK w enc cap B N (.findB K l p) B₁ N₁ := fun ρ hρ => by
  obtain ⟨fl, sl⟩ := hl ρ hρ
  have hρ₁ := uEnvSat_mono hm hB hN hρ
  refine ⟨⟨hK, fl, fun x hx => (hp (.cons x ρ) ⟨sl.2 x (List.mem_of_mem_take hx), hρ₁⟩).1⟩, ?_⟩
  simp only [Expr.eval]; rcases hf : ((l.eval ρ).take K).find? (fun x => p.eval (.cons x ρ)) with _ | v
  · trivial
  · exact sl.2 v (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))

theorem ueok_anyB_same {Γ : List (Ty S)} {t : Ty S} {B N Bp Np B' N' : Nat} (K : Nat)
    {l : Expr O Γ (.list t)} {p : Expr O (t :: Γ) .bool}
    (hK : MainSecurity.Fits w K) (hl : UEOK w enc cap B N l B N)
    (hp : UEOK w enc cap B N p Bp Np) : UEOK w enc cap B N (.anyB K l p) B' N' := fun ρ hρ =>
  let ⟨fl, sl⟩ := hl ρ hρ
  ⟨⟨hK, fl, fun x hx => (hp (.cons x ρ) ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩).1⟩, trivial⟩

theorem ueok_anyB (hm : ∀ b B B', B ≤ B' → cap b B ≤ cap b B')
    {Γ : List (Ty S)} {t : Ty S} {B N B₁ N₁ Bp Np B' N' : Nat} (K : Nat)
    {l : Expr O Γ (.list t)} {p : Expr O (t :: Γ) .bool}
    (hB : B ≤ B₁) (hN : N ≤ N₁) (hK : MainSecurity.Fits w K)
    (hl : UEOK w enc cap B N l B₁ N₁) (hp : UEOK w enc cap B₁ N₁ p Bp Np) :
    UEOK w enc cap B N (.anyB K l p) B' N' := fun ρ hρ =>
  let ⟨fl, sl⟩ := hl ρ hρ
  let hρ₁ := uEnvSat_mono hm hB hN hρ
  ⟨⟨hK, fl, fun x hx => (hp (.cons x ρ) ⟨sl.2 x (List.mem_of_mem_take hx), hρ₁⟩).1⟩, trivial⟩

theorem ueok_mapB_same {Γ : List (Ty S)} {t u : Ty S} {B N B' N' : Nat} (K : Nat)
    {l : Expr O Γ (.list t)} {f : Expr O (t :: Γ) u}
    (hK : MainSecurity.Fits w K) (hl : UEOK w enc cap B N l B N)
    (hf : UEOK w enc cap B N f B' N') (hlen : N ≤ N') :
    UEOK w enc cap B N (.mapB K l f) B' N' := fun ρ hρ => by
  obtain ⟨fl, sl⟩ := hl ρ hρ
  have hf' := fun x (hx : x ∈ (l.eval ρ).take K) => hf (.cons x ρ) ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩
  refine ⟨⟨hK, fl, fun x hx => (hf' x hx).1⟩,
    Nat.le_trans (by simp only [Expr.eval, List.length_map, List.length_take]; exact Nat.le_trans (Nat.min_le_right _ _) sl.1) hlen,
    fun y hy => by simp only [Expr.eval, List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy; exact (hf' x hx).2⟩

theorem ueok_mapB (hm : ∀ b B B', B ≤ B' → cap b B ≤ cap b B')
    {Γ : List (Ty S)} {t u : Ty S} {B N B₁ N₁ B' N' : Nat} (K : Nat)
    {l : Expr O Γ (.list t)} {f : Expr O (t :: Γ) u}
    (hB : B ≤ B₁) (hN : N ≤ N₁) (hK : MainSecurity.Fits w K)
    (hl : UEOK w enc cap B N l B₁ N₁) (hf : UEOK w enc cap B₁ N₁ f B' N')
    (hlen : N₁ ≤ N') : UEOK w enc cap B N (.mapB K l f) B' N' := fun ρ hρ => by
  obtain ⟨fl, sl⟩ := hl ρ hρ
  have hρ₁ := uEnvSat_mono hm hB hN hρ
  have hf' := fun x (hx : x ∈ (l.eval ρ).take K) => hf (.cons x ρ) ⟨sl.2 x (List.mem_of_mem_take hx), hρ₁⟩
  refine ⟨⟨hK, fl, fun x hx => (hf' x hx).1⟩,
    Nat.le_trans (by simp only [Expr.eval, List.length_map, List.length_take]; exact Nat.le_trans (Nat.min_le_right _ _) sl.1) hlen,
    fun y hy => by simp only [Expr.eval, List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy; exact (hf' x hx).2⟩

theorem ueok_tconst {Γ : List (Ty S)} {t : Ty S} {B N B' N' : Nat} {a : Expr O Γ t}
    (ha : UEOK w enc cap B N a B' N') : UEOK w enc cap B N (.tconst a) B' N' := fun ρ hρ =>
  let ⟨fa, sa⟩ := ha ρ hρ; ⟨fa, fun _ => sa⟩

theorem ueok_tget {Γ : List (Ty S)} {t : Ty S} {B N Bi Ni B' N' : Nat}
    {m : Expr O Γ (.tbl t)} {i : Expr O Γ .nat}
    (hm_e : UEOK w enc cap B N m B' N') (hi : UEOK w enc cap B N i Bi Ni) :
    UEOK w enc cap B N (.tget m i) B' N' := fun ρ hρ =>
  let ⟨fm, sm⟩ := hm_e ρ hρ; ⟨⟨fm, (hi ρ hρ).1⟩, sm _⟩

theorem ueok_tset {Γ : List (Ty S)} {t : Ty S} {B N Bi Ni B' N' : Nat}
    {m : Expr O Γ (.tbl t)} {i : Expr O Γ .nat} {a : Expr O Γ t}
    (hm_e : UEOK w enc cap B N m B' N') (hi : UEOK w enc cap B N i Bi Ni)
    (ha : UEOK w enc cap B N a B' N') : UEOK w enc cap B N (.tset m i a) B' N' := fun ρ hρ => by
  obtain ⟨fm, sm⟩ := hm_e ρ hρ; obtain ⟨fa, sa⟩ := ha ρ hρ
  refine ⟨⟨fm, (hi ρ hρ).1, fa⟩, fun j => ?_⟩
  simp only [Expr.eval]; split <;> [exact sa; exact sm j]

private def envOfRen {Γ Δ : List (Ty S)} (ξ : ∀ {a}, Var Γ a → Var Δ a) (ρ' : Env Δ) :
    {Γ' : List (Ty S)} → (∀ {a}, Var Γ' a → Var Δ a) → Env Γ'
  | [], _ => .nil
  | _ :: _, f => .cons (ρ'.get (f .zero)) (envOfRen ξ ρ' (fun v => f (.succ v)))

private theorem envOfRen_get {Γ Δ : List (Ty S)} (ξ : ∀ {a}, Var Γ a → Var Δ a) (ρ' : Env Δ) :
    ∀ {Γ' : List (Ty S)} (f : ∀ {a}, Var Γ' a → Var Δ a) {a : Ty S} (v : Var Γ' a),
      (envOfRen ξ ρ' f).get v = ρ'.get (f v)
  | _ :: _, _, _, .zero => rfl
  | _ :: _, f, _, .succ v => envOfRen_get ξ ρ' (fun v => f (.succ v)) v

private theorem uEnvSat_envOfRen {Γ Δ : List (Ty S)} {B N : Nat}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) {ρ' : Env Δ} (hρ' : UEnvSat enc cap B N ρ') :
    ∀ {Γ' : List (Ty S)} (f : ∀ {a}, Var Γ' a → Var Δ a),
      UEnvSat enc cap B N (envOfRen ξ ρ' f)
  | [], _ => trivial
  | _ :: _, f => ⟨uEnvSat_get (f .zero) hρ', uEnvSat_envOfRen ξ hρ' (fun v => f (.succ v))⟩

theorem ueok_rename {Γ Δ : List (Ty S)} {t : Ty S} {B N B' N' : Nat}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) {e : Expr O Γ t}
    (h : UEOK w enc cap B N e B' N') : UEOK w enc cap B N (exprRename ξ e) B' N' := fun ρ' hρ' => by
  let ρ := envOfRen ξ ρ' ξ
  have hget : ∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v := fun v => (envOfRen_get ξ ρ' ξ v).symm
  rw [exprFitsW_rename w enc e ξ ρ ρ' hget, exprRename_eval e ξ ρ ρ' hget]
  exact h ρ (uEnvSat_envOfRen ξ hρ' ξ)

/-! ### `USOK` structural rules -/

theorem usok_ret {Γ : List (Ty S)} {t : Ty S} {B N B' N' : Nat} {e : Expr O Γ t}
    (he : UEOK w enc cap B N e B' N') : USOK w enc A cap B N (.ret e) B' N' := fun ρ hρ =>
  let ⟨fe, se⟩ := he ρ hρ; ⟨fe, fun _ hy => (mem_gsupp_pure hy) ▸ se⟩

theorem usok_bind_same {Γ : List (Ty S)} {a t : Ty S} {B N B' N' : Nat}
    {c : Comp O I Γ a} {k : Comp O I (a :: Γ) t}
    (hc : USOK w enc A cap B N c B N) (hcap : Caps w a (Shp.unif cap B N a))
    (hk : USOK w enc A cap B N k B' N') : USOK w enc A cap B N (.bind c k) B' N' := fun ρ hρ => by
  obtain ⟨fc, sc⟩ := hc ρ hρ
  refine ⟨⟨fc, fun x hx => ⟨valFitsW_of_sat enc w _ _ _ hcap (sc x hx), (hk (.cons x ρ) ⟨sc x hx, hρ⟩).1⟩⟩,
    fun y hy => let ⟨x, hx, hy⟩ := mem_gsupp_bind hy; (hk (.cons x ρ) ⟨sc x hx, hρ⟩).2 y hy⟩

theorem usok_bind (hm : ∀ b B B', B ≤ B' → cap b B ≤ cap b B')
    {Γ : List (Ty S)} {a t : Ty S} {B N B₁ N₁ B' N' : Nat}
    {c : Comp O I Γ a} {k : Comp O I (a :: Γ) t}
    (hB : B ≤ B₁) (hN : N ≤ N₁) (hc : USOK w enc A cap B N c B₁ N₁)
    (hcap : Caps w a (Shp.unif cap B₁ N₁ a)) (hk : USOK w enc A cap B₁ N₁ k B' N') :
    USOK w enc A cap B N (.bind c k) B' N' := fun ρ hρ => by
  obtain ⟨fc, sc⟩ := hc ρ hρ
  have hρ₁ := uEnvSat_mono hm hB hN hρ
  refine ⟨⟨fc, fun x hx => ⟨valFitsW_of_sat enc w _ _ _ hcap (sc x hx), (hk (.cons x ρ) ⟨sc x hx, hρ₁⟩).1⟩⟩,
    fun y hy => let ⟨x, hx, hy⟩ := mem_gsupp_bind hy; (hk (.cons x ρ) ⟨sc x hx, hρ₁⟩).2 y hy⟩

theorem usok_ite {Γ : List (Ty S)} {t : Ty S} {B N Bb Nb B' N' : Nat}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t}
    (hb : UEOK w enc cap B N b Bb Nb) (hc : USOK w enc A cap B N c B' N')
    (hd : USOK w enc A cap B N d B' N') : USOK w enc A cap B N (.ite b c d) B' N' := fun ρ hρ => by
  obtain ⟨fb, _⟩ := hb ρ hρ
  refine ⟨⟨fb, by split <;> [exact (hc ρ hρ).1; exact (hd ρ hρ).1]⟩, fun y hy => ?_⟩
  simp only [wireEval] at hy; split at hy <;> [exact (hc ρ hρ).2 y hy; exact (hd ρ hρ).2 y hy]

theorem usok_caseOpt_same {Γ : List (Ty S)} {a t : Ty S} {B N B' N' : Nat}
    {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    (he : UEOK w enc cap B N e B N) (hn : USOK w enc A cap B N n B' N')
    (hs : USOK w enc A cap B N s B' N') : USOK w enc A cap B N (.caseOpt e n s) B' N' := fun ρ hρ => by
  obtain ⟨fe, se⟩ := he ρ hρ
  refine ⟨⟨fe, ?_⟩, fun y hy => ?_⟩
  · rcases hx : e.eval ρ with _ | x
    · exact (hn ρ hρ).1
    · rw [hx] at se; exact (hs (.cons x ρ) ⟨se, hρ⟩).1
  · simp only [wireEval] at hy; rcases hx : e.eval ρ with _ | x
    · rw [hx] at hy; exact (hn ρ hρ).2 y hy
    · rw [hx] at se hy; exact (hs (.cons x ρ) ⟨se, hρ⟩).2 y hy

theorem usok_caseOpt (hm : ∀ b B B', B ≤ B' → cap b B ≤ cap b B')
    {Γ : List (Ty S)} {a t : Ty S} {B N B₁ N₁ B' N' : Nat}
    {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    (hB : B ≤ B₁) (hN : N ≤ N₁) (he : UEOK w enc cap B N e B₁ N₁)
    (hn : USOK w enc A cap B N n B' N') (hs : USOK w enc A cap B₁ N₁ s B' N') :
    USOK w enc A cap B N (.caseOpt e n s) B' N' := fun ρ hρ => by
  obtain ⟨fe, se⟩ := he ρ hρ
  have hρ₁ := uEnvSat_mono hm hB hN hρ
  refine ⟨⟨fe, ?_⟩, fun y hy => ?_⟩
  · rcases hx : e.eval ρ with _ | x
    · exact (hn ρ hρ).1
    · rw [hx] at se; exact (hs (.cons x ρ) ⟨se, hρ₁⟩).1
  · simp only [wireEval] at hy; rcases hx : e.eval ρ with _ | x
    · rw [hx] at hy; exact (hn ρ hρ).2 y hy
    · rw [hx] at se hy; exact (hs (.cons x ρ) ⟨se, hρ₁⟩).2 y hy

theorem usok_caseSum_same {Γ : List (Ty S)} {a b t : Ty S} {B N B' N' : Nat}
    {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    (he : UEOK w enc cap B N e B N) (hl : USOK w enc A cap B N l B' N')
    (hr : USOK w enc A cap B N r B' N') : USOK w enc A cap B N (.caseSum e l r) B' N' := fun ρ hρ => by
  obtain ⟨fe, se⟩ := he ρ hρ
  refine ⟨⟨fe, ?_⟩, fun y hy => ?_⟩
  · rcases hx : e.eval ρ with x | x <;> rw [hx] at se
    · exact (hl (.cons x ρ) ⟨se, hρ⟩).1
    · exact (hr (.cons x ρ) ⟨se, hρ⟩).1
  · simp only [wireEval] at hy; rcases hx : e.eval ρ with x | x <;> rw [hx] at se hy
    · exact (hl (.cons x ρ) ⟨se, hρ⟩).2 y hy
    · exact (hr (.cons x ρ) ⟨se, hρ⟩).2 y hy

theorem usok_caseSum (hm : ∀ b B B', B ≤ B' → cap b B ≤ cap b B')
    {Γ : List (Ty S)} {a b t : Ty S} {B N B₁ N₁ B' N' : Nat}
    {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    (hB : B ≤ B₁) (hN : N ≤ N₁) (he : UEOK w enc cap B N e B₁ N₁)
    (hl : USOK w enc A cap B₁ N₁ l B' N') (hr : USOK w enc A cap B₁ N₁ r B' N') :
    USOK w enc A cap B N (.caseSum e l r) B' N' := fun ρ hρ => by
  obtain ⟨fe, se⟩ := he ρ hρ
  have hρ₁ := uEnvSat_mono hm hB hN hρ
  refine ⟨⟨fe, ?_⟩, fun y hy => ?_⟩
  · rcases hx : e.eval ρ with x | x <;> rw [hx] at se
    · exact (hl (.cons x ρ) ⟨se, hρ₁⟩).1
    · exact (hr (.cons x ρ) ⟨se, hρ₁⟩).1
  · simp only [wireEval] at hy; rcases hx : e.eval ρ with x | x <;> rw [hx] at se hy
    · exact (hl (.cons x ρ) ⟨se, hρ₁⟩).2 y hy
    · exact (hr (.cons x ρ) ⟨se, hρ₁⟩).2 y hy

theorem usok_sample (G : IfHooks I) (hS : G.SmpSound enc)
    {Γ : List (Ty S)} {B N Be Ne B' N' : Nat} (s : I.smp.Samp) {e : Expr O Γ (I.smp.sDom s)}
    (he : UEOK w enc cap B N e Be Ne)
    (hcap : Caps w (I.smp.sTy s) (G.smpShp s (Shp.unif cap Be Ne (I.smp.sDom s))))
    (hle : Shp.Le (I.smp.sTy s) (G.smpShp s (Shp.unif cap Be Ne (I.smp.sDom s)))
      (Shp.unif cap B' N' (I.smp.sTy s))) :
    USOK w enc A cap B N (.sample s e) B' N' := fun ρ hρ =>
  let ⟨fe, se⟩ := he ρ hρ
  ⟨⟨fe, fun x hx => valFitsW_of_sat enc w _ _ _ hcap (hS s _ _ se x hx)⟩,
   fun y hy => sat_mono enc _ _ _ y hle (hS s _ _ se y (gsupp_coins_subset A _ hy))⟩

theorem usok_query (G : IfHooks I) (hA : G.AnsSound enc A)
    {Γ : List (Ty S)} {B N Be Ne B' N' : Nat} (g : I.Tag) {e : Expr O Γ (I.dom g)}
    (he : UEOK w enc cap B N e Be Ne)
    (hcap : Caps w (I.cod g) (G.ansShp g (Shp.unif cap Be Ne (I.dom g))))
    (hle : Shp.Le (I.cod g) (G.ansShp g (Shp.unif cap Be Ne (I.dom g)))
      (Shp.unif cap B' N' (I.cod g))) :
    USOK w enc A cap B N (.query g e) B' N' := fun ρ hρ =>
  let ⟨fe, se⟩ := he ρ hρ
  ⟨⟨fe, fun y hy => valFitsW_of_sat enc w _ _ _ hcap (hA g _ _ y se hy)⟩,
   fun y hy => sat_mono enc _ _ _ y hle (hA g _ _ y se (gsupp_query_inr_subset A g _ hy))⟩

theorem usok_findM_same {Γ : List (Ty S)} {a : Ty S} {B N Bp Np : Nat} (K : Nat)
    {l : Expr O Γ (.list a)} {p : Comp O I (a :: Γ) .bool}
    (hK : MainSecurity.Fits w K) (hl : UEOK w enc cap B N l B N)
    (hp : USOK w enc A cap B N p Bp Np) : USOK w enc A cap B N (.findM K l p) B N := fun ρ hρ => by
  obtain ⟨fl, sl⟩ := hl ρ hρ
  refine ⟨⟨hK, fl, fun x hx => (hp (.cons x ρ) ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩).1⟩, fun y hy => ?_⟩
  simp only [wireEval] at hy; rcases y with _ | v
  · trivial
  · exact sl.2 v (List.mem_of_mem_take (gsupp_findML_mem A _ _ v hy))

theorem usok_findM (hm : ∀ b B B', B ≤ B' → cap b B ≤ cap b B')
    {Γ : List (Ty S)} {a : Ty S} {B N B₁ N₁ Bp Np : Nat} (K : Nat)
    {l : Expr O Γ (.list a)} {p : Comp O I (a :: Γ) .bool}
    (hB : B ≤ B₁) (hN : N ≤ N₁) (hK : MainSecurity.Fits w K)
    (hl : UEOK w enc cap B N l B₁ N₁) (hp : USOK w enc A cap B₁ N₁ p Bp Np) :
    USOK w enc A cap B N (.findM K l p) B₁ N₁ := fun ρ hρ => by
  obtain ⟨fl, sl⟩ := hl ρ hρ
  have hρ₁ := uEnvSat_mono hm hB hN hρ
  refine ⟨⟨hK, fl, fun x hx => (hp (.cons x ρ) ⟨sl.2 x (List.mem_of_mem_take hx), hρ₁⟩).1⟩, fun y hy => ?_⟩
  simp only [wireEval] at hy; rcases y with _ | v
  · trivial
  · exact sl.2 v (List.mem_of_mem_take (gsupp_findML_mem A _ _ v hy))

theorem usok_anyM_same {Γ : List (Ty S)} {a : Ty S} {B N Bp Np B' N' : Nat} (K : Nat)
    {l : Expr O Γ (.list a)} {p : Comp O I (a :: Γ) .bool}
    (hK : MainSecurity.Fits w K) (hl : UEOK w enc cap B N l B N)
    (hp : USOK w enc A cap B N p Bp Np) : USOK w enc A cap B N (.anyM K l p) B' N' := fun ρ hρ =>
  let ⟨fl, sl⟩ := hl ρ hρ
  ⟨⟨hK, fl, fun x hx => (hp (.cons x ρ) ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩).1⟩, fun _ _ => trivial⟩

theorem usok_anyM (hm : ∀ b B B', B ≤ B' → cap b B ≤ cap b B')
    {Γ : List (Ty S)} {a : Ty S} {B N B₁ N₁ Bp Np B' N' : Nat} (K : Nat)
    {l : Expr O Γ (.list a)} {p : Comp O I (a :: Γ) .bool}
    (hB : B ≤ B₁) (hN : N ≤ N₁) (hK : MainSecurity.Fits w K)
    (hl : UEOK w enc cap B N l B₁ N₁) (hp : USOK w enc A cap B₁ N₁ p Bp Np) :
    USOK w enc A cap B N (.anyM K l p) B' N' := fun ρ hρ =>
  let ⟨fl, sl⟩ := hl ρ hρ
  let hρ₁ := uEnvSat_mono hm hB hN hρ
  ⟨⟨hK, fl, fun x hx => (hp (.cons x ρ) ⟨sl.2 x (List.mem_of_mem_take hx), hρ₁⟩).1⟩, fun _ _ => trivial⟩

theorem usok_mapM (hm : ∀ b B B', B ≤ B' → cap b B ≤ cap b B')
    {Γ : List (Ty S)} {a b : Ty S} {B N B₁ N₁ B' N' : Nat} (K : Nat)
    {l : Expr O Γ (.list a)} {f : Comp O I (a :: Γ) b}
    (hB : B ≤ B₁) (hN : N ≤ N₁) (hK : MainSecurity.Fits w K)
    (hl : UEOK w enc cap B N l B₁ N₁) (hf : USOK w enc A cap B₁ N₁ f B' N')
    (hlen : N₁ ≤ N') : USOK w enc A cap B N (.mapM K l f) B' N' := fun ρ hρ => by
  obtain ⟨fl, sl⟩ := hl ρ hρ
  have hρ₁ := uEnvSat_mono hm hB hN hρ
  have hf' := fun x (hx : x ∈ (l.eval ρ).take K) => hf (.cons x ρ) ⟨sl.2 x (List.mem_of_mem_take hx), hρ₁⟩
  refine ⟨⟨hK, fl, fun x hx => (hf' x hx).1⟩, fun y hy => ?_⟩
  simp only [wireEval] at hy; obtain ⟨hlen', hm'⟩ := gsupp_mapML_mem A _ _ y hy
  exact ⟨Nat.le_trans (by rw [hlen', List.length_take]; exact Nat.le_trans (Nat.min_le_right _ _) sl.1) hlen,
    fun z hz => let ⟨x, hx, hz⟩ := hm' z hz; (hf' x hx).2 z hz⟩

theorem usok_iter_step (hm : ∀ b B B', B ≤ B' → cap b B ≤ cap b B')
    {Γ : List (Ty S)} {t : Ty S} {B N B₀ N₀ : Nat} (M d : Nat)
    {n : Nat} {e : Expr O Γ t} {body : Comp O I (t :: Γ) t}
    (hn : MainSecurity.Fits w n) (hnM : n ≤ M)
    (he : UEOK w enc cap B N e B₀ N₀) (hB0 : B ≤ B₀) (hN0 : N ≤ N₀)
    (hb : ∀ o, o + d ≤ M * d →
      USOK w enc A cap (B₀ + o) (N₀ + o) body (B₀ + o + d) (N₀ + o + d))
    (hcap : Caps w t (Shp.unif cap (B₀ + M * d) (N₀ + M * d) t)) :
    USOK w enc A cap B N (.iter n e body) (B₀ + M * d) (N₀ + M * d) := fun ρ hρ => by
  obtain ⟨fe, se⟩ := he ρ hρ
  have hstep : ∀ j, j < n → ∀ a, Sat enc t (Shp.unif cap (B₀ + j * d) (N₀ + j * d) t) a →
      compFitsW w enc A body (.cons a ρ) ∧
        ∀ y ∈ gsupp I A (wireEval body (.cons a ρ)),
          Sat enc t (Shp.unif cap (B₀ + (j + 1) * d) (N₀ + (j + 1) * d) t) y := by
    intro j hj a ha
    have h1 : j * d + d ≤ M * d := by
      have : j + 1 ≤ M := Nat.le_trans hj hnM
      calc j * d + d = (j + 1) * d := (Nat.succ_mul j d).symm
        _ ≤ M * d := Nat.mul_le_mul_right d this
    have hρj := uEnvSat_mono hm (Nat.le_trans hB0 (Nat.le_add_right B₀ (j * d)))
      (Nat.le_trans hN0 (Nat.le_add_right N₀ (j * d))) hρ
    have hr := hb (j * d) h1 (.cons a ρ) ⟨ha, hρj⟩
    refine ⟨hr.1, fun y hy => ?_⟩
    have hEqB : B₀ + j * d + d = B₀ + (j + 1) * d := by rw [Nat.succ_mul, Nat.add_assoc]
    have hEqN : N₀ + j * d + d = N₀ + (j + 1) * d := by rw [Nat.succ_mul, Nat.add_assoc]
    simpa only [hEqB, hEqN] using hr.2 y hy
  have hinv : ∀ j ≤ n, ∀ y ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)),
      Sat enc t (Shp.unif cap (B₀ + j * d) (N₀ + j * d) t) y := fun j hj y hy => by
    have := gsupp_iterM_fits A (fun j a => j ≤ n → Sat enc t (Shp.unif cap (B₀ + j * d) (N₀ + j * d) t) a) 1
      (fun a => wireEval body (.cons a ρ))
      (fun j a ha y hy hj' => (hstep j (by omega) a (ha (by omega))).2 y hy)
      j 0 (e.eval ρ) (fun _ => by simpa using se) y hy
    simpa using this (by simpa using hj)
  refine ⟨⟨hn, fe, fun j hj a ha => ?_⟩, fun y hy => ?_⟩
  · have hsa := hinv j (Nat.le_of_lt hj) a ha
    have hle := unif_mono cap hm (Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.le_trans (Nat.le_of_lt hj) hnM)) B₀)
      (Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.le_trans (Nat.le_of_lt hj) hnM)) N₀) t
    exact ⟨valFitsW_of_sat enc w t _ a hcap (sat_mono enc t _ _ a hle hsa), (hstep j hj a hsa).1⟩
  · have hle := unif_mono cap hm (Nat.add_le_add_left (Nat.mul_le_mul_right d hnM) B₀)
      (Nat.add_le_add_left (Nat.mul_le_mul_right d hnM) N₀) t
    exact sat_mono enc t _ _ y hle (hinv n (Nat.le_refl n) y hy)

theorem usok_foldM_step (hm : ∀ b B B', B ≤ B' → cap b B ≤ cap b B')
    {Γ : List (Ty S)} {t u : Ty S} {B N B₀ N₀ : Nat} (M d : Nat)
    {K : Nat} {l : Expr O Γ (.list t)} {z : Expr O Γ u} {f : Comp O I (t :: u :: Γ) u}
    (hK : MainSecurity.Fits w K) (hKM : K ≤ M)
    (hl : UEOK w enc cap B N l B₀ N₀) (hz : UEOK w enc cap B N z B₀ N₀)
    (hB0 : B ≤ B₀) (hN0 : N ≤ N₀)
    (hb : ∀ o, o + d ≤ M * d →
      USOK w enc A cap (B₀ + o) (N₀ + o) f (B₀ + o + d) (N₀ + o + d))
    (hcap : Caps w u (Shp.unif cap (B₀ + M * d) (N₀ + M * d) u)) :
    USOK w enc A cap B N (.foldM K l z f) (B₀ + M * d) (N₀ + M * d) := fun ρ hρ => by
  obtain ⟨fl, sl⟩ := hl ρ hρ; obtain ⟨fz, sz⟩ := hz ρ hρ
  have hstep : ∀ j x acc, j < K → Sat enc t (Shp.unif cap B₀ N₀ t) x →
      Sat enc u (Shp.unif cap (B₀ + j * d) (N₀ + j * d) u) acc →
      compFitsW w enc A f (.cons x (.cons acc ρ)) ∧
        ∀ y ∈ gsupp I A (wireEval f (.cons x (.cons acc ρ))),
          Sat enc u (Shp.unif cap (B₀ + (j + 1) * d) (N₀ + (j + 1) * d) u) y := by
    intro j x acc hj hx hacc
    have h1 : j * d + d ≤ M * d := by
      calc j * d + d = (j + 1) * d := (Nat.succ_mul j d).symm
        _ ≤ M * d := Nat.mul_le_mul_right d (Nat.le_trans hj hKM)
    have hx' := sat_mono enc t _ _ x (unif_mono cap hm (Nat.le_add_right B₀ (j * d))
      (Nat.le_add_right N₀ (j * d)) t) hx
    have hρj := uEnvSat_mono hm (Nat.le_trans hB0 (Nat.le_add_right B₀ (j * d)))
      (Nat.le_trans hN0 (Nat.le_add_right N₀ (j * d))) hρ
    have hr := hb (j * d) h1 (.cons x (.cons acc ρ)) ⟨hx', hacc, hρj⟩
    refine ⟨hr.1, fun y hy => ?_⟩
    have hEqB : B₀ + j * d + d = B₀ + (j + 1) * d := by rw [Nat.succ_mul, Nat.add_assoc]
    have hEqN : N₀ + j * d + d = N₀ + (j + 1) * d := by rw [Nat.succ_mul, Nat.add_assoc]
    simpa only [hEqB, hEqN] using hr.2 y hy
  have hinv : ∀ xs, (∀ x ∈ xs, Sat enc t (Shp.unif cap B₀ N₀ t) x) → xs.length ≤ K →
      ∀ y ∈ gsupp I A (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) xs),
        Sat enc u (Shp.unif cap (B₀ + xs.length * d) (N₀ + xs.length * d) u) y := fun xs hxs hl' y hy => by
    have := gsupp_foldML_fits A (fun j b => j ≤ K → Sat enc u (Shp.unif cap (B₀ + j * d) (N₀ + j * d) u) b)
      (fun x => Sat enc t (Shp.unif cap B₀ N₀ t) x) 1
      (fun x acc => wireEval f (.cons x (.cons acc ρ)))
      (fun j x b hx hb' b' hb'' hj' => (hstep j x b (by omega) hx (hb' (by omega))).2 b' hb'')
      xs 0 (z.eval ρ) hxs (fun _ => by simpa using sz) y hy
    simpa using this (by simpa using hl')
  have hsl : ∀ j, ∀ v ∈ (l.eval ρ).take j, Sat enc t (Shp.unif cap B₀ N₀ t) v :=
    fun _ v hv => sl.2 v (List.mem_of_mem_take hv)
  refine ⟨⟨hK, fl, fz, fun j hj x hx acc hacc => ?_⟩, fun y hy => ?_⟩
  · have hjl : j < (l.eval ρ).length := by by_contra h; rw [List.getElem?_eq_none (by omega)] at hx; cases hx
    have hsa := hinv _ (hsl j) (by rw [List.length_take]; omega) acc hacc
    rw [List.length_take, Nat.min_eq_left (by omega)] at hsa
    have hle := unif_mono cap hm (Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.le_trans (Nat.le_of_lt hj) hKM)) B₀)
      (Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.le_trans (Nat.le_of_lt hj) hKM)) N₀) u
    exact ⟨valFitsW_of_sat enc w u _ acc hcap (sat_mono enc u _ _ acc hle hsa),
      (hstep j x acc hj (sl.2 x (List.mem_of_getElem? hx)) hsa).1⟩
  · simp only [wireEval] at hy
    have hlen : ((l.eval ρ).take K).length ≤ K := by rw [List.length_take]; exact Nat.min_le_left _ _
    have hle := unif_mono cap hm (Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.le_trans hlen hKM)) B₀)
      (Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.le_trans hlen hKM)) N₀) u
    exact sat_mono enc u _ _ y hle (hinv _ (hsl K) hlen y hy)

theorem usok_rename {Γ Δ : List (Ty S)} {t : Ty S} {B N B' N' : Nat}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) {c : Comp O I Γ t}
    (h : USOK w enc A cap B N c B' N') : USOK w enc A cap B N (compRename ξ c) B' N' := fun ρ' hρ' => by
  let ρ := envOfRen ξ ρ' ξ
  have hget : ∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v := fun v => (envOfRen_get ξ ρ' ξ v).symm
  rw [compFitsW_rename w enc A c ξ ρ ρ' hget, wireEval_rename c ξ ρ ρ' hget]
  exact h ρ (uEnvSat_envOfRen ξ hρ' ξ)

end UniformSOK

end Computational.Proofs.WordRAM.Compile.NatRangeCutTac
