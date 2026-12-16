/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean -- shake: keep
import Computational.Proofs.SpecLemmas.Reductions.ReductionDsl.Core

/-!
# Syntactic Sugar for `ReductionDsl`

Compile-time macros (`rdsl`, `rdslRaw`, `rdslExpr`, `rdslExprRaw`) for writing `ReductionDsl.Comp`
and `ReductionDsl.Expr` ASTs with `do` notation, named lexical binders, tuple/`as`-patterns, and
`Option`/`Bool`/nested-`Sum` pattern matching (`rdsl_pat`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.ReductionDsl.Notation

open Lean Parser.Term

/-- Extensible pattern category for constructor-named sum arms inside `rdsl` and `rdslExpr`. -/
declare_syntax_cat rdsl_pat

scoped syntax term : rdsl_pat

/-- Monadic `ReductionDsl.Comp` block with optional innermost-first context binder list. -/
scoped syntax "rdsl" ("[" term,* "]")? "do" doSeq : term

/-- Monadic `ReductionDsl.Comp` block emitting `Expr.var (.succ^k .zero)` instead of `Expr.v0..v7`. -/
scoped syntax "rdslRaw" ("[" term,* "]")? "do" doSeq : term

/-- Pure `ReductionDsl.Expr` block with optional innermost-first context binder list. -/
scoped syntax "rdslExpr" ("[" term,* "]")? "=>" term : term

/-- Pure `ReductionDsl.Expr` block emitting `Expr.var (.succ^k .zero)` instead of `Expr.v0..v7`. -/
scoped syntax "rdslExprRaw" ("[" term,* "]")? "=>" term : term

meta inductive ProjStep where | fst | snd deriving Repr, BEq

meta inductive Binding where
  | var (slotId : Nat) (path : List ProjStep)
  | letAlias (rhs : TSyntax `term) (savedBindings : List (Name × Binding))

meta structure Ctx where
  nextId : Nat := 0
  slots : List Nat := []
  bindings : List (Name × Binding) := []
  rawVars : Bool := false

private meta def Ctx.pushAnon (ctx : Ctx) : Ctx :=
  { ctx with nextId := ctx.nextId + 1, slots := ctx.nextId :: ctx.slots }

private meta def Ctx.addAlias (ctx : Ctx) (nm : Name) (rhs : TSyntax `term) : Ctx :=
  { ctx with bindings := (nm, .letAlias rhs ctx.bindings) :: ctx.bindings }

private meta def Ctx.lookup? (ctx : Ctx) (nm : Name) : Option Binding :=
  ctx.bindings.findSome? fun (k, v) => if k == nm then some v else none

private meta def findSlotIdx? (slots : List Nat) (slotId : Nat) : Option Nat :=
  let rec go : List Nat → Nat → Option Nat
    | [], _ => none
    | s :: ss, i => if s == slotId then some i else go ss (i + 1)
  go slots 0

private meta def mkVarSuccs (idx : Nat) (base : TSyntax `term) : MacroM (TSyntax `term) := do
  let mut v := base
  for _ in [:idx] do v ← `(ReductionDsl.Var.succ $v)
  return v

private meta def mkVarSyntax (idx : Nat) : MacroM (TSyntax `term) := do
  mkVarSuccs idx (← `(ReductionDsl.Var.zero))

private meta def mkExprVarSyntax (rawVars : Bool) (idx : Nat) : MacroM (TSyntax `term) := do
  if !rawVars then
    match idx with
    | 0 => return (← `(ReductionDsl.Expr.v0))
    | 1 => return (← `(ReductionDsl.Expr.v1))
    | 2 => return (← `(ReductionDsl.Expr.v2))
    | 3 => return (← `(ReductionDsl.Expr.v3))
    | 4 => return (← `(ReductionDsl.Expr.v4))
    | 5 => return (← `(ReductionDsl.Expr.v5))
    | 6 => return (← `(ReductionDsl.Expr.v6))
    | 7 => return (← `(ReductionDsl.Expr.v7))
    | _ => pure ()
  `(ReductionDsl.Expr.var $(← mkVarSyntax idx))

private meta def applyProjPath (base : TSyntax `term) (path : List ProjStep) : MacroM (TSyntax `term) :=
  path.foldlM (fun e step => match step with
    | .fst => `(ReductionDsl.Expr.fst $e)
    | .snd => `(ReductionDsl.Expr.snd $e)) base

private meta partial def stripParens (stx : TSyntax `term) : TSyntax `term :=
  if stx.raw.getKind == ``Lean.Parser.Term.paren && stx.raw.getNumArgs == 3 then
    let inner := stx.raw[1]
    if inner.isMissing || inner.getKind == nullKind then stx else stripParens ⟨inner⟩
  else stx

private meta partial def bindPatAt (bindings : List (Name × Binding)) (slotId : Nat)
    (path : List ProjStep) (pat : TSyntax `term) : MacroM (List (Name × Binding)) := do
  let p := stripParens pat
  if p.raw.isIdent then
    let nm := p.raw.getId
    return if nm == `_ || nm == ``Unit.unit then bindings else (nm, .var slotId path) :: bindings
  if p.raw.getKind == ``Lean.Parser.Term.namedPattern && p.raw.getNumArgs >= 3 then
    let x := p.raw[0]
    let b1 := if x.isIdent && x.getId != `_ then (x.getId, .var slotId path) :: bindings else bindings
    return ← bindPatAt b1 slotId path ⟨p.raw[p.raw.getNumArgs - 1]!⟩
  match p with
  | `(_) | `(()) | `(.unit) | `(Unit.unit) => return bindings
  | `(($pSub:term : $_ty:term)) => bindPatAt bindings slotId path pSub
  | `(($a:term, $bs:term,*)) =>
    let elems := #[a] ++ bs.getElems
    let rec goTuple (idx : Nat) (curPath : List ProjStep) (acc : List (Name × Binding)) :
        MacroM (List (Name × Binding)) := do
      if h : idx + 1 < elems.size then
        goTuple (idx + 1) (curPath ++ [.snd]) (← bindPatAt acc slotId (curPath ++ [.fst]) elems[idx])
      else if h2 : idx < elems.size then
        bindPatAt acc slotId curPath elems[idx]
      else return acc
    goTuple 0 path bindings
  | _ => Macro.throwErrorAt pat s!"rdsl: unsupported binder pattern `{pat}`"

private meta def pushBinderPat (ctx : Ctx) (pat : TSyntax `term) : MacroM Ctx := do
  let slotId := ctx.nextId
  let bindings' ← bindPatAt ctx.bindings slotId [] pat
  return { ctx with nextId := slotId + 1, slots := slotId :: ctx.slots, bindings := bindings' }

private meta def initCtx (pats : Array (TSyntax `term)) (rawVars : Bool := false) : MacroM Ctx :=
  pats.reverse.foldlM pushBinderPat { rawVars }

private meta def unpackFun? (stx : TSyntax `term) : Option (Array (TSyntax `term) × TSyntax `term) :=
  let s := stripParens stx
  if s.raw.getKind == ``Lean.Parser.Term.fun && s.raw.getNumArgs >= 2 then
    let bf := s.raw[1]
    if bf.getKind == ``Lean.Parser.Term.basicFun && bf.getNumArgs >= 4 then
      some (bf[0].getArgs.map (⟨·⟩), ⟨bf[3]⟩)
    else none
  else none

private meta def expandFun1 (rec : Ctx → TSyntax `term → MacroM (TSyntax `term))
    (ctx : Ctx) (fnArg : TSyntax `term) : MacroM (TSyntax `term) := do
  match unpackFun? fnArg with
  | some (#[pat], body) => rec (← pushBinderPat ctx pat) body
  | _ => rec ctx.pushAnon fnArg

private meta def expandFun2 (rec : Ctx → TSyntax `term → MacroM (TSyntax `term))
    (ctx : Ctx) (fnArg : TSyntax `term) : MacroM (TSyntax `term) := do
  match unpackFun? fnArg with
  | some (#[xPat, accPat], body) => rec (← pushBinderPat (← pushBinderPat ctx accPat) xPat) body
  | _ => rec ctx.pushAnon.pushAnon fnArg

private meta def getDoElems (seq : TSyntax ``doSeq) : MacroM (Array (TSyntax `doElem)) := do
  if seq.raw.getKind == ``Lean.Parser.Term.doSeqIndent && seq.raw.getNumArgs >= 1 then
    return seq.raw[0].getArgs.map fun item => ⟨item[0]⟩
  if seq.raw.getKind == ``Lean.Parser.Term.doSeqBracketed && seq.raw.getNumArgs >= 2 then
    return seq.raw[1].getArgs.map fun item => ⟨item[0]⟩
  Macro.throwErrorAt seq "rdsl: unsupported `do` sequence syntax"

private meta def unpackDoIf? (el : TSyntax `doElem) :
    Option (TSyntax `term × TSyntax ``doSeq × Array (TSyntax `term × TSyntax ``doSeq) × TSyntax ``doSeq) :=
  if el.raw.getKind == ``Lean.Parser.Term.doIf && el.raw.getNumArgs >= 6 then
    let prop0 := el.raw[1]
    let elseNode := el.raw[5]
    if prop0.getKind == ``Lean.Parser.Term.doIfProp && prop0.getNumArgs >= 2 && elseNode.getNumArgs >= 2 then
      let elseIfs := el.raw[4].getArgs.filterMap fun g =>
        if g.getNumArgs >= 4 && g[1].getKind == ``Lean.Parser.Term.doIfProp && g[1].getNumArgs >= 2 then
          some ((⟨g[1][1]⟩ : TSyntax `term), (⟨g[3]⟩ : TSyntax ``doSeq))
        else none
      some (⟨prop0[1]⟩, ⟨el.raw[3]⟩, elseIfs, ⟨elseNode[1]⟩)
    else none
  else none

private meta def unpackMatchCore? (node : Syntax) (discrIdx altsIdx : Nat) :
    Option (TSyntax `term × Array (TSyntax `term) × Array Syntax) := Id.run do
  if node.getNumArgs <= altsIdx then return none
  let discrs := node[discrIdx]; let altsNode := node[altsIdx]
  if discrs.getNumArgs != 1 then return none
  let d0 := discrs[0]
  if d0.getKind != ``Lean.Parser.Term.matchDiscr || d0.getNumArgs < 2 then return none
  if altsNode.getKind != ``Lean.Parser.Term.matchAlts || altsNode.getNumArgs < 1 then return none
  let mut pats : Array (TSyntax `term) := #[]; let mut rhss : Array Syntax := #[]
  for alt in altsNode[0].getArgs do
    if alt.getKind != ``Lean.Parser.Term.matchAlt || alt.getNumArgs < 4 then return none
    let patGroups := alt[1].getArgs
    if patGroups.isEmpty then return none
    for g in patGroups do
      if g.getNumArgs != 1 then return none
      pats := pats.push ⟨g[0]⟩; rhss := rhss.push alt[3]
  return some (⟨d0[1]⟩, pats, rhss)

private meta def unpackTermMatch? (stx : TSyntax `term) :
    Option (TSyntax `term × Array (TSyntax `term) × Array (TSyntax `term)) :=
  if stx.raw.getKind == ``Lean.Parser.Term.match then
    (unpackMatchCore? stx.raw 3 5).map fun (s, ps, rs) => (s, ps, rs.map (⟨·⟩))
  else none

private meta def unpackDoMatch? (el : TSyntax `doElem) :
    Option (TSyntax `term × Array (TSyntax `term) × Array (TSyntax ``doSeq)) :=
  if el.raw.getKind == ``Lean.Parser.Term.doMatch then
    (unpackMatchCore? el.raw 4 6).map fun (s, ps, rs) => (s, ps, rs.map (⟨·⟩))
  else none

private meta inductive SumPat where
  | leaf (pat : TSyntax `term) | inl (inner : SumPat) | inr (inner : SumPat)
  deriving Inhabited

private meta def expandPatOnce? (p : TSyntax `term) : MacroM (Option (TSyntax `term)) := do
  match ← Macro.expandMacro? (← `(rdsl_pat| $p:term)) with
  | some expanded =>
    match (⟨expanded⟩ : TSyntax `rdsl_pat) with
    | `(rdsl_pat| $p':term) => return some p'
    | _ => return none
  | none => return none

private meta partial def parseSumPat (fuel : Nat) (pat : TSyntax `term) : MacroM SumPat := do
  let p := stripParens pat
  match p with
  | `(.inl $sub:term) | `(Sum.inl $sub:term) => return .inl (← parseSumPat fuel sub)
  | `(.inr $sub:term) | `(Sum.inr $sub:term) => return .inr (← parseSumPat fuel sub)
  | _ =>
    if fuel > 0 then
      if let some p' ← expandPatOnce? p then return ← parseSumPat (fuel - 1) p'
    return .leaf p

private meta partial def expandPatTerm (fuel : Nat) (pat : TSyntax `term) : MacroM (TSyntax `term) := do
  let p := stripParens pat
  if fuel == 0 then return p
  match ← expandPatOnce? p with
  | some p' => expandPatTerm (fuel - 1) p'
  | none => return p

private meta def isNonePat (pat : TSyntax `term) : Bool :=
  match stripParens pat with | `(none) | `(.none) | `(Option.none) => true | _ => false

private meta def isSomePat? (pat : TSyntax `term) : Option (TSyntax `term) :=
  match stripParens pat with | `(some $sub:term) | `(.some $sub:term) | `(Option.some $sub:term) => some sub | _ => none

private meta def isBoolPat? (pat : TSyntax `term) : Option Bool :=
  match stripParens pat with
  | `(true) | `(.true) | `(Bool.true) => some true
  | `(false) | `(.false) | `(Bool.false) => some false
  | _ => none

private meta partial def compileSumArms {α : Type} (ref : Syntax)
    (scrutExpr : TSyntax `term) (ctx : Ctx) (arms : List (SumPat × α))
    (mkCaseSum : TSyntax `term → TSyntax `term → TSyntax `term → MacroM (TSyntax `term))
    (expandLeaf : Ctx → TSyntax `term → α → MacroM (TSyntax `term)) :
    MacroM (TSyntax `term) := do
  let mut inlArms : List (SumPat × α) := []; let mut inrArms : List (SumPat × α) := []
  for (sp, rhs) in arms do
    match sp with
    | .inl sub => inlArms := inlArms ++ [(sub, rhs)]
    | .inr sub => inrArms := inrArms ++ [(sub, rhs)]
    | .leaf p =>
      Macro.throwErrorAt p "rdsl: mixed leaf/constructor sum pattern in `match`; expected `.inl ...` or `.inr ...`"
  if inlArms.isEmpty then Macro.throwErrorAt ref "rdsl: non-exhaustive sum `match` (missing `.inl` branch)"
  if inrArms.isEmpty then Macro.throwErrorAt ref "rdsl: non-exhaustive sum `match` (missing `.inr` branch)"
  let v0 ← mkExprVarSyntax ctx.rawVars 0
  let goBranch := fun bs => match bs with
    | [(.leaf pat, rhs)] => expandLeaf ctx pat rhs
    | _ => compileSumArms ref v0 ctx.pushAnon bs mkCaseSum expandLeaf
  mkCaseSum scrutExpr (← goBranch inlArms) (← goBranch inrArms)

private meta def resolveDirectSlotIdx (ctx : Ctx) (x : Ident) : MacroM Nat := do
  match ctx.lookup? x.getId with
  | some (.var slotId []) =>
    match findSlotIdx? ctx.slots slotId with
    | some idx => return idx
    | none => Macro.throwErrorAt x s!"rdsl: internal error: slot for `{x.getId}` not in scope"
  | some (.var _ (_ :: _)) =>
    Macro.throwErrorAt x s!"rdsl: `{x.getId}` is a projected tuple field, not a standalone `Var` slot"
  | some (.letAlias _ _) => Macro.throwErrorAt x s!"rdsl: `{x.getId}` is a `let` alias, not a `Var` slot"
  | none => Macro.throwErrorAt x s!"rdsl: unknown variable `{x.getId}`"

private meta def isHeadOneOf (fn : Syntax) (names : List Name) : Bool :=
  if fn.isIdent then
    let id := fn.getId
    names.any fun nm => id == nm || id == (`Expr ++ nm) || id == (`Comp ++ nm) ||
      id == (`ReductionDsl.Expr ++ nm) || id == (`ReductionDsl.Comp ++ nm)
  else fn.getKind == ``Lean.Parser.Term.dotIdent && fn.getNumArgs >= 2 && fn[1].isIdent &&
    names.contains fn[1].getId

private meta partial def compileMatch {α : Type} [Inhabited α] (ref : Syntax) (ctx : Ctx)
    (scrut : TSyntax `term) (pats : Array (TSyntax `term)) (rhss : Array α)
    (mkIte : TSyntax `term → TSyntax `term → TSyntax `term → MacroM (TSyntax `term))
    (mkCaseOpt : TSyntax `term → TSyntax `term → TSyntax `term → MacroM (TSyntax `term))
    (mkCaseSum : TSyntax `term → TSyntax `term → TSyntax `term → MacroM (TSyntax `term))
    (expandPlain : Ctx → α → MacroM (TSyntax `term)) : MacroM (TSyntax `term) := do
  let expPats ← pats.mapM (expandPatTerm 16)
  if expPats.size == 2 then
    if isNonePat expPats[0]! then
      if let some sub := isSomePat? expPats[1]! then
        return ← mkCaseOpt scrut (← expandPlain ctx rhss[0]!) (← expandPlain (← pushBinderPat ctx sub) rhss[1]!)
    if isNonePat expPats[1]! then
      if let some sub := isSomePat? expPats[0]! then
        return ← mkCaseOpt scrut (← expandPlain ctx rhss[1]!) (← expandPlain (← pushBinderPat ctx sub) rhss[0]!)
    if let (some b0, some b1) := (isBoolPat? expPats[0]!, isBoolPat? expPats[1]!) then
      if b0 && !b1 then return ← mkIte scrut (← expandPlain ctx rhss[0]!) (← expandPlain ctx rhss[1]!)
      if !b0 && b1 then return ← mkIte scrut (← expandPlain ctx rhss[1]!) (← expandPlain ctx rhss[0]!)
  let mut sumArms : List (SumPat × α) := []
  for i in [:pats.size] do sumArms := sumArms ++ [(← parseSumPat 16 pats[i]!, rhss[i]!)]
  compileSumArms ref scrut ctx sumArms mkCaseSum fun ctxLeaf leafPat rhs => do
    expandPlain (← pushBinderPat ctxLeaf leafPat) rhs

private meta def expandExprLitSyntax? (rec : Ctx → TSyntax `term → MacroM (TSyntax `term))
    (ctx : Ctx) (s : TSyntax `term) : MacroM (Option (TSyntax `term)) := do
  match s with
  | `(()) | `(.unit) => return some (← `(ReductionDsl.Expr.unit))
  | `(.true) => return some (← `(ReductionDsl.Expr.bool true))
  | `(.false) => return some (← `(ReductionDsl.Expr.bool false))
  | `(.none) => return some (← `(ReductionDsl.Expr.none))
  | `([]) | `(.nil) => return some (← `(ReductionDsl.Expr.nil))
  | `([$xs:term,*]) =>
    let acc ← xs.getElems.reverse.foldlM (fun acc x => do `(ReductionDsl.Expr.cons $(← rec ctx x) $acc))
      (← `(ReductionDsl.Expr.nil))
    return some acc
  | `($n:num) => return some (← `(ReductionDsl.Expr.nat $n))
  | `(($a:term, $bs:term,*)) =>
    let elems := #[a] ++ bs.getElems
    let mut acc ← rec ctx elems.back!
    for i in [:elems.size - 1] do
      acc ← `(ReductionDsl.Expr.pair $(← rec ctx elems[elems.size - 2 - i]!) $acc)
    return some acc
  | `(($e:term : $ty:term)) => return some (← `(($(← rec ctx e) : $ty)))
  | _ => return none

private meta def expandExprOpSyntax? (rec : Ctx → TSyntax `term → MacroM (TSyntax `term))
    (ctx : Ctx) (s : TSyntax `term) : MacroM (Option (TSyntax `term)) := do
  match s with
  | `($x:term :: $xs:term) => return some (← `(ReductionDsl.Expr.cons $(← rec ctx x) $(← rec ctx xs)))
  | `(if $c:term then $t:term else $f:term) =>
    return some (← `(ReductionDsl.Expr.ite $(← rec ctx c) $(← rec ctx t) $(← rec ctx f)))
  | `(let $x:ident := $v:term; $b:term) | `(let $x:ident : $_ty:term := $v:term; $b:term) =>
    return some (← rec (ctx.addAlias x.getId v) b)
  | `($a:term + $b:term) => return some (← `(ReductionDsl.Expr.add $(← rec ctx a) $(← rec ctx b)))
  | `($a:term - $b:term) => return some (← `(ReductionDsl.Expr.sub $(← rec ctx a) $(← rec ctx b)))
  | `($k:term * $a:term) => return some (← `(ReductionDsl.Expr.mulK $k $(← rec ctx a)))
  | `($a:term / $k:term) => return some (← `(ReductionDsl.Expr.divK $k $(← rec ctx a)))
  | `($a:term % $k:term) => return some (← `(ReductionDsl.Expr.modK $k $(← rec ctx a)))
  | `($a:term < $b:term) => return some (← `(ReductionDsl.Expr.lt $(← rec ctx a) $(← rec ctx b)))
  | `($a:term == $b:term) => return some (← `(ReductionDsl.Expr.eqN $(← rec ctx a) $(← rec ctx b)))
  | `(!$a:term) => return some (← `(ReductionDsl.Expr.not $(← rec ctx a)))
  | `($a:term && $b:term) => return some (← `(ReductionDsl.Expr.and $(← rec ctx a) $(← rec ctx b)))
  | _ => return none

private meta def mkAppTerm (head : Name) (args : Array (TSyntax `term)) : TSyntax `term :=
  ⟨Syntax.node .none ``Lean.Parser.Term.app
    #[mkIdent (`_root_ ++ head), Syntax.node .none nullKind (args.map (·.raw))]⟩

private meta def expandExprPureApp? (rec : Ctx → TSyntax `term → MacroM (TSyntax `term))
    (ctx : Ctx) (fn : Syntax) (args : Array Syntax) : MacroM (Option (TSyntax `term)) := do
  if args.size == 1 then
    if isHeadOneOf fn [`nat] then return some (← `(ReductionDsl.Expr.nat $(⟨args[0]!⟩)))
    if isHeadOneOf fn [`bool] then return some (← `(ReductionDsl.Expr.bool $(⟨args[0]!⟩)))
    let unary : List (Name × Option Name) := [
      (`fst, none), (`snd, none), (`inl, some ``Sum.inl), (`inr, some ``Sum.inr),
      (`some, some ``Option.some), (`not, none), (`len, none), (`tconst, none)]
    for (nm, alt) in unary do
      if isHeadOneOf fn [nm] || alt.any (fn.getId == ·) then
        return some (mkAppTerm (`ReductionDsl.Expr ++ nm) #[← rec ctx ⟨args[0]!⟩])
  if args.size == 2 then
    for nm in [`mulK, `divK, `modK, `op] do
      if isHeadOneOf fn [nm] then
        return some (mkAppTerm (`ReductionDsl.Expr ++ nm) #[⟨args[0]!⟩, ← rec ctx ⟨args[1]!⟩])
    for nm in [`pair, `add, `sub, `lt, `eqN, `and, `cons, `take, `tget] do
      if isHeadOneOf fn [nm] then
        return some (mkAppTerm (`ReductionDsl.Expr ++ nm) #[← rec ctx ⟨args[0]!⟩, ← rec ctx ⟨args[1]!⟩])
  if args.size == 3 then
    if isHeadOneOf fn [`appendL] then
      return some (← `(ReductionDsl.Expr.appendL $(⟨args[0]!⟩) $(← rec ctx ⟨args[1]!⟩) $(← rec ctx ⟨args[2]!⟩)))
    for nm in [`ite, `tset] do
      if isHeadOneOf fn [nm] then
        return some (mkAppTerm (`ReductionDsl.Expr ++ nm)
          #[← rec ctx ⟨args[0]!⟩, ← rec ctx ⟨args[1]!⟩, ← rec ctx ⟨args[2]!⟩])
  return none

private meta def expandExprBinderApp? (rec : Ctx → TSyntax `term → MacroM (TSyntax `term))
    (ctx : Ctx) (fn : Syntax) (args : Array Syntax) : MacroM (Option (TSyntax `term)) := do
  if isHeadOneOf fn [`letE] && args.size == 2 then
    return some (← `(ReductionDsl.Expr.letE $(← rec ctx ⟨args[0]!⟩) $(← expandFun1 rec ctx ⟨args[1]!⟩)))
  if args.size == 3 then
    for nm in [`findB, `anyB, `mapB] do
      if isHeadOneOf fn [nm] then
        return some (mkAppTerm (`ReductionDsl.Expr ++ nm)
          #[⟨args[0]!⟩, ← rec ctx ⟨args[1]!⟩, ← expandFun1 rec ctx ⟨args[2]!⟩])
  if isHeadOneOf fn [`foldrB] && args.size == 4 then
    return some (← `(ReductionDsl.Expr.foldrB $(⟨args[0]!⟩) $(← rec ctx ⟨args[1]!⟩)
      $(← rec ctx ⟨args[2]!⟩) $(← expandFun2 rec ctx ⟨args[3]!⟩)))
  return none

mutual

private meta partial def substVarsOnly (ctx : Ctx) (stx : Syntax) : MacroM Syntax := do
  if stx.isIdent then
    match ctx.lookup? stx.getId with
    | some _ => return (← expandExpr ctx ⟨stx⟩).raw
    | none => return stx
  match stx with
  | .node info kind args =>
    if kind == ``Lean.Parser.Term.dotIdent then return stx
    if kind == ``Lean.Parser.Term.namedArgument && args.size >= 4 then
      let mut args' := args
      for i in [2 : args.size] do args' := args'.set! i (← substVarsOnly ctx args[i]!)
      return .node info kind args'
    if kind == ``Lean.Parser.Term.proj && args.size >= 3 then
      return .node info kind (args.set! 0 (← substVarsOnly ctx args[0]!))
    return .node info kind (← args.mapM (substVarsOnly ctx))
  | _ => return stx

meta partial def expandExpr (ctx : Ctx) (stx : TSyntax `term) : MacroM (TSyntax `term) := do
  let s := stripParens stx
  if s.raw.getKind == ``Lean.Parser.Term.app && s.raw.getNumArgs >= 2 then
    let fn := s.raw[0]; let args := s.raw[1].getArgs
    if fn.isIdent && args.size == 1 then
      let arg0 := stripParens ⟨args[0]!⟩
      if fn.getId == `raw then return ⟨← substVarsOnly ctx arg0.raw⟩
      if fn.getId == `extVar then return ← `(ReductionDsl.Expr.var $(← mkVarSuccs ctx.slots.length arg0))
      if fn.getId == `parentVar then
        if !arg0.raw.isIdent then Macro.throwErrorAt arg0 "rdsl: `parentVar` expects an identifier"
        let x : Ident := ⟨arg0.raw⟩; let idx ← resolveDirectSlotIdx ctx x
        if idx == 0 then
          Macro.throwErrorAt x s!"rdsl: `parentVar {x.getId}` requires `{x.getId}` to be outside the innermost binder"
        return ← mkVarSyntax (idx - 1)
      if fn.getId == `varOf then
        if !arg0.raw.isIdent then Macro.throwErrorAt arg0 "rdsl: `varOf` expects an identifier"
        return ← mkVarSyntax (← resolveDirectSlotIdx ctx ⟨arg0.raw⟩)
  if s.raw.isIdent then
    let nm := s.raw.getId
    match ctx.lookup? nm with
    | some (.var slotId path) =>
      match findSlotIdx? ctx.slots slotId with
      | some idx => return ← applyProjPath (← mkExprVarSyntax ctx.rawVars idx) path
      | none => Macro.throwErrorAt s s!"rdsl: internal error: slot for `{nm}` not found"
    | some (.letAlias rhs saved) => return ← expandExpr { ctx with bindings := saved } rhs
    | none =>
      if nm == ``true || nm == `true then return ← `(ReductionDsl.Expr.bool true)
      if nm == ``false || nm == `false then return ← `(ReductionDsl.Expr.bool false)
      if nm == ``Option.none || nm == `none then return ← `(ReductionDsl.Expr.none)
      return s
  if s.raw.getKind == ``Lean.Parser.Term.proj && s.raw.getNumArgs >= 3 then
    let base : TSyntax `term := ⟨s.raw[0]⟩; let fld := s.raw[2]
    let projFst := (fld.getKind == `fieldIdx && fld.getNumArgs >= 1 && fld[0].getAtomVal == "1") ||
      (fld.isIdent && fld.getId == `fst)
    let projSnd := (fld.getKind == `fieldIdx && fld.getNumArgs >= 1 && fld[0].getAtomVal == "2") ||
      (fld.isIdent && fld.getId == `snd)
    if projFst then return ← `(ReductionDsl.Expr.fst $(← expandExpr ctx base))
    if projSnd then return ← `(ReductionDsl.Expr.snd $(← expandExpr ctx base))
    return ⟨← substVarsOnly ctx s.raw⟩
  if let some (d, pats, rhss) := unpackTermMatch? s then
    return ← compileMatch s.raw ctx (← expandExpr ctx d) pats rhss
      (fun c t f => `(ReductionDsl.Expr.ite $c $t $f))
      (fun e n sm => `(ReductionDsl.Expr.caseOpt $e $n $sm))
      (fun e l r => `(ReductionDsl.Expr.caseSum $e $l $r)) expandExpr
  if let some out ← expandExprLitSyntax? expandExpr ctx s then return out
  if let some out ← expandExprOpSyntax? expandExpr ctx s then return out
  if s.raw.getKind == ``Lean.Parser.Term.app && s.raw.getNumArgs >= 2 then
    let fn := s.raw[0]; let args := s.raw[1].getArgs
    if let some out ← expandExprPureApp? expandExpr ctx fn args then return out
    if let some out ← expandExprBinderApp? expandExpr ctx fn args then return out
    let fn' ← substVarsOnly ctx fn
    let args' ← args.mapM fun a =>
      if a.getKind == ``Lean.Parser.Term.namedArgument then substVarsOnly ctx a
      else return (← expandExpr ctx ⟨a⟩).raw
    return ⟨Syntax.node .none ``Lean.Parser.Term.app #[fn', Syntax.node .none nullKind args']⟩
  return ⟨← substVarsOnly ctx s.raw⟩

end

private meta def expandCompSyntax? (recComp : Ctx → TSyntax `term → MacroM (TSyntax `term))
    (recDoSeq : Ctx → TSyntax ``doSeq → MacroM (TSyntax `term))
    (ctx : Ctx) (s : TSyntax `term) : MacroM (Option (TSyntax `term)) := do
  match s with
  | `(do $seq:doSeq) | `(rdsl do $seq:doSeq) => return some (← recDoSeq ctx seq)
  | `(pure $e:term) => return some (← `(ReductionDsl.Comp.ret $(← expandExpr ctx e)))
  | `(if $c:term then $t:term else $f:term) =>
    return some (← `(ReductionDsl.Comp.ite $(← expandExpr ctx c) $(← recComp ctx t) $(← recComp ctx f)))
  | `(let $x:ident := $v:term; $b:term) | `(let $x:ident : $_ty:term := $v:term; $b:term) =>
    return some (← recComp (ctx.addAlias x.getId v) b)
  | `(($c:term : $ty:term)) => return some (← `(($(← recComp ctx c) : $ty)))
  | _ => return none

private meta def expandCompPrimApp? (recComp : Ctx → TSyntax `term → MacroM (TSyntax `term))
    (ctx : Ctx) (fn : Syntax) (args : Array Syntax) : MacroM (Option (TSyntax `term)) := do
  if isHeadOneOf fn [`ret] && args.size >= 1 then
    let head ← `(ReductionDsl.Comp.ret)
    return some ⟨Syntax.node .none ``Lean.Parser.Term.app
      #[head.raw, Syntax.node .none nullKind ((args.extract 0 (args.size - 1)).push (← expandExpr ctx ⟨args.back!⟩).raw)]⟩
  for nm in [`query, `sample] do
    if isHeadOneOf fn [nm] && args.size >= 2 then
      let prefixArgs ← (args.extract 0 (args.size - 1)).mapM (substVarsOnly ctx)
      return some ⟨Syntax.node .none ``Lean.Parser.Term.app
        #[mkIdent (`_root_.ReductionDsl.Comp ++ nm), Syntax.node .none nullKind (prefixArgs.push (← expandExpr ctx ⟨args.back!⟩).raw)]⟩
  if isHeadOneOf fn [`ite] && args.size == 3 then
    return some (← `(ReductionDsl.Comp.ite $(← expandExpr ctx ⟨args[0]!⟩) $(← recComp ctx ⟨args[1]!⟩) $(← recComp ctx ⟨args[2]!⟩)))
  return none

private meta def expandCompBinderApp? (recComp : Ctx → TSyntax `term → MacroM (TSyntax `term))
    (ctx : Ctx) (fn : Syntax) (args : Array Syntax) : MacroM (Option (TSyntax `term)) := do
  if args.size == 3 then
    for nm in [`iter, `findM, `anyM, `mapM] do
      if isHeadOneOf fn [nm] then
        return some (mkAppTerm (`ReductionDsl.Comp ++ nm)
          #[⟨args[0]!⟩, ← expandExpr ctx ⟨args[1]!⟩, ← expandFun1 recComp ctx ⟨args[2]!⟩])
  if isHeadOneOf fn [`consumeFirstM] && args.size == 4 then
    return some (← `(ReductionDsl.Comp.consumeFirstM $(⟨args[0]!⟩) $(← expandExpr ctx ⟨args[1]!⟩)
      $(← expandFun1 recComp ctx ⟨args[2]!⟩) $(← expandFun1 expandExpr ctx ⟨args[3]!⟩)))
  if isHeadOneOf fn [`foldM] && args.size == 4 then
    return some (← `(ReductionDsl.Comp.foldM $(⟨args[0]!⟩) $(← expandExpr ctx ⟨args[1]!⟩)
      $(← expandExpr ctx ⟨args[2]!⟩) $(← expandFun2 recComp ctx ⟨args[3]!⟩)))
  return none

private meta def expandDoTerminal (recComp : Ctx → TSyntax `term → MacroM (TSyntax `term))
    (recDoSeq : Ctx → TSyntax ``doSeq → MacroM (TSyntax `term))
    (ctx : Ctx) (last : TSyntax `doElem) : MacroM (TSyntax `term) := do
  if let some (c, t, elseIfs, f) := unpackDoIf? last then
    let mut elseComp ← recDoSeq ctx f
    for i in [:elseIfs.size] do
      let (ci, ti) := elseIfs[elseIfs.size - 1 - i]!
      elseComp ← `(ReductionDsl.Comp.ite $(← expandExpr ctx ci) $(← recDoSeq ctx ti) $elseComp)
    return ← `(ReductionDsl.Comp.ite $(← expandExpr ctx c) $(← recDoSeq ctx t) $elseComp)
  if let some (d, pats, rhss) := unpackDoMatch? last then
    return ← compileMatch last.raw ctx (← expandExpr ctx d) pats rhss
      (fun c t f => `(ReductionDsl.Comp.ite $c $t $f))
      (fun e n sm => `(ReductionDsl.Comp.caseOpt $e $n $sm))
      (fun e l r => `(ReductionDsl.Comp.caseSum $e $l $r)) recDoSeq
  match last with
  | `(doElem| return $e:term) => `(ReductionDsl.Comp.ret $(← expandExpr ctx e))
  | `(doElem| for $pat:term in ($K:term, $l:term) do $body:doSeq) =>
    `(ReductionDsl.Comp.mapM $K $(← expandExpr ctx l) $(← recDoSeq (← pushBinderPat ctx pat) body))
  | `(doElem| $t:term) => recComp ctx t
  | _ => Macro.throwErrorAt last "rdsl: unsupported terminal statement in `do` block"

private meta def expandDoStep (recComp : Ctx → TSyntax `term → MacroM (TSyntax `term))
    (recItems : Ctx → List (TSyntax `doElem) → MacroM (TSyntax `term))
    (ctx : Ctx) (first : TSyntax `doElem) (rest : List (TSyntax `doElem)) : MacroM (TSyntax `term) := do
  match first with
  | `(doElem| let $x:ident := $v:term) | `(doElem| let $x:ident : $_ty:term := $v:term) =>
    recItems (ctx.addAlias x.getId v) rest
  | `(doElem| $x:ident ← $rhs:doElem) | `(doElem| let $x:ident ← $rhs:doElem) =>
    `(ReductionDsl.Comp.bind $(← recItems ctx [rhs]) $(← recItems (← pushBinderPat ctx ⟨x.raw⟩) rest))
  | `(doElem| $pat:term ← $rhs:doElem) | `(doElem| let $pat:term ← $rhs:doElem) =>
    `(ReductionDsl.Comp.bind $(← recItems ctx [rhs]) $(← recItems (← pushBinderPat ctx pat) rest))
  | `(doElem| $c:term) =>
    `(ReductionDsl.Comp.bind $(← recComp ctx c) $(← recItems ctx.pushAnon rest))
  | _ => Macro.throwErrorAt first "rdsl: unsupported non-terminal statement in `do` block"

mutual

meta partial def expandCompTerm (ctx : Ctx) (stx : TSyntax `term) : MacroM (TSyntax `term) := do
  let s := stripParens stx
  if s.raw.getKind == ``Lean.Parser.Term.app && s.raw.getNumArgs >= 2 then
    let fn := s.raw[0]; let args := s.raw[1].getArgs
    if fn.isIdent && fn.getId == `raw && args.size == 1 then
      return ⟨← substVarsOnly ctx (stripParens ⟨args[0]!⟩).raw⟩
  if let some (d, pats, rhss) := unpackTermMatch? s then
    return ← compileMatch s.raw ctx (← expandExpr ctx d) pats rhss
      (fun c t f => `(ReductionDsl.Comp.ite $c $t $f))
      (fun e n sm => `(ReductionDsl.Comp.caseOpt $e $n $sm))
      (fun e l r => `(ReductionDsl.Comp.caseSum $e $l $r)) expandCompTerm
  if let some out ← expandCompSyntax? expandCompTerm expandDoSeq ctx s then return out
  if s.raw.getKind == ``Lean.Parser.Term.app && s.raw.getNumArgs >= 2 then
    let fn := s.raw[0]; let args := s.raw[1].getArgs
    if let some out ← expandCompPrimApp? expandCompTerm ctx fn args then return out
    if let some out ← expandCompBinderApp? expandCompTerm ctx fn args then return out
    let fn' ← substVarsOnly ctx fn
    let args' ← args.mapM fun a =>
      if a.getKind == ``Lean.Parser.Term.namedArgument then substVarsOnly ctx a
      else return (← expandExpr ctx ⟨a⟩).raw
    return ⟨Syntax.node .none ``Lean.Parser.Term.app #[fn', Syntax.node .none nullKind args']⟩
  return ⟨← substVarsOnly ctx s.raw⟩

meta partial def expandDoSeq (ctx : Ctx) (seq : TSyntax ``doSeq) : MacroM (TSyntax `term) := do
  expandDoItems ctx (← getDoElems seq).toList

meta partial def expandDoItems (ctx : Ctx) (items : List (TSyntax `doElem)) : MacroM (TSyntax `term) :=
  match items with
  | [] => Macro.throwError "rdsl: empty `do` block"
  | [last] => expandDoTerminal expandCompTerm expandDoSeq ctx last
  | first :: rest => expandDoStep expandCompTerm expandDoItems ctx first rest

end

scoped macro_rules
  | `(rdsl [$pats:term,*] do $seq:doSeq) => do expandDoSeq (← initCtx pats.getElems false) seq
  | `(rdsl do $seq:doSeq) => expandDoSeq { rawVars := false } seq
  | `(rdslRaw [$pats:term,*] do $seq:doSeq) => do expandDoSeq (← initCtx pats.getElems true) seq
  | `(rdslRaw do $seq:doSeq) => expandDoSeq { rawVars := true } seq
  | `(rdslExpr [$pats:term,*] => $e:term) => do expandExpr (← initCtx pats.getElems false) e
  | `(rdslExpr => $e:term) => expandExpr { rawVars := false } e
  | `(rdslExprRaw [$pats:term,*] => $e:term) => do expandExpr (← initCtx pats.getElems true) e
  | `(rdslExprRaw => $e:term) => expandExpr { rawVars := true } e

end Computational.Proofs.ReductionDsl.Notation
