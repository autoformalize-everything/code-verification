/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean -- shake: keep
public import Computational.Proofs.WordRAM.Compile.AutoCodec.Micro -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.AutoCodec.Ite -- proof-setup: allow-public-import

/-! # Proof-Producing `MetaM` Tactics for `AutoCodec` (`AutoCodec/Tactic`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.AutoCodec.Tactic

open Lean Elab Tactic Meta
open _root_.MainSecurity (RAMInstr)
open RamLib.Spec (BlockAt)
open CodeSizeCompile (SmallF SmallP smallP_append)
open AutoCodec.Micro (iteCode iteCode_length blkSplit smallP_of_maxFields_le smallP_of_maxFields_trans)
open AutoCodec.Ite (smallP_iteCode)

abbrev SimpArgStx :=
  TSyntax [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase, `Lean.Parser.Tactic.simpLemma]

meta def tryClose (g : MVarId) (tac : TSyntax `tactic) : TacticM Bool := do
  let s ← saveState
  let errCount := do return (← Core.getMessageLog).toList.filter (·.severity == .error) |>.length
  let nErr ← errCount
  try
    let gs ← withoutRecover <| Term.withoutErrToSorry <| Tactic.run g (evalTactic tac)
    if gs.isEmpty && !(← instantiateMVars (mkMVar g)).hasSorry && (← errCount) == nErr then return true
    s.restore; return false
  catch _ => s.restore; return false

private meta partial def collectLenLemmas (followFVar : Bool) (e : Expr) (acc : Array Name := #[]) :
    MetaM (Array Name) := do
  if e.isAppOfArity ``List.nil 1 then return acc
  else if e.isAppOfArity ``List.cons 3 then collectLenLemmas followFVar (e.getArg! 2) acc
  else if e.isAppOfArity ``HAppend.hAppend 6 then
    collectLenLemmas followFVar (e.getArg! 5) (← collectLenLemmas followFVar (e.getArg! 4) acc)
  else if e.isAppOfArity ``iteCode 4 then
    let acc := if acc.contains ``iteCode_length then acc else acc.push ``iteCode_length
    collectLenLemmas followFVar (e.getArg! 2) (← collectLenLemmas followFVar (e.getArg! 1) acc)
  else if followFVar && e.isFVar then
    if let some val := (← e.fvarId!.getDecl).value? then collectLenLemmas true val acc else return acc
  else if let .const c _ := e.getAppFn then
    let nm := c.appendAfter "_length"
    return if (← getEnv).contains nm && !acc.contains nm then acc.push nm else acc
  else return acc

private meta def simpCodeLen (codeExpr : Expr) (extraConsts : Array Name := #[]) : MetaM (Expr × Array Name) := do
  let lenNames ← collectLenLemmas true codeExpr
  let mut thms : Meta.SimpTheorems := {}
  for nm in #[``List.length_append, ``List.length_cons, ``List.length_nil, ``List.length_singleton,
      ``iteCode_length, ``Nat.add_assoc, ``Nat.add_zero, ``Nat.zero_add] ++ lenNames ++ extraConsts do
    try thms ← thms.addConst nm catch _ => pure ()
  let ctx ← Simp.mkContext (config := { zeta := true, zetaDelta := true })
    (simpTheorems := #[thms]) (congrTheorems := ← Meta.getSimpCongrTheorems)
  return ((← Meta.simp (← mkAppM ``List.length #[codeExpr]) ctx #[← Simp.getSimprocs]).1.expr, lenNames)

private meta def foldOffsetAdd (oExpr lenSimp : Expr) : MetaM Expr := do
  match lenSimp.nat? with
  | some 0 => return oExpr
  | some k2 =>
    if oExpr.isAppOfArity ``HAdd.hAdd 6 then
      if let some k1 := (oExpr.getArg! 5).nat? then return ← mkAppM ``HAdd.hAdd #[oExpr.getArg! 4, mkNatLit (k1 + k2)]
    if let some k1 := oExpr.nat? then return mkNatLit (k1 + k2)
    mkAppM ``HAdd.hAdd #[oExpr, mkNatLit k2]
  | none => mkAppM ``HAdd.hAdd #[oExpr, lenSimp]

syntax (name := detSplit) "det_split " ident " [" term,* "]" " => " "[" ident,* "]" : tactic
syntax (name := detSplitBare) "det_split " ident " => " "[" ident,* "]" : tactic
syntax (name := detSplitGrouped) "det_split! " ident " => " "[" ident,* "]" : tactic
syntax (name := detSplitGroupedDefs) "det_split! " ident " [" term,* "]" " => " "[" ident,* "]" : tactic

private meta def mkSimpArg (nm : Name) : MacroM SimpArgStx := do
  return ⟨(← `(Lean.Parser.Tactic.simpLemma| $(mkIdent nm):ident)).raw⟩

private meta def runDetSplit (hbId : Ident) (defs : Array Term) (outIds : Array Ident)
    (doAssoc : Bool := true) : TacticM Unit := do
  if outIds.size < 2 then throwError "det_split: need at least 2 output identifiers"
  let mut simpArgs : Array SimpArgStx := #[]; let mut extraNames : Array Name := #[]
  for d in defs do
    simpArgs := simpArgs.push ⟨(← `(Lean.Parser.Tactic.simpLemma| $d:term)).raw⟩
    if d.raw.isIdent then try extraNames := extraNames.push (← resolveGlobalConstNoOverload d.raw) catch _ => pure ()
  if doAssoc then simpArgs := simpArgs.push (← liftMacroM <| mkSimpArg ``List.append_assoc)
  if !simpArgs.isEmpty then evalTactic (← `(tactic| try simp only [$simpArgs,*] at $hbId:ident))
  let mut curHb := hbId; let n := outIds.size
  for idx in [:n - 1] do
    let hHead := outIds[idx]!
    let hTail := if idx + 2 == n then outIds[idx + 1]! else mkIdent (Name.mkSimple s!"_hbRest_{idx}")
    let splitInfo? : Option (Term × Array SimpArgStx) ← (← getMainGoal).withContext do
      let ty ← instantiateMVars (← inferType (← Term.elabTerm curHb none))
      if ty.isAppOfArity ``BlockAt 4 && (ty.getArg! 3).isAppOfArity ``HAppend.hAppend 6 then
        let (lenSimp, lenNames) ← simpCodeLen ((ty.getArg! 3).getArg! 4) extraNames
        let offSimp ← foldOffsetAdd (ty.getArg! 2) lenSimp
        let lArgs := simpArgs ++ (← lenNames.mapM fun nm => liftMacroM <| mkSimpArg nm)
        return some (← Term.exprToSyntax offSimp, lArgs)
      return none
    let (oBOpt, lArgs) := match splitInfo? with | some (o, l) => (some o, l) | none => (none, #[])
    let hoTac ← `(tactic| first | omega | (simp +zetaDelta only [List.length_append, List.length_cons, List.length_nil, List.length_singleton, iteCode_length, Nat.add_assoc, $lArgs,*]; omega) | (simp +zetaDelta [$lArgs,*]; try omega))
    match oBOpt with
    | some oBStx => evalTactic (← `(tactic| obtain ⟨$hHead:ident, $hTail:ident⟩ := blkSplit (oB := $oBStx) $curHb (ho := by $hoTac:tactic)))
    | none => evalTactic (← `(tactic| obtain ⟨$hHead:ident, $hTail:ident⟩ := blkSplit $curHb (ho := by $hoTac:tactic)))
    curHb := hTail

elab_rules : tactic
  | `(tactic| det_split $hb [$ds,*] => [$os,*]) => runDetSplit hb ds.getElems os.getElems true
  | `(tactic| det_split $hb => [$os,*]) => runDetSplit hb #[] os.getElems true
  | `(tactic| det_split! $hb => [$os,*]) => runDetSplit hb #[] os.getElems false
  | `(tactic| det_split! $hb [$ds,*] => [$os,*]) => runDetSplit hb ds.getElems os.getElems false

private meta def tryCloseClosedSmallP (g : MVarId) (nExpr : Expr) : TacticM Bool := g.withContext do
  if !nExpr.hasFVar then
    if ← tryClose g (← `(tactic| exact smallP_of_maxFields_le (by decide))) then return true
  for d in (← getLCtx) do
    if !d.isImplementationDetail then
      let dt ← instantiateMVars d.type
      if dt.isAppOfArity ``LE.le 4 && dt.getArg! 3 == nExpr && !(dt.getArg! 2).hasFVar then
        let h ← Term.exprToSyntax d.toExpr
        if ← tryClose g (← `(tactic| exact smallP_of_maxFields_trans (by decide) $h)) then return true
  return false

private meta def isAutoUnfoldPrefix (c : Name) : Bool :=
  c.toString.startsWith "Computational.Proofs.WordRAM.Compile.Templates." ||
  c.toString.startsWith "Computational.Proofs.WordRAM.Compile.AutoCodec."

private meta partial def collectNatLenLemmas (e : Expr) (acc : Array Name := #[]) : MetaM (Array Name) := do
  if e.isAppOfArity ``List.length 2 then collectLenLemmas false (e.getArg! 1) acc
  else match e with
    | .app f a => collectNatLenLemmas a (← collectNatLenLemmas f acc)
    | .letE _ _ v b _ => collectNatLenLemmas b (← collectNatLenLemmas v acc)
    | _ => return acc

private meta def mkLenSimpArgs (names : Array Name) (extra : Array SimpArgStx) : MacroM (Array SimpArgStx) :=
  return (← (#[``List.length_append, ``List.length_cons, ``List.length_nil] ++ names).mapM mkSimpArg) ++ extra

private meta def closeSmallF (g : MVarId) (nExpr hd : Expr) (lenSimpArgs : Array SimpArgStx) : TacticM Bool :=
  g.withContext do
    if let .const c _ := hd.getAppFn then
      if c ∈ [``RAMInstr.copy, ``RAMInstr.bin, ``RAMInstr.load, ``RAMInstr.store,
              ``RAMInstr.rand, ``RAMInstr.query, ``RAMInstr.halt] then g.assign (mkConst ``True.intro); return true
      let valOpt? : Option Expr :=
        if (c == ``RAMInstr.const || c == ``RAMInstr.branch) && hd.getAppNumArgs == 3 then some (hd.getArg! 2)
        else if c == ``RAMInstr.jump && hd.getAppNumArgs == 2 then some (hd.getArg! 1)
        else if c == ``RAMInstr.macro && hd.getAppNumArgs == 6 then some (hd.getArg! 1) else none
      if let some v := valOpt? then
        let v' ← Meta.transform v fun sub => do
          if let .const c _ := sub then
            if isAutoUnfoldPrefix c && (← inferType sub).isConstOf ``Nat then
              if let some val ← unfoldDefinition? sub then if !val.hasFVar then return .continue val
          return .continue sub
        let g' ← g.replaceTargetDefEq (← mkAppM ``LE.le #[v', nExpr])
        let allLen ← liftMacroM <| mkLenSimpArgs (← collectNatLenLemmas v') lenSimpArgs
        return ← tryClose g' (← `(tactic|
          first | assumption | omega | (simp only [$allLen,*]; omega) | (simp [$lenSimpArgs,*]; omega)))
    tryClose g (← `(tactic|
      first | assumption | (simp only [SmallF]; omega) | (simp [SmallF, $lenSimpArgs,*]; omega)))

private meta def tryApplySmallPLemma (g : MVarId) (hd lemTy : Expr) (lemStx : Term)
    (lenSimpArgs : Array SimpArgStx) : TacticM Bool := g.withContext do
  let body := lemTy.getForallBody
  unless body.isAppOfArity ``SmallP 2 && (body.getArg! 1).getAppFn == hd do return false
  tryClose g (← `(tactic| apply $lemStx <;> (first | assumption | decide | omega | (simp only [List.length_append, List.length_cons, List.length_nil, $lenSimpArgs,*]; omega) | (simp [$lenSimpArgs,*]; omega))))

private meta def solveSmallP (fuel : Nat) (g0 : MVarId) (extraNames : Array Name)
    (lenSimpArgs : Array SimpArgStx) : TacticM (List MVarId) := do
  let env ← getEnv; let mut work : List MVarId := [g0]; let mut rem : List MVarId := []; let mut steps := 0
  while !work.isEmpty && steps < fuel do
    steps := steps + 1; let g := work.head!; work := work.tail!
    let done ← g.withContext do
      let t ← whnfR (← instantiateMVars (← g.getType))
      unless t.isAppOfArity ``SmallP 2 do return (false, ([] : List MVarId))
      let nE := t.getArg! 0; let e := t.getArg! 1
      let mkSP (x : Expr) := mkApp2 (mkConst ``SmallP) nE x
      if e.isAppOfArity ``List.nil 1 then g.assign (mkConst ``True.intro); return (true, [])
      if e.isAppOfArity ``HAppend.hAppend 6 then
        let a := e.getArg! 4; let b := e.getArg! 5; let ta := mkSP a; let tb := mkSP b
        let ga ← mkFreshExprSyntheticOpaqueMVar ta; let gb ← mkFreshExprSyntheticOpaqueMVar tb
        g.assign (mkApp (mkApp3 (mkConst ``Iff.mpr) (mkSP e) (mkApp2 (mkConst ``And) ta tb)
          (mkApp3 (mkConst ``smallP_append) nE a b)) (mkApp4 (mkConst ``And.intro) ta tb ga gb))
        return (true, [ga.mvarId!, gb.mvarId!])
      if e.isAppOfArity ``iteCode 4 then
        let autoLen ← collectLenLemmas false (e.getArg! 2) (← collectLenLemmas false (e.getArg! 1))
        let allLen ← liftMacroM <| mkLenSimpArgs autoLen lenSimpArgs; let s ← saveState
        try
          let gs ← withoutRecover <| Term.withoutErrToSorry <| Tactic.run g (evalTactic (← `(tactic|
            refine smallP_iteCode _ _ _ _ ?_ ?_ (by
              first | omega | (simp only [$allLen,*]; omega) | (simp [$lenSimpArgs,*]; try omega)))))
          return (true, gs)
        catch _ => s.restore
      if e.isAppOfArity ``List.cons 3 then
        let hd := e.getArg! 1; let tl := e.getArg! 2
        let th := mkApp2 (mkConst ``SmallF) nE hd; let tt := mkSP tl
        let gh ← mkFreshExprSyntheticOpaqueMVar th; let gt ← mkFreshExprSyntheticOpaqueMVar tt
        g.assign (mkApp4 (mkConst ``And.intro) th tt gh gt)
        return (true, if ← closeSmallF gh.mvarId! nE hd lenSimpArgs then [gt.mvarId!] else [gh.mvarId!, gt.mvarId!])
      let hd := e.getAppFn
      for d in (← getLCtx) do
        if !d.isImplementationDetail then
          if ← tryApplySmallPLemma g hd d.type (← Term.exprToSyntax d.toExpr) lenSimpArgs then return (true, [])
      for nm in extraNames do
        if let some info := env.find? nm then
          if ← tryApplySmallPLemma g hd info.type (mkIdent nm) lenSimpArgs then return (true, [])
      let e'? ← if e.isLet then pure (some (e.letBody!.instantiate1 e.letValue!))
        else if hd.isFVar then pure ((← hd.fvarId!.getDecl).value?.map (·.beta e.getAppArgs))
        else if let .const c _ := hd then
          if c != ``iteCode && (extraNames.contains c || isAutoUnfoldPrefix c) then unfoldDefinition? e else pure none
        else pure none
      if let some e' := e'? then
        if !e.hasFVar && e'.isAppOfArity ``List.cons 3 then if ← tryCloseClosedSmallP g nE then return (true, [])
        let g' ← mkFreshExprSyntheticOpaqueMVar (mkSP e'); g.assign g'; return (true, [g'.mvarId!])
      if !e.hasFVar then if ← tryCloseClosedSmallP g nE then return (true, [])
      if ← tryClose g (← `(tactic| (simp only [SmallP, SmallF, List.cons_append, List.nil_append, true_and, and_true]; try omega))) then
        return (true, [])
      return (false, [])
    if done.1 then work := done.2 ++ work else rem := rem ++ [g]
  return rem ++ work

syntax (name := smallPAuto) "smallP_auto" : tactic
syntax (name := smallPAutoArgs) "smallP_auto" " [" ident,* "]" : tactic

private meta def runSmallPAuto (ids : Array Ident) : TacticM Unit := do
  let mut names : Array Name := #[]; let mut simpArgs : Array SimpArgStx := #[]
  for i in ids do
    simpArgs := simpArgs.push ⟨(← `(Lean.Parser.Tactic.simpLemma| $i:ident)).raw⟩
    try names := names.push (← resolveGlobalConstNoOverload i) catch _ => pure ()
  setGoals (← solveSmallP 20000 (← getMainGoal) names simpArgs)

elab_rules : tactic
  | `(tactic| smallP_auto) => runSmallPAuto #[]
  | `(tactic| smallP_auto [$ids,*]) => runSmallPAuto ids.getElems

end Computational.Proofs.WordRAM.Compile.AutoCodec.Tactic
