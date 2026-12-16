/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import ProofLib.IPM
public import ProofLib.VDec.V2
public import LibsignalBinary.Proofs.Cli.VDecIpmBase
public meta import ProofLib.IPM.Engine
public meta import ProofLib.IPM.Tactics
public meta import ProofLib.VDec.V2.Tactics

/-!
# Metaprogrammed VDec V2 + IPM Memory Tactics (`LibsignalBinary.Proofs.Cli.VDecIpmTactics`)

Provides automated IPM memory tactics (`iSplitU`, `iNormAb`, `iReclaimMerge`, `iMergeU`,
`iHide [...] in ...`) built over `LibsignalBinary.Proofs.Cli.VDecIpmBase`.
-/

set_option autoImplicit false

public meta section

namespace LibsignalBinary.Proofs.Cli.VDecIpmTactics

open Lean Meta Elab Tactic
open AtomSep.IPM.Engine (parseEnvsEntailsCtx? pullEnvName? envLeaves)
open LibsignalBinary.Proofs.Cli.VDecIpmBase (
  ab_add ab_add_ofNat ptsTo_ab_add ptsToU8_ab_add ptsToU16_ab_add ptsToU32_ab_add
  ptsToU64_ab_add ptsToU128_ab_add ptsToUninit_ab_add
  u_split u_split_ab0 u_split_ab u_merge u_merge_ab0 u_merge_ab
  u_reclaim1 u_reclaim2 u_reclaim4 u_reclaim8 u_reclaim16 hide_hyp
)

/-- Extract a closed `Nat` from an `Expr` (`Nat` numeral, `OfNat.ofNat`, or closed `+`/`-`). -/
private partial def getNatLit? (e : Expr) : Option Nat :=
  let e := e.cleanupAnnotations
  if let some n := e.rawNatLit? then some n
  else match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, n, _]) => n.rawNatLit?
  | (``Nat.add, #[a, b]) | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
    match getNatLit? a, getNatLit? b with
    | some x, some y => some (x + y)
    | _, _ => none
  | (``Nat.sub, #[a, b]) | (``HSub.hSub, #[_, _, _, _, a, b]) =>
    match getNatLit? a, getNatLit? b with
    | some x, some y => some (x - y)
    | _, _ => none
  | _ => none

/-- Extract a `BitVec 64` constant numeral from `BitVec.ofNat 64 n` or `OfNat.ofNat n`. -/
private def getBv64Lit? (e : Expr) : Option Nat :=
  let e := e.cleanupAnnotations
  match e.getAppFnArgs with
  | (``BitVec.ofNat, #[_, n]) => getNatLit? n
  | (``OfNat.ofNat, #[_, n, _]) => getNatLit? n
  | _ => none

/-- Decompose `addr : BitVec 64` into `(base, offsetNat, addDepth)`. -/
private partial def splitBaseOff (addr : Expr) : Expr × Nat × Nat :=
  let a := addr.cleanupAnnotations
  match a.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, lhs, rhs]) =>
    if let some k := getBv64Lit? rhs then
      let (base, off, depth) := splitBaseOff lhs
      (base, off + k, depth + 1)
    else
      (a, 0, 0)
  | _ => (a, 0, 0)

/-- Look up the current spatial type of `hName` in the active IPM goal. -/
private def lookupSpatialType? (hName : String) : TacticM (Option Expr) := do
  let g ← getMainGoal
  g.withContext do
    let some (_, _, Δs, _) ← parseEnvsEntailsCtx? (← g.getType) | return none
    let some (p, _, _) ← pullEnvName? Δs hName | return none
    return some (← instantiateMVars p)

/-- Syntactically estimate the concrete byte length of a `List (BitVec 8)` expression,
    checking local hypotheses `h : bs.length = N` when needed. -/
private partial def inferBytesLen? (bs : Expr) (fuel : Nat := 8) : MetaM (Option Nat) := do
  if fuel == 0 then return none
  let bs := bs.cleanupAnnotations
  match bs.getAppFnArgs with
  | (``List.nil, _) => return some 0
  | (``List.cons, #[_, _, tail]) =>
    match ← inferBytesLen? tail (fuel - 1) with
    | some n => return some (n + 1)
    | none => return none
  | (``Arm64.leBytes16, _) => return some 2
  | (``Arm64.leBytes32, _) => return some 4
  | (``Arm64.leBytes64, _) => return some 8
  | (``Arm64.leBytes128, _) => return some 16
  | (``List.replicate, #[_, n, _]) => return getNatLit? n
  | (``List.take, #[_, n, xs]) =>
    if let some k := getNatLit? n then
      if let some l := ← inferBytesLen? xs (fuel - 1) then
        return some (min k l)
      return some k
    return none
  | (``List.drop, #[_, n, xs]) =>
    if let some k := getNatLit? n then
      if let some l := ← inferBytesLen? xs (fuel - 1) then
        return some (l - k)
    return none
  | (``HAppend.hAppend, #[_, _, _, _, a, b])
  | (``List.append, #[_, a, b]) =>
    match (← inferBytesLen? a (fuel - 1)), (← inferBytesLen? b (fuel - 1)) with
    | some la, some lb => return some (la + lb)
    | _, _ => return none
  | (``Vector.toList, #[_, n, _]) => return getNatLit? n
  | (nm, args) =>
    if nm.toString.endsWith "keyToBytes32" then
      return some 32
    if nm.toString.endsWith "x25519Pubkey" then
      return some 32
    if nm.toString.endsWith "blockToBytesLE" then
      return some 16
    if nm.toString.endsWith "toList" then
      for a in args do
        if let some n := getNatLit? a then
          return some n
    let lctx ← getLCtx
    for decl in lctx do
      if decl.isImplementationDetail then continue
      let ty ← instantiateMVars decl.type
      match ty.eq? with
      | some (_, lhs, rhs) =>
        match lhs.cleanupAnnotations.getAppFnArgs with
        | (``List.length, #[_, xs]) =>
          if let some n := getNatLit? rhs then
            if xs == bs || (← withTransparency .reducible (isDefEq xs bs)) then
              return some n
        | _ => pure ()
      | none => pure ()
    -- Try unfolding a local `let` binding if `bs` is an fvar
    if bs.isFVar then
      if let some val ← bs.fvarId!.getValue? then
        return ← inferBytesLen? val (fuel - 1)
    -- Try reducing head projection (e.g. `PublicKey.bytes.toList`)
    let bs' ← whnfR bs
    if bs' != bs then
      return ← inferBytesLen? bs' (fuel - 1)
    return none

/-- Run `t` silently; returns `true` if it succeeded without errors/sorries. -/
private def tryIpmTac (t : TSyntax `tactic) : TacticM Bool := do
  let saved ← saveState
  try
    withoutRecover <| Term.withoutErrToSorry <| evalTactic t
    return true
  catch _ =>
    restoreState saved
    return false

/-- Split a spatial `ptsToUninit` hypothesis into concrete sizes:
    `iSplitU h [s1, s2, ..., sk] as [h1 h2 ... hk]`. -/
elab "iSplitU " h:ident " [" szs:num,+ "] " "as" " [" outs:ident+ "]" : tactic => do
  let szArr := szs.getElems
  let outArr := outs
  if szArr.size != outArr.size then
    throwError "iSplitU: expected {szArr.size} output names, got {outArr.size}"
  if szArr.size < 2 then
    throwError "iSplitU: need at least 2 chunks"
  let sizes := szArr.map (·.getNat)
  let some ty ← lookupSpatialType? h.getId.toString
    | throwError "iSplitU: spatial hypothesis `{h}` not found"
  let (addr, totalOpt) ← match ty.cleanupAnnotations.getAppFnArgs with
    | (``AtomSep.ptsToUninit, #[addr, tot]) => pure (addr, getNatLit? tot)
    | _ => throwError "iSplitU: `{h}` is not `ptsToUninit`, got `{ty}`"
  let (_, startOff, depth) := splitBaseOff addr
  let sum := sizes.foldl (· + ·) 0
  if let some tot := totalOpt then
    if sum != tot then
      throwError "iSplitU: chunk sizes sum to {sum}, expected {tot}"
  let total := totalOpt.getD sum
  let mut curH : Ident := h
  let mut curOff : Nat := startOff
  let mut rem : Nat := total
  let mut atZeroBase : Bool := (depth == 0)
  for i in [:sizes.size - 1] do
    let s := sizes[i]!
    let nextRem := rem - s
    let outI := outArr[i]!
    let nextH : Ident :=
      if i + 2 == sizes.size then outArr[i + 1]!
      else mkIdent (Name.mkSimple s!"__isu_{i}")
    let kLit := Syntax.mkNumLit (toString rem)
    let sLit := Syntax.mkNumLit (toString s)
    let remLit := Syntax.mkNumLit (toString nextRem)
    if atZeroBase then
      let ok ← tryIpmTac
        (← `(tactic| iDestruct (VDecIpmBase.u_split_ab0 (k := $kLit) (m := $sLit) (n := $remLit) rfl) with [$curH:ident] as [$outI:ident $nextH:ident]))
      if !ok then
        evalTactic (← `(tactic| iDestruct (VDecIpmBase.u_split (k := $kLit) (m := $sLit) (n := $remLit) (by omega) (by bv_omega)) with [$curH:ident] as [$outI:ident $nextH:ident]))
      atZeroBase := false
    else
      let offLit := Syntax.mkNumLit (toString curOff)
      let off2Lit := Syntax.mkNumLit (toString (curOff + s))
      let ok ← tryIpmTac
        (← `(tactic| iDestruct (VDecIpmBase.u_split_ab (off := $offLit) (k := $kLit) (m := $sLit) (n := $remLit) (off2 := $off2Lit) rfl rfl) with [$curH:ident] as [$outI:ident $nextH:ident]))
      if !ok then
        evalTactic (← `(tactic| iDestruct (VDecIpmBase.u_split (k := $kLit) (m := $sLit) (n := $remLit) (by omega) (by bv_omega)) with [$curH:ident] as [$outI:ident $nextH:ident]))
    curH := nextH
    curOff := curOff + s
    rem := nextRem

private def splitOuterAdd2? (addr : Expr) : Option (Nat × Nat) :=
  match addr.cleanupAnnotations.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, lhs, rhs]) =>
    match getBv64Lit? rhs, lhs.cleanupAnnotations.getAppFnArgs with
    | some b, (``HAdd.hAdd, #[_, _, _, _, _, rhs1]) =>
      match getBv64Lit? rhs1 with
      | some a => some (a, b)
      | none => none
    | _, _ => none
  | _ => none

private def splitAddOfNatSum? (addr : Expr) : Option (Nat × Nat) :=
  match addr.cleanupAnnotations.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, _, rhs]) =>
    match rhs.cleanupAnnotations.getAppFnArgs with
    | (``BitVec.ofNat, #[_, sumE]) =>
      match sumE.cleanupAnnotations.getAppFnArgs with
      | (``Nat.add, #[aE, bE]) | (``HAdd.hAdd, #[_, _, _, _, aE, bE]) =>
        match getNatLit? aE, getNatLit? bE with
        | some a, some b => some (a, b)
        | _, _ => none
      | _ => none
    | _ => none
  | _ => none

private def normAbOne (h : Ident) : TacticM Unit := do
  let mut changed := true
  while changed do
    changed := false
    let some ty ← lookupSpatialType? h.getId.toString | break
    let tyc := ty.cleanupAnnotations
    let (fnName, args) := tyc.getAppFnArgs
    let normOne (lemmaId : Ident) (addr : Expr) : TacticM Bool := do
      let some (a, b) := splitOuterAdd2? addr | return false
      let aLit := Syntax.mkNumLit (toString a)
      let bLit := Syntax.mkNumLit (toString b)
      let cLit := Syntax.mkNumLit (toString (a + b))
      tryIpmTac (← `(tactic| iDestruct ($lemmaId _ (a := $aLit) (b := $bLit) (c := $cLit) rfl) with [$h:ident] as $h:ident))
    if fnName == ``AtomSep.ptsTo && args.size == 3 then
      changed ← normOne (mkIdent ``VDecIpmBase.ptsTo_ab_add) args[0]!
    else if fnName == ``AtomSep.ptsToU8 && args.size == 3 then
      changed ← normOne (mkIdent ``VDecIpmBase.ptsToU8_ab_add) args[0]!
    else if fnName == ``AtomSep.ptsToU16 && args.size == 3 then
      changed ← normOne (mkIdent ``VDecIpmBase.ptsToU16_ab_add) args[0]!
    else if fnName == ``AtomSep.ptsToU32 && args.size == 3 then
      changed ← normOne (mkIdent ``VDecIpmBase.ptsToU32_ab_add) args[0]!
    else if fnName == ``AtomSep.ptsToU64 && args.size == 3 then
      changed ← normOne (mkIdent ``VDecIpmBase.ptsToU64_ab_add) args[0]!
    else if fnName == ``AtomSep.ptsToU128 && args.size == 3 then
      changed ← normOne (mkIdent ``VDecIpmBase.ptsToU128_ab_add) args[0]!
    else if fnName == ``AtomSep.ptsToUninit && args.size == 2 then
      changed ← normOne (mkIdent ``VDecIpmBase.ptsToUninit_ab_add) args[0]!
    if !changed then
      let fn := tyc.getAppFn
      for idx in [:args.size] do
        let arg := args[idx]!
        let hit? : Option (Ident × Nat × Nat) :=
          if let some (a, b) := splitOuterAdd2? arg then some (mkIdent ``VDecIpmBase.ab_add, a, b)
          else if let some (a, b) := splitAddOfNatSum? arg then some (mkIdent ``VDecIpmBase.ab_add_ofNat, a, b)
          else none
        if let some (eqLem, a, b) := hit? then
          let aLit := Syntax.mkNumLit (toString a)
          let bLit := Syntax.mkNumLit (toString b)
          let cLit := Syntax.mkNumLit (toString (a + b))
          let lamStx ← (← getMainGoal).withContext do
            let bv64 := mkApp (mkConst ``BitVec) (mkRawNatLit 64)
            withLocalDeclD `p bv64 fun p => do
              let newArgs := args.set! idx p
              let body := mkAppN fn newArgs
              Lean.Elab.Term.exprToSyntax (← mkLambdaFVars #[p] body)
          let ok ← tryIpmTac (← `(tactic|
            iDestruct (AtomSep.Entails.of_eq (congrArg ($lamStx) ($eqLem _ (a := $aLit) (b := $bLit) (c := $cLit) rfl)))
              with [$h:ident] as $h:ident))
          if ok then
            changed := true
            break

/-- Normalize nested `base + a#64 + b#64` offsets in specified spatial hypotheses. -/
elab "iNormAb " "[" hs:ident+ "]" : tactic => do
  for h in hs do
    normAbOne h

/-- Normalize nested `base + a#64 + b#64` offsets across all spatial hypotheses in the goal. -/
elab "iNormAb" : tactic => do
  let g ← getMainGoal
  let names ← g.withContext do
    let some (_, _, Δs, _) ← parseEnvsEntailsCtx? (← g.getType) | return #[]
    let leaves ← envLeaves Δs
    return leaves.map fun (nm, _) => mkIdent (Name.mkSimple nm)
  for h in names do
    normAbOne h

/-- Collect local `h : _.length = N` hypotheses and `let`-values referenced in `bs` as simp lemmas. -/
private def collectLenSimpArgs (bs : Expr) : TacticM (Array (TSyntax ``Lean.Parser.Tactic.simpLemma) × Array Ident) := do
  (← getMainGoal).withContext do
    let lctx ← getLCtx
    let mut lems : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := #[]
    let mut unfoldNms : Array Name := #[]
    let mut seenFVars : Std.HashSet FVarId := {}
    let mut queue : List Expr := [bs]
    let mut fuel : Nat := 16
    while !queue.isEmpty && fuel > 0 do
      fuel := fuel - 1
      let e :: rest := queue | break
      queue := rest
      unfoldNms := e.foldConsts unfoldNms fun n acc =>
        let s := n.toString
        if (s.endsWith "keyToBytes32" || s.endsWith "blockToBytesLE") &&
            !acc.contains n then acc.push n else acc
      let fvars := (Lean.collectFVars {} e).fvarIds
      for fv in fvars do
        if !seenFVars.contains fv then
          seenFVars := seenFVars.insert fv
          if let some d := lctx.find? fv then
            if let some val := d.value? then
              queue := val :: queue
              if !d.isImplementationDetail && !d.userName.hasMacroScopes then
                let id := mkIdent d.userName
                lems := lems.push (← `(Lean.Parser.Tactic.simpLemma| $id:term))
    for decl in lctx do
      if decl.isImplementationDetail || decl.userName.hasMacroScopes then continue
      let ty ← instantiateMVars decl.type
      match ty.eq? with
      | some (_, lhs, rhs) =>
        if lhs.cleanupAnnotations.isAppOf ``List.length && (getNatLit? rhs).isSome then
          let id := mkIdent decl.userName
          lems := lems.push (← `(Lean.Parser.Tactic.simpLemma| $id:term))
      | none => pure ()
    return (lems, unfoldNms.map mkIdent)

/-- Build a fast, `simp only`-based proof term for `bs.length = N` (never invokes global `simp`/`simp_all`). -/
private def mkLenProofTerm (bs : Expr) : TacticM (TSyntax `term) := do
  let (lenLems, unfoldIds) ← collectLenSimpArgs bs
  let baseSimp : TSyntax `Lean.Parser.Tactic.tacticSeq ← `(tacticSeq|
    (simp only [List.length_take, List.length_drop, List.length_append,
      List.length_cons, List.length_nil, List.length_replicate,
      List.length_ofFn, List.length_map, List.length_range,
      AtomSep.Pure.leBytes16_length, AtomSep.Pure.leBytes32_length,
      AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes128_length, $lenLems,*]) <;> omega)
  let mut steps : Array (TSyntax `Lean.Parser.Tactic.tacticSeq) := #[← `(tacticSeq| with_reducible assumption)]
  if let some nm := bs.getAppFn.constName? then
    if nm.toString.endsWith ".toList" then
      let lenLem := mkIdent (nm.getPrefix ++ `toList_length)
      steps := steps.push (← `(tacticSeq| exact $lenLem _))
  steps := steps.push baseSimp
  if !unfoldIds.isEmpty then
    let mut unfoldAll : TSyntax `Lean.Parser.Tactic.tacticSeq := baseSimp
    for uId in unfoldIds.reverse do
      unfoldAll ← `(tacticSeq| (try unfold $uId:ident); ($unfoldAll))
    steps := steps.push unfoldAll
  let mut comb : TSyntax `Lean.Parser.Tactic.tacticSeq := steps.back!
  for idx in [:steps.size - 1] do
    let s := steps[steps.size - 2 - idx]!
    comb ← `(tacticSeq| first | $s | $comb)
  `(term| by $comb)

private def reclaimOneHyp (h : Ident) : TacticM Unit := do
  let some ty ← lookupSpatialType? h.getId.toString
    | throwError "iReclaimMerge: spatial hypothesis `{h}` not found"
  let (fnName, args) := ty.cleanupAnnotations.getAppFnArgs
  if fnName == ``AtomSep.ptsToUninit then
    return
  else if fnName == ``AtomSep.ptsToU8 then
    evalTactic (← `(tactic| iMod (AtomSep.IPM.ptsToU8_to_uninit _ _) with [$h:ident] as $h:ident))
  else if fnName == ``AtomSep.ptsToU16 then
    evalTactic (← `(tactic| iMod (AtomSep.IPM.ptsToU16_to_uninit _ _) with [$h:ident] as $h:ident))
  else if fnName == ``AtomSep.ptsToU32 then
    evalTactic (← `(tactic| iMod (AtomSep.IPM.ptsToU32_to_uninit _ _) with [$h:ident] as $h:ident))
  else if fnName == ``AtomSep.ptsToU64 then
    evalTactic (← `(tactic| iMod (AtomSep.IPM.ptsToU64_to_uninit _ _) with [$h:ident] as $h:ident))
  else if fnName == ``AtomSep.ptsToU128 then
    evalTactic (← `(tactic| iMod (AtomSep.IPM.ptsToU128_to_uninit _ _) with [$h:ident] as $h:ident))
  else if fnName == ``AtomSep.ptsTo && args.size == 3 then
    let bs := args[2]!.cleanupAnnotations
    match bs.getAppFnArgs with
    | (``List.cons, #[_, _, tail]) =>
      if tail.isAppOf ``List.nil then
        evalTactic (← `(tactic| iMod (VDecIpmBase.u_reclaim1 _ _) with [$h:ident] as $h:ident))
        return
    | (``Arm64.leBytes16, _) =>
      evalTactic (← `(tactic| iMod (VDecIpmBase.u_reclaim2 _ _) with [$h:ident] as $h:ident)); return
    | (``Arm64.leBytes32, _) =>
      evalTactic (← `(tactic| iMod (VDecIpmBase.u_reclaim4 _ _) with [$h:ident] as $h:ident)); return
    | (``Arm64.leBytes64, _) =>
      evalTactic (← `(tactic| iMod (VDecIpmBase.u_reclaim8 _ _) with [$h:ident] as $h:ident)); return
    | (``Arm64.leBytes128, _) =>
      evalTactic (← `(tactic| iMod (VDecIpmBase.u_reclaim16 _ _) with [$h:ident] as $h:ident)); return
    | _ => pure ()
    let lenOpt ← (← getMainGoal).withContext (inferBytesLen? bs)
    if let some n := lenOpt then
      let nLit := Syntax.mkNumLit (toString n)
      let bsStx ← (← getMainGoal).withContext (PrettyPrinter.delab bs)
      let lenPf ← mkLenProofTerm bs
      let ok ← tryIpmTac (← `(tactic|
        iMod (AtomSep.IPM.ptsTo_reclaim_len (bs := $bsStx) $nLit ($lenPf))
          with [$h:ident] as $h:ident))
      if ok then return
    evalTactic (← `(tactic| iMod (AtomSep.IPM.ptsTo_reclaim (addr := _) (bs := _)) with [$h:ident] as $h:ident))
  else
    throwError "iReclaimMerge: unsupported hypothesis `{h}` of type `{ty}`"

private def reclaimMergeCore (hs : Array Ident) (hOut : Ident) : TacticM Unit := do
  for h in hs do
    reclaimOneHyp h
  evalTactic (← `(tactic| iNormAb [$hs*]))
  if hs.size == 1 then
    if hs[0]!.getId != hOut.getId then
      evalTactic (← `(tactic| iRename $(hs[0]!) to $hOut))
    return
  let mut items : Array (Ident × Expr × Nat × Nat × Option Nat) := #[]
  for h in hs do
    let some ty ← lookupSpatialType? h.getId.toString
      | throwError "iReclaimMerge: `{h}` disappeared after reclaim"
    match ty.cleanupAnnotations.getAppFnArgs with
    | (``AtomSep.ptsToUninit, #[addr, lenE]) =>
      let (base, off, depth) := splitBaseOff addr
      items := items.push (h, base, off, depth, getNatLit? lenE)
    | _ => throwError "iReclaimMerge: expected `ptsToUninit` for `{h}`, got `{ty}`"
  let base0 := items[0]!.2.1
  let mut sameBase := true
  for it in items do
    if !(it.2.1 == base0 || (← (← getMainGoal).withContext (withTransparency .reducible (isDefEq it.2.1 base0)))) then
      sameBase := false
      break
  let ordered :=
    if sameBase then
      items.qsort (fun a b => a.2.2.1 < b.2.2.1)
    else
      items
  let mut accH : Ident := ordered[0]!.1
  let mut accOff : Nat := ordered[0]!.2.2.1
  let mut accDepth : Nat := ordered[0]!.2.2.2.1
  let mut accLen : Option Nat := ordered[0]!.2.2.2.2
  for i in [1:ordered.size] do
    let (curH, _, curOff, _, curLen) := ordered[i]!
    let nextH : Ident :=
      if i + 1 == ordered.size then hOut
      else mkIdent (Name.mkSimple s!"__irm_{i}")
    let merged ← match accLen, curLen with
      | some m, some n =>
        if sameBase && accOff + m == curOff then
          let mLit := Syntax.mkNumLit (toString m)
          let nLit := Syntax.mkNumLit (toString n)
          let kLit := Syntax.mkNumLit (toString (m + n))
          let ok ←
            if accDepth == 0 then
              tryIpmTac (← `(tactic| iDestruct (VDecIpmBase.u_merge_ab0 (m := $mLit) (n := $nLit) (k := $kLit) rfl) with [$accH:ident $curH:ident] as $nextH:ident))
            else
              let offLit := Syntax.mkNumLit (toString accOff)
              let off2Lit := Syntax.mkNumLit (toString curOff)
              tryIpmTac (← `(tactic| iDestruct (VDecIpmBase.u_merge_ab (off := $offLit) (m := $mLit) (n := $nLit) (k := $kLit) (off2 := $off2Lit) rfl rfl) with [$accH:ident $curH:ident] as $nextH:ident))
          if ok then
            accLen := some (m + n)
            pure true
          else pure false
        else pure false
      | _, _ => pure false
    if !merged then
      let ok ← tryIpmTac (← `(tactic| iDestruct (AtomSep.IPM.ptsToUninit_merge_at (by bv_omega)) with [$accH:ident $curH:ident] as $nextH:ident))
      if !ok then
        evalTactic (← `(tactic| iDestruct (VDecIpmBase.u_merge (m := _) (n := _) (by omega) (by bv_omega)) with [$accH:ident $curH:ident] as $nextH:ident))
      accLen := match accLen, curLen with | some m, some n => some (m + n) | _, _ => none
    accH := nextH

/-- Reclaim any `ptsTo`/`ptsToU*` hypotheses in `[h1 h2 ...]` to `ptsToUninit`,
    normalize nested offsets, sort contiguous chunks on a common base, and merge
    into a single `ptsToUninit` hypothesis `hOut`. -/
elab "iReclaimMerge " "[" hs:ident+ "]" " as " hOut:ident : tactic =>
  reclaimMergeCore hs hOut

/-- Alias for merging already-uninit (or mixed) chunks into `hOut`. -/
elab "iMergeU " "[" hs:ident+ "]" " as " hOut:ident : tactic =>
  reclaimMergeCore hs hOut

/-- Build a left-nested IPM destruct pattern `[[[h1 h2] h3] ... hk]` matching `iCombine`. -/
private def mkLeftNestedIPat (hs : Array Ident) : MacroM (TSyntax `ipat) := do
  let mut pat : TSyntax `ipat ← `(ipat| $(hs[0]!):ident)
  for i in [1:hs.size] do
    pat ← `(ipat| [$pat $(hs[i]!):ident])
  return pat

/-- Pick a plain simple name `pfx_k` fresh in both the Lean local context and IPM spatial env. -/
private def freshSimpleName (pfx : String) : TacticM Name := do
  let g ← getMainGoal
  g.withContext do
    let lctx ← getLCtx
    let mut used : Std.HashSet String := {}
    for d in lctx do
      used := used.insert d.userName.toString
    if let some (_, _, Δs, _) ← parseEnvsEntailsCtx? (← g.getType) then
      for (nm, _) in ← envLeaves Δs do
        used := used.insert nm
    let mut k := 0
    while used.contains s!"{pfx}_{k}" do
      k := k + 1
    return Name.mkSimple s!"{pfx}_{k}"

private def forAllGoals (act : TacticM Unit) : TacticM Unit := do
  let gs ← getGoals
  let mut out : List MVarId := []
  for g in gs do
    setGoals [g]
    act
    out := out ++ (← getGoals)
  setGoals out

/-- Core implementation of `iHide` / `iFocus`: hide `hs` behind `hide_hyp`, run `body`
    focused on the current goal, and unpack `hs` in every surviving subgoal. -/
private def hideAndRun (hs : Array Ident) (body : TSyntax `Lean.Parser.Tactic.tacticSeq) :
    TacticM Unit := do
  if hs.isEmpty then
    evalTactic body
    return
  focus do
    let sName ← freshSimpleName "__iHideS"
    let eqName ← freshSimpleName "__iHideEq"
    let hName ← freshSimpleName "__iHideH"
    let sSym := mkIdent sName
    let eqSym := mkIdent eqName
    let hSym := mkIdent hName
    let pS ← liftMacroM `(ipat| % $sSym)
    let pEq ← liftMacroM `(ipat| % $eqSym)
    let pH ← liftMacroM `(ipat| $hSym:ident)
    let pHide ← liftMacroM `(ipat| ⟨$pS, [$pEq $pH]⟩)
    if hs.size == 1 then
      let h0 := hs[0]!
      evalTactic (← `(tactic| iDestruct (VDecIpmBase.hide_hyp) with [$h0:ident] as $pHide))
      evalTactic body
      forAllGoals do
        if (← lookupSpatialType? hName.toString).isSome then
          evalTactic (← `(tactic| iDestruct ($eqSym) with [$hSym:ident] as $h0:ident))
          let _ ← tryIpmTac (← `(tactic| clear $eqSym $sSym))
    else
      let pat ← liftMacroM (mkLeftNestedIPat hs)
      let h0 := hs[0]!
      let hRest : Array Ident := hs.extract 1 hs.size
      evalTactic (← `(tactic| iCombine $h0 $hRest* as $hSym))
      evalTactic (← `(tactic| iDestruct (VDecIpmBase.hide_hyp) with [$hSym:ident] as $pHide))
      evalTactic body
      forAllGoals do
        if (← lookupSpatialType? hName.toString).isSome then
          evalTactic (← `(tactic| iDestruct ($eqSym) with [$hSym:ident] as $pat))
          let _ ← tryIpmTac (← `(tactic| clear $eqSym $sSym))

/-- Hide spatial hypotheses `[h1 ... hk]` behind `hide_hyp` while running `body`,
    then automatically unpack them back in every surviving subgoal. -/
elab "iHide " "[" hs:ident+ "]" " in " body:tacticSeq : tactic =>
  hideAndRun hs body

/-- Keep only `[keep1 ... keepk]` visible by automatically hiding all other spatial hypotheses
    behind `hide_hyp` while running `body`, then restoring them in every surviving subgoal. -/
elab "iKeep " "[" keeps:ident* "]" " in " body:tacticSeq : tactic => do
  let g ← getMainGoal
  let keepSet : Std.HashSet String :=
    keeps.foldl (fun s id => s.insert id.getId.toString) {}
  let toHide ← g.withContext do
    let some (_, _, Δs, _) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iKeep: goal is not an IPM goal"
    let leaves ← envLeaves Δs
    return leaves.filterMap fun (nm, _) =>
      if keepSet.contains nm then none else some (mkIdent (Name.mkSimple nm))
  hideAndRun toHide body

/-! ## Smart V2 Pair Load/Store Tactics (`wp_spq`, `wp_spq32`, `wp_sp64`, `wp_sp64_16`, `wp_lpq`, `wp_lp64`) -/

/-- Extract the address expression of a spatial `ptsTo` / `ptsToUninit` / `ptsToU*` hypothesis. -/
private def spatialAddr? (h : Ident) : TacticM (Option Expr) := do
  let some ty ← lookupSpatialType? h.getId.toString | return none
  let (fn, args) := ty.cleanupAnnotations.getAppFnArgs
  if (fn == ``AtomSep.ptsTo || fn == ``AtomSep.ptsToU8 || fn == ``AtomSep.ptsToU16 ||
      fn == ``AtomSep.ptsToU32 || fn == ``AtomSep.ptsToU64 || fn == ``AtomSep.ptsToU128 ||
      fn == ``AtomSep.ptsToUninit) && args.size ≥ 1 then
    return some args[0]!
  return none

/-- Build a syntax term representing `p + k#64` normalized when `p = base + a#64`. -/
private def mkAddrPlus (addr : Expr) (k : Nat) : MetaM (TSyntax `term) := do
  let (base, off, _) := splitBaseOff addr
  let baseStx ← PrettyPrinter.delab base
  let offLit := Syntax.mkNumLit (toString (off + k))
  `(term| $baseStx + BitVec.ofNat 64 $offLit)

private def delabExpr (e : Expr) : TacticM (TSyntax `term) := do
  (← getMainGoal).withContext (PrettyPrinter.delab e)

/-- Build a closed proof term for `p2 = p1 + k#64` without unassigned metavariables or `rfl` on BitVec `+`. -/
private def mkHp2Proof (a1 : Expr) (k : Nat) : TacticM (TSyntax `term) := do
  let (_, off, depth) := splitBaseOff a1
  if depth == 1 then
    let aLit := Syntax.mkNumLit (toString off)
    let bLit := Syntax.mkNumLit (toString k)
    let cLit := Syntax.mkNumLit (toString (off + k))
    `(term| by first | exact (VDecIpmBase.ab_add _ (a := $aLit) (b := $bLit) (c := $cLit) rfl).symm | bv_omega)
  else
    `(term| by first | (with_reducible rfl) | bv_omega)

/-- Proof term for `p1 = (envGet env idx).as64` avoiding deep `BitVec` unfolding in `rfl`. -/
private def mkHp1Proof : TacticM (TSyntax `term) :=
  `(term| by first | (dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; first | (with_reducible rfl) | bv_omega) | with_reducible assumption | bv_omega)

/-- Store-pair 2×16B into two separate `ptsToUninit 16` hyps `h1 h2`, without trailing `wp_steps`. -/
elab "wp_spq_raw " h1:ident h2:ident : tactic => do
  let some a1 ← spatialAddr? h1 | throwError "wp_spq_raw: `{h1}` not found"
  let some a2 ← spatialAddr? h2 | throwError "wp_spq_raw: `{h2}` not found"
  let p1 ← delabExpr a1
  let p2 ← delabExpr a2
  let hp1 ← mkHp1Proof
  let hp2 ← mkHp2Proof a1 16
  evalTactic (← `(tactic| (
    iApply (VDecIpmBase.v2_storePairQ_split $p1 $p2 ($hp1) ($hp2))
    iFrame [$h1 $h2]
    iIntros [$h1:ident $h2:ident])))

/-- Store-pair 2×16B into two separate `ptsToUninit 16` hyps `h1 h2`, then run `wp_steps`. -/
elab "wp_spq " h1:ident h2:ident : tactic => do
  evalTactic (← `(tactic| (wp_spq_raw $h1 $h2; wp_steps)))

/-- Store-pair 2×16B into one `ptsToUninit 32` hyp `h`, producing `[h1 h2]`, then `wp_steps`. -/
elab "wp_spq32 " h:ident " as " "[" h1:ident h2:ident "]" : tactic => do
  let some a1 ← spatialAddr? h | throwError "wp_spq32: `{h}` not found"
  let p1 ← delabExpr a1
  let p2 ← (← getMainGoal).withContext (mkAddrPlus a1 16)
  let hp1 ← mkHp1Proof
  let hp2 ← mkHp2Proof a1 16
  evalTactic (← `(tactic| (
    iApply (VDecIpmBase.v2_storePairQ_uninit $p1 $p2 ($hp1) ($hp2))
    iFrame [$h]
    iIntros [$h1:ident $h2:ident]
    wp_steps)))

/-- Store-pair 2×8B into two separate `ptsToUninit 8` hyps `h1 h2`, then `wp_steps`. -/
elab "wp_sp64 " h1:ident h2:ident : tactic => do
  let some a1 ← spatialAddr? h1 | throwError "wp_sp64: `{h1}` not found"
  let some a2 ← spatialAddr? h2 | throwError "wp_sp64: `{h2}` not found"
  let p1 ← delabExpr a1
  let p2 ← delabExpr a2
  let hp1 ← mkHp1Proof
  let hp2 ← mkHp2Proof a1 8
  evalTactic (← `(tactic| (
    iApply (VDecIpmBase.v2_storePair64_split $p1 $p2 ($hp1) ($hp2))
    iFrame [$h1 $h2]
    iIntros [$h1:ident $h2:ident]
    wp_steps)))

/-- Store-pair 2×8B into one `ptsToUninit 16` hyp `h`, producing `[h1 h2]`, then `wp_steps`. -/
elab "wp_sp64_16 " h:ident " as " "[" h1:ident h2:ident "]" : tactic => do
  let some a1 ← spatialAddr? h | throwError "wp_sp64_16: `{h}` not found"
  let p1 ← delabExpr a1
  let p2 ← (← getMainGoal).withContext (mkAddrPlus a1 8)
  let hp1 ← mkHp1Proof
  let hp2 ← mkHp2Proof a1 8
  evalTactic (← `(tactic| (
    iApply (VDecIpmBase.v2_storePair64_uninit $p1 $p2 ($hp1) ($hp2))
    iFrame [$h]
    iIntros [$h1:ident $h2:ident]
    wp_steps)))

/-- Load-pair 2×16B from spatial `ptsTo` hyps `h1 h2`, automatically discharging lengths. -/
elab "wp_lpq " h1:ident h2:ident : tactic => do
  let some ty1 ← lookupSpatialType? h1.getId.toString | throwError "wp_lpq: `{h1}` not found"
  let some ty2 ← lookupSpatialType? h2.getId.toString | throwError "wp_lpq: `{h2}` not found"
  let (a1, dq1, bs1) ← match ty1.cleanupAnnotations.getAppFnArgs with
    | (``AtomSep.ptsTo, #[a, dq, bs]) => pure (a, dq, bs)
    | _ => throwError "wp_lpq: `{h1}` is not `ptsTo`, got `{ty1}`"
  let (a2, bs2) ← match ty2.cleanupAnnotations.getAppFnArgs with
    | (``AtomSep.ptsTo, #[a, _, bs]) => pure (a, bs)
    | _ => throwError "wp_lpq: `{h2}` is not `ptsTo`, got `{ty2}`"
  let p1 ← delabExpr a1
  let p2 ← delabExpr a2
  let dqS ← delabExpr dq1
  let bs1S ← delabExpr bs1
  let bs2S ← delabExpr bs2
  let hp1 ← mkHp1Proof
  let hp2 ← mkHp2Proof a1 16
  let hlen1 ← mkLenProofTerm bs1
  let hlen2 ← mkLenProofTerm bs2
  evalTactic (← `(tactic| (
    iApply (VDecIpmBase.v2_loadPairQ $dqS $p1 $p2 (bs1 := $bs1S) (bs2 := $bs2S) ($hp1) ($hp2) ($hlen1) ($hlen2))
    iFrame [$h1 $h2]
    iIntros [$h1:ident $h2:ident]
    wp_steps)))

/-- Load-pair 2×8B from spatial `ptsTo` hyps `h1 h2`, automatically discharging lengths. -/
elab "wp_lp64 " h1:ident h2:ident : tactic => do
  let some ty1 ← lookupSpatialType? h1.getId.toString | throwError "wp_lp64: `{h1}` not found"
  let some ty2 ← lookupSpatialType? h2.getId.toString | throwError "wp_lp64: `{h2}` not found"
  let (a1, dq1, bs1) ← match ty1.cleanupAnnotations.getAppFnArgs with
    | (``AtomSep.ptsTo, #[a, dq, bs]) => pure (a, dq, bs)
    | _ => throwError "wp_lp64: `{h1}` is not `ptsTo`, got `{ty1}`"
  let (a2, bs2) ← match ty2.cleanupAnnotations.getAppFnArgs with
    | (``AtomSep.ptsTo, #[a, _, bs]) => pure (a, bs)
    | _ => throwError "wp_lp64: `{h2}` is not `ptsTo`, got `{ty2}`"
  let p1 ← delabExpr a1
  let p2 ← delabExpr a2
  let dqS ← delabExpr dq1
  let bs1S ← delabExpr bs1
  let bs2S ← delabExpr bs2
  let hp1 ← mkHp1Proof
  let hp2 ← mkHp2Proof a1 8
  let hlen1 ← mkLenProofTerm bs1
  let hlen2 ← mkLenProofTerm bs2
  evalTactic (← `(tactic| (
    iApply (VDecIpmBase.v2_loadPair64 $dqS $p1 $p2 (bs1 := $bs1S) (bs2 := $bs2S) ($hp1) ($hp2) ($hlen1) ($hlen2))
    iFrame [$h1 $h2]
    iIntros [$h1:ident $h2:ident]
    wp_steps)))

end LibsignalBinary.Proofs.Cli.VDecIpmTactics
