/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import ProofLib.IPM.Core
public meta import ProofLib.IPM.Engine

/-!
# Public IPM Tactic Language (`ProofLib.IPM.Tactics`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Design**: Dispatches automatically on every registered `IpmLogic` carrier (`AtomSep.SepProp`
  and any other registered separation-logic carrier) via `AtomSep.IPM.Engine.IpmOpsNames` with zero
  duplicated tactic code.
- **Public Surface** (~15 concise tactics):
  - Mode control: `iStart`, `iStop`
  - Intro & elimination: `iIntros pat*`, `iDestruct h as pat`, `iDestruct (e) as pat`
  - Connectives: `iExists t,*`, `iSplit`, `iSplitL [[h*]]`, `iSplitR [[h*]]`, `iPureIntro`, `iLeft`, `iRight`
  - Modalities: `iMod h as pat`, `iMod (e) as pat`, `iModIntro`, `iMaterialize h as ⟨%bs, %hlen, h'⟩`
  - Framing & application: `iFrame`, `iFrame [h*]`, `iFrame!`, `iApply h`, `iApply (e)`,
    `iSpecialize h with ...`, `iApplyWand hWand hArg as hOut`, `iPure h with e as %hp`,
    `iExact h`, `iAssumption`
  - Context management: `iClear h*`, `iRename h1 to h2`, `iCombine h1 h2 ... as h`,
    `iFocus h at off, len as [hSub hBack]`, `iFocusRo`, `iNorm`, `iUnfold [d,*]`
-/

public section

declare_syntax_cat ipat
syntax ident : ipat
syntax "#" ident : ipat
syntax "%" ident : ipat
syntax "_" : ipat
syntax "[" ipat+ "]" : ipat
syntax "⟨" sepBy1(ipat, ",") "⟩" : ipat
syntax "(" ipat " | " ipat ")" : ipat
syntax ">" ipat : ipat

declare_syntax_cat ipmWithHyp
syntax ident : ipmWithHyp
syntax "#" ident : ipmWithHyp

declare_syntax_cat ispecArg
syntax "%" term:max : ispecArg
syntax "#" ident : ispecArg
syntax term:max : ispecArg

end

public meta section

set_option autoImplicit false

namespace AtomSep.IPM

open Lean Meta Elab Tactic
open AtomSep.IPM AtomSep.IPM.Engine

/-! ## 1. Intro / Destruct Pattern AST & Parser -/

/-- Parsed IPM intro/destruct pattern. -/
inductive IPat where
  | ident (name : Name)
  | pers (name : Name)
  | pure (name : Name)
  | wild
  | conj (pats : List IPat)
  | tuple (pats : List IPat)
  | disj (l r : IPat)
  | mod (inner : IPat)
  deriving Inhabited

/-- Parse a `TSyntax `ipat` into an `IPat` AST. -/
partial def parseIPat (stx : TSyntax `ipat) : MacroM IPat := do
  match stx with
  | `(ipat| $id:ident) => return .ident id.getId
  | `(ipat| #$id:ident) => return .pers id.getId
  | `(ipat| %$id:ident) => return .pure id.getId
  | `(ipat| _) => return .wild
  | `(ipat| [$ps:ipat*]) =>
    let parsed ← ps.toList.mapM parseIPat
    return .conj parsed
  | `(ipat| ⟨$ps:ipat,*⟩) =>
    let parsed ← ps.getElems.toList.mapM parseIPat
    return .tuple parsed
  | `(ipat| ($l:ipat | $r:ipat)) =>
    return .disj (← parseIPat l) (← parseIPat r)
  | `(ipat| >$p:ipat) =>
    return .mod (← parseIPat p)
  | _ => Macro.throwErrorAt stx "unsupported IPM intro pattern"

/-! ## 1b. Quantifier Proof Helpers Over Any `IpmCtx` -/

private def mkSepExistsElimArgs (ctx : IpmCtx) (u : Level) (α : Expr) :
    Expr × Expr × Expr :=
  ctx.mkSepExistsElimArgs u α

private def mkSepExistsIntroArgs (ctx : IpmCtx) (u : Level) (α : Expr) :
    Expr × Expr :=
  ctx.mkSepExistsIntroArgs u α

private def mkSepForallIntroArgs (ctx : IpmCtx) (u : Level) (α : Expr) :
    Expr × Expr :=
  ctx.mkSepForallIntroArgs u α

private def mkSepForallElimArgs (ctx : IpmCtx) (u : Level) (α : Expr) :
    Expr × Expr :=
  ctx.mkSepForallElimArgs u α

private def parseEntailsOrEq (ctx : IpmCtx) (eVal eTy : Expr) :
    MetaM (Option (Expr × Expr × Expr)) := do
  if let some (a, b) := ctx.isEntails? eTy then
    return some (a, b, eVal)
  match eTy.getAppFnArgs with
  | (``Eq, #[_, a, b]) =>
    return some (a, b, ctx.mkEntailsOfEq a b eVal)
  | _ => return none

/-! ## 1c. Safe Head Reduction & Unfolding Helpers -/

/-- Reduce an expression at reducible transparency while unfolding local `let` free variables
    (never unfolding global definitions like `IRFn` or `FnMachCFG`). -/
private def whnfRZeta (e : Expr) : MetaM Expr :=
  withConfig (fun cfg => { cfg with zetaDelta := true }) <| whnfR e

/-- Check whether `info` is a large IR/CFG/WP constant that default-transparency `isDefEq`
    must never unfold. -/
private def isLargeBlobConst (info : ConstantInfo) : Bool :=
  match info with
  | .defnInfo d =>
    let retTy := d.type.getForallBody.getAppFn.constName?.getD .anonymous
    retTy == `VDec.IR.IRFn || retTy == `VDec.Lift.FnMachCFG ||
    retTy == `VDec.Lift.FnHints || retTy == `Arm64.Obj.CodeAtom ||
    info.name == `VDec.V2.wpBlockG || info.name == `VDec.V2.wpOpsG ||
    info.name == `VDec.V2.wpTermG || info.name == `VDec.V2.wpSwitchG
  | _ => false

/-- Check whether an expression references any large IR/CFG/WP constant. -/
private def exprHasLargeBlob (env : Environment) (e : Expr) : Bool :=
  e.getUsedConstants.any fun nm =>
    match env.find? nm with
    | some info => isLargeBlobConst info
    | none => false

private def thinWpWrapperNames : Array Name := #[
  `VDec.V2.wpBlock, `VDec.V2.wpOps, `VDec.V2.wpTerm, `VDec.V2.wpSwitch,
  `VDec.V2.CallCfg.ofFn, `VDec.V2.CallCfg.ofFnWith
]

private def whnfRZetaThin (e : Expr) : MetaM Expr := do
  let mut cur ← whnfRZeta e
  for _ in [0:3] do
    match cur.getAppFn.constName? with
    | some nm =>
      if thinWpWrapperNames.contains nm then
        if let some next ← unfoldDefinition? cur then
          cur ← whnfRZeta next
          continue
      break
    | none => break
  return cur

private def isDefEqCapped (maxHB : Nat) (a b : Expr) : MetaM Bool := do
  let saved ← saveState
  let curr ← IO.getNumHeartbeats
  let ctx0 ← readThe Core.Context
  let outerMax := ctx0.toCold.maxHeartbeats
  let outerInit := ctx0.toCold.initHeartbeats
  if outerMax > 0 && curr - outerInit ≥ outerMax then return false
  let localLim := maxHB * 1000
  let rem := if outerMax == 0 then localLim else outerMax - (curr - outerInit)
  let cap := Nat.min rem localLim
  if cap == 0 then return false
  let ok ← MonadRuntimeException.tryCatchRuntimeEx
    (withTheReader Core.Context
      (fun ctx => { ctx with toCold := { ctx.toCold with initHeartbeats := curr, maxHeartbeats := cap } }) do
      try
        withConfig (fun cfg => { cfg with zetaDelta := true }) <| isDefEq a b
      catch _ => return false)
    (fun _ => return false)
  if !ok then
    restoreState saved
  return ok

/-- `isDefEq` that tries reducible+`zetaDelta` first, and guards default-transparency fallback
    against unfolding huge `IRFn`/`FnMachCFG`/`FnHints`/`CodeAtom`/`wp*G` constants. -/
private partial def isDefEqSafe (a b : Expr) : MetaM Bool := do
  if ← withConfig (fun cfg => { cfg with zetaDelta := true }) <|
      withTransparency .reducible (isDefEq a b) then
    return true
  let env ← getEnv
  if !exprHasLargeBlob env a && !exprHasLargeBlob env b then
    return ← isDefEq a b
  -- Both sides involve a large IR/CFG/WP constant: unfold only thin wrappers (`wpBlock`,
  -- `CallCfg.ofFn`, etc.), match head + arguments structurally, and use a small heartbeat cap
  -- for any remaining definitional equality on blob-referencing subterms.
  let aR ← whnfRZetaThin a
  let bR ← whnfRZetaThin b
  let (fnA, argsA) := aR.getAppFnArgs
  let (fnB, argsB) := bR.getAppFnArgs
  if fnA != .anonymous && fnA == fnB && argsA.size == argsB.size then
    let saved ← saveState
    let mut allOk := true
    for i in [0:argsA.size] do
      let ai ← whnfRZetaThin argsA[i]!
      let bi ← whnfRZetaThin argsB[i]!
      if exprHasLargeBlob env ai || exprHasLargeBlob env bi then
        if !(← withConfig (fun cfg => { cfg with zetaDelta := true }) <|
            withTransparency .reducible (isDefEq ai bi)) then
          if !(← isDefEqCapped 20000 ai bi) then
            allOk := false
            break
      else
        if !(← isDefEqSafe ai bi) then
          allOk := false
          break
    if allOk then
      return true
    restoreState saved
  isDefEqCapped 20000 aR bR

private def specHeadProjNames : Array Name := #[
  `AtomSep.AbiSpec.pre, `AtomSep.AbiSpec.post,
  `AtomSep.ABI.V2.GenericCallSpec.pre, `AtomSep.ABI.V2.GenericCallSpec.post
]

private def specUnfoldNames : Array Name := #[
  `AtomSep.AbiSpec.pre, `AtomSep.AbiSpec.post, `AtomSep.AbiSpec.frame,
  `AtomSep.ABI.V2.GenericCallSpec.pre, `AtomSep.ABI.V2.GenericCallSpec.post,
  `AtomSep.ABI.V2.CallSpec.toAbiSpec, `AtomSep.ABI.V2.CallSpec.ofAbiSpec,
  `AtomSep.ABI.V2.CallSpec.frame,
  `AtomSep.ABI.V2.CallSpec.fn0, `AtomSep.ABI.V2.CallSpec.fn1, `AtomSep.ABI.V2.CallSpec.fn2,
  `AtomSep.ABI.V2.CallSpec.fn3, `AtomSep.ABI.V2.CallSpec.fn4, `AtomSep.ABI.V2.CallSpec.fn5,
  `AtomSep.ABI.V2.CallSpec.fn6, `AtomSep.ABI.V2.CallSpec.fn7, `AtomSep.ABI.V2.CallSpec.fn8,
  `AtomSep.ABI.V2.CallSpec.fn0_void, `AtomSep.ABI.V2.CallSpec.fn1_void, `AtomSep.ABI.V2.CallSpec.fn2_void,
  `AtomSep.ABI.V2.CallSpec.fn3_void, `AtomSep.ABI.V2.CallSpec.fn4_void, `AtomSep.ABI.V2.CallSpec.fn5_void,
  `AtomSep.ABI.V2.CallSpec.fn6_void, `AtomSep.ABI.V2.CallSpec.fn7_void, `AtomSep.ABI.V2.CallSpec.fn8_void,
  `AtomSep.ABI.V2.CallSpec.fn0_pair, `AtomSep.ABI.V2.CallSpec.fn1_pair, `AtomSep.ABI.V2.CallSpec.fn2_pair,
  `AtomSep.ABI.V2.CallSpec.fn3_pair, `AtomSep.ABI.V2.CallSpec.fn4_pair,
  `AtomSep.ABI.V2.CallSpec.sret0, `AtomSep.ABI.V2.CallSpec.sret1, `AtomSep.ABI.V2.CallSpec.sret2,
  `AtomSep.ABI.V2.CallSpec.sret3, `AtomSep.ABI.V2.CallSpec.sret4,
  `AtomSep.ABI.V2.CallSpec.fn_v1, `AtomSep.ABI.V2.CallSpec.fn_v2,
  `AtomSep.ABI.V2.CallSpec.fn_x1_v1, `AtomSep.ABI.V2.CallSpec.fn_x2_v1,
  `AtomSep.ABI.V2.CallSpec.fn_x1_v1_pair,
  `AtomSep.ABI.V2.CallSpec.fn_v1_ret_v1, `AtomSep.ABI.V2.CallSpec.fn_v2_ret_v1,
  `AtomSep.ABI.V2.CallSpec.fn_x1_v1_ret_v1,
  `AtomSep.ABI.V2.CallSpec.fn_v1_void, `AtomSep.ABI.V2.CallSpec.fn_x1_v1_void,
  `AtomSep.ABI.V2.CallSpec.a64, `AtomSep.ABI.V2.CallSpec.a128,
  `AtomSep.ABI.V2.AbiVal.as64, `AtomSep.ABI.V2.AbiVal.as128
]

private def isSpecProjectionHead (e : Expr) : Bool :=
  match e.getAppFn with
  | .const nm _ => specHeadProjNames.contains nm
  | .proj structName _ _ =>
    structName == `AtomSep.AbiSpec || structName == `AtomSep.ABI.V2.GenericCallSpec
  | _ => false

private def isSpecRetDef (env : Environment) (nm : Name) : Bool :=
  match env.find? nm with
  | some (.defnInfo d) =>
    let retHead := d.type.getForallBody.getAppFn.constName?.getD .anonymous
    retHead == `AtomSep.AbiSpec || retHead == `AtomSep.ABI.V2.CallSpec ||
    retHead == `AtomSep.ABI.V2.GenericCallSpec
  | _ => false

/-- Try `whnfRZeta` on an IPM formula `e`, and if the resulting head is `AbiSpec.{pre,post}` or
    `GenericCallSpec.{pre,post}`, run one targeted `dsimp` unfolding spec wrappers and reducible
    heads. Returns `some e'` iff `e'` differs from `e`. -/
private def reduceIpmHead? (e : Expr) : MetaM (Option Expr) := do
  let e1 ← whnfRZeta e
  if isSpecProjectionHead e1 then
    let env ← getEnv
    let mut unfoldSet : NameSet := {}
    for nm in specUnfoldNames do
      if env.contains nm then
        unfoldSet := unfoldSet.insert nm
    let mut frontier : Array Expr := #[e1]
    for _ in [0:2] do
      let mut next : Array Expr := #[]
      for cur in frontier do
        for nm in cur.getUsedConstants do
          if !unfoldSet.contains nm && isSpecRetDef env nm then
            unfoldSet := unfoldSet.insert nm
            if let some (.defnInfo d) := env.find? nm then
              next := next.push d.value
      frontier := next
      if frontier.isEmpty then break
    let mut thms : SimpTheorems := {}
    for nm in unfoldSet do
      thms ← thms.addDeclToUnfold nm
    let simpCtx ← Simp.mkContext { zetaDelta := true, dsimp := true }
      (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    let (e2, _) ←
      try Lean.Meta.dsimp e1 simpCtx
      catch _ => Pure.pure (e1, {})
    let e3 ← whnfRZeta e2
    return if e3 != e then some e3 else none
  if e1 != e then
    return some e1
  -- Last-resort 1-step unfold of a non-primitive user spatial `def` (e.g. a recursive ownership
  -- predicate applied to `idx + 1` or `x :: xs`), strictly bounded and never touching sealed ops.
  if let some fnNm := e1.getAppFn.constName? then
    let isProtected :=
      fnNm == `AtomSep.ptsTo || fnNm == `AtomSep.ptsToUninit ||
      fnNm == `AtomSep.ptsToU8 || fnNm == `AtomSep.ptsToU16 || fnNm == `AtomSep.ptsToU32 ||
      fnNm == `AtomSep.ptsToU64 || fnNm == `AtomSep.ptsToU128 ||
      fnNm == `AtomSep.sepConj || fnNm == `AtomSep.sepImp || fnNm == `AtomSep.sepAnd ||
      fnNm == `AtomSep.sepOr || fnNm == `AtomSep.pers || fnNm == `AtomSep.bupd ||
      fnNm == `AtomSep.pure || fnNm == `AtomSep.emp ||
      fnNm == `AtomSep.sepExists || fnNm == `AtomSep.sepForall ||
      fnNm == `AtomSep.IPM.IpmLogic.ptsTo || fnNm == `AtomSep.IPM.IpmLogic.ptsToUninit ||
      fnNm == `AtomSep.IPM.IpmLogic.sepConj || fnNm == `AtomSep.IPM.IpmLogic.sepImp ||
      fnNm == `AtomSep.IPM.IpmLogic.sepAnd || fnNm == `AtomSep.IPM.IpmLogic.sepOr ||
      fnNm == `AtomSep.IPM.IpmLogic.pers || fnNm == `AtomSep.IPM.IpmLogic.bupd ||
      fnNm == `AtomSep.IPM.IpmLogic.pure || fnNm == `AtomSep.IPM.IpmLogic.emp ||
      fnNm == `AtomSep.IPM.IpmLogic.sepExistsT || fnNm == `AtomSep.IPM.IpmLogic.sepForallT ||
      fnNm == `AtomSep.ABI.V2.FnSpecAt || fnNm == `AtomSep.ObjLink.CodeAtomLoaded ||
      fnNm == `AtomSep.ObjLink.RODataAtomLoaded || fnNm == `AtomSep.ObjLink.AtomVeneersLoaded ||
      fnNm == `VDec.V2.wpBlockG || fnNm == `VDec.V2.wpOpsG || fnNm == `VDec.V2.wpTermG
    if !isProtected then
      let curr ← IO.getNumHeartbeats
      let ctx0 ← readThe Core.Context
      let outerMax := ctx0.toCold.maxHeartbeats
      let outerInit := ctx0.toCold.initHeartbeats
      let localLim := 15000 * 1000
      let cap := if outerMax == 0 then localLim else min localLim (outerMax - (curr - outerInit))
      if cap > 0 then
        let res? ← MonadRuntimeException.tryCatchRuntimeEx
          (withTheReader Core.Context
            (fun ctx => { ctx with toCold := { ctx.toCold with initHeartbeats := curr, maxHeartbeats := cap } }) do
            try unfoldDefinition? e1 catch _ => Pure.pure none)
          (fun _ => Pure.pure none)
        if let some u := res? then
          let u' ← whnfRZeta u
          if u' != e1 then
            return some u'
  return none

/-! ## 2. Pattern Elimination Engine on a Named Spatial Hypothesis -/

/-- Reduce `.proj` and projection-function applications on syntactic constructor literals
    (`C.mk ...`) inside `e`, without unfolding any global constants and skipping `List.cons` chains
    longer than 24 elements (capped at depth 40). -/
private partial def reduceLiteralCtorProjsAux (env : Environment) (depth consRun : Nat)
    (e : Expr) : Expr :=
  if depth == 0 then e
  else
    match e with
    | .proj sName idx b =>
      let b' := reduceLiteralCtorProjsAux env (depth - 1) 0 b
      let bClean := b'.consumeMData
      match bClean.getAppFn.constName? with
      | some ctorName =>
        match env.find? ctorName with
        | some (.ctorInfo ci) =>
          let cArgs := bClean.getAppArgs
          let fieldIdx := ci.numParams + idx
          if h : fieldIdx < cArgs.size then cArgs[fieldIdx]
          else if b' == b then e else .proj sName idx b'
        | _ => if b' == b then e else .proj sName idx b'
      | none => if b' == b then e else .proj sName idx b'
    | .app .. =>
      e.withApp fun fn args =>
        if fn.isConstOf ``List.cons && args.size == 3 then
          if consRun ≥ 24 then e
          else
            let hd' := reduceLiteralCtorProjsAux env (depth - 1) 0 args[1]!
            let tl' := reduceLiteralCtorProjsAux env (depth - 1) (consRun + 1) args[2]!
            if hd' == args[1]! && tl' == args[2]! then e
            else mkApp3 fn args[0]! hd' tl'
        else
          let fn' := reduceLiteralCtorProjsAux env (depth - 1) 0 fn
          let args' := args.map (reduceLiteralCtorProjsAux env (depth - 1) 0)
          let reduced? : Option Expr :=
            match fn'.constName? with
            | some fnName =>
              match env.getProjectionFnInfo? fnName with
              | some info =>
                if h : info.numParams < args'.size then
                  let major := args'[info.numParams].consumeMData
                  if major.getAppFn.constName? == some info.ctorName then
                    let cArgs := major.getAppArgs
                    let fieldIdx := info.numParams + info.i
                    if h2 : fieldIdx < cArgs.size then
                      let trailing := args'.extract (info.numParams + 1) args'.size
                      some (mkAppN cArgs[fieldIdx] trailing).headBeta
                    else none
                  else none
                else none
              | none => none
            | none => none
          match reduced? with
          | some res => res
          | none =>
            if fn' == fn && args' == args then e
            else mkAppN fn' args'
    | .lam n d b bi =>
      let d' := reduceLiteralCtorProjsAux env (depth - 1) 0 d
      let b' := reduceLiteralCtorProjsAux env (depth - 1) 0 b
      if d' == d && b' == b then e else .lam n d' b' bi
    | .forallE n d b bi =>
      let d' := reduceLiteralCtorProjsAux env (depth - 1) 0 d
      let b' := reduceLiteralCtorProjsAux env (depth - 1) 0 b
      if d' == d && b' == b then e else .forallE n d' b' bi
    | .letE n t v b nonDep =>
      let t' := reduceLiteralCtorProjsAux env (depth - 1) 0 t
      let v' := reduceLiteralCtorProjsAux env (depth - 1) 0 v
      let b' := reduceLiteralCtorProjsAux env (depth - 1) 0 b
      if t' == t && v' == v && b' == b then e else .letE n t' v' b' nonDep
    | .mdata m b =>
      let b' := reduceLiteralCtorProjsAux env (depth - 1) 0 b
      if b' == b then e else .mdata m b'
    | _ => e

/-- Reduce syntactic literal-constructor projections in `e` without unfolding any constants. -/
private def reduceLiteralCtorProjs (env : Environment) (e : Expr) : Expr :=
  reduceLiteralCtorProjsAux env 40 0 e

/-- If local hypothesis `fvar` is a `Prop` containing literal constructor projections
    (e.g. `{ x0 := a, x1 := b }.x1`), reduce them in place so `rcases`/`subst`/`omega` work
    immediately after `iDestruct ... as [%h ...]` or `iIntros %h`. -/
private def reducePureHypLiteralCtorProjs (g : MVarId) (fvar : FVarId) : MetaM MVarId := do
  g.withContext do
    let ldecl ← fvar.getDecl
    let ty ← instantiateMVars ldecl.type
    if !(← Meta.isProp ty) then return g
    let ty' := reduceLiteralCtorProjs (← getEnv) ty.headBeta
    if ty' == ty then return g
    try g.replaceLocalDeclDefEq fvar ty' catch _ => return g

/-- Apply an `IPat` to a named spatial hypothesis `hName` in `EnvsEntails Δp Δs Q`,
    returning all resulting subgoals. -/
partial def destructSpatialHyp (mvarId : MVarId) (hName : String) (pat : IPat) :
    TacticM (List MVarId) := do
  let mvarId ← normIpmGoal mvarId
  mvarId.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← mvarId.getType)
      | throwError "IPM: expected EnvsEntails goal"
    let some (p0, Δs', hpull) ← pullEnvName? Δs hName
      | throwError "IPM: spatial hypothesis `{hName}` not found"
    let p0 ← instantiateMVars p0
    let rec go (p : Expr) (didReduce : Bool) : TacticM (List MVarId) := do
      let retryOr (err : MessageData) : TacticM (List MVarId) := do
        if !didReduce then
          if let some p' ← reduceIpmHead? p then
            return ← go p' true
        throwError err
      match pat with
      | .wild =>
        let prf := ctx.mkApp ``EnvsEntails.elim_spatial_clear #[Δp, Δs, Δs', p0, Q, hpull]
        let [g] ← mvarId.apply prf | throwError "IPM: clear failed"
        return [← normIpmGoal g]
      | .ident nm =>
        let newName := nm.toString
        if newName == hName then
          return [mvarId]
        let he := ctx.mkEntailsRefl p0
        let prf := ctx.mkApp ``EnvsEntails.elim_spatial_entails
          #[mkStrLit newName, Δp, Δs, Δs', p0, p0, Q, hpull, he]
        let [g] ← mvarId.apply prf | throwError "IPM: rename failed"
        return [← normIpmGoal g]
      | .pers nm =>
        let newName := nm.toString
        if let some inner := ctx.isPers? p then
          let prf := ctx.mkApp ``EnvsEntails.elim_spatial_box
            #[mkStrLit newName, Δp, Δs, Δs', inner, Q, hpull]
          let [g] ← mvarId.apply prf | throwError "IPM: box elim failed"
          return [← normIpmGoal g]
        else if let some inst ← trySynthPersistentCtx? ctx p then
          let prf := ctx.mkApp ``EnvsEntails.elim_spatial_persistentG
            #[mkStrLit newName, Δp, Δs, Δs', p, Q, inst, hpull]
          let [g] ← mvarId.apply prf | throwError "IPM: persistent intro failed"
          return [← normIpmGoal g]
        else
          retryOr m!"IPM: hypothesis `{hName}` of type `{p}` is not `□ _` and has no `SepPersistent` instance"
      | .pure nm =>
        if let some φ := ctx.isPure? p then
          let prf := ctx.mkApp ``EnvsEntails.elim_spatial_pure #[Δp, Δs, Δs', φ, Q, hpull]
          let [g] ← mvarId.apply prf | throwError "IPM: pure elim failed"
          let (fv, g') ← g.intro nm
          let g' ← reducePureHypLiteralCtorProjs g' fv
          return [← normIpmGoal g']
        else
          retryOr m!"IPM: expected `⌜φ⌝` for `%{nm}`, got `{p}`"
      | .mod inner =>
        if let some pInner := ctx.isBupd? p then
          let some inst ← trySynthElimBupdCtx? ctx Q
            | throwError "IPM: goal `{Q}` does not have an `ElimBupd` instance"
          let tmp ← freshName Δp Δs' "__mod"
          let prf := ctx.mkApp ``EnvsEntails.elim_spatial_bupd
            #[mkStrLit tmp, Δp, Δs, Δs', pInner, Q, inst, hpull]
          let [g] ← mvarId.apply prf | throwError "IPM: bupd elim failed"
          destructSpatialHyp g tmp inner
        else
          retryOr m!"IPM: expected `|==> _` for `>` pattern, got `{p}`"
      | .disj pl pr =>
        if let some (p1, p2) := ctx.isSepOr? p then
          let n1 ← freshName Δp Δs' "__orL"
          let n2 ← freshName Δp Δs' "__orR"
          let prf := ctx.mkApp ``EnvsEntails.elim_spatial_or
            #[mkStrLit n1, mkStrLit n2, Δp, Δs, Δs', p1, p2, Q, hpull]
          let [g1, g2] ← mvarId.apply prf | throwError "IPM: sepOr elim failed"
          let gs1 ← destructSpatialHyp g1 n1 pl
          let gs2 ← destructSpatialHyp g2 n2 pr
          return gs1 ++ gs2
        else
          retryOr m!"IPM: expected `P ∨ₛ Q` for `(_ | _)` pattern, got `{p}`"
      | .conj ps =>
        match ps with
        | [] => return [mvarId]
        | [p1] => destructSpatialHyp mvarId hName p1
        | p1 :: rest =>
          let restPat := match rest with | [r] => r | rs => .conj rs
          if let some (a, b) := ctx.isSepConj? p then
            let n1 ← freshName Δp Δs' "__c1"
            let n2 ← freshName Δp (ctx.mkEnvMkNode Δs' (ctx.mkEnvLeaf (mkStrLit n1) a)) "__c2"
            let prf := ctx.mkApp ``EnvsEntails.elim_spatial_sepConj
              #[mkStrLit n1, mkStrLit n2, Δp, Δs, Δs', a, b, Q, hpull]
            let [g] ← mvarId.apply prf | throwError "IPM: sepConj elim failed"
            let gs1 ← destructSpatialHyp g n1 p1
            let mut out : List MVarId := []
            for g1 in gs1 do
              out := out ++ (← destructSpatialHyp g1 n2 restPat)
            return out
          else if let some inner := ctx.isPers? p then
            if let some (a, b) := ctx.isSepConj? inner then
              let pa := ctx.mkPers a
              let n1 ← freshName Δp Δs' "__bc1"
              let n2 ← freshName Δp (ctx.mkEnvMkNode Δs' (ctx.mkEnvLeaf (mkStrLit n1) pa)) "__bc2"
              let prf := ctx.mkApp ``EnvsEntails.elim_spatial_box_sepConj
                #[mkStrLit n1, mkStrLit n2, Δp, Δs, Δs', a, b, Q, hpull]
              let [g] ← mvarId.apply prf | throwError "IPM: box sepConj elim failed"
              let gs1 ← destructSpatialHyp g n1 p1
              let mut out : List MVarId := []
              for g1 in gs1 do
                out := out ++ (← destructSpatialHyp g1 n2 restPat)
              return out
            else
              retryOr m!"IPM: expected `P ∗ Q` for `[...]` pattern, got `{p}`"
          else if let some φ := ctx.isPure? p then
            let rec isPureOnlyPat : IPat → Bool
              | .pure _ | .wild | .ident _ => true
              | .conj qs | .tuple qs => qs.all isPureOnlyPat
              | _ => false
            let rec destructLeanAnd (g : MVarId) (fv : FVarId) (pat : IPat) : TacticM (List MVarId) := do
              match pat with
              | .wild =>
                let g' ← try g.clear fv catch _ => Pure.pure g
                return [g']
              | .pure nm | .ident nm =>
                let g' ← g.withContext do
                  let lctx ← getLCtx
                  if let some d := lctx.find? fv then
                    if d.userName == nm then return g
                  let (newFv, g1) ← g.note nm (.fvar fv)
                  let g2 ← try g1.clear fv catch _ => Pure.pure g1
                  let _ := newFv
                  return g2
                return [g']
              | .conj qs | .tuple qs =>
                match qs with
                | [] => return [g]
                | [q1] => destructLeanAnd g fv q1
                | q1 :: qrest =>
                  let ty ← g.withContext do whnfR (← fv.getType)
                  if ty.isAppOfArity ``And 2 then
                    let a := ty.getArg! 0
                    let b := ty.getArg! 1
                    let n1 := match q1 with | .pure nm | .ident nm => nm | _ => `_h1
                    let n2 := match qrest with | [.pure nm] | [.ident nm] => nm | _ => `_h2
                    let (fv1, g1) ← g.note n1 (mkApp3 (mkConst ``And.left) a b (.fvar fv))
                    let (fv2, g2) ← g1.note n2 (mkApp3 (mkConst ``And.right) a b (.fvar fv))
                    let g3 ← try g2.clear fv catch _ => Pure.pure g2
                    let gs1 ← destructLeanAnd g3 fv1 q1
                    let qRestPat := match qrest with | [r] => r | rs => .conj rs
                    let mut out : List MVarId := []
                    for ga in gs1 do
                      out := out ++ (← destructLeanAnd ga fv2 qRestPat)
                    return out
                  else
                    throwError "IPM: expected `P ∧ Q` for pure `[...]` pattern, got `{ty}`"
              | _ => throwError "IPM: unsupported pattern inside pure `[...]`"
            let φR ← whnfR φ
            if φR.isAppOfArity ``And 2 && ps.all isPureOnlyPat then
              let prf := ctx.mkApp ``EnvsEntails.elim_spatial_pure #[Δp, Δs, Δs', φ, Q, hpull]
              let [g] ← mvarId.apply prf | throwError "IPM: pure elim failed"
              let (fv, g') ← g.intro `_hpure
              destructLeanAnd g' fv (.conj ps)
            else
              retryOr m!"IPM: expected `P ∗ Q` for `[...]` pattern, got `{p}`"
          else
            retryOr m!"IPM: expected `P ∗ Q` for `[...]` pattern, got `{p}`"
      | .tuple ps =>
        match ps with
        | [] => return [mvarId]
        | [p1] => destructSpatialHyp mvarId hName p1
        | p1 :: rest =>
          let restPat := match rest with | [r] => r | rs => .tuple rs
          if let some (u, α, Φ) := ctx.isSepExists? p then
            let tmp ← freshName Δp Δs' "__ex"
            let (ex, hexElim, hexL) := mkSepExistsElimArgs ctx u α
            let prf := ctx.mkApp ``EnvsEntails.elim_spatial_existsG
              #[α, ex, hexElim, hexL, mkStrLit tmp, Δp, Δs, Δs', Φ, Q, hpull] [u]
            let [g] ← mvarId.apply prf | throwError "IPM: sepExists elim failed"
            let varName := match p1 with
              | .pure nm => nm
              | .ident nm => nm
              | .wild => `_
              | _ => `x
            let (_, g') ← g.intro varName
            destructSpatialHyp g' tmp restPat
          else if let some (a, b) := ctx.isSepConj? p then
            let n1 ← freshName Δp Δs' "__t1"
            let n2 ← freshName Δp (ctx.mkEnvMkNode Δs' (ctx.mkEnvLeaf (mkStrLit n1) a)) "__t2"
            let prf := ctx.mkApp ``EnvsEntails.elim_spatial_sepConj
              #[mkStrLit n1, mkStrLit n2, Δp, Δs, Δs', a, b, Q, hpull]
            let [g] ← mvarId.apply prf | throwError "IPM: sepConj tuple elim failed"
            let gs1 ← destructSpatialHyp g n1 p1
            let mut out : List MVarId := []
            for g1 in gs1 do
              out := out ++ (← destructSpatialHyp g1 n2 restPat)
            return out
          else
            retryOr m!"IPM: expected `∃ₛ` or `∗` for `⟨...⟩` pattern, got `{p}`"
    go p0 false

/-- Introduce one `IPat` from the goal (`∀`, `∀ₛ`, `⌜φ⌝ -∗`, `P -∗`, `□ P -∗`). -/
partial def introOnePat (mvarId : MVarId) (pat : IPat) : TacticM (List MVarId) := do
  let mvarId ← normIpmGoal mvarId
  mvarId.withContext do
    let ty ← instantiateMVars (← mvarId.getType)
    -- Plain Lean `∀` / `→` binder outside `EnvsEntails`:
    if ty.isForall then
      match pat with
      | .pure nm =>
        let (fv, g) ← mvarId.intro nm
        let g ← reducePureHypLiteralCtorProjs g fv
        return [g]
      | .ident nm =>
        let (_, g) ← mvarId.intro nm
        return [g]
      | .wild =>
        let (_, g) ← mvarId.intro `_
        return [g]
      | _ =>
        throwError "IPM iIntros: expected `%x` or `_` for Lean `∀` binder"
    -- Auto-enter IPM if not already in `EnvsEntails`:
    let (mvarId, freshH?) ←
      if (← parseEnvsEntailsCtx? ty).isSome then
        Pure.pure (mvarId, none)
      else
        ensureIpmGoal mvarId
    -- If entering IPM created a fresh spatial hypothesis `"H"`, destruct IT with `pat`!
    if let some hName := freshH? then
      return ← destructSpatialHyp mvarId hName pat
    -- Otherwise introduce from the goal `Q` inside `EnvsEntails Δp Δs Q`:
    mvarId.withContext do
      let some (ctx, Δp, Δs, Q0) ← parseEnvsEntailsCtx? (← mvarId.getType)
        | throwError "IPM iIntros: expected EnvsEntails goal"
      let Q0 ← instantiateMVars Q0
      let rec goIntro (gCur : MVarId) (Q : Expr) (didReduce : Bool) : TacticM (List MVarId) := do
        if let some (u, α, Φ) := ctx.isSepForall? Q then
          let (fa, hfaIntro) := mkSepForallIntroArgs ctx u α
          let prf := ctx.mkApp ``EnvsEntails.forall_introG #[α, fa, hfaIntro, Δp, Δs, Φ] [u]
          let [g] ← gCur.apply prf | throwError "IPM iIntros: forall_intro failed"
          let nm := match pat with
            | .pure n | .ident n => n
            | .wild => `_
            | _ => `x
          let (_, g') ← g.intro nm
          return [← normIpmGoal g']
        else if let some (p0, q) := ctx.isSepImp? Q then
          match pat with
          | .pure nm =>
            let p ← match ctx.isPure? p0 with
              | some _ => Pure.pure p0
              | none => Pure.pure ((← reduceIpmHead? p0).getD p0)
            if let some φ := ctx.isPure? p then
              let gCur ← if p != p0 then
                  gCur.replaceTargetDefEq (ctx.mkEnvsEntails Δp Δs (ctx.mkSepImp p q))
                else Pure.pure gCur
              let prf := ctx.mkApp ``EnvsEntails.wand_intro_pure #[Δp, Δs, φ, q]
              let [g] ← gCur.apply prf | throwError "IPM iIntros: wand_intro_pure failed"
              let (fv, g') ← g.intro nm
              let g' ← reducePureHypLiteralCtorProjs g' fv
              return [← normIpmGoal g']
            else
              throwError "IPM iIntros: expected `⌜φ⌝ -∗ _` for `%{nm}`, got `{Q}`"
          | .wild =>
            let prf := ctx.mkApp ``EnvsEntails.wand_intro_drop #[Δp, Δs, p0, q]
            let [g] ← gCur.apply prf | throwError "IPM iIntros: wand_intro_drop failed"
            return [← normIpmGoal g]
          | .pers nm =>
            let p ← match ctx.isPers? p0 with
              | some _ => Pure.pure p0
              | none =>
                if (← trySynthPersistentCtx? ctx p0).isSome then Pure.pure p0
                else Pure.pure ((← reduceIpmHead? p0).getD p0)
            let gCur ← if p != p0 then
                gCur.replaceTargetDefEq (ctx.mkEnvsEntails Δp Δs (ctx.mkSepImp p q))
              else Pure.pure gCur
            if let some inner := ctx.isPers? p then
              let prf := ctx.mkApp ``EnvsEntails.wand_intro_box
                #[mkStrLit nm.toString, Δp, Δs, inner, q]
              let [g] ← gCur.apply prf | throwError "IPM iIntros: wand_intro_box failed"
              return [← normIpmGoal g]
            else if let some inst ← trySynthPersistentCtx? ctx p then
              let prf := ctx.mkApp ``EnvsEntails.wand_intro_persG
                #[mkStrLit nm.toString, Δp, Δs, p, q, inst]
              let [g] ← gCur.apply prf | throwError "IPM iIntros: wand_intro_pers failed"
              return [← normIpmGoal g]
            else
              throwError "IPM iIntros: `{p}` is not `□ _` and has no `SepPersistent` instance"
          | .ident nm =>
            let prf := ctx.mkApp ``EnvsEntails.wand_intro_spatial
              #[mkStrLit nm.toString, Δp, Δs, p0, q]
            let [g] ← gCur.apply prf | throwError "IPM iIntros: wand_intro_spatial failed"
            return [← normIpmGoal g]
          | other =>
            let tmp ← freshName Δp Δs "__intro"
            let prf := ctx.mkApp ``EnvsEntails.wand_intro_spatial
              #[mkStrLit tmp, Δp, Δs, p0, q]
            let [g] ← gCur.apply prf | throwError "IPM iIntros: wand_intro_spatial failed"
            destructSpatialHyp g tmp other
        else
          if !didReduce then
            if let some Q' ← reduceIpmHead? Q then
              let gCur' ← gCur.replaceTargetDefEq (ctx.mkEnvsEntails Δp Δs Q')
              return ← goIntro gCur' Q' true
          throwError "IPM iIntros: cannot introduce `{Q}` (expected `∀ₛ` or `-∗`)"
      goIntro mvarId Q0 false

/-! ## 3. Public Tactic Declarations -/

/-- Enter IPM proof mode from `P ⊢ Q` or `Reaches`, splitting top-level `∗` conjuncts into named hypotheses. -/
elab (name := legacyIpmStart) "iStart" : tactic => do
  let g ← getMainGoal
  let (g', hName?) ← ensureIpmGoal g
  let g'' ← match hName? with
    | some h => autoSplitSpatial g' h
    | none => normIpmGoal g'
  replaceMainGoal [g'']

/-- Enter IPM proof mode and destruct the initial precondition using a legacy `ipat`.
    Used internally by `v2_start as <ipat>` without invoking the
    deprecated `iStart` syntax. -/
def startWithIpatCore (g : MVarId) (pat : TSyntax `ipat) : TacticM (List MVarId) := do
  let parsed ← liftMacroM <| parseIPat pat
  let (g', hName?) ← ensureIpmGoal g
  match hName? with
  | some h => destructSpatialHyp g' h parsed
  | none => return [← normIpmGoal g']

/-- Enter IPM proof mode and immediately destruct the initial precondition using `pat`. -/
elab (name := legacyIpmStartAs) "iStart" " as " pat:ipat : tactic => do
  replaceMainGoal (← startWithIpatCore (← getMainGoal) pat)

/-- Exit IPM proof mode back to a plain `Entails` (`⊢`) goal. -/
elab (name := legacyIpmStop) "iStop" : tactic => do
  let g ← getMainGoal
  let some (ctx, Δp, Δs, Q) ← g.withContext do parseEnvsEntailsCtx? (← g.getType)
    | throwError "iStop: goal is not an `EnvsEntails`"
  let [g'] ← g.apply (ctx.mkApp ``EnvsEntails.stop #[])
    | throwError "iStop: goal is not an `EnvsEntails`"
  let g'' ← g'.withContext do
    let pExpr ← interpEnvConcrete ctx Δp
    let sExpr ← interpEnvConcrete ctx Δs
    let qExpr := unfoldIpmProj ctx (← instantiateMVars Q)
    let newTy := ctx.mkEntails (ctx.mkSepConj (ctx.mkPers pExpr) sExpr) qExpr
    g'.change newTy
  replaceMainGoal [g'']

/-- Introduce Lean binders (`%x`), pure facts (`%h`), persistent facts (`#h`), spatial hypotheses (`h`),
    and compound patterns (`[h1 h2]`, `⟨%x, h⟩`, `(h1 | h2)`, `>h`, `_`). -/
elab (name := legacyIpmIntros) "iIntros" pats:(colGt ipat)+ : tactic => do
  let parsed ← liftMacroM <| pats.toList.mapM parseIPat
  let mut goals := [← getMainGoal]
  for pat in parsed do
    let mut nextGoals : List MVarId := []
    for g in goals do
      nextGoals := nextGoals ++ (← introOnePat g pat)
    goals := nextGoals
  replaceMainGoal goals

/-- Destruct a named spatial or persistent hypothesis using an IPM pattern. -/
elab (name := legacyIpmDestructHyp) "iDestruct" h:ident " as " pat:ipat : tactic => do
  let parsed ← liftMacroM <| parseIPat pat
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  let hName := h.getId.toString
  let some (ctx, Δp, Δs, Q) ← g.withContext do parseEnvsEntailsCtx? (← g.getType)
    | throwError "iDestruct: expected EnvsEntails goal"
  if (← g.withContext do pullEnvName? Δs hName).isSome then
    replaceMainGoal (← destructSpatialHyp g hName parsed)
  else if let some (p, Δp', hpull) ← g.withContext do pullEnvName? Δp hName then
    let tmp ← g.withContext do freshName Δp Δs "__pcopy"
    let prf := ctx.mkApp ``EnvsEntails.copy_pers_to_spatial
      #[mkStrLit tmp, Δp, Δp', Δs, p, Q, hpull]
    let [g1] ← g.apply prf | throwError "iDestruct: persistent copy failed"
    replaceMainGoal (← destructSpatialHyp g1 tmp parsed)
  else
    throwError "iDestruct: hypothesis `{hName}` not found in spatial or persistent context"

/-- Parse one `ipmWithHyp` entry into `(forcePers, name)`. -/
private def parseWithHyp (stx : TSyntax `ipmWithHyp) : MacroM (Bool × String) := do
  match stx with
  | `(ipmWithHyp| #$id:ident) => return (true, id.getId.toString)
  | `(ipmWithHyp| $id:ident) => return (false, id.getId.toString)
  | _ => Macro.throwErrorAt stx "unsupported hypothesis reference in `with [...]`"

/-- Pull/copy each named hypothesis in `hyps` (from `Δs`, or duplicating from `Δp` without
    deleting from `Δp`) and fold them right-to-left into one right-associated spatial leaf
    `h1 ∗ (h2 ∗ ... ∗ hn)`. Returns `(nextGoal, combinedLeafName)`. -/
private def combineWithHyps (mvarId : MVarId) (hyps : List (Bool × String)) (tag : String) :
    TacticM (MVarId × String) := do
  if hyps.isEmpty then
    throwError "{tag}: empty `with [...]` list"
  let mut g ← normIpmGoal mvarId
  let mut resolved : List String := []
  for (forcePers, hName) in hyps do
    let g1 ← normIpmGoal g
    let (nextG, spatName) ← g1.withContext do
      let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g1.getType)
        | throwError "{tag}: expected EnvsEntails goal"
      if !forcePers then
        if (← pullEnvName? Δs hName).isSome then
          return (g1, hName)
      if let some (p, Δp', hpull) ← pullEnvName? Δp hName then
        let tmp ← freshName Δp Δs "__pcopy"
        let prf := ctx.mkApp ``EnvsEntails.copy_pers_to_spatial
          #[mkStrLit tmp, Δp, Δp', Δs, p, Q, hpull]
        let [gNext] ← g1.apply prf | throwError "{tag}: persistent copy failed for `{hName}`"
        return (← normIpmGoal gNext, tmp)
      else if forcePers then
        throwError "{tag}: persistent hypothesis `{hName}` not found"
      else
        throwError "{tag}: hypothesis `{hName}` not found in spatial or persistent context"
    g := nextG
    resolved := resolved ++ [spatName]
  match resolved.reverse with
  | [] => throwError "{tag}: empty `with [...]` list"
  | [single] => return (g, single)
  | last :: restRev =>
    let mut acc := last
    for hLeft in restRev do
      let g1 ← normIpmGoal g
      let (nextG, nextAcc) ← g1.withContext do
        let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g1.getType)
          | throwError "{tag}: expected EnvsEntails goal"
        let some (p1, Δs1, hpull1) ← pullEnvName? Δs hLeft
          | throwError "{tag}: spatial hypothesis `{hLeft}` not found"
        let some (p2, Δs2, hpull2) ← pullEnvName? Δs1 acc
          | throwError "{tag}: spatial hypothesis `{acc}` not found"
        let tmp ← freshName Δp Δs2 "__with_comb"
        let prf := ctx.mkApp ``EnvsEntails.combine_spatial
          #[mkStrLit tmp, Δp, Δs, Δs1, Δs2, p1, p2, Q, hpull1, hpull2]
        let [gNext] ← g1.apply prf | throwError "{tag}: combine_spatial failed"
        return (← normIpmGoal gNext, tmp)
      g := nextG
      acc := nextAcc
    return (g, acc)

/-- Apply a Lean entailment lemma (`P ⊢ Q` or `P = Q`) to a named hypothesis, or assert `emp ⊢ Q`,
    and destruct the result with `pat`. -/
elab (name := legacyIpmDestructTerm) "iDestruct" "(" e:term ")" " as " pat:ipat : tactic => do
  let parsed ← liftMacroM <| parseIPat pat
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iDestruct: expected EnvsEntails goal"
    let eVal ← elabTerm e none
    let eTy ← whnf (← inferType eVal)
    let some (pSrc, pDst, he) ← parseEntailsOrEq ctx eVal eTy
      | throwError "iDestruct: term must have type `P ⊢ Q` or `P = Q`, got `{eTy}`"
    let tmp ← freshName Δp Δs "__lem"
    if ctx.isEmp pSrc then
      let (ΔsEmpty, ΔsKeep, hsplit) ← splitEnvCtxBy ctx Δs (fun _ => false)
      let prf := ctx.mkApp ``EnvsEntails.assert_spatial
        #[mkStrLit tmp, Δp, Δs, ΔsEmpty, ΔsKeep, pDst, Q, hsplit]
      let [gArg, gCont] ← g.apply prf | throwError "iDestruct: assert_spatial failed"
      let [gEnt] ← gArg.apply (ctx.mkApp ``EnvsEntails.stop #[])
        | throwError "iDestruct: stop failed"
      let lhs ← gEnt.withContext do return (← gEnt.getType).appFn!.appArg!
      let hClose := ctx.mkEntailsTrans lhs ctx.mkEmp pDst (ctx.mkAffineElim lhs) he
      gEnt.assign hClose
      replaceMainGoal (← destructSpatialHyp gCont tmp parsed)
    else
      if let some (_, _, Δs', hpull) ← pullEnvCtxBy? ctx Δs (fun _ p => atomsMatch p pSrc) then
        let prf := ctx.mkApp ``EnvsEntails.elim_spatial_entails
          #[mkStrLit tmp, Δp, Δs, Δs', pSrc, pDst, Q, hpull, he]
        let [gCont] ← g.apply prf | throwError "iDestruct: elim_spatial_entails failed"
        replaceMainGoal (← destructSpatialHyp gCont tmp parsed)
      else if let some (_, _, Δp', hpull) ← pullEnvCtxBy? ctx Δp (fun _ p => atomsMatch p pSrc) then
        let pcName ← freshName Δp Δs "__pc"
        let prf := ctx.mkApp ``EnvsEntails.copy_pers_to_spatial
          #[mkStrLit pcName, Δp, Δp', Δs, pSrc, Q, hpull]
        let [g1] ← g.apply prf | throwError "iDestruct: persistent copy failed"
        let g1 ← normIpmGoal g1
        let some (ctx1, Δp1, Δs1, Q1) ← g1.withContext do parseEnvsEntailsCtx? (← g1.getType)
          | throwError "iDestruct: expected EnvsEntails"
        let some (_, Δs1', hpull1) ← g1.withContext do pullEnvName? Δs1 pcName
          | throwError "iDestruct: missing temporary copy `{pcName}`"
        let prf2 := ctx1.mkApp ``EnvsEntails.elim_spatial_entails
          #[mkStrLit tmp, Δp1, Δs1, Δs1', pSrc, pDst, Q1, hpull1, he]
        let [gCont] ← g1.apply prf2 | throwError "iDestruct: elim_spatial_entails failed"
        replaceMainGoal (← destructSpatialHyp gCont tmp parsed)
      else
        throwError "iDestruct: no hypothesis in context matches premise `{pSrc}`"

/-- Apply a multi-atom entailment lemma (`(P1 ∗ P2 ∗ ...) ⊢ Q` or `(P1 ∗ P2 ∗ ...) = Q`)
    by combining named spatial or persistent hypotheses `[h1 h2 ...]` in right-associated order
    (leaving persistent hypotheses intact in `Δp`) and destructing the result with `pat`. -/
elab (name := legacyIpmDestructWith) "iDestruct" "(" e:term ")" " with " "[" hs:ipmWithHyp+ "]" " as " pat:ipat : tactic => do
  let parsed ← liftMacroM <| parseIPat pat
  let hyps ← liftMacroM <| hs.toList.mapM parseWithHyp
  let (g0, _) ← ensureIpmGoal (← getMainGoal)
  let (g, combName) ← combineWithHyps g0 hyps "iDestruct"
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iDestruct: expected EnvsEntails goal"
    let some (pComb, Δs', hpull) ← pullEnvName? Δs combName
      | throwError "iDestruct: combined hypothesis `{combName}` not found"
    let pDstMv ← mkFreshExprMVar ctx.propTy
    let eVal ← elabTermWithEntails ctx e pComb pDstMv
    let eTy ← whnf (← instantiateMVars (← inferType eVal))
    let some (pSrc, pDst, he) ← parseEntailsOrEq ctx eVal eTy
      | throwError "iDestruct: term must have type `P ⊢ Q` or `P = Q`, got `{eTy}`"
    if !(← atomsMatch pComb pSrc) && !(← isDefEq pComb pSrc) then
      throwError "iDestruct: combined hypotheses `{pComb}` do not match premise `{pSrc}`"
    let tmp ← freshName Δp Δs' "__lem"
    let prf := ctx.mkApp ``EnvsEntails.elim_spatial_entails
      #[mkStrLit tmp, Δp, Δs, Δs', pSrc, pDst, Q, hpull, he]
    let [gCont] ← g.apply prf | throwError "iDestruct: elim_spatial_entails failed"
    replaceMainGoal (← destructSpatialHyp gCont tmp parsed)

/-- Check whether `e` contains a `∃ₛ` reachable through top-level `∗` (`sepConj`) nodes. -/
private partial def hasSepExistsInSepConj (ctx : IpmCtx) (e : Expr) : MetaM Bool := do
  let e ← instantiateMVars e
  if (ctx.isSepExists? e).isSome then return true
  if let some (a, b) := ctx.isSepConj? e then
    if ← hasSepExistsInSepConj ctx a then return true
    return ← hasSepExistsInSepConj ctx b
  return false

/-- Instantiate the leftmost `∃ₛ` reachable through top-level `∗` (`sepConj`) nodes with
    witness `w`, returning `(Q', prf : Q' ⊢ Q)`. -/
private partial def peelExistsInSepConj? (ctx : IpmCtx) (Q : Expr) (w : TSyntax `term) :
    TacticM (Option (Expr × Expr)) := do
  let Q ← instantiateMVars Q
  if let some (u, α, Φ) := ctx.isSepExists? Q then
    let wVal ← elabTerm w (some α)
    let Q' := (mkApp Φ wVal).headBeta
    let (_, hexIntro) := mkSepExistsIntroArgs ctx u α
    let prf := mkApp2 hexIntro Φ wVal
    return some (Q', prf)
  if let some (a, b) := ctx.isSepConj? Q then
    if ← hasSepExistsInSepConj ctx a then
      if let some (a', hA) ← peelExistsInSepConj? ctx a w then
        let Q' := ctx.mkSepConj a' b
        let prf := ctx.mkApp ``IpmLogic.sepConj_mono_left #[a', a, b, hA]
        return some (Q', prf)
    else if ← hasSepExistsInSepConj ctx b then
      if let some (b', hB) ← peelExistsInSepConj? ctx b w then
        let Q' := ctx.mkSepConj a b'
        let prf := ctx.mkApp ``IpmLogic.sepConj_mono_right #[a, b', b, hB]
        return some (Q', prf)
  return none

/-- Provide existential witnesses for `∃ₛ` in the goal (including under top-level `∗`). -/
elab (name := legacyIpmExists) "iExists" ws:term,+ : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let mut cur := g
  for w in ws.getElems do
    let g1 ← normIpmGoal cur
    let next ← g1.withContext do
      let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g1.getType)
        | throwError "iExists: expected EnvsEntails goal"
      let Q ← instantiateMVars Q
      if let some (u, α, Φ) := ctx.isSepExists? Q then
        let wVal ← elabTerm w (some α)
        let (ex, hexIntro) := mkSepExistsIntroArgs ctx u α
        let prf := ctx.mkApp ``EnvsEntails.exists_introG #[α, ex, hexIntro, Δp, Δs, Φ, wVal] [u]
        let [g'] ← g1.apply prf | throwError "iExists: exists_intro failed"
        return g'
      else if let some (Q', hGoal) ← peelExistsInSepConj? ctx Q w then
        let prf := ctx.mkApp ``EnvsEntails.conseq_goal #[Δp, Δs, Q, Q', hGoal]
        let [g'] ← g1.apply prf | throwError "iExists: conseq_goal failed"
        return g'
      else
        throwError "iExists: goal is not an existential `∃ₛ`, got `{Q}`"
    cur := next
  replaceMainGoal [cur]

/-- Introduce `|==>` or `□` in the goal (`iModIntro` handles both `|==> Q` and `□ Q`). -/
elab (name := legacyIpmModIntro) "iModIntro" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  g.withContext do
    let some (ctx, _, _, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iModIntro: expected EnvsEntails goal"
    let Q ← instantiateMVars Q
    if (ctx.isBupd? Q).isSome then
      let [g'] ← g.apply (ctx.mkApp ``EnvsEntails.bupd_intro #[])
        | throwError "iModIntro: bupd_intro failed"
      replaceMainGoal [g']
    else if (ctx.isPers? Q).isSome then
      let [g'] ← g.apply (ctx.mkApp ``EnvsEntails.pers_intro #[])
        | throwError "iModIntro: pers_intro failed"
      replaceMainGoal [g']
    else
      throwError "iModIntro: goal is neither `|==> _` nor `□ _`, got `{Q}`"

/-- Eliminate a basic update `|==> P` from hypothesis `h` when the goal satisfies `ElimBupd`. -/
elab (name := legacyIpmModHyp) "iMod" h:ident " as " pat:ipat : tactic => do
  let parsed ← liftMacroM <| parseIPat pat
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  replaceMainGoal (← destructSpatialHyp g h.getId.toString (.mod parsed))

/-- Apply a view-shift lemma (`P ⊢ |==> P'` or `emp ⊢ |==> P'`) inside an `ElimBupd` goal. -/
elab (name := legacyIpmModTerm) "iMod" "(" e:term ")" " as " pat:ipat : tactic => do
  let parsed ← liftMacroM <| parseIPat pat
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iMod: expected EnvsEntails goal"
    let some inst ← trySynthElimBupdCtx? ctx Q
      | throwError "iMod: goal `{Q}` does not have an `ElimBupd` instance"
    let eVal ← elabTerm e none
    let eTy ← whnf (← inferType eVal)
    let (pSrc, pDst) ← match ctx.isEntails? eTy with
      | some (a, b) =>
        match ctx.isBupd? b with
        | some bInner => Pure.pure (a, bInner)
        | none => throwError "iMod: expected `P ⊢ |==> Q`, got `{eTy}`"
      | none => throwError "iMod: expected `P ⊢ |==> Q`, got `{eTy}`"
    let tmp ← freshName Δp Δs "__bupd"
    if ctx.isEmp pSrc then
      let rawName ← freshName Δp Δs "__bupd_raw"
      let (ΔsEmpty, ΔsKeep, hsplit) ← splitEnvCtxBy ctx Δs (fun _ => false)
      let prf := ctx.mkApp ``EnvsEntails.assert_spatial
        #[mkStrLit rawName, Δp, Δs, ΔsEmpty, ΔsKeep, ctx.mkBupd pDst, Q, hsplit]
      let [gArg, gCont] ← g.apply prf | throwError "iMod: assert_spatial failed"
      let [gEnt] ← gArg.apply (ctx.mkApp ``EnvsEntails.stop #[])
        | throwError "iMod: stop failed"
      let lhs ← gEnt.withContext do return (← gEnt.getType).appFn!.appArg!
      gEnt.assign <| ctx.mkEntailsTrans lhs ctx.mkEmp (ctx.mkBupd pDst) (ctx.mkAffineElim lhs) eVal
      replaceMainGoal (← destructSpatialHyp gCont rawName (.mod parsed))
    else if let some (_, _, Δs', hpull) ← pullEnvCtxBy? ctx Δs (fun _ p => atomsMatch p pSrc) then
      let prf := ctx.mkApp ``EnvsEntails.elim_spatial_bupd_entails
        #[mkStrLit tmp, Δp, Δs, Δs', pSrc, pDst, Q, inst, hpull, eVal]
      let [gCont] ← g.apply prf | throwError "iMod: elim_spatial_bupd_entails failed"
      replaceMainGoal (← destructSpatialHyp gCont tmp parsed)
    else if let some (_, _, Δp', hpull) ← pullEnvCtxBy? ctx Δp (fun _ p => atomsMatch p pSrc) then
      let pcName ← freshName Δp Δs "__pc"
      let prfCopy := ctx.mkApp ``EnvsEntails.copy_pers_to_spatial
        #[mkStrLit pcName, Δp, Δp', Δs, pSrc, Q, hpull]
      let [g1] ← g.apply prfCopy | throwError "iMod: persistent copy failed"
      let g1 ← normIpmGoal g1
      let some (ctx1, Δp1, Δs1, Q1) ← g1.withContext do parseEnvsEntailsCtx? (← g1.getType)
        | throwError "iMod: expected EnvsEntails"
      let some (_, Δs1', hpull1) ← g1.withContext do pullEnvName? Δs1 pcName
        | throwError "iMod: missing temporary copy `{pcName}`"
      let prf := ctx1.mkApp ``EnvsEntails.elim_spatial_bupd_entails
        #[mkStrLit tmp, Δp1, Δs1, Δs1', pSrc, pDst, Q1, inst, hpull1, eVal]
      let [gCont] ← g1.apply prf | throwError "iMod: elim_spatial_bupd_entails failed"
      replaceMainGoal (← destructSpatialHyp gCont tmp parsed)
    else
      throwError "iMod: no spatial or persistent hypothesis matches `{pSrc}`"

/-- Apply a multi-atom view-shift lemma (`(P1 ∗ P2 ∗ ...) ⊢ |==> P'`) by combining the named
    spatial or persistent hypotheses `[h1 h2 ...]` in right-associated order inside an `ElimBupd`
    goal (leaving persistent hypotheses intact in `Δp`). -/
elab (name := legacyIpmModWith) "iMod" "(" e:term ")" " with " "[" hs:ipmWithHyp+ "]" " as " pat:ipat : tactic => do
  let parsed ← liftMacroM <| parseIPat pat
  let hyps ← liftMacroM <| hs.toList.mapM parseWithHyp
  let (g0, _) ← ensureIpmGoal (← getMainGoal)
  let (g, combName) ← combineWithHyps g0 hyps "iMod"
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iMod: expected EnvsEntails goal"
    let some inst ← trySynthElimBupdCtx? ctx Q
      | throwError "iMod: goal `{Q}` does not have an `ElimBupd` instance"
    let some (pComb, Δs', hpull) ← pullEnvName? Δs combName
      | throwError "iMod: combined hypothesis `{combName}` not found"
    let eVal ← elabTerm e none
    let eTy ← whnf (← inferType eVal)
    let (pSrc, pDst) ← match ctx.isEntails? eTy with
      | some (a, b) =>
        match ctx.isBupd? b with
        | some bInner => Pure.pure (a, bInner)
        | none => throwError "iMod: expected `P ⊢ |==> Q`, got `{eTy}`"
      | none => throwError "iMod: expected `P ⊢ |==> Q`, got `{eTy}`"
    if !(← atomsMatch pComb pSrc) && !(← isDefEq pComb pSrc) then
      throwError "iMod: combined hypotheses `{pComb}` do not match premise `{pSrc}`"
    let tmp ← freshName Δp Δs' "__bupd"
    let prf := ctx.mkApp ``EnvsEntails.elim_spatial_bupd_entails
      #[mkStrLit tmp, Δp, Δs, Δs', pSrc, pDst, Q, inst, hpull, eVal]
    let [gCont] ← g.apply prf | throwError "iMod: elim_spatial_bupd_entails failed"
    replaceMainGoal (← destructSpatialHyp gCont tmp parsed)

/-- Materialize `ptsToUninit addr len` in hypothesis `h` into `ptsTo addr .full bs` with `bs.length = len`
    inside any `ElimUninit` goal (`ExecAt`, `WpAt`, `VDec.V2.wp*`). -/
elab (name := legacyIpmMaterialize) "iMaterialize" h:ident " as " "⟨" "%" bsId:ident "," "%" lenId:ident "," hOut:ident "⟩" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iMaterialize: expected EnvsEntails goal"
    let some inst ← trySynthElimUninitCtx? ctx Q
      | throwError "iMaterialize: goal `{Q}` does not have an `ElimUninit` instance"
    let some (p, Δs', hpull) ← pullEnvName? Δs h.getId.toString
      | throwError "iMaterialize: spatial hypothesis `{h.getId}` not found"
    let p ← instantiateMVars p
    if let some (addr, len) := ctx.isPtsToUninit? p then
      let ptsFn := ctx.mkPtsToFn
      let hpts ← mkEqRefl ptsFn
      let prf := ctx.mkApp ``EnvsEntails.elim_spatial_uninit_with
        #[ptsFn, hpts, mkStrLit hOut.getId.toString, Δp, Δs, Δs', addr, len, Q, inst, hpull]
      let [g1] ← g.apply prf | throwError "iMaterialize: elim_spatial_uninit failed"
      let (_, g2) ← g1.intro bsId.getId
      let (_, g3) ← g2.intro lenId.getId
      replaceMainGoal [← normIpmGoal g3]
    else
      throwError "iMaterialize: expected `ptsToUninit addr len`, got `{p}`"

/-- Recursively discharge `emp`, `⌜φ⌝`, and pure/emp conjunctions (`⌜φ⌝ ∗ emp`, `emp ∗ ⌜φ⌝`,
    `⌜φ₁⌝ ∗ ⌜φ₂⌝`) into plain Lean `Prop` goals. -/
private partial def iPureIntroCore (g : MVarId) : TacticM (List MVarId) := do
  let g ← normIpmGoal g
  g.withContext do
    let some (ctx, Δp, Δs, Q0) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iPureIntro: expected EnvsEntails goal"
    let Q0 ← instantiateMVars Q0
    let (g, Q) ←
      if ctx.isEmp Q0 || (ctx.isPure? Q0).isSome || (ctx.isSepConj? Q0).isSome then
        Pure.pure (g, Q0)
      else
        match ← reduceIpmHead? Q0 with
        | some Q' => Pure.pure (← g.replaceTargetDefEq (ctx.mkEnvsEntails Δp Δs Q'), Q')
        | none => Pure.pure (g, Q0)
    if ctx.isEmp Q then
      let _ ← g.apply (ctx.mkApp ``EnvsEntails.emp_intro #[])
      return []
    else if (ctx.isPure? Q).isSome then
      let [gPure] ← g.apply (ctx.mkApp ``EnvsEntails.pure_intro #[])
        | throwError "iPureIntro: pure_intro failed"
      return [gPure]
    else if let some (q1, q2) := ctx.isSepConj? Q then
      if (ctx.isPure? q1).isSome then
        let [gPure, gRest] ← g.apply (ctx.mkApp ``EnvsEntails.pure_sepConj_intro #[])
          | throwError "iPureIntro: pure_sepConj_intro failed"
        let gsRest ← iPureIntroCore gRest
        return gPure :: gsRest
      else if (ctx.isPure? q2).isSome then
        let [gRest, gPure] ← g.apply (ctx.mkApp ``EnvsEntails.sepConj_pure_intro #[])
          | throwError "iPureIntro: sepConj_pure_intro failed"
        let gsRest ← iPureIntroCore gRest
        return gsRest ++ [gPure]
      else if ctx.isEmp q1 then
        let [g1, g2] ← g.apply (ctx.mkApp ``EnvsEntails.sepConj_intro_left_empty #[])
          | throwError "iPureIntro: emp left split failed"
        let _ ← g1.apply (ctx.mkApp ``EnvsEntails.emp_intro #[])
        iPureIntroCore g2
      else if ctx.isEmp q2 then
        let [g1, g2] ← g.apply (ctx.mkApp ``EnvsEntails.sepConj_intro_right_empty #[])
          | throwError "iPureIntro: emp right split failed"
        let _ ← g2.apply (ctx.mkApp ``EnvsEntails.emp_intro #[])
        iPureIntroCore g1
      else
        throwError "iPureIntro: goal is not `⌜φ⌝` or `emp`, got `{Q}`"
    else
      throwError "iPureIntro: goal is not `⌜φ⌝` or `emp`, got `{Q}`"

/-- Discharge a `⌜φ⌝` goal (or `emp` / `⌜φ⌝ ∗ emp` / `⌜φ₁⌝ ∗ ⌜φ₂⌝` goal) into plain Lean `Prop`. -/
elab (name := legacyIpmPureIntro) "iPureIntro" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let gs ← iPureIntroCore g
  replaceMainGoal gs

/-- Select left/right disjunct of `Q1 ∨ₛ Q2`. -/
elab (name := legacyIpmLeft) "iLeft" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let some (ctx, _, _, _) ← g.withContext do parseEnvsEntailsCtx? (← g.getType)
    | throwError "iLeft: expected EnvsEntails goal"
  let [g'] ← g.apply (ctx.mkApp ``EnvsEntails.sepOr_intro_left #[])
    | throwError "iLeft: goal is not `Q1 ∨ₛ Q2`"
  replaceMainGoal [g']

elab (name := legacyIpmRight) "iRight" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let some (ctx, _, _, _) ← g.withContext do parseEnvsEntailsCtx? (← g.getType)
    | throwError "iRight: expected EnvsEntails goal"
  let [g'] ← g.apply (ctx.mkApp ``EnvsEntails.sepOr_intro_right #[])
    | throwError "iRight: goal is not `Q1 ∨ₛ Q2`"
  replaceMainGoal [g']

/-- Split `Q1 ∧ₛ Q2`, `⌜φ⌝ ∗ Q`, `Q ∗ ⌜φ⌝`, or `Q1 ∗ Q2` when one side is `□ _` / `[SepPersistent]`
    (putting all of `Δs` on the non-persistent side and `Δp` on both sides). -/
elab (name := legacyIpmSplit) "iSplit" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  g.withContext do
    let some (ctx, Δp, Δs, Q0) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iSplit: expected EnvsEntails goal"
    let Q0 ← instantiateMVars Q0
    let (g, Q) ←
      if (ctx.isSepAnd? Q0).isSome || (ctx.isSepConj? Q0).isSome then
        Pure.pure (g, Q0)
      else
        match ← reduceIpmHead? Q0 with
        | some Q' => Pure.pure (← g.replaceTargetDefEq (ctx.mkEnvsEntails Δp Δs Q'), Q')
        | none => Pure.pure (g, Q0)
    if (ctx.isSepAnd? Q).isSome then
      let gs ← g.apply (ctx.mkApp ``EnvsEntails.sepAnd_intro #[])
      replaceMainGoal gs
    else if let some (q1, q2) := ctx.isSepConj? Q then
      if (ctx.isPure? q1).isSome then
        let gs ← g.apply (ctx.mkApp ``EnvsEntails.pure_sepConj_intro #[])
        replaceMainGoal gs
      else if (ctx.isPure? q2).isSome then
        let gs ← g.apply (ctx.mkApp ``EnvsEntails.sepConj_pure_intro #[])
        replaceMainGoal gs
      else if (ctx.isPers? q1).isSome || (← trySynthPersistentCtx? ctx q1).isSome then
        let [g1, g2] ← g.apply (ctx.mkApp ``EnvsEntails.sepConj_intro_left_empty #[])
          | throwError "iSplit: sepConj_intro_left_empty failed"
        replaceMainGoal [← normIpmGoal g1, ← normIpmGoal g2]
      else if (ctx.isPers? q2).isSome || (← trySynthPersistentCtx? ctx q2).isSome then
        let [g1, g2] ← g.apply (ctx.mkApp ``EnvsEntails.sepConj_intro_right_empty #[])
          | throwError "iSplit: sepConj_intro_right_empty failed"
        replaceMainGoal [← normIpmGoal g1, ← normIpmGoal g2]
      else
        throwError "iSplit: for `Q1 ∗ Q2`, use `iSplitL [h1 ...]` or `iSplitR [h1 ...]`"
    else
      throwError "iSplit: goal is not `∧ₛ`, `⌜φ⌝ ∗ Q`, `Q ∗ ⌜φ⌝`, or persistent-sided `∗`, got `{Q}`"

/-- Shared core for `iSplitL` / `iSplitR`: splits `Q1 ∗ Q2` sending spatial hypotheses satisfying
    `goLeft` to the left subgoal and the remainder to the right subgoal. -/
private def iSplitSepBy (tacticName : String) (goLeft : String → Bool) : TacticM Unit := do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  g.withContext do
    let some (ctx, Δp, Δs, Q0) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "{tacticName}: expected EnvsEntails goal"
    let Q0 ← instantiateMVars Q0
    let (g, Q) ← match ctx.isSepConj? Q0 with
      | some _ => Pure.pure (g, Q0)
      | none =>
        match ← reduceIpmHead? Q0 with
        | some Q' => Pure.pure (← g.replaceTargetDefEq (ctx.mkEnvsEntails Δp Δs Q'), Q')
        | none => Pure.pure (g, Q0)
    if let some (q1, q2) := ctx.isSepConj? Q then
      let (Δs1, Δs2, hsplit) ← splitEnvCtxBy ctx Δs goLeft
      let prf := ctx.mkApp ``EnvsEntails.sepConj_intro
        #[Δp, Δs, Δs1, Δs2, q1, q2, hsplit]
      let [g1, g2] ← g.apply prf | throwError "{tacticName}: sepConj_intro failed"
      replaceMainGoal [← normIpmGoal g1, ← normIpmGoal g2]
    else
      throwError "{tacticName}: goal is not `Q1 ∗ Q2`, got `{Q}`"

/-- Split `Q1 ∗ Q2`, sending ALL spatial hypotheses to the left subgoal (same as `iSplitR []`). -/
elab (name := legacyIpmSplitLAll) "iSplitL" : tactic => iSplitSepBy "iSplitL" (fun _ => true)

/-- Split `Q1 ∗ Q2`, sending the listed spatial hypotheses to the left subgoal and the rest to the right. -/
elab (name := legacyIpmSplitL) "iSplitL" colGt "[" hs:ident* "]" : tactic => do
  let names := hs.map (·.getId.toString)
  iSplitSepBy "iSplitL" (fun n => names.contains n)

/-- Split `Q1 ∗ Q2`, sending ALL spatial hypotheses to the right subgoal (same as `iSplitL []`). -/
elab (name := legacyIpmSplitRAll) "iSplitR" : tactic => iSplitSepBy "iSplitR" (fun _ => false)

/-- Split `Q1 ∗ Q2`, sending the listed spatial hypotheses to the right subgoal and the rest to the left. -/
elab (name := legacyIpmSplitR) "iSplitR" colGt "[" hs:ident* "]" : tactic => do
  let names := hs.map (·.getId.toString)
  iSplitSepBy "iSplitR" (fun n => !names.contains n)

/-- Close the goal with named hypothesis `h` (or `#h`, spatial or persistent). -/
elab (name := legacyIpmExact) "iExact" pers:("#")? h:ident : tactic => do
  let _ := pers
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  let hName := h.getId.toString
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iExact: expected EnvsEntails goal"
    if let some (p, Δs', hpull) ← pullEnvName? Δs hName then
      if !(← atomsMatch p Q) then
        throwError "iExact: hypothesis `{hName}` has type `{p}`, expected `{Q}`"
      let prf := ctx.mkApp ``EnvsEntails.elim_spatial_exact
        #[Δp, Δs, Δs', p, Q, hpull, ctx.mkEntailsRefl p]
      let _ ← g.apply prf
      replaceMainGoal []
    else if let some (p, Δp', hpull) ← pullEnvName? Δp hName then
      if let some q1 := ctx.isPers? Q then
        if !(← atomsMatch p q1) then
          throwError "iExact: persistent hypothesis `{hName}` has type `{p}`, expected `{q1}`"
        let prf := ctx.mkApp ``EnvsEntails.elim_pers_exact_box
          #[Δp, Δp', Δs, p, Q, hpull, ctx.mkEntailsRefl (ctx.mkPers p)]
        let _ ← g.apply prf
        replaceMainGoal []
      else
        if !(← atomsMatch p Q) then
          throwError "iExact: persistent hypothesis `{hName}` has type `{p}`, expected `{Q}`"
        let prf := ctx.mkApp ``EnvsEntails.elim_pers_exact
          #[Δp, Δp', Δs, p, Q, hpull, ctx.mkEntailsRefl p]
        let _ ← g.apply prf
        replaceMainGoal []
    else
      throwError "iExact: hypothesis `{hName}` not found"

/-- Close the goal if any hypothesis in `Δp` or `Δs` matches `Q` (or `Q = emp`). -/
elab (name := legacyIpmAssumption) "iAssumption" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iAssumption: expected EnvsEntails goal"
    let Q ← instantiateMVars Q
    if ctx.isEmp Q then
      let _ ← g.apply (ctx.mkApp ``EnvsEntails.emp_intro #[])
      replaceMainGoal []
      return
    if let some (isPers, p, rem, hpull) ← findMatchingHyp? Δp Δs Q none then
      let he := ctx.mkEntailsRefl p
      let prf :=
        if isPers then
          ctx.mkApp ``EnvsEntails.elim_pers_exact #[Δp, rem, Δs, p, Q, hpull, he]
        else
          ctx.mkApp ``EnvsEntails.elim_spatial_exact #[Δp, Δs, rem, p, Q, hpull, he]
      let _ ← g.apply prf
      replaceMainGoal []
    else
      throwError "iAssumption: no matching hypothesis for `{Q}`"

/-- Clear one or more named hypotheses from `Δs` or `Δp`. -/
elab (name := legacyIpmClear) "iClear" hs:(colGt ident)+ : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let mut cur ← normIpmGoal g
  for h in hs do
    let hName := h.getId.toString
    cur ← cur.withContext do
      let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← cur.getType)
        | throwError "iClear: expected EnvsEntails goal"
      if let some (p, Δs', hpull) ← pullEnvName? Δs hName then
        let prf := ctx.mkApp ``EnvsEntails.elim_spatial_clear #[Δp, Δs, Δs', p, Q, hpull]
        let [g'] ← cur.apply prf | throwError "iClear: spatial clear failed"
        normIpmGoal g'
      else if let some (p, Δp', hpull) ← pullEnvName? Δp hName then
        let prf := ctx.mkApp ``EnvsEntails.elim_pers_clear #[Δp, Δp', Δs, p, Q, hpull]
        let [g'] ← cur.apply prf | throwError "iClear: persistent clear failed"
        normIpmGoal g'
      else
        throwError "iClear: hypothesis `{hName}` not found"
  replaceMainGoal [cur]

/-- Rename a spatial or persistent hypothesis `h1` to `h2` (optionally prefixed with `#` for persistent). -/
elab (name := legacyIpmRename) "iRename" p1:("#")? h1:ident " to " p2:("#")? h2:ident : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  let oldName := h1.getId.toString
  let newName := h2.getId.toString
  let forcePers := p1.isSome || p2.isSome
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iRename: expected EnvsEntails goal"
    if !forcePers then
      if (← pullEnvName? Δs oldName).isSome then
        replaceMainGoal (← destructSpatialHyp g oldName (.ident h2.getId))
        return
    if let some (p, Δp', hpull) ← pullEnvName? Δp oldName then
      if oldName == newName then
        replaceMainGoal [g]
        return
      let he := ctx.mkEntailsRefl p
      let prf := ctx.mkApp ``EnvsEntails.elim_pers_entails
        #[mkStrLit newName, Δp, Δp', Δs, p, p, Q, hpull, he]
      let [g'] ← g.apply prf | throwError "iRename: persistent rename failed"
      replaceMainGoal [← normIpmGoal g']
    else if forcePers then
      throwError "iRename: persistent hypothesis `{oldName}` not found"
    else
      throwError "iRename: hypothesis `{oldName}` not found in spatial or persistent context"

/-- Combine two or more spatial hypotheses `h1 h2 ... hn` (left-folded) into `hOut : ((P1 ∗ P2) ∗ ...)`. -/
elab (name := legacyIpmCombine) "iCombine" h1:ident hs:(colGt ident)+ " as " hOut:ident : tactic => do
  let (g0, _) ← ensureIpmGoal (← getMainGoal)
  let mut g ← normIpmGoal g0
  let rest := hs.toList.map (·.getId.toString)
  let outName := hOut.getId.toString
  let mut acc := h1.getId.toString
  let total := rest.length
  let mut idx := 0
  for hNext in rest do
    idx := idx + 1
    let isLast := idx == total
    let g1 ← normIpmGoal g
    let (nextG, nextAcc) ← g1.withContext do
      let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g1.getType)
        | throwError "iCombine: expected EnvsEntails goal"
      let some (p1, Δs1, hpull1) ← pullEnvName? Δs acc
        | throwError "iCombine: spatial hypothesis `{acc}` not found"
      let some (p2, Δs2, hpull2) ← pullEnvName? Δs1 hNext
        | throwError "iCombine: spatial hypothesis `{hNext}` not found"
      let targetName ← if isLast then Pure.pure outName else freshName Δp Δs2 "__icomb"
      let prf := ctx.mkApp ``EnvsEntails.combine_spatial
        #[mkStrLit targetName, Δp, Δs, Δs1, Δs2, p1, p2, Q, hpull1, hpull2]
      let [g'] ← g1.apply prf | throwError "iCombine: combine_spatial failed"
      return (← normIpmGoal g', targetName)
    g := nextG
    acc := nextAcc
  replaceMainGoal [g]

/-- Deterministic framing: cancels matched goal conjuncts from `Δp` and `Δs`, with optional
    `SpatialPlanner` sub-slice carving fallback. -/
elab (name := legacyIpmFrame) "iFrame" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let gs ← iFrameCore g none false
  replaceMainGoal gs

/-- Frame specific named hypotheses `[h1, h2, ...]`. -/
elab (name := legacyIpmFrameList) "iFrame" "[" hs:ident* "]" : tactic => do
  let names := hs.map (·.getId.toString)
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let gs ← iFrameCore g (some names) false
  replaceMainGoal gs

/-- Aggressive deterministic framing: also discharges pure `⌜φ⌝` conjuncts and invokes
    `sepFrameCore` + `omega`/`decide`/`assumption` on residual goals. -/
elab (name := legacyIpmFrameBang) "iFrame!" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let gs ← iFrameCore g none true
  replaceMainGoal gs

/-- Peel leading `∀ₛ`, `∧ₛ`, and `□` from `p` to match `Q` directly, returning `proof : p ⊢ Q`. -/
private partial def peelExactToGoal? (ctx : IpmCtx) (p Q : Expr) :
    MetaM (Option Expr) := do
  let p ← instantiateMVars p
  let saved ← saveState
  if ← atomsMatch p Q then
    return some (ctx.mkEntailsRefl p)
  restoreState saved
  if let some (u, α, Φ) := ctx.isSepForall? p then
    let mv ← mkFreshExprMVar (some α)
    let pNext := (mkApp Φ mv).headBeta
    if let some hsub ← peelExactToGoal? ctx pNext Q then
      let hElim := ctx.mkSepForallElim u α Φ mv
      let prf := ctx.mkEntailsTrans p pNext Q hElim hsub
      return some prf
    restoreState saved
    return none
  if let some (a, b) := ctx.isSepAnd? p then
    if let some hsub ← peelExactToGoal? ctx a Q then
      let hElim := ctx.mkApp ``IpmLogic.sepAnd_elim_left #[a, b]
      let prf := ctx.mkEntailsTrans p a Q hElim hsub
      return some prf
    restoreState saved
    if let some hsub ← peelExactToGoal? ctx b Q then
      let hElim := ctx.mkApp ``IpmLogic.sepAnd_elim_right #[a, b]
      let prf := ctx.mkEntailsTrans p b Q hElim hsub
      return some prf
    restoreState saved
    return none
  if let some inner := ctx.isPers? p then
    if let some hsub ← peelExactToGoal? ctx inner Q then
      let hElim := ctx.mkApp ``IpmLogic.pers_elim #[inner]
      let prf := ctx.mkEntailsTrans p inner Q hElim hsub
      return some prf
    restoreState saved
    return none
  return none

/-- Uncurry a chained magic wand `(∀ₛ ..., A1 -∗ ∀ₛ ..., A2 -∗ ... -∗ Q')`, also descending
    into conjunction (`∧ₛ`) arms and `□` wrappers, into `(pre ∗ ..., Q', proof : p ⊢ pre -∗ Q')`
    matching `Q` at the tail if possible. -/
private partial def peelWandToGoal? (ctx : IpmCtx) (p Q : Expr) :
    MetaM (Option (Expr × Expr × Expr)) := do
  let p ← instantiateMVars p
  if let some (u, α, Φ) := ctx.isSepForall? p then
    let saved ← saveState
    let mv ← mkFreshExprMVar (some α)
    let pNext := (mkApp Φ mv).headBeta
    if let some (pre, post, hsub) ← peelWandToGoal? ctx pNext Q then
      let hElim := ctx.mkSepForallElim u α Φ mv
      let wand := ctx.mkSepImp pre post
      let prf := ctx.mkEntailsTrans p pNext wand hElim hsub
      return some (pre, post, prf)
    else
      restoreState saved
      return none
  if let some (a, b) := ctx.isSepAnd? p then
    let saved ← saveState
    if let some (pre, post, hsub) ← peelWandToGoal? ctx a Q then
      let hElim := ctx.mkApp ``IpmLogic.sepAnd_elim_left #[a, b]
      let wand := ctx.mkSepImp pre post
      let prf := ctx.mkEntailsTrans p a wand hElim hsub
      return some (pre, post, prf)
    restoreState saved
    if let some (pre, post, hsub) ← peelWandToGoal? ctx b Q then
      let hElim := ctx.mkApp ``IpmLogic.sepAnd_elim_right #[a, b]
      let wand := ctx.mkSepImp pre post
      let prf := ctx.mkEntailsTrans p b wand hElim hsub
      return some (pre, post, prf)
    restoreState saved
    return none
  if let some inner := ctx.isPers? p then
    let saved ← saveState
    if let some (pre, post, hsub) ← peelWandToGoal? ctx inner Q then
      let hElim := ctx.mkApp ``IpmLogic.pers_elim #[inner]
      let wand := ctx.mkSepImp pre post
      let prf := ctx.mkEntailsTrans p inner wand hElim hsub
      return some (pre, post, prf)
    restoreState saved
    return none
  if let some (pre, post) := ctx.isSepImp? p then
    let saved ← saveState
    if ← atomsMatch post Q then
      return some (pre, post, ctx.mkEntailsRefl p)
    restoreState saved
    if let some (pre2, post2, hsub) ← peelWandToGoal? ctx post Q then
      let wand1 := ctx.mkSepImp pre2 post2
      let hmono := ctx.mkSepImpMono pre pre post wand1 (ctx.mkEntailsRefl pre) hsub
      let hunc := ctx.mkApp ``EnvsEntails.wand_uncurry #[pre, pre2, post2]
      let prf := ctx.mkEntailsTrans p
        (ctx.mkSepImp pre wand1)
        (ctx.mkSepImp (ctx.mkSepConj pre pre2) post2)
        hmono hunc
      return some (ctx.mkSepConj pre pre2, post2, prf)
    restoreState saved
    if let some hpost ← peelExactToGoal? ctx post Q then
      let hmono := ctx.mkSepImpMono pre pre post Q (ctx.mkEntailsRefl pre) hpost
      return some (pre, Q, hmono)
    restoreState saved
    return none
  return none

/-- Apply a named spatial or persistent hypothesis `h : ∀ₛ ..., P1 -∗ P2 -∗ Q` (or `h : Q`),
    also picking the matching arm of `∧ₛ` conjunctions, instantiating leading `∀ₛ` quantifiers
    with fresh metavariables, and leaving `P1 ∗ P2` as the new goal. -/
elab (name := legacyIpmApplyHyp) "iApply" h:ident : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  let hName := h.getId.toString
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iApply: expected EnvsEntails goal"
    let tryApply (isPers : Bool) (p rem hpull : Expr) : TacticM (List MVarId) := do
      let p ← instantiateMVars p
      let saved ← saveState
      if let some (pre, post, hunc) ← peelWandToGoal? ctx p Q then
        let pre ← instantiateMVars pre
        let post ← instantiateMVars post
        let hunc ← instantiateMVars hunc
        let uncurriedP := ctx.mkSepImp pre post
        let hq := ctx.mkEntailsRefl post
        if isPers then
          let tmp ← freshName Δp Δs "__wand"
          let prfCopy := ctx.mkApp ``EnvsEntails.copy_pers_entails
            #[mkStrLit tmp, Δp, rem, Δs, p, uncurriedP, Q, hpull, hunc]
          let g1 :: _ ← g.apply prfCopy { newGoals := .nonDependentOnly }
            | throwError "iApply: copy_pers_entails failed"
          let g1 ← normIpmGoal g1
          let some (ctx1, Δp1, Δs1, Q1) ← g1.withContext do parseEnvsEntailsCtx? (← g1.getType)
            | throwError "iApply: expected EnvsEntails"
          let some (_, Δp1', hpull1) ← g1.withContext do pullEnvName? Δp1 tmp
            | throwError "iApply: missing __wand"
          let prf := ctx1.mkApp ``EnvsEntails.apply_pers_wand
            #[Δp1, Δp1', Δs1, pre, post, Q1, hpull1, hq]
          let gPre :: _ ← g1.apply prf { newGoals := .nonDependentOnly }
            | throwError "iApply: wand application failed"
          return [← normIpmGoal gPre]
        else
          let tmp ← freshName Δp rem "__wand"
          let prfEnt := ctx.mkApp ``EnvsEntails.elim_spatial_entails
            #[mkStrLit tmp, Δp, Δs, rem, p, uncurriedP, Q, hpull, hunc]
          let g1 :: _ ← g.apply prfEnt { newGoals := .nonDependentOnly }
            | throwError "iApply: elim_spatial_entails failed"
          let g1 ← normIpmGoal g1
          let some (ctx1, Δp1, Δs1, Q1) ← g1.withContext do parseEnvsEntailsCtx? (← g1.getType)
            | throwError "iApply: expected EnvsEntails"
          let some (_, Δs1', hpull1) ← g1.withContext do pullEnvName? Δs1 tmp
            | throwError "iApply: missing __wand"
          let prf := ctx1.mkApp ``EnvsEntails.apply_spatial_wand
            #[Δp1, Δs1, Δs1', pre, post, Q1, hpull1, hq]
          let gPre :: _ ← g1.apply prf { newGoals := .nonDependentOnly }
            | throwError "iApply: wand application failed"
          return [← normIpmGoal gPre]
      else
        restoreState saved
        let some hInst ← peelExactToGoal? ctx p Q
          | do
              restoreState saved
              throwError "iApply: hypothesis `{hName}` has type `{p}`, expected `{Q}`"
        let hInst ← instantiateMVars hInst
        let prf :=
          if isPers then
            ctx.mkApp ``EnvsEntails.elim_pers_exact #[Δp, rem, Δs, p, Q, hpull, hInst]
          else
            ctx.mkApp ``EnvsEntails.elim_spatial_exact #[Δp, Δs, rem, p, Q, hpull, hInst]
        let _ ← g.apply prf
        return []
    if let some (p, Δs', hpull) ← pullEnvName? Δs hName then
      replaceMainGoal (← tryApply false p Δs' hpull)
    else if let some (p, Δp', hpull) ← pullEnvName? Δp hName then
      replaceMainGoal (← tryApply true p Δp' hpull)
    else
      throwError "iApply: hypothesis `{hName}` not found"

/-- Apply an external entailment `e : P ⊢ Q` (or `P = Q`) to reduce goal `Q` to `P`.
    Supports `?_` proof holes in `e` (returning them as additional subgoals) and elaborates
    `e` against `(?P ⊢ Q)` when possible so implicits and `(by ...)` proofs see `Q`. -/
elab (name := legacyIpmApplyTerm) "iApply" "(" e:term ")" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iApply: expected EnvsEntails goal"
    let pSrcMv ← mkFreshExprMVar ctx.propTy
    let eVal ← elabTermWithEntails ctx e pSrcMv Q
    let eTy0 ← instantiateMVars (← inferType eVal)
    let eTy ← whnfRZeta eTy0
    let parsed? ← match ← parseEntailsOrEq ctx eVal eTy with
      | some r => Pure.pure (some r)
      | none =>
        let env ← getEnv
        if exprHasLargeBlob env eTy then
          Pure.pure none
        else
          let eTy2 ← whnf eTy
          parseEntailsOrEq ctx eVal eTy2
    let some (pSrc, pDst, he) := parsed?
      | throwError "iApply: term must have type `P ⊢ Q` or `P = Q`, got `{eTy}`"
    if !(← atomsMatch pDst Q) then
      if !(← isDefEqSafe pDst Q) then
        throwError "iApply: conclusion `{pDst}` does not match goal `{Q}`"
    let prf := ctx.mkApp ``EnvsEntails.conseq_goal #[Δp, Δs, Q, pSrc, he]
    let g' :: extra ← g.apply prf | throwError "iApply: conseq_goal failed"
    replaceMainGoal ((← normIpmGoal g') :: extra)

/-- Parsed single specialization item for `iSpecialize`. -/
private inductive ISpecArg where
  | pure (t : TSyntax `term)
  | persHyp (name : String)
  | termOrHyp (t : TSyntax `term)

private def parseISpecArg (stx : TSyntax `ispecArg) : MacroM ISpecArg := do
  match stx with
  | `(ispecArg| %$t:term) => return .pure t
  | `(ispecArg| #$id:ident) => return .persHyp id.getId.toString
  | `(ispecArg| $t:term) => return .termOrHyp t
  | _ => Macro.throwErrorAt stx "unsupported argument in `iSpecialize`"

/-- Clear a named persistent leaf from `Δp` (no-op if absent). -/
private def clearPersIfPresent (mvarId : MVarId) (name : String) : TacticM MVarId := do
  let g ← normIpmGoal mvarId
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType) | return g
    if let some (p, Δp', hpull) ← pullEnvName? Δp name then
      let prf := ctx.mkApp ``EnvsEntails.elim_pers_clear #[Δp, Δp', Δs, p, Q, hpull]
      let [g'] ← g.apply prf | return g
      normIpmGoal g'
    else
      return g

/-- Execute one specialization step on hypothesis `hName` (in `Δs` or `Δp`).
    When `inPlaceIfPers` is `true`, intermediate copies in `Δp` are updated in-place instead of
    leaving extra intermediate persistent hypotheses behind. -/
private def specializeOneStep (mvarId : MVarId) (hName : String) (inPlaceIfPers : Bool)
    (arg : ISpecArg) : TacticM (MVarId × String) := do
  let g ← normIpmGoal mvarId
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iSpecialize: expected EnvsEntails goal"
    match arg with
    | .pure t =>
      if let some (p, Δs', hpull) ← pullEnvName? Δs hName then
        let p ← instantiateMVars p
        if let some (pre, post) := ctx.isSepImp? p then
          if let some phi := ctx.isPure? (← instantiateMVars pre) then
            let hφ ← elabTermEnsuringType t phi
            let prf := ctx.mkApp ``EnvsEntails.elim_spatial_wand_pure
              #[mkStrLit hName, Δp, Δs, Δs', phi, post, Q, hpull, hφ]
            let [g'] ← g.apply prf | throwError "iSpecialize: elim_spatial_wand_pure failed"
            return (← normIpmGoal g', hName)
          else
            throwError "iSpecialize %: `{hName}` premise is not `⌜φ⌝`, got `{pre}`"
        else
          throwError "iSpecialize %: `{hName}` is not `⌜φ⌝ -∗ R`, got `{p}`"
      else if let some (p, Δp', hpull) ← pullEnvName? Δp hName then
        let p ← instantiateMVars p
        if let some (pre, post) := ctx.isSepImp? p then
          if let some phi := ctx.isPure? (← instantiateMVars pre) then
            let hφ ← elabTermEnsuringType t phi
            if inPlaceIfPers then
              let tmp ← freshName Δp Δs "__spec_pure"
              let prf := ctx.mkApp ``EnvsEntails.copy_pers_wand_pure
                #[mkStrLit tmp, Δp, Δp', Δs, phi, post, Q, hpull, hφ]
              let [g1] ← g.apply prf | throwError "iSpecialize: copy_pers_wand_pure failed"
              let g2 ← clearPersIfPresent g1 hName
              let g3 ← g2.withContext do
                let some (ctx2, Δp2, Δs2, Q2) ← parseEnvsEntailsCtx? (← g2.getType)
                  | throwError "iSpecialize: expected EnvsEntails goal"
                let some (p2, Δp2', hpull2) ← pullEnvName? Δp2 tmp
                  | return g2
                let prfR := ctx2.mkApp ``EnvsEntails.elim_pers_entails
                  #[mkStrLit hName, Δp2, Δp2', Δs2, p2, p2, Q2, hpull2,
                    ctx2.mkEntailsRefl p2]
                let [gR] ← g2.apply prfR | return g2
                normIpmGoal gR
              return (g3, hName)
            else
              let fresh ← freshName Δp Δs hName
              let prf := ctx.mkApp ``EnvsEntails.copy_pers_wand_pure
                #[mkStrLit fresh, Δp, Δp', Δs, phi, post, Q, hpull, hφ]
              let [g'] ← g.apply prf | throwError "iSpecialize: copy_pers_wand_pure failed"
              return (← normIpmGoal g', fresh)
          else
            throwError "iSpecialize %: persistent `{hName}` premise is not `⌜φ⌝`, got `{pre}`"
        else
          throwError "iSpecialize %: persistent `{hName}` is not `⌜φ⌝ -∗ R`, got `{p}`"
      else
        throwError "iSpecialize: hypothesis `{hName}` not found"
    | .persHyp aName =>
      if let some (pW, Δs1, hpullW) ← pullEnvName? Δs hName then
        let pW ← instantiateMVars pW
        if let some (pPre, pPost) := ctx.isSepImp? pW then
          let some (pA, Δp', hpullA) ← pullEnvName? Δp aName
            | throwError "iSpecialize: persistent wand argument `{aName}` not found"
          if !(← atomsMatch pA pPre) && !(← isDefEq pA pPre) then
            throwError "iSpecialize: persistent argument `{aName}` has type `{pA}`, expected `{pPre}`"
          let prf := ctx.mkApp ``EnvsEntails.elim_spatial_wand_mp_pers
            #[mkStrLit hName, Δp, Δp', Δs, Δs1, pPre, pPost, Q, hpullW, hpullA]
          let [g'] ← g.apply prf | throwError "iSpecialize: elim_spatial_wand_mp_pers failed"
          return (← normIpmGoal g', hName)
        else
          throwError "iSpecialize: `{hName}` is not a magic wand (`P -∗ R`), got `{pW}`"
      else if let some (pW, Δp1, hpullW) ← pullEnvName? Δp hName then
        let pW ← instantiateMVars pW
        if let some (pPre, pPost) := ctx.isSepImp? pW then
          let some (pA, Δp2, hpullA) ← pullEnvName? Δp aName
            | throwError "iSpecialize: persistent wand argument `{aName}` not found"
          if !(← atomsMatch pA pPre) && !(← isDefEq pA pPre) then
            throwError "iSpecialize: persistent argument `{aName}` has type `{pA}`, expected `{pPre}`"
          let outName ← if inPlaceIfPers && hName != aName then freshName Δp Δs "__spec_mp"
                        else freshName Δp Δs hName
          let prf := ctx.mkApp ``EnvsEntails.copy_pers_wand_mp_pers
            #[mkStrLit outName, Δp, Δp1, Δp2, Δs, pPre, pPost, Q, hpullW, hpullA]
          let [g1] ← g.apply prf | throwError "iSpecialize: copy_pers_wand_mp_pers failed"
          if inPlaceIfPers && hName != aName then
            let g2 ← clearPersIfPresent g1 hName
            let g3 ← g2.withContext do
              let some (ctx2, Δp2, Δs2, Q2) ← parseEnvsEntailsCtx? (← g2.getType)
                | throwError "iSpecialize: expected EnvsEntails goal"
              let some (p2, Δp2', hpull2) ← pullEnvName? Δp2 outName | return g2
              let prfR := ctx2.mkApp ``EnvsEntails.elim_pers_entails
                #[mkStrLit hName, Δp2, Δp2', Δs2, p2, p2, Q2, hpull2,
                  ctx2.mkEntailsRefl p2]
              let [gR] ← g2.apply prfR | return g2
              normIpmGoal gR
            return (g3, hName)
          else
            return (← normIpmGoal g1, outName)
        else
          throwError "iSpecialize: persistent `{hName}` is not a magic wand (`P -∗ R`), got `{pW}`"
      else
        throwError "iSpecialize: hypothesis `{hName}` not found"
    | .termOrHyp t =>
      if let some (p, Δs', hpull) ← pullEnvName? Δs hName then
        let p ← instantiateMVars p
        if let some (u, α, Φ) := ctx.isSepForall? p then
          let tVal ← elabTerm t (some α)
          let (fa, hfaElim) := mkSepForallElimArgs ctx u α
          let prf := ctx.mkApp ``EnvsEntails.elim_spatial_forallG
            #[α, fa, hfaElim, mkStrLit hName, Δp, Δs, Δs', Φ, Q, hpull, tVal] [u]
          let [g'] ← g.apply prf | throwError "iSpecialize: elim_spatial_forall failed"
          return (← normIpmGoal g', hName)
        else if let some (pPre, pPost) := ctx.isSepImp? p then
          if !t.raw.isIdent then
            throwError "iSpecialize: `{hName}` is a magic wand `{p}`; pass a hypothesis name `hArg` (or `%hp` for `⌜φ⌝ -∗ _`) instead of `{t}`"
          let aName := t.raw.getId.toString
          if let some (pA, Δs2, hpullA) ← pullEnvName? Δs' aName then
            if !(← atomsMatch pA pPre) && !(← isDefEq pA pPre) then
              throwError "iSpecialize: argument `{aName}` has type `{pA}`, expected `{pPre}`"
            let prf := ctx.mkApp ``EnvsEntails.elim_spatial_wand_mp
              #[mkStrLit hName, Δp, Δs, Δs', Δs2, pPre, pPost, Q, hpull, hpullA]
            let [g'] ← g.apply prf | throwError "iSpecialize: elim_spatial_wand_mp failed"
            return (← normIpmGoal g', hName)
          else if let some (pA, Δp', hpullA) ← pullEnvName? Δp aName then
            if !(← atomsMatch pA pPre) && !(← isDefEq pA pPre) then
              throwError "iSpecialize: persistent argument `{aName}` has type `{pA}`, expected `{pPre}`"
            let prf := ctx.mkApp ``EnvsEntails.elim_spatial_wand_mp_pers
              #[mkStrLit hName, Δp, Δp', Δs, Δs', pPre, pPost, Q, hpull, hpullA]
            let [g'] ← g.apply prf | throwError "iSpecialize: elim_spatial_wand_mp_pers failed"
            return (← normIpmGoal g', hName)
          else
            throwError "iSpecialize: wand argument hypothesis `{aName}` not found in spatial or persistent context"
        else
          throwError "iSpecialize: `{hName}` is neither `∀ₛ` nor `-∗`, got `{p}`"
      else if let some (p, Δp', hpull) ← pullEnvName? Δp hName then
        let p ← instantiateMVars p
        if let some (u, α, Φ) := ctx.isSepForall? p then
          let tVal ← elabTerm t (some α)
          if inPlaceIfPers then
            let hElim := ctx.mkSepForallElim u α Φ tVal
            let pDst := (mkApp Φ tVal).headBeta
            let prf := ctx.mkApp ``EnvsEntails.elim_pers_entails
              #[mkStrLit hName, Δp, Δp', Δs, p, pDst, Q, hpull, hElim]
            let [g'] ← g.apply prf | throwError "iSpecialize: elim_pers_entails failed"
            return (← normIpmGoal g', hName)
          else
            let (fa, hfaElim) := mkSepForallElimArgs ctx u α
            let fresh ← freshName Δp Δs hName
            let prf := ctx.mkApp ``EnvsEntails.copy_pers_forallG
              #[α, fa, hfaElim, mkStrLit fresh, Δp, Δp', Δs, Φ, Q, hpull, tVal] [u]
            let [g'] ← g.apply prf | throwError "iSpecialize: copy_pers_forall failed"
            return (← normIpmGoal g', fresh)
        else if let some (pPre, pPost) := ctx.isSepImp? p then
          if !t.raw.isIdent then
            throwError "iSpecialize: persistent `{hName}` is a magic wand `{p}`; pass a hypothesis name `hArg` (or `%hp` for `⌜φ⌝ -∗ _`) instead of `{t}`"
          let aName := t.raw.getId.toString
          if let some (pA, Δs', hpullA) ← pullEnvName? Δs aName then
            if !(← atomsMatch pA pPre) && !(← isDefEq pA pPre) then
              throwError "iSpecialize: argument `{aName}` has type `{pA}`, expected `{pPre}`"
            let outName ← if inPlaceIfPers then Pure.pure hName else freshName Δp Δs' hName
            let prf := ctx.mkApp ``EnvsEntails.copy_pers_wand_mp_spatial
              #[mkStrLit outName, Δp, Δp', Δs, Δs', pPre, pPost, Q, hpull, hpullA]
            let [g1] ← g.apply prf | throwError "iSpecialize: copy_pers_wand_mp_spatial failed"
            let g2 ← if inPlaceIfPers then clearPersIfPresent g1 hName else normIpmGoal g1
            return (g2, outName)
          else if let some (pA, Δp2, hpullA) ← pullEnvName? Δp aName then
            if !(← atomsMatch pA pPre) && !(← isDefEq pA pPre) then
              throwError "iSpecialize: persistent argument `{aName}` has type `{pA}`, expected `{pPre}`"
            let outName ← if inPlaceIfPers && hName != aName then freshName Δp Δs "__spec_mp"
                          else freshName Δp Δs hName
            let prf := ctx.mkApp ``EnvsEntails.copy_pers_wand_mp_pers
              #[mkStrLit outName, Δp, Δp', Δp2, Δs, pPre, pPost, Q, hpull, hpullA]
            let [g1] ← g.apply prf | throwError "iSpecialize: copy_pers_wand_mp_pers failed"
            if inPlaceIfPers && hName != aName then
              let g2 ← clearPersIfPresent g1 hName
              let g3 ← g2.withContext do
                let some (ctx2, Δp2, Δs2, Q2) ← parseEnvsEntailsCtx? (← g2.getType)
                  | throwError "iSpecialize: expected EnvsEntails goal"
                let some (p2, Δp2', hpull2) ← pullEnvName? Δp2 outName | return g2
                let prfR := ctx2.mkApp ``EnvsEntails.elim_pers_entails
                  #[mkStrLit hName, Δp2, Δp2', Δs2, p2, p2, Q2, hpull2,
                    ctx2.mkEntailsRefl p2]
                let [gR] ← g2.apply prfR | return g2
                normIpmGoal gR
              return (g3, hName)
            else
              return (← normIpmGoal g1, outName)
          else
            throwError "iSpecialize: wand argument hypothesis `{aName}` not found in spatial or persistent context"
        else
          throwError "iSpecialize: persistent `{hName}` is neither `∀ₛ` nor `-∗`, got `{p}`"
      else
        throwError "iSpecialize: hypothesis `{hName}` not found"

/-- Instantiate a universal quantifier `∀ₛ x, Φ x` with term `t`, or apply a magic wand `P -∗ R`
    to a spatial/persistent hypothesis `hArg`. -/
elab (name := legacyIpmSpecializeTerm) "iSpecialize" h:ident " with " t:term : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let (g', _) ← specializeOneStep g h.getId.toString false (.termOrHyp t)
  replaceMainGoal [g']

/-- Discharge a leading pure wand `⌜φ⌝ -∗ R` in spatial or persistent hypothesis `h` using `t : φ`. -/
elab (name := legacyIpmSpecializePure) "iSpecialize" h:ident " with " "%" t:term : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let (g', _) ← specializeOneStep g h.getId.toString false (.pure t)
  replaceMainGoal [g']

/-- Apply a magic wand `P -∗ R` in `h` to an explicit persistent hypothesis `#hArg`. -/
elab (name := legacyIpmSpecializePers) "iSpecialize" h:ident " with " "#" a:ident : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let (g', _) ← specializeOneStep g h.getId.toString false (.persHyp a.getId.toString)
  replaceMainGoal [g']

/-- Multi-argument specialization `iSpecialize h with a1 a2 ...` where each item is a term (for `∀ₛ`),
    `%hp` (for `⌜φ⌝ -∗`), or a spatial/persistent hypothesis name `hArg` / `#hArg` (for `P -∗ Q`).
    Falls back to single-term function application if all items are plain terms and multi-arg fails. -/
elab (name := legacyIpmSpecializeMulti) (priority := high) "iSpecialize" h:ident " with " a0:ispecArg rest:(colGt ispecArg)+ : tactic => do
  let parsed0 ← liftMacroM <| parseISpecArg a0
  let parsedRest ← liftMacroM <| rest.toList.mapM parseISpecArg
  let allArgs := parsed0 :: parsedRest
  let (g0, _) ← ensureIpmGoal (← getMainGoal)
  let saved ← saveState
  try
    let mut curG := g0
    let mut curName := h.getId.toString
    let mut stepIdx := 0
    for arg in allArgs do
      let (nextG, nextName) ← specializeOneStep curG curName (stepIdx > 0) arg
      curG := nextG
      curName := nextName
      stepIdx := stepIdx + 1
    replaceMainGoal [curG]
  catch err =>
    -- Backwards-compatible fallback for unparenthesized single-term applications like
    -- `iSpecialize h with ((x).truncate 32).truncate 8` or `iSpecialize h with %f x`.
    let plainRest? : Option (Array (TSyntax `term)) :=
      parsedRest.foldlM (init := #[]) fun acc a =>
        match a with
        | .termOrHyp t => some (acc.push t)
        | _ => none
    match parsed0, plainRest? with
    | .termOrHyp t0, some ts =>
      restoreState saved
      let appStx : TSyntax `term := Syntax.mkApp t0 ts
      let (g', _) ← specializeOneStep g0 h.getId.toString false (.termOrHyp appStx)
      replaceMainGoal [g']
    | .pure t0, some ts =>
      restoreState saved
      let appStx : TSyntax `term := Syntax.mkApp t0 ts
      let (g', _) ← specializeOneStep g0 h.getId.toString false (.pure appStx)
      replaceMainGoal [g']
    | _, _ => throw err

/-- Apply a spatial or persistent magic wand `hWand : P -∗ R` to a spatial or persistent argument
    `hArg : P`, producing `hOut : R` (in `Δp` if both `hWand` and `hArg` are persistent,
    otherwise in `Δs`, consuming any spatial inputs and keeping persistent inputs intact). -/
elab (name := legacyIpmApplyWand) "iApplyWand" wPers:("#")? hWand:ident aPers:("#")? hArg:ident " as " outPers:("#")? hOut:ident : tactic => do
  let _ := outPers
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  let wName := hWand.getId.toString
  let aName := hArg.getId.toString
  let outName := hOut.getId.toString
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iApplyWand: expected EnvsEntails goal"
    if wPers.isNone then
      if let some (pW, Δs1, hpullW) ← pullEnvName? Δs wName then
        let pW ← instantiateMVars pW
        if let some (pPre, pPost) := ctx.isSepImp? pW then
          if aPers.isNone then
            if let some (pA, Δs2, hpullA) ← pullEnvName? Δs1 aName then
              if !(← atomsMatch pA pPre) && !(← isDefEq pA pPre) then
                throwError "iApplyWand: argument `{aName}` has type `{pA}`, expected `{pPre}`"
              let prf := ctx.mkApp ``EnvsEntails.elim_spatial_wand_mp
                #[mkStrLit outName, Δp, Δs, Δs1, Δs2, pPre, pPost, Q, hpullW, hpullA]
              let [g'] ← g.apply prf | throwError "iApplyWand: elim_spatial_wand_mp failed"
              replaceMainGoal [← normIpmGoal g']
              return
          if let some (pA, Δp', hpullA) ← pullEnvName? Δp aName then
            if !(← atomsMatch pA pPre) && !(← isDefEq pA pPre) then
              throwError "iApplyWand: persistent argument `{aName}` has type `{pA}`, expected `{pPre}`"
            let prf := ctx.mkApp ``EnvsEntails.elim_spatial_wand_mp_pers
              #[mkStrLit outName, Δp, Δp', Δs, Δs1, pPre, pPost, Q, hpullW, hpullA]
            let [g'] ← g.apply prf | throwError "iApplyWand: elim_spatial_wand_mp_pers failed"
            replaceMainGoal [← normIpmGoal g']
            return
          throwError "iApplyWand: argument hypothesis `{aName}` not found"
        else
          throwError "iApplyWand: `{wName}` is not a magic wand (`P -∗ R`), got `{pW}`"
    if let some (pW, Δp1, hpullW) ← pullEnvName? Δp wName then
      let pW ← instantiateMVars pW
      if let some (pPre, pPost) := ctx.isSepImp? pW then
        if aPers.isNone then
          if let some (pA, Δs1, hpullA) ← pullEnvName? Δs aName then
            if !(← atomsMatch pA pPre) && !(← isDefEq pA pPre) then
              throwError "iApplyWand: argument `{aName}` has type `{pA}`, expected `{pPre}`"
            let prf := ctx.mkApp ``EnvsEntails.copy_pers_wand_mp_spatial
              #[mkStrLit outName, Δp, Δp1, Δs, Δs1, pPre, pPost, Q, hpullW, hpullA]
            let [g'] ← g.apply prf | throwError "iApplyWand: copy_pers_wand_mp_spatial failed"
            replaceMainGoal [← normIpmGoal g']
            return
        if let some (pA, Δp2, hpullA) ← pullEnvName? Δp aName then
          if !(← atomsMatch pA pPre) && !(← isDefEq pA pPre) then
            throwError "iApplyWand: persistent argument `{aName}` has type `{pA}`, expected `{pPre}`"
          let prf := ctx.mkApp ``EnvsEntails.copy_pers_wand_mp_pers
            #[mkStrLit outName, Δp, Δp1, Δp2, Δs, pPre, pPost, Q, hpullW, hpullA]
          let [g'] ← g.apply prf | throwError "iApplyWand: copy_pers_wand_mp_pers failed"
          replaceMainGoal [← normIpmGoal g']
          return
        throwError "iApplyWand: argument hypothesis `{aName}` not found"
      else
        throwError "iApplyWand: persistent `{wName}` is not a magic wand (`P -∗ R`), got `{pW}`"
    else
      throwError "iApplyWand: wand hypothesis `{wName}` not found in spatial or persistent context"

/-- Non-consuming pure fact extraction: given `h : P` (spatial or persistent) and `e : P ⊢ ⌜φ⌝`,
    keep `h` intact in context and introduce `hp : φ` into the Lean local context. -/
elab (name := legacyIpmPure) "iPure" h:ident " with " e:term " as " "%" hp:ident : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  let hName := h.getId.toString
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iPure: expected EnvsEntails goal"
    let elabPureLemma (p : Expr) : TacticM (Expr × Expr × Expr) := do
      let phiMv ← mkFreshExprMVar (mkSort Level.zero)
      let eVal ← elabTermWithEntails ctx e p (ctx.mkPure phiMv)
      let eTy ← whnf (← instantiateMVars (← inferType eVal))
      match ctx.isEntails? eTy with
      | some (a, b) =>
        match ctx.isPure? (← instantiateMVars b) with
        | some phi => Pure.pure (eVal, a, phi)
        | none => throwError "iPure: lemma conclusion must be `⌜φ⌝`, got `{b}`"
      | none => throwError "iPure: lemma must have type `P ⊢ ⌜φ⌝`, got `{eTy}`"
    if let some (p, Δs', hpull) ← pullEnvName? Δs hName then
      let p ← instantiateMVars p
      let (eVal, pSrc, φ) ← elabPureLemma p
      if !(← atomsMatch p pSrc) && !(← isDefEq p pSrc) then
        throwError "iPure: `{hName}` has type `{p}`, expected `{pSrc}`"
      let prf := ctx.mkApp ``EnvsEntails.elim_spatial_assert_pure
        #[Δp, Δs, Δs', pSrc, Q, φ, hpull, eVal]
      let [g1] ← g.apply prf | throwError "iPure: elim_spatial_assert_pure failed"
      let (fv, g2) ← g1.intro hp.getId
      let g2 ← reducePureHypLiteralCtorProjs g2 fv
      replaceMainGoal [← normIpmGoal g2]
    else if let some (p, Δp', hpull) ← pullEnvName? Δp hName then
      let p ← instantiateMVars p
      let (eVal, pSrc, φ) ← elabPureLemma p
      if !(← atomsMatch p pSrc) && !(← isDefEq p pSrc) then
        throwError "iPure: persistent `{hName}` has type `{p}`, expected `{pSrc}`"
      let prf := ctx.mkApp ``EnvsEntails.elim_pers_assert_pure
        #[Δp, Δp', Δs, pSrc, Q, φ, hpull, eVal]
      let [g1] ← g.apply prf | throwError "iPure: elim_pers_assert_pure failed"
      let (fv, g2) ← g1.intro hp.getId
      let g2 ← reducePureHypLiteralCtorProjs g2 fv
      replaceMainGoal [← normIpmGoal g2]
    else
      throwError "iPure: hypothesis `{hName}` not found"

/-- Shared implementation for focusing an uninitialized slice `[off, off + len)` out of
    spatial `h : ptsToUninit base cap`, producing `[hSub hBack]`. -/
private def focusUninitCore (mvarId : MVarId) (hName : String) (off len : TSyntax `term)
    (hSubName : Name) (hBackName? : Option Name) (tag : String) : TacticM (List MVarId) := do
  let g ← normIpmGoal mvarId
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "{tag}: expected EnvsEntails goal"
    let some (p, Δs', hpull) ← pullEnvName? Δs hName
      | throwError "{tag}: spatial hypothesis `{hName}` not found"
    let p ← instantiateMVars p
    if let some (base, cap) := ctx.isPtsToUninit? p then
      let offVal ← elabTerm off (some (mkConst ``Nat))
      let lenVal ← elabTerm len (some (mkConst ``Nat))
      let (lem, boundMVar, solved) ←
        if offVal.nat? == some 0 then
          let boundTy ← mkAppM ``LE.le #[lenVal, cap]
          let boundMVar ← mkFreshExprMVar boundTy .syntheticOpaque `hbound
          let solved ← trySolvePureGoal boundMVar.mvarId!
          let lem := ctx.mkApp ``EnvsEntails.ptsToUninit_focus_zero_wandG
            #[base, cap, lenVal, boundMVar]
          Pure.pure (lem, boundMVar, solved)
        else
          let boundTy ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offVal, lenVal], cap]
          let boundMVar ← mkFreshExprMVar boundTy .syntheticOpaque `hbound
          let solved ← trySolvePureGoal boundMVar.mvarId!
          let lem := ctx.mkApp ``EnvsEntails.ptsToUninit_focus_wandG
            #[base, cap, offVal, lenVal, boundMVar]
          Pure.pure (lem, boundMVar, solved)
      let lemTy ← inferType lem
      let pDst := lemTy.appArg!
      let tmp ← freshName Δp Δs' "__focusUninit"
      let backName ← match hBackName? with
        | some bn => Pure.pure bn
        | none =>
          if hSubName.toString != hName then
            Pure.pure (Name.mkSimple hName)
          else
            Pure.pure (Name.mkSimple (← freshName Δp Δs' (hName ++ "_back")))
      let prf := ctx.mkApp ``EnvsEntails.elim_spatial_entails
        #[mkStrLit tmp, Δp, Δs, Δs', p, pDst, Q, hpull, lem]
      let gCont :: _ ← g.apply prf | throwError "{tag}: elim_spatial_entails failed"
      let gsCont ← destructSpatialHyp gCont tmp (.conj [.ident hSubName, .ident backName])
      if solved then
        return gsCont
      else
        return (boundMVar.mvarId! :: gsCont)
    else
      throwError "{tag}: expected `ptsToUninit base cap`, got `{p}`"

/-- Focus a byte sub-slice `[off, off + len)` out of spatial `h : ptsTo base .full bs` or
    `h : ptsToUninit base cap`, producing `[hSub hBack]` where `hBack` is the closing magic wand.
    Specializes `off = 0` to clean prefix slicing (`ptsTo base .full (bs.take len)` / `ptsToUninit base len`). -/
elab (name := legacyIpmFocus) "iFocus" h:ident " at " off:term ", " len:term " as " "[" hSub:ident hBack:ident "]" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  let hName := h.getId.toString
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iFocus: expected EnvsEntails goal"
    let some (p, Δs', hpull) ← pullEnvName? Δs hName
      | throwError "iFocus: spatial hypothesis `{hName}` not found"
    let p ← instantiateMVars p
    if let some (base, dq, bs) := ctx.isPtsTo? p then
      let dq ← instantiateMVars dq
      if !(← isDefEq dq (mkConst ``AtomSep.Dfrac.full)) then
        throwError "iFocus: hypothesis `{hName}` has non-`.full` fraction `{dq}`; use `iFocusRo` for read-only / fractional `ptsTo`"
      let offVal ← elabTerm off (some (mkConst ``Nat))
      let lenVal ← elabTerm len (some (mkConst ``Nat))
      let (lem, sideGoals) ←
        if offVal.nat? == some 0 then
          let boundTy ← mkAppM ``LE.le #[lenVal, ← mkAppM ``List.length #[bs]]
          let boundMVar ← mkFreshExprMVar boundTy .syntheticOpaque `hbound
          let solved ← trySolvePureGoal boundMVar.mvarId!
          let lem := match ctx.ops.bind (·.ptsToFocusZeroWand?) with
            | some nm => mkAppN (mkConst nm) #[base, bs, lenVal, boundMVar]
            | none => ctx.mkApp ``EnvsEntails.ptsTo_focus_zero_wandG #[base, bs, lenVal, boundMVar]
          Pure.pure (lem, if solved then [] else [boundMVar.mvarId!])
        else
          let endOffVal ← match offVal.nat?, lenVal.nat? with
            | some o, some l => Pure.pure (mkNatLit (o + l))
            | _, _ => mkAppM ``HAdd.hAdd #[offVal, lenVal]
          let hendTy ← mkAppM ``Eq #[← mkAppM ``HAdd.hAdd #[offVal, lenVal], endOffVal]
          let hendMVar ← mkFreshExprMVar hendTy .syntheticOpaque `hend
          let hendSolved ← trySolvePureGoal hendMVar.mvarId!
          let boundTy ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offVal, lenVal], ← mkAppM ``List.length #[bs]]
          let boundMVar ← mkFreshExprMVar boundTy .syntheticOpaque `hbound
          let boundSolved ← trySolvePureGoal boundMVar.mvarId!
          let lem := match ctx.ops.bind (·.ptsToFocusWand?) with
            | some nm => mkAppN (mkConst nm) #[base, bs, offVal, lenVal, endOffVal, hendMVar, boundMVar]
            | none => ctx.mkApp ``EnvsEntails.ptsTo_focus_wandG #[base, bs, offVal, lenVal, endOffVal, hendMVar, boundMVar]
          let mut sides : List MVarId := []
          if !hendSolved then sides := sides ++ [hendMVar.mvarId!]
          if !boundSolved then sides := sides ++ [boundMVar.mvarId!]
          Pure.pure (lem, sides)
      let lemTy ← inferType lem
      let pDst := lemTy.appArg!
      let tmp ← freshName Δp Δs' "__focus"
      let prf := ctx.mkApp ``EnvsEntails.elim_spatial_entails
        #[mkStrLit tmp, Δp, Δs, Δs', p, pDst, Q, hpull, lem]
      let gCont :: _ ← g.apply prf | throwError "iFocus: elim_spatial_entails failed"
      let gsCont ← destructSpatialHyp gCont tmp (.conj [.ident hSub.getId, .ident hBack.getId])
      replaceMainGoal (sideGoals ++ gsCont)
    else if (ctx.isPtsToUninit? p).isSome then
      let gs ← focusUninitCore g hName off len hSub.getId (some hBack.getId) "iFocus"
      replaceMainGoal gs
    else
      throwError "iFocus: expected `ptsTo base .full bs` or `ptsToUninit base cap`, got `{p}`"

/-- Focus a read-only / polymorphic-`Dfrac` byte sub-slice `[off, off + len)` out of spatial
    `h : ptsTo base dq bs`, producing `[hSub hBack]` with non-mutating restoration wand. -/
elab (name := legacyIpmFocusRo) "iFocusRo" h:ident " at " off:term ", " len:term " as " "[" hSub:ident hBack:ident "]" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  let hName := h.getId.toString
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iFocusRo: expected EnvsEntails goal"
    let some (p, Δs', hpull) ← pullEnvName? Δs hName
      | throwError "iFocusRo: spatial hypothesis `{hName}` not found"
    let p ← instantiateMVars p
    if let some (base, dq, bs) := ctx.isPtsTo? p then
      let offVal ← elabTerm off (some (mkConst ``Nat))
      let lenVal ← elabTerm len (some (mkConst ``Nat))
      let (lem, boundMVar, solved) ←
        if offVal.nat? == some 0 then
          let boundTy ← mkAppM ``LE.le #[lenVal, ← mkAppM ``List.length #[bs]]
          let boundMVar ← mkFreshExprMVar boundTy .syntheticOpaque `hbound
          let solved ← trySolvePureGoal boundMVar.mvarId!
          let lem := match ctx.ops.bind (·.ptsToFocusRoZeroWand?) with
            | some nm => mkAppN (mkConst nm) #[base, dq, bs, lenVal, boundMVar]
            | none => ctx.mkApp ``EnvsEntails.ptsTo_focus_ro_zero_wandG #[base, dq, bs, lenVal, boundMVar]
          Pure.pure (lem, boundMVar, solved)
        else
          let boundTy ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offVal, lenVal], ← mkAppM ``List.length #[bs]]
          let boundMVar ← mkFreshExprMVar boundTy .syntheticOpaque `hbound
          let solved ← trySolvePureGoal boundMVar.mvarId!
          let lem := match ctx.ops.bind (·.ptsToFocusRoWand?) with
            | some nm => mkAppN (mkConst nm) #[base, dq, bs, offVal, lenVal, boundMVar]
            | none => ctx.mkApp ``EnvsEntails.ptsTo_focus_ro_wandG #[base, dq, bs, offVal, lenVal, boundMVar]
          Pure.pure (lem, boundMVar, solved)
      let lemTy ← inferType lem
      let pDst := lemTy.appArg!
      let tmp ← freshName Δp Δs' "__focusRo"
      let prf := ctx.mkApp ``EnvsEntails.elim_spatial_entails
        #[mkStrLit tmp, Δp, Δs, Δs', p, pDst, Q, hpull, lem]
      let gCont :: _ ← g.apply prf | throwError "iFocusRo: elim_spatial_entails failed"
      let gsCont ← destructSpatialHyp gCont tmp (.conj [.ident hSub.getId, .ident hBack.getId])
      if solved then
        replaceMainGoal gsCont
      else
        replaceMainGoal (boundMVar.mvarId! :: gsCont)
    else
      throwError "iFocusRo: expected `ptsTo base dq bs`, got `{p}`"

/-- Persistent read-only sub-slice projection: given persistent `h : ptsTo base dq bs` in `Δp`,
    project `ptsTo (base + off) dq ((bs.drop off).take len)` directly into `Δp` as `#hSub`. -/
elab (name := legacyIpmFocusRoPers) "iFocusRo" "#"? h:ident " at " off:term ", " len:term " as " "#" hSub:ident : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  let hName := h.getId.toString
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iFocusRo #: expected EnvsEntails goal"
    let some (p, Δp', hpull) ← pullEnvName? Δp hName
      | throwError "iFocusRo #: persistent hypothesis `{hName}` not found"
    let p ← instantiateMVars p
    if let some (base, dq, bs) := ctx.isPtsTo? p then
      let offVal ← elabTerm off (some (mkConst ``Nat))
      let lenVal ← elabTerm len (some (mkConst ``Nat))
      let (lem, boundMVar, solved) ←
        if offVal.nat? == some 0 then
          let boundTy ← mkAppM ``LE.le #[lenVal, ← mkAppM ``List.length #[bs]]
          let boundMVar ← mkFreshExprMVar boundTy .syntheticOpaque `hbound
          let solved ← trySolvePureGoal boundMVar.mvarId!
          let lem := match ctx.ops.bind (·.ptsToFocusRoZeroPers?) with
            | some nm => mkAppN (mkConst nm) #[base, dq, bs, lenVal, boundMVar]
            | none => ctx.mkApp ``EnvsEntails.ptsTo_focus_ro_zero_persG #[base, dq, bs, lenVal, boundMVar]
          Pure.pure (lem, boundMVar, solved)
        else
          let boundTy ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offVal, lenVal], ← mkAppM ``List.length #[bs]]
          let boundMVar ← mkFreshExprMVar boundTy .syntheticOpaque `hbound
          let solved ← trySolvePureGoal boundMVar.mvarId!
          let lem := match ctx.ops.bind (·.ptsToFocusRoPers?) with
            | some nm => mkAppN (mkConst nm) #[base, dq, bs, offVal, lenVal, boundMVar]
            | none => ctx.mkApp ``EnvsEntails.ptsTo_focus_ro_persG #[base, dq, bs, offVal, lenVal, boundMVar]
          Pure.pure (lem, boundMVar, solved)
      let lemTy ← inferType lem
      let pDst := lemTy.appArg!
      let prf := ctx.mkApp ``EnvsEntails.copy_pers_entails
        #[mkStrLit hSub.getId.toString, Δp, Δp', Δs, p, pDst, Q, hpull, lem]
      let gCont :: _ ← g.apply prf | throwError "iFocusRo #: copy_pers_entails failed"
      let gCont ← normIpmGoal gCont
      if solved then
        replaceMainGoal [gCont]
      else
        replaceMainGoal [boundMVar.mvarId!, gCont]
    else
      throwError "iFocusRo #: expected `ptsTo base dq bs`, got `{p}`"

/-- Recursively split any `∗` or `emp` leaf in `Δp`. -/
private partial def autoSplitPers (mvarId : MVarId) (hName : String) : MetaM MVarId := do
  let mvarId ← normIpmGoal mvarId
  mvarId.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← mvarId.getType) | return mvarId
    let some (p, Δp', hpull) ← pullEnvName? Δp hName | return mvarId
    let p ← instantiateMVars p
    if ctx.isEmp p then
      let prf := ctx.mkApp ``EnvsEntails.elim_pers_emp #[Δp, Δp', Δs, Q, hpull]
      let [g] ← mvarId.apply prf | return mvarId
      normIpmGoal g
    else if let some inner := ctx.isPers? p then
      let prf := ctx.mkApp ``EnvsEntails.elim_pers_box
        #[mkStrLit hName, Δp, Δp', Δs, inner, Q, hpull]
      let [g] ← mvarId.apply prf | return mvarId
      autoSplitPers g hName
    else if let some (p1, p2) := ctx.isSepConj? p then
      let n1 ← freshName Δp' Δs hName
      let n2 ← freshName (ctx.mkEnvMkNode Δp' (ctx.mkEnvLeaf (mkStrLit n1) p1)) Δs hName
      let prf := ctx.mkApp ``EnvsEntails.elim_pers_sepConj
        #[mkStrLit n1, mkStrLit n2, Δp, Δp', Δs, p1, p2, Q, hpull]
      let [g] ← mvarId.apply prf | return mvarId
      let g ← autoSplitPers g n1
      autoSplitPers g n2
    else
      return mvarId

/-- Re-split any newly exposed `∗` / `emp` leaves across both `Δp` and `Δs`. -/
private partial def collectEnvLeafNames (env : Expr) : List String :=
  match env.getAppFnArgs with
  | (``Env.leaf, #[_, nameExpr, _]) =>
    match nameExpr with
    | .lit (.strVal s) => [s]
    | _ => []
  | (``Env.node, #[_, l, r]) | (``Env.mkNode, #[_, l, r]) =>
    collectEnvLeafNames l ++ collectEnvLeafNames r
  | _ => []

private def normAllLeavesCore (g0 : MVarId) : TacticM MVarId := do
  let (g, _) ← ensureIpmGoal g0
  let mut cur ← normIpmGoal g
  let (pNames, sNames) ← cur.withContext do
    let some (Δp, Δs, _) ← parseEnvsEntails? (← cur.getType) | return ([], [])
    return (collectEnvLeafNames Δp, collectEnvLeafNames Δs)
  for n in pNames do
    cur ← autoSplitPers cur n
  for n in sNames do
    cur ← autoSplitSpatial cur n
  normIpmGoal cur

/-- Normalize all leaves in `Δp` and `Δs` by splitting exposed `∗` / `emp` conjuncts. -/
elab (name := legacyIpmNorm) "iNorm" : tactic => do
  replaceMainGoal [← normAllLeavesCore (← getMainGoal)]

/-- Unfold user-defined `SepProp` predicates cleanly in the IPM goal and split any newly exposed
    `∗` conjuncts in both `Δp` and `Δs` (never unfolding `SepProp` internals). -/
elab (name := legacyIpmUnfold) "iUnfold" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic => do
  evalTactic (← `(tactic| dsimp only [$ds,*]))
  try
    replaceMainGoal [← normAllLeavesCore (← getMainGoal)]
  catch _ =>
    pure ()

/-! ## 4. Native Lean 4 Syntax Deprecations (`linter.deprecated.syntax`) -/

deprecated_syntax legacyIpmStart "use `ipm enter`" (since := "2026-12-10")
deprecated_syntax legacyIpmStartAs "use `ipm enter as <pat>`" (since := "2026-12-10")
deprecated_syntax legacyIpmStop "use `ipm exit`" (since := "2026-12-10")
deprecated_syntax legacyIpmIntros "use `ipm intro <pat>, ...`" (since := "2026-12-10")
deprecated_syntax legacyIpmDestructHyp "use `ipm have <pat> from hyp <h>`" (since := "2026-12-10")
deprecated_syntax legacyIpmDestructTerm "use `ipm have <pat> by <e>`" (since := "2026-12-10")
deprecated_syntax legacyIpmDestructWith "use `ipm have <pat> consuming [hs] by <e>`" (since := "2026-12-10")
deprecated_syntax legacyIpmExists "use `ipm goal exists <ws>`" (since := "2026-12-10")
deprecated_syntax legacyIpmModIntro "use `ipm update intro`" (since := "2026-12-10")
deprecated_syntax legacyIpmModHyp "use `ipm update <pat> from hyp <h>`" (since := "2026-12-10")
deprecated_syntax legacyIpmModTerm "use `ipm update <pat> by <e>`" (since := "2026-12-10")
deprecated_syntax legacyIpmModWith "use `ipm update <pat> consuming [hs] by <e>`" (since := "2026-12-10")
deprecated_syntax legacyIpmMaterialize "use `ipm update exists bs, [pure hlen, hOut] from hyp <h>`" (since := "2026-12-10")
deprecated_syntax legacyIpmPureIntro "use `ipm goal pure`" (since := "2026-12-10")
deprecated_syntax legacyIpmLeft "use `ipm goal left`" (since := "2026-12-10")
deprecated_syntax legacyIpmRight "use `ipm goal right`" (since := "2026-12-10")
deprecated_syntax legacyIpmSplit "use `ipm goal split`" (since := "2026-12-10")
deprecated_syntax legacyIpmSplitLAll "use `ipm goal split right []`" (since := "2026-12-10")
deprecated_syntax legacyIpmSplitL "use `ipm goal split left [hs]`" (since := "2026-12-10")
deprecated_syntax legacyIpmSplitRAll "use `ipm goal split left []`" (since := "2026-12-10")
deprecated_syntax legacyIpmSplitR "use `ipm goal split right [hs]`" (since := "2026-12-10")
deprecated_syntax legacyIpmExact "use `ipm goal exact <h>`" (since := "2026-12-10")
deprecated_syntax legacyIpmAssumption "use `ipm goal assumption`" (since := "2026-12-10")
deprecated_syntax legacyIpmClear "use `ipm ctx clear [hs]`" (since := "2026-12-10")
deprecated_syntax legacyIpmRename "use `ipm ctx rename <h1> to <h2>`" (since := "2026-12-10")
deprecated_syntax legacyIpmCombine "use `ipm have <hOut> := combine [hs]`" (since := "2026-12-10")
deprecated_syntax legacyIpmFrame "use `ipm frame`" (since := "2026-12-10")
deprecated_syntax legacyIpmFrameList "use `ipm frame [hs]`" (since := "2026-12-10")
deprecated_syntax legacyIpmFrameBang "use `ipm frame!`" (since := "2026-12-10")
deprecated_syntax legacyIpmApplyHyp "use `ipm goal apply hyp <h>`" (since := "2026-12-10")
deprecated_syntax legacyIpmApplyTerm "use `ipm goal apply by <e>`" (since := "2026-12-10")
deprecated_syntax legacyIpmSpecializeTerm "use `ipm have <h> from hyp <h> with [val t]`" (since := "2026-12-10")
deprecated_syntax legacyIpmSpecializePure "use `ipm have <h> from hyp <h> with [proof hp]`" (since := "2026-12-10")
deprecated_syntax legacyIpmSpecializePers "use `ipm have <h> from hyp <h> with [pers a]`" (since := "2026-12-10")
deprecated_syntax legacyIpmSpecializeMulti "use `ipm have <h> from hyp <h> with [...]`" (since := "2026-12-10")
deprecated_syntax legacyIpmApplyWand "use `ipm have <hOut> from hyp <hWand> with [hyp <hArg>]`" (since := "2026-12-10")
deprecated_syntax legacyIpmPure "use `ipm have pure <hp> borrowing <h> by <e>`" (since := "2026-12-10")
deprecated_syntax legacyIpmFocus "use `ipm have [hSub, hBack] consuming <h> by ptsTo_slice <off> <len>`" (since := "2026-12-10")
deprecated_syntax legacyIpmFocusRo "use `ipm have [hSub, hBack] consuming <h> by ptsTo_slice_ro <off> <len>`" (since := "2026-12-10")
deprecated_syntax legacyIpmFocusRoPers "use `ipm have pers <hSub> borrowing <h> by ptsTo_slice_ro_pers <off> <len>`" (since := "2026-12-10")
deprecated_syntax legacyIpmNorm "use `ipm ctx norm`" (since := "2026-12-10")
deprecated_syntax legacyIpmUnfold "use `ipm ctx unfold [ds]`" (since := "2026-12-10")

end AtomSep.IPM
