/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import ProofLib.IPM.Core
public import ProofLib.IPM.Memory
public meta import ProofLib.IPM.Engine

/-!
# Shared IPM Semantic Operations (`ProofLib.IPM.CoreOps`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Design**: Syntax-agnostic core operations shared across IPM frontends:
  - Open `ElimModal` pattern elimination (`destructSpatialHyp`, `introOnePat`).
  - Premise-directed forward lemma elaboration (`forwardLemmaCore`, `modLemmaCore`) that pulls
    target hypotheses *before* elaborating `e`, unifies implicit arguments from concrete hypothesis
    types, and auto-discharges `Prop` side-obligations (returning unsolved ones as clean subgoals).
  - Non-consuming borrowing (`keep := true`) supporting both pure extraction (`P ⊢ ⌜φ⌝`) and
    persistent projection (`P ⊢ R` with `[SepPersistent R]` or from `Δp`).
  - Unified multi-argument specialization & wand application (`specializeHypCore`) mixing terms
    (`∀ₛ`), pure proofs (`⌜φ⌝ -∗`), and spatial/persistent hypotheses (`P -∗`) in one step.
  - Typeclass-driven `CombineSepAs` hypothesis merging (`combineHypsCore`).
-/

public meta section

set_option autoImplicit false

namespace AtomSep.IPM.CoreOps

open Lean Meta Elab Tactic
open AtomSep.IPM AtomSep.IPM.Engine

/-! ## 1. Syntax-Agnostic ASTs (`IPat`, `SpecArg`, `HypRef`) -/

/-- Parsed IPM intro / destruct pattern. -/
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

/-- Reference to a hypothesis in `Δs` or `Δp`. -/
structure HypRef where
  name : Name
  isPersHint : Bool := false
  deriving Inhabited

/-- Argument to multi-argument specialization / wand application. -/
inductive SpecArg where
  | term (stx : Term)
  | pure (stx : Term)
  | spatialHyp (name : Name)
  | persHyp (name : Name)
  | autoHypOrTerm (stx : Term) -- Used by Rocq-style syntax where bare `h` can be a spatial hyp or term
  deriving Inhabited

/-! ## 2. Enhanced Pure Side-Condition Discharge -/

/-- Enhanced deterministic solver for pure `Prop` side-obligations (slice bounds, non-empty lists,
    BitVec address arithmetic, `List.length` equalities). -/
def solvePureObligation (mvarId : MVarId) : TacticM Bool := do
  let saved ← saveState
  try
    let rest ← evalTacticAt (← `(tactic|
      first
      | rfl
      | assumption
      | decide
      | omega
      | (simp only [List.length_take, List.length_drop, List.length_append, List.length_set,
          List.length_map, List.length_cons, List.length_nil] at *; omega)
      | (intro h__; subst h__; simp at *; omega)
      | bv_omega)) mvarId
    if rest.isEmpty then
      return true
    else
      restoreState saved
      return false
  catch _ =>
    restoreState saved
    return false

/-! ## 3. Typeclass & Quantifier Helpers Over Any `IpmCtx` -/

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

/-- Synthesize `ElimModal P ?P' Q` for `ctx`, returning `(P', inst)`. -/
def trySynthElimModalCtx? (ctx : IpmCtx) (p q : Expr) : MetaM (Option (Expr × Expr)) := do
  withCtxIpmLogicPair ctx do
    let p'Mv ← mkFreshExprMVar ctx.propTy
    let goalTy := ctx.mkApp ``AtomSep.IPM.ElimModal #[p, p'Mv, q]
    try
      match ← synthInstance? goalTy with
      | some inst =>
        let p' ← instantiateMVars p'Mv
        return some (p', inst)
      | none => return none
    catch _ =>
      return none

/-- Synthesize `CombineSepAs P1 P2 ?Q` for `ctx`, returning `(Q, inst)`. -/
def trySynthCombineSepAsCtx? (ctx : IpmCtx) (p1 p2 : Expr) : MetaM (Option (Expr × Expr)) := do
  withCtxIpmLogicPair ctx do
    let qMv ← mkFreshExprMVar ctx.propTy
    let goalTy := ctx.mkApp ``AtomSep.IPM.CombineSepAs #[p1, p2, qMv]
    try
      match ← synthInstance? goalTy with
      | some inst =>
        let q ← instantiateMVars qMv
        return some (q, inst)
      | none => return none
    catch _ =>
      return none

/-- Synthesize `HasPersAndSep ctx.propTy`. -/
def trySynthHasPersAndSepCtx? (ctx : IpmCtx) : MetaM (Option Expr) := do
  withCtxIpmLogicExpr ctx do
    try
      synthInstance? (ctx.mkApp ``AtomSep.IPM.EnvsEntails.HasPersAndSep #[])
    catch _ =>
      return none

/-! ## 3b. Safe Head Reduction & Unfolding Helpers -/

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
    heads. Falls back to a bounded 1-step unfold of non-primitive user spatial `def`s. -/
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

/-- Reduce literal-constructor projections in a newly introduced pure hypothesis `fvar`. -/
private def reducePureHypLiteralCtorProjs (g : MVarId) (fvar : FVarId) : MetaM MVarId := do
  g.withContext do
    let ldecl ← fvar.getDecl
    let ty ← instantiateMVars ldecl.type
    if !(← Meta.isProp ty) then return g
    let ty' := reduceLiteralCtorProjs (← getEnv) ty.headBeta
    if ty' == ty then return g
    try g.replaceLocalDeclDefEq fvar ty' catch _ => return g

/-! ## 4. Pattern Elimination (`destructSpatialHyp`) & Introduction (`introOnePat`) -/

/-- Apply an `IPat` to a named spatial hypothesis `hName` in `EnvsEntails Δp Δs Q`. -/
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
          retryOr m!"IPM: expected `⌜φ⌝` for pure pattern `{nm}`, got `{p}`"
      | .mod inner =>
        -- Open `ElimModal` dispatch: handles `|==> P`, `ptsToUninit addr len`, and user modalities!
        if let some (pInner, inst) ← trySynthElimModalCtx? ctx p Q then
          let tmp ← freshName Δp Δs' "__mod"
          let prf := ctx.mkApp ``EnvsEntails.elim_spatial_modal
            #[mkStrLit tmp, Δp, Δs, Δs', p, pInner, Q, inst, hpull]
          let [g] ← mvarId.apply prf | throwError "IPM: ElimModal elimination failed"
          destructSpatialHyp g tmp inner
        else
          retryOr m!"IPM: cannot eliminate modality on `{p}` for goal `{Q}` (no `ElimModal` instance)"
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
          retryOr m!"IPM: expected `P ∨ₛ Q` for disjunction pattern, got `{p}`"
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
              retryOr m!"IPM: expected `P ∗ Q` for conjunction pattern, got `{p}`"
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
                  let (_, g1) ← g.note nm (.fvar fv)
                  let g2 ← try g1.clear fv catch _ => Pure.pure g1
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
              retryOr m!"IPM: expected `P ∗ Q` for conjunction pattern, got `{p}`"
          else
            retryOr m!"IPM: expected `P ∗ Q` for conjunction pattern, got `{p}`"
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
              | .pure nm | .ident nm => nm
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
            retryOr m!"IPM: expected `∃ₛ` or `∗` for existential/tuple pattern, got `{p}`"
    go p0 false

/-- Destruct a named spatial or persistent hypothesis using `pat`. -/
def destructHypCore (mvarId : MVarId) (hName : String) (pat : IPat) : TacticM (List MVarId) := do
  let (g, _) ← ensureIpmGoal mvarId
  let g ← normIpmGoal g
  let some (ctx, Δp, Δs, Q) ← g.withContext do parseEnvsEntailsCtx? (← g.getType)
    | throwError "IPM: expected EnvsEntails goal"
  if (← g.withContext do pullEnvName? Δs hName).isSome then
    destructSpatialHyp g hName pat
  else if let some (p, Δp', hpull) ← g.withContext do pullEnvName? Δp hName then
    let tmp ← g.withContext do freshName Δp Δs "__pcopy"
    let prf := ctx.mkApp ``EnvsEntails.copy_pers_to_spatial
      #[mkStrLit tmp, Δp, Δp', Δs, p, Q, hpull]
    let [g1] ← g.apply prf | throwError "IPM: persistent copy failed"
    destructSpatialHyp g1 tmp pat
  else
    throwError "IPM: hypothesis `{hName}` not found in spatial or persistent context"

/-- Introduce one `IPat` from the goal (`∀`, `∀ₛ`, `⌜φ⌝ -∗`, `P -∗`, `□ P -∗`). -/
partial def introOnePat (mvarId : MVarId) (pat : IPat) : TacticM (List MVarId) := do
  let mvarId ← normIpmGoal mvarId
  mvarId.withContext do
    let ty ← instantiateMVars (← mvarId.getType)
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
        throwError "IPM intro: expected binder name or `_` for Lean `∀` binder"
    let (mvarId, freshH?) ←
      if (← parseEnvsEntailsCtx? ty).isSome then
        Pure.pure (mvarId, none)
      else
        ensureIpmGoal mvarId
    if let some hName := freshH? then
      return ← destructSpatialHyp mvarId hName pat
    mvarId.withContext do
      let some (ctx, Δp, Δs, Q0) ← parseEnvsEntailsCtx? (← mvarId.getType)
        | throwError "IPM intro: expected EnvsEntails goal"
      let Q0 ← instantiateMVars Q0
      let rec goIntro (gCur : MVarId) (Q : Expr) (didReduce : Bool) : TacticM (List MVarId) := do
        if let some (u, α, Φ) := ctx.isSepForall? Q then
          let (fa, hfaIntro) := mkSepForallIntroArgs ctx u α
          let prf := ctx.mkApp ``EnvsEntails.forall_introG #[α, fa, hfaIntro, Δp, Δs, Φ] [u]
          let [g] ← gCur.apply prf | throwError "IPM intro: forall_intro failed"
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
              let [g] ← gCur.apply prf | throwError "IPM intro: wand_intro_pure failed"
              let (fv, g') ← g.intro nm
              let g' ← reducePureHypLiteralCtorProjs g' fv
              return [← normIpmGoal g']
            else
              throwError "IPM intro: expected `⌜φ⌝ -∗ _` for pure pattern `{nm}`, got `{Q}`"
          | .wild =>
            let prf := ctx.mkApp ``EnvsEntails.wand_intro_drop #[Δp, Δs, p0, q]
            let [g] ← gCur.apply prf | throwError "IPM intro: wand_intro_drop failed"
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
              let [g] ← gCur.apply prf | throwError "IPM intro: wand_intro_box failed"
              return [← normIpmGoal g]
            else if let some inst ← trySynthPersistentCtx? ctx p then
              let prf := ctx.mkApp ``EnvsEntails.wand_intro_persG
                #[mkStrLit nm.toString, Δp, Δs, p, q, inst]
              let [g] ← gCur.apply prf | throwError "IPM intro: wand_intro_pers failed"
              return [← normIpmGoal g]
            else
              throwError "IPM intro: `{p}` is not `□ _` and has no `SepPersistent` instance"
          | .ident nm =>
            let prf := ctx.mkApp ``EnvsEntails.wand_intro_spatial
              #[mkStrLit nm.toString, Δp, Δs, p0, q]
            let [g] ← gCur.apply prf | throwError "IPM intro: wand_intro_spatial failed"
            return [← normIpmGoal g]
          | other =>
            let tmp ← freshName Δp Δs "__intro"
            let prf := ctx.mkApp ``EnvsEntails.wand_intro_spatial
              #[mkStrLit tmp, Δp, Δs, p0, q]
            let [g] ← gCur.apply prf | throwError "IPM intro: wand_intro_spatial failed"
            destructSpatialHyp g tmp other
        else
          if !didReduce then
            if let some Q' ← reduceIpmHead? Q then
              let gCur' ← gCur.replaceTargetDefEq (ctx.mkEnvsEntails Δp Δs Q')
              return ← goIntro gCur' Q' true
          throwError "IPM intro: cannot introduce `{Q}` (expected `∀ₛ` or `-∗`)"
      goIntro mvarId Q0 false

/-! ## 5. Premise-Directed Lemma Elaboration & Forward Application -/

/-- Fold a non-empty list of spatial/persistent hypotheses into a single temporary spatial leaf
    whose type is right-associated `P1 ∗ (P2 ∗ ...)`. Persistent hypotheses are copied cleanly
    without consuming them from `Δp`. -/
def preparePremiseLeaf (g0 : MVarId) (refs : List HypRef) : TacticM (MVarId × String) := do
  let mut g ← normIpmGoal g0
  let mut spatialNames : List String := []
  for r in refs do
    let hName := r.name.toString
    let (nextG, sName) ← g.withContext do
      let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
        | throwError "IPM: expected EnvsEntails goal"
      if !r.isPersHint then
        if (← pullEnvName? Δs hName).isSome then
          return (g, hName)
      if let some (p, Δp', hpull) ← pullEnvName? Δp hName then
        let tmp ← freshName Δp Δs s!"__p_{hName}"
        let prf := ctx.mkApp ``EnvsEntails.copy_pers_to_spatial
          #[mkStrLit tmp, Δp, Δp', Δs, p, Q, hpull]
        let [g1] ← g.apply prf | throwError "IPM: persistent copy failed for `{hName}`"
        return (← normIpmGoal g1, tmp)
      else if (← pullEnvName? Δs hName).isSome then
        return (g, hName)
      else
        throwError "IPM: hypothesis `{hName}` not found"
    g := nextG
    spatialNames := spatialNames ++ [sName]
  match spatialNames.reverse with
  | [] => throwError "IPM: empty hypothesis list"
  | [single] => return (g, single)
  | last :: restRev =>
    let mut acc := last
    for hLeft in restRev do
      let g1 ← normIpmGoal g
      let (nextG, nextAcc) ← g1.withContext do
        let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g1.getType)
          | throwError "IPM: expected EnvsEntails goal"
        let some (p1, Δs1, hpull1) ← pullEnvName? Δs hLeft
          | throwError "IPM: spatial hypothesis `{hLeft}` not found"
        let some (p2, Δs2, hpull2) ← pullEnvName? Δs1 acc
          | throwError "IPM: spatial hypothesis `{acc}` not found"
        let tmp ← freshName Δp Δs2 "__comb"
        let prf := ctx.mkApp ``EnvsEntails.combine_spatial
          #[mkStrLit tmp, Δp, Δs, Δs1, Δs2, p1, p2, Q, hpull1, hpull2]
        let [gNext] ← g1.apply prf | throwError "IPM: combine_spatial failed"
        return (← normIpmGoal gNext, tmp)
      g := nextG
      acc := nextAcc
    return (g, acc)

/-- Elaborate a Lean lemma `e` against a concrete premise `pSrc`, peeling trailing `∀` / `Prop`
    binders, unifying the lemma's LHS with `pSrc`, and auto-discharging pure `Prop` obligations.
    Returns `(pSrcMatched, pDst, entailProof, remainingSideGoals)`. -/
def elabPremiseDirected (ctx : IpmCtx) (e : Term) (pSrc? : Option Expr) (expectBupd : Bool) :
    TacticM (Expr × Expr × Expr × List MVarId) := do
  -- Elaborate `e` without forcing an expected type first so trailing `Prop` parameters stay peelable.
  let eRaw ← elabTerm e none
  let eRawTy ← instantiateMVars (← inferType eRaw)
  let (mvars, _, bodyTy0) ← forallMetaTelescopeReducing eRawTy
  let eApplied := mkAppN eRaw mvars
  let bodyTy ← whnfRZeta (← instantiateMVars bodyTy0)
  let parseBody (bt : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
    if let some (a, b) := ctx.isEntails? bt then
      return some (a, b, eApplied)
    else match bt.getAppFnArgs with
      | (``Eq, #[_, a, b]) =>
        if expectBupd then
          throwError "IPM: expected `P ⊢ |==> Q`, got equality `{bt}`"
        return some (a, b, ctx.mkEntailsOfEq a b eApplied)
      | _ => return none
  let parsed? ← match ← parseBody bodyTy with
    | some r => Pure.pure (some r)
    | none =>
      let env ← getEnv
      if exprHasLargeBlob env bodyTy then Pure.pure none
      else parseBody (← whnf bodyTy)
  let some (a, b, heRaw) := parsed?
    | throwError "IPM: lemma must have type `P ⊢ Q` or `P = Q`, got `{bodyTy}`"
  let (pSrcMatched, pDst, heFinal) ← do
    if let some pSrc := pSrc? then
      let ok ← isDefEqSafe a pSrc
      if !ok then
        let a' ← instantiateMVars a
        throwError "IPM: lemma premise `{a'}` does not match hypothesis `{pSrc}`"
    let a ← instantiateMVars a
    let b ← instantiateMVars b
    if expectBupd then
      if let some bInner := ctx.isBupd? b then
        Pure.pure (a, bInner, heRaw)
      else
        throwError "IPM: expected view-shift conclusion `|==> _`, got `{b}`"
    else
      Pure.pure (a, b, heRaw)
  -- Discharge any unassigned `Prop` metavariables created by peeling binders.
  let mut unsolved : List MVarId := []
  for mv in mvars do
    let mvid := mv.mvarId!
    if !(← mvid.isAssigned) then
      let mvTy ← instantiateMVars (← mvid.getType)
      if ← isProp mvTy then
        if !(← solvePureObligation mvid) then
          unsolved := unsolved ++ [mvid]
      else
        unsolved := unsolved ++ [mvid]
  let pSrcFinal ← instantiateMVars pSrcMatched
  let pDstFinal ← instantiateMVars pDst
  let heFinal ← instantiateMVars heFinal
  return (pSrcFinal, pDstFinal, heFinal, unsolved)

/-- Collect unassigned metavariables from `extra` that are not already tracked in `sideGoals`
    or already present in `targetMvars` (deduplicated, preserving order). -/
private def filterExtraHoles (sideGoals : List MVarId) (targetMvars : Array MVarId)
    (extra : List MVarId) : MetaM (List MVarId) := do
  let mut acc : List MVarId := []
  for m in extra do
    if !(← m.isAssigned) && !sideGoals.contains m && !targetMvars.contains m && !acc.contains m then
      acc := acc ++ [m]
  return acc

/-- Forward-apply a Lean entailment lemma `e : P ⊢ Q` (or `P = Q`), either:
    - `usingRefs = []`: asserts from `emp` or auto-matches a single hyp in `Δs`/`Δp`.
    - `usingRefs = [h1, ...]` with `keep = false`: consumes spatial hyps (copies persistent hyps).
    - `usingRefs = [h]` with `keep = true`: non-consuming borrow (supports `P ⊢ ⌜φ⌝` or `[SepPersistent Q]` or persistent `h`!). -/
def forwardLemmaCore (mvarId : MVarId) (e : Term) (usingRefs : List HypRef) (keep : Bool)
    (pat : IPat) : TacticM (List MVarId) := do
  let (g0, _) ← ensureIpmGoal mvarId
  let g0 ← normIpmGoal g0
  if keep then
    match usingRefs with
    | [ref] =>
      let hName := ref.name.toString
      g0.withContext do
        let g0Ty ← g0.getType
        let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? g0Ty
          | throwError "IPM: expected EnvsEntails goal"
        let targetMvars ← getMVarsNoDelayed g0Ty
        -- Case 1: Persistent hypothesis in `Δp` (borrowing is always free!)
        if let some (p, Δp', hpull) ← pullEnvName? Δp hName then
          let p ← instantiateMVars p
          let (pSrc, pDst, he, sideGoals) ← elabPremiseDirected ctx e (some p) false
          if let some φ := ctx.isPure? pDst then
            let prf := ctx.mkApp ``EnvsEntails.elim_pers_assert_pure
              #[Δp, Δp', Δs, pSrc, Q, φ, hpull, he]
            let g1 :: extra ← g0.apply prf | throwError "IPM: elim_pers_assert_pure failed"
            let extraHoles ← filterExtraHoles sideGoals targetMvars extra
            let nm := match pat with | .pure n | .ident n => n | .wild => `_ | _ => `hp
            let (fv, g2) ← g1.intro nm
            let g2 ← reducePureHypLiteralCtorProjs g2 fv
            return sideGoals ++ extraHoles ++ [← normIpmGoal g2]
          else
            match pat with
            | .pers nm =>
              let prf2 := ctx.mkApp ``EnvsEntails.copy_pers_entails
                #[mkStrLit nm.toString, Δp, Δp', Δs, pSrc, pDst, Q, hpull, he]
              let gDirect :: extra ← g0.apply prf2 | throwError "IPM: copy_pers_entails failed"
              let extraHoles ← filterExtraHoles sideGoals targetMvars extra
              return sideGoals ++ extraHoles ++ [← normIpmGoal gDirect]
            | _ =>
              let tmp ← freshName Δp Δs "__borrow"
              let prf := ctx.mkApp ``EnvsEntails.copy_pers_entails
                #[mkStrLit tmp, Δp, Δp', Δs, pSrc, pDst, Q, hpull, he]
              let g1 :: extra ← g0.apply prf | throwError "IPM: copy_pers_entails failed"
              let extraHoles ← filterExtraHoles sideGoals targetMvars extra
              let g1 ← normIpmGoal g1
              let gs ← destructHypCore g1 tmp pat
              return sideGoals ++ extraHoles ++ gs
        -- Case 2: Spatial hypothesis in `Δs` (borrowing supports `⌜φ⌝` or `[SepPersistent pDst]` / `□ _`)
        else if let some (p, Δs', hpull) ← pullEnvName? Δs hName then
          let p ← instantiateMVars p
          let (pSrc, pDst, he, sideGoals) ← elabPremiseDirected ctx e (some p) false
          if let some φ := ctx.isPure? pDst then
            let prf := ctx.mkApp ``EnvsEntails.elim_spatial_assert_pure
              #[Δp, Δs, Δs', pSrc, Q, φ, hpull, he]
            let g1 :: extra ← g0.apply prf | throwError "IPM: elim_spatial_assert_pure failed"
            let extraHoles ← filterExtraHoles sideGoals targetMvars extra
            let nm := match pat with | .pure n | .ident n => n | .wild => `_ | _ => `hp
            let (fv, g2) ← g1.intro nm
            let g2 ← reducePureHypLiteralCtorProjs g2 fv
            return sideGoals ++ extraHoles ++ [← normIpmGoal g2]
          else if let some inst ← trySynthPersistentCtx? ctx pDst then
            let some hPersAnd ← trySynthHasPersAndSepCtx? ctx
              | throwError "IPM: no `HasPersAndSep` instance for `{ctx.propTy}`"
            let outName := match pat with | .pers n | .ident n => n.toString | _ => "__bpers"
            let prf := ctx.mkApp ``EnvsEntails.elim_spatial_borrow_persG
              #[hPersAnd, mkStrLit outName, Δp, Δs, Δs', pSrc, pDst, Q, inst, hpull, he]
            let g1 :: extra ← g0.apply prf | throwError "IPM: elim_spatial_borrow_pers failed"
            let extraHoles ← filterExtraHoles sideGoals targetMvars extra
            let g1 ← normIpmGoal g1
            match pat with
            | .pers _ | .ident _ => return sideGoals ++ extraHoles ++ [g1]
            | _ =>
              let gs ← destructHypCore g1 outName pat
              return sideGoals ++ extraHoles ++ gs
          else
            throwError "IPM: non-consuming borrow from spatial `{hName}` requires a pure `⌜φ⌝` or persistent conclusion, got `{pDst}`"
        else
          throwError "IPM: hypothesis `{hName}` not found"
    | _ =>
      throwError "IPM: non-consuming borrow (`keeping`/`borrowing`) takes a single hypothesis"
  else if usingRefs.isEmpty then
    g0.withContext do
      let g0Ty ← g0.getType
      let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? g0Ty
        | throwError "IPM: expected EnvsEntails goal"
      let targetMvars ← getMVarsNoDelayed g0Ty
      let (pSrc, pDst, he, sideGoals) ← elabPremiseDirected ctx e none false
      let tmp ← freshName Δp Δs "__lem"
      if ctx.isEmp pSrc then
        let (ΔsEmpty, ΔsKeep, hsplit) ← splitEnvCtxBy ctx Δs (fun _ => false)
        let prf := ctx.mkApp ``EnvsEntails.assert_spatial
          #[mkStrLit tmp, Δp, Δs, ΔsEmpty, ΔsKeep, pDst, Q, hsplit]
        let gArg :: gCont :: extra ← g0.apply prf | throwError "IPM: assert_spatial failed"
        let gEnt :: _ ← gArg.apply (ctx.mkApp ``EnvsEntails.stop #[]) | throwError "IPM: stop failed"
        let lhs ← gEnt.withContext do return (← gEnt.getType).appFn!.appArg!
        gEnt.assign <| ctx.mkEntailsTrans lhs ctx.mkEmp pDst (ctx.mkAffineElim lhs) he
        let heMvars ← getMVarsNoDelayed he
        let extraHoles ← filterExtraHoles sideGoals targetMvars (extra ++ heMvars.toList)
        let gs ← destructSpatialHyp gCont tmp pat
        return sideGoals ++ extraHoles ++ gs
      else if let some (_, _, Δs', hpull) ← pullEnvBy? Δs (fun _ p => atomsMatch p pSrc) then
        let prf := ctx.mkApp ``EnvsEntails.elim_spatial_entails
          #[mkStrLit tmp, Δp, Δs, Δs', pSrc, pDst, Q, hpull, he]
        let gCont :: extra ← g0.apply prf | throwError "IPM: elim_spatial_entails failed"
        let extraHoles ← filterExtraHoles sideGoals targetMvars extra
        let gs ← destructSpatialHyp gCont tmp pat
        return sideGoals ++ extraHoles ++ gs
      else if let some (_, _, Δp', hpull) ← pullEnvBy? Δp (fun _ p => atomsMatch p pSrc) then
        let prf := ctx.mkApp ``EnvsEntails.copy_pers_to_spatial
          #[mkStrLit "__pc", Δp, Δp', Δs, pSrc, Q, hpull]
        let g1 :: _ ← g0.apply prf | throwError "IPM: persistent copy failed"
        let g1 ← normIpmGoal g1
        let some (ctx1, Δp1, Δs1, Q1) ← g1.withContext do parseEnvsEntailsCtx? (← g1.getType)
          | throwError "IPM: expected EnvsEntails"
        let some (_, Δs1', hpull1) ← g1.withContext do pullEnvName? Δs1 "__pc"
          | throwError "IPM: missing __pc"
        let prf2 := ctx1.mkApp ``EnvsEntails.elim_spatial_entails
          #[mkStrLit tmp, Δp1, Δs1, Δs1', pSrc, pDst, Q1, hpull1, he]
        let gCont :: extra ← g1.apply prf2 | throwError "IPM: elim_spatial_entails failed"
        let extraHoles ← filterExtraHoles sideGoals targetMvars extra
        let gs ← destructSpatialHyp gCont tmp pat
        return sideGoals ++ extraHoles ++ gs
      else
        throwError "IPM: no hypothesis in context matches premise `{pSrc}`"
  else
    let (g, combName) ← preparePremiseLeaf g0 usingRefs
    g.withContext do
      let gTy ← g.getType
      let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? gTy
        | throwError "IPM: expected EnvsEntails goal"
      let targetMvars ← getMVarsNoDelayed gTy
      let some (pComb, Δs', hpull) ← pullEnvName? Δs combName
        | throwError "IPM: combined hypothesis `{combName}` not found"
      let pComb ← instantiateMVars pComb
      let (pSrc, pDst, he, sideGoals) ← elabPremiseDirected ctx e (some pComb) false
      let tmp ← freshName Δp Δs' "__lem"
      let prf := ctx.mkApp ``EnvsEntails.elim_spatial_entails
        #[mkStrLit tmp, Δp, Δs, Δs', pSrc, pDst, Q, hpull, he]
      let gCont :: extra ← g.apply prf | throwError "IPM: elim_spatial_entails failed"
      let extraHoles ← filterExtraHoles sideGoals targetMvars extra
      let gs ← destructSpatialHyp gCont tmp pat
      return sideGoals ++ extraHoles ++ gs

/-- Apply a view-shift lemma `e : P ⊢ |==> P'` inside an `ElimBupd` goal. -/
def modLemmaCore (mvarId : MVarId) (e : Term) (usingRefs : List HypRef) (pat : IPat) :
    TacticM (List MVarId) := do
  let (g0, _) ← ensureIpmGoal mvarId
  let g0 ← normIpmGoal g0
  if usingRefs.isEmpty then
    g0.withContext do
      let g0Ty ← g0.getType
      let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? g0Ty
        | throwError "IPM: expected EnvsEntails goal"
      let targetMvars ← getMVarsNoDelayed g0Ty
      let some inst ← trySynthElimBupdCtx? ctx Q
        | throwError "IPM: goal `{Q}` does not have an `ElimBupd` instance"
      let (pSrc, pDst, he, sideGoals) ← elabPremiseDirected ctx e none true
      let tmp ← freshName Δp Δs "__bupd"
      if ctx.isEmp pSrc then
        let (ΔsEmpty, ΔsKeep, hsplit) ← splitEnvCtxBy ctx Δs (fun _ => false)
        let prf := ctx.mkApp ``EnvsEntails.assert_spatial
          #[mkStrLit "__bupd_raw", Δp, Δs, ΔsEmpty, ΔsKeep, ctx.mkBupd pDst, Q, hsplit]
        let gArg :: gCont :: extra ← g0.apply prf | throwError "IPM: assert_spatial failed"
        let gEnt :: _ ← gArg.apply (ctx.mkApp ``EnvsEntails.stop #[]) | throwError "IPM: stop failed"
        let lhs ← gEnt.withContext do return (← gEnt.getType).appFn!.appArg!
        gEnt.assign <| ctx.mkEntailsTrans lhs ctx.mkEmp (ctx.mkBupd pDst) (ctx.mkAffineElim lhs) he
        let heMvars ← getMVarsNoDelayed he
        let extraHoles ← filterExtraHoles sideGoals targetMvars (extra ++ heMvars.toList)
        let gs ← destructSpatialHyp gCont "__bupd_raw" (.mod pat)
        return sideGoals ++ extraHoles ++ gs
      else if let some (_, _, Δs', hpull) ← pullEnvBy? Δs (fun _ p => atomsMatch p pSrc) then
        let prf := ctx.mkApp ``EnvsEntails.elim_spatial_bupd_entails
          #[mkStrLit tmp, Δp, Δs, Δs', pSrc, pDst, Q, inst, hpull, he]
        let gCont :: extra ← g0.apply prf | throwError "IPM: elim_spatial_bupd_entails failed"
        let extraHoles ← filterExtraHoles sideGoals targetMvars extra
        let gs ← destructSpatialHyp gCont tmp pat
        return sideGoals ++ extraHoles ++ gs
      else
        throwError "IPM: no spatial hypothesis matches view-shift premise `{pSrc}`"
  else
    let (g, combName) ← preparePremiseLeaf g0 usingRefs
    g.withContext do
      let gTy ← g.getType
      let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? gTy
        | throwError "IPM: expected EnvsEntails goal"
      let targetMvars ← getMVarsNoDelayed gTy
      let some inst ← trySynthElimBupdCtx? ctx Q
        | throwError "IPM: goal `{Q}` does not have an `ElimBupd` instance"
      let some (pComb, Δs', hpull) ← pullEnvName? Δs combName
        | throwError "IPM: combined hypothesis `{combName}` not found"
      let pComb ← instantiateMVars pComb
      let (pSrc, pDst, he, sideGoals) ← elabPremiseDirected ctx e (some pComb) true
      let tmp ← freshName Δp Δs' "__bupd"
      let prf := ctx.mkApp ``EnvsEntails.elim_spatial_bupd_entails
        #[mkStrLit tmp, Δp, Δs, Δs', pSrc, pDst, Q, inst, hpull, he]
      let gCont :: extra ← g.apply prf | throwError "IPM: elim_spatial_bupd_entails failed"
      let extraHoles ← filterExtraHoles sideGoals targetMvars extra
      let gs ← destructSpatialHyp gCont tmp pat
      return sideGoals ++ extraHoles ++ gs

/-! ## 6. Multi-Argument Specialization & Wand Application -/

/-- Apply one `SpecArg` to spatial or persistent hypothesis `hName`, returning `(nextGoal, outName, sideGoals)`.
    If `hName` is persistent, creates a fresh spatial/persistent leaf on the first step so `hName`
    itself remains intact in `Δp`. -/
private partial def specializeOneStep (mvarId : MVarId) (hName : String) (arg : SpecArg) :
    TacticM (MVarId × String × List MVarId) := do
  let g ← normIpmGoal mvarId
  g.withContext do
    let gTy ← g.getType
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? gTy
      | throwError "IPM specialize: expected EnvsEntails goal"
    let targetMvars ← getMVarsNoDelayed gTy
    -- Helper to apply a single step on spatial `hName : p`
    let stepSpatial (p Δs' hpull : Expr) : TacticM (MVarId × String × List MVarId) := do
      let p ← instantiateMVars p
      -- Resolve `autoHypOrTerm` by checking `p`'s head connective (`∀ₛ` vs `-∗`)
      let resolvedArg ← match arg with
        | .autoHypOrTerm stx =>
          if (ctx.isSepForall? p).isSome then
            Pure.pure (.term stx)
          else if (ctx.isSepImp? p).isSome then
            if stx.raw.isIdent then
              Pure.pure (.spatialHyp stx.raw.getId)
            else
              throwError "IPM specialize: expected hypothesis name for wand `{p}`, got `{stx}`"
          else
            throwError "IPM specialize: `{hName}` is neither `∀ₛ` nor `-∗`, got `{p}`"
        | other => Pure.pure other
      match resolvedArg with
      | .term t =>
        if let some (u, α, Φ) := ctx.isSepForall? p then
          let tVal ← elabTerm t (some α)
          let (fa, hfaElim) := mkSepForallElimArgs ctx u α
          let prf := ctx.mkApp ``EnvsEntails.elim_spatial_forallG
            #[α, fa, hfaElim, mkStrLit hName, Δp, Δs, Δs', Φ, Q, hpull, tVal] [u]
          let g' :: extra ← g.apply prf | throwError "IPM specialize: elim_spatial_forall failed"
          let extraHoles ← filterExtraHoles [] targetMvars extra
          return (← normIpmGoal g', hName, extraHoles)
        else
          throwError "IPM specialize: `{hName}` is not `∀ₛ` for term argument, got `{p}`"
      | .pure t =>
        if let some (pre, post) := ctx.isSepImp? p then
          if let some φ := ctx.isPure? (← instantiateMVars pre) then
            let (hφ, side) ←
              if t.raw.isOfKind ``Lean.Parser.Term.hole then
                let mv ← mkFreshExprMVar φ .syntheticOpaque `hpure
                if ← solvePureObligation mv.mvarId! then
                  Pure.pure (mv, [])
                else
                  Pure.pure (mv, [mv.mvarId!])
              else
                Pure.pure (← elabTermEnsuringType t φ, [])
            let prf := ctx.mkApp ``EnvsEntails.elim_spatial_wand_pure
              #[mkStrLit hName, Δp, Δs, Δs', φ, post, Q, hpull, hφ]
            let g' :: extra ← g.apply prf | throwError "IPM specialize: elim_spatial_wand_pure failed"
            let extraHoles ← filterExtraHoles side targetMvars extra
            return (← normIpmGoal g', hName, side ++ extraHoles)
          else
            throwError "IPM specialize: `{hName}` premise is not `⌜φ⌝`, got `{pre}`"
        else
          throwError "IPM specialize: `{hName}` is not `⌜φ⌝ -∗ R`, got `{p}`"
      | .spatialHyp aNm =>
        let aName := aNm.toString
        if let some (pPre, pPost) := ctx.isSepImp? p then
          if let some (pA, Δs2, hpullA) ← pullEnvName? Δs' aName then
            if !(← atomsMatch pA pPre) && !(← isDefEq pA pPre) then
              throwError "IPM specialize: argument `{aName}` has type `{pA}`, expected `{pPre}`"
            let prf := ctx.mkApp ``EnvsEntails.elim_spatial_wand_mp
              #[mkStrLit hName, Δp, Δs, Δs', Δs2, pPre, pPost, Q, hpull, hpullA]
            let g' :: _ ← g.apply prf | throwError "IPM specialize: elim_spatial_wand_mp failed"
            return (← normIpmGoal g', hName, [])
          else if let some (pA, Δp', hpullA) ← pullEnvName? Δp aName then
            if !(← atomsMatch pA pPre) && !(← isDefEq pA pPre) then
              throwError "IPM specialize: persistent argument `{aName}` has type `{pA}`, expected `{pPre}`"
            let prf := ctx.mkApp ``EnvsEntails.elim_spatial_wand_mp_pers
              #[mkStrLit hName, Δp, Δp', Δs, Δs', pPre, pPost, Q, hpull, hpullA]
            let g' :: _ ← g.apply prf | throwError "IPM specialize: elim_spatial_wand_mp_pers failed"
            return (← normIpmGoal g', hName, [])
          else
            throwError "IPM specialize: argument hypothesis `{aName}` not found"
        else
          throwError "IPM specialize: `{hName}` is not a wand `P -∗ R`, got `{p}`"
      | .persHyp aNm =>
        let aName := aNm.toString
        if let some (pPre, pPost) := ctx.isSepImp? p then
          if let some (pA, Δp', hpullA) ← pullEnvName? Δp aName then
            if !(← atomsMatch pA pPre) && !(← isDefEq pA pPre) then
              throwError "IPM specialize: persistent argument `{aName}` has type `{pA}`, expected `{pPre}`"
            let prf := ctx.mkApp ``EnvsEntails.elim_spatial_wand_mp_pers
              #[mkStrLit hName, Δp, Δp', Δs, Δs', pPre, pPost, Q, hpull, hpullA]
            let g' :: _ ← g.apply prf | throwError "IPM specialize: elim_spatial_wand_mp_pers failed"
            return (← normIpmGoal g', hName, [])
          else
            throwError "IPM specialize: persistent argument `{aName}` not found in `Δp`"
        else
          throwError "IPM specialize: `{hName}` is not a wand `P -∗ R`, got `{p}`"
      | .autoHypOrTerm _ => unreachable!
    if let some (p, Δs', hpull) ← pullEnvName? Δs hName then
      stepSpatial p Δs' hpull
    else if let some (p, Δp', hpull) ← pullEnvName? Δp hName then
      -- Copy persistent hypothesis to a fresh spatial leaf, then apply the step cleanly!
      let tmp ← freshName Δp Δs s!"__sp_{hName}"
      let prfCopy := ctx.mkApp ``EnvsEntails.copy_pers_to_spatial
        #[mkStrLit tmp, Δp, Δp', Δs, p, Q, hpull]
      let g1 :: _ ← g.apply prfCopy | throwError "IPM specialize: persistent copy failed"
      specializeOneStep g1 tmp arg
    else
      throwError "IPM specialize: hypothesis `{hName}` not found"

/-- Specialize hypothesis `hName` with a list of arguments, optionally destructing the resulting
    hypothesis using `pat?` (when `pat? = none`, keeps the specialized hypothesis in-place under
    `hName`, or a fresh copy if `hName` was persistent). -/
def specializeHypCore (mvarId : MVarId) (hName : String) (args : List SpecArg)
    (pat? : Option IPat) : TacticM (List MVarId) := do
  let (g0, _) ← ensureIpmGoal mvarId
  let mut cur ← normIpmGoal g0
  let mut curName := hName
  let mut sideGoals : List MVarId := []
  for a in args do
    let (gNext, nextName, sides) ← specializeOneStep cur curName a
    cur := gNext
    curName := nextName
    sideGoals := sideGoals ++ sides
  match pat? with
  | none => return sideGoals ++ [cur]
  | some pat =>
    let gs ← destructHypCore cur curName pat
    return sideGoals ++ gs

/-! ## 7. Typeclass-Driven `CombineSepAs` Hypothesis Merging -/

/-- Combine 2+ spatial hypotheses `[h1, h2, ...]` right-to-left using `CombineSepAs` (automatically
    merging adjacent `ptsToUninit` / `ptsTo` slices, falling back to `P1 ∗ P2`). -/
def combineHypsCore (mvarId : MVarId) (names : List String) (outName : String) :
    TacticM (List MVarId) := do
  let (g0, _) ← ensureIpmGoal mvarId
  let mut g ← normIpmGoal g0
  match names.reverse with
  | [] | [_] => throwError "IPM combine: need at least two spatial hypotheses"
  | last :: restRev =>
    let mut acc := last
    let totalSteps := restRev.length
    let mut stepIdx := 0
    for hLeft in restRev do
      stepIdx := stepIdx + 1
      let isLast := stepIdx == totalSteps
      let g1 ← normIpmGoal g
      let (nextG, nextAcc) ← g1.withContext do
        let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g1.getType)
          | throwError "IPM combine: expected EnvsEntails goal"
        let some (p1, Δs1, hpull1) ← pullEnvName? Δs hLeft
          | throwError "IPM combine: spatial hypothesis `{hLeft}` not found"
        let some (p2, Δs2, hpull2) ← pullEnvName? Δs1 acc
          | throwError "IPM combine: spatial hypothesis `{acc}` not found"
        let p1 ← instantiateMVars p1
        let p2 ← instantiateMVars p2
        let targetName ← if isLast then Pure.pure outName else freshName Δp Δs2 "__comb"
        if let some (r, inst) ← trySynthCombineSepAsCtx? ctx p1 p2 then
          let prf := ctx.mkApp ``EnvsEntails.combine_spatial_as
            #[mkStrLit targetName, Δp, Δs, Δs1, Δs2, p1, p2, r, Q, inst, hpull1, hpull2]
          let [gNext] ← g1.apply prf | throwError "IPM combine: combine_spatial_as failed"
          return (← normIpmGoal gNext, targetName)
        else
          let prf := ctx.mkApp ``EnvsEntails.combine_spatial
            #[mkStrLit targetName, Δp, Δs, Δs1, Δs2, p1, p2, Q, hpull1, hpull2]
          let [gNext] ← g1.apply prf | throwError "IPM combine: combine_spatial failed"
          return (← normIpmGoal gNext, targetName)
      g := nextG
      acc := nextAcc
    return [g]

/-! ## 8. Goal Connectives, Backward Chaining, Framing, & Housekeeping -/

def startCore (mvarId : MVarId) (pat? : Option IPat) : TacticM (List MVarId) := do
  let (g', hName?) ← ensureIpmGoal mvarId
  match pat?, hName? with
  | some pat, some h => destructSpatialHyp g' h pat
  | none, some h => return [← autoSplitSpatial g' h]
  | _, none => return [← normIpmGoal g']

def stopCore (mvarId : MVarId) : TacticM (List MVarId) := do
  let some (ctx, Δp, Δs, Q) ← mvarId.withContext do parseEnvsEntailsCtx? (← mvarId.getType)
    | throwError "IPM stop: goal is not an `EnvsEntails`"
  let [g'] ← mvarId.apply (ctx.mkApp ``EnvsEntails.stop #[])
    | throwError "IPM stop: goal is not an `EnvsEntails`"
  let g'' ← g'.withContext do
    let pExpr ← interpEnvConcrete ctx Δp
    let sExpr ← interpEnvConcrete ctx Δs
    let qExpr := unfoldIpmProj ctx (← instantiateMVars Q)
    let newTy := ctx.mkEntails (ctx.mkSepConj (ctx.mkPers pExpr) sExpr) qExpr
    g'.change newTy
  return [g'']

def introsCore (mvarId : MVarId) (pats : List IPat) : TacticM (List MVarId) := do
  let mut goals := [mvarId]
  for pat in pats do
    let mut nextGoals : List MVarId := []
    for g in goals do
      nextGoals := nextGoals ++ (← introOnePat g pat)
    goals := nextGoals
  return goals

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
private partial def peelExistsInSepConj? (ctx : IpmCtx) (Q : Expr) (w : Term) :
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

def existsCore (mvarId : MVarId) (ws : List Term) : TacticM (List MVarId) := do
  let (g, _) ← ensureIpmGoal mvarId
  let mut cur := g
  for w in ws do
    let g1 ← normIpmGoal cur
    let next ← g1.withContext do
      let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g1.getType)
        | throwError "IPM exists: expected EnvsEntails goal"
      let Q ← instantiateMVars Q
      if let some (u, α, Φ) := ctx.isSepExists? Q then
        let wVal ← elabTerm w (some α)
        let (ex, hexIntro) := mkSepExistsIntroArgs ctx u α
        let prf := ctx.mkApp ``EnvsEntails.exists_introG #[α, ex, hexIntro, Δp, Δs, Φ, wVal] [u]
        let [g'] ← g1.apply prf | throwError "IPM exists: exists_intro failed"
        return g'
      else if let some (Q', hGoal) ← peelExistsInSepConj? ctx Q w then
        let prf := ctx.mkApp ``EnvsEntails.conseq_goal #[Δp, Δs, Q, Q', hGoal]
        let [g'] ← g1.apply prf | throwError "IPM exists: conseq_goal failed"
        return g'
      else
        throwError "IPM exists: goal is not an existential `∃ₛ`, got `{Q}`"
    cur := next
  return [cur]

def modIntroCore (mvarId : MVarId) : TacticM (List MVarId) := do
  let (g, _) ← ensureIpmGoal mvarId
  let g ← normIpmGoal g
  g.withContext do
    let some (ctx, _, _, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "IPM modIntro: expected EnvsEntails goal"
    let Q ← instantiateMVars Q
    if (ctx.isBupd? Q).isSome then
      let [g'] ← g.apply (ctx.mkApp ``EnvsEntails.bupd_intro #[])
        | throwError "IPM modIntro: bupd_intro failed"
      return [g']
    else if (ctx.isPers? Q).isSome then
      let [g'] ← g.apply (ctx.mkApp ``EnvsEntails.pers_intro #[])
        | throwError "IPM modIntro: pers_intro failed"
      return [g']
    else
      throwError "IPM modIntro: goal is neither `|==> _` nor `□ _`, got `{Q}`"

private partial def pureIntroIpmAux (g : MVarId) : TacticM (List MVarId) := do
  let g ← normIpmGoal g
  g.withContext do
    let some (ctx, Δp, Δs, Q0) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "IPM pure: expected EnvsEntails goal"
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
        | throwError "IPM pure: pure_intro failed"
      return [gPure]
    else if let some (q1, q2) := ctx.isSepConj? Q then
      if (ctx.isPure? q1).isSome then
        let [gPure, gRest] ← g.apply (ctx.mkApp ``EnvsEntails.pure_sepConj_intro #[])
          | throwError "IPM pure: pure_sepConj_intro failed"
        let gsRest ← pureIntroIpmAux gRest
        return gPure :: gsRest
      else if (ctx.isPure? q2).isSome then
        let [gRest, gPure] ← g.apply (ctx.mkApp ``EnvsEntails.sepConj_pure_intro #[])
          | throwError "IPM pure: sepConj_pure_intro failed"
        let gsRest ← pureIntroIpmAux gRest
        return gsRest ++ [gPure]
      else if ctx.isEmp q1 then
        let [g1, g2] ← g.apply (ctx.mkApp ``EnvsEntails.sepConj_intro_left_empty #[])
          | throwError "IPM pure: emp left split failed"
        let _ ← g1.apply (ctx.mkApp ``EnvsEntails.emp_intro #[])
        pureIntroIpmAux g2
      else if ctx.isEmp q2 then
        let [g1, g2] ← g.apply (ctx.mkApp ``EnvsEntails.sepConj_intro_right_empty #[])
          | throwError "IPM pure: emp right split failed"
        let _ ← g2.apply (ctx.mkApp ``EnvsEntails.emp_intro #[])
        pureIntroIpmAux g1
      else
        throwError "IPM pure: goal is not `⌜φ⌝` or `emp`, got `{Q}`"
    else
      throwError "IPM pure: goal is not `⌜φ⌝` or `emp`, got `{Q}`"

def pureIntroCore (mvarId : MVarId) : TacticM (List MVarId) := do
  -- If `split` on `⌜φ⌝ ∗ Q` already lowered the goal into a plain Lean `Prop`, succeed cleanly!
  let rawTy ← mvarId.withContext do instantiateMVars (← mvarId.getType)
  let allOps ← getAllIpmOps
  let isLogicGoal :=
    (← parseEnvsEntailsCtx? rawTy).isSome ||
    allOps.any fun ops =>
      rawTy.isAppOfArity ops.entails 2 ||
      (ops.reaches?.any fun r => rawTy.isAppOfArity r 4)
  if !isLogicGoal then
    if ← mvarId.withContext (isProp rawTy) then
      return [mvarId]
  let (g, _) ← ensureIpmGoal mvarId
  pureIntroIpmAux g

def leftCore (mvarId : MVarId) : TacticM (List MVarId) := do
  let (g, _) ← ensureIpmGoal mvarId
  let some (ctx, _, _, _) ← g.withContext do parseEnvsEntailsCtx? (← g.getType)
    | throwError "IPM left: expected EnvsEntails goal"
  let [g'] ← g.apply (ctx.mkApp ``EnvsEntails.sepOr_intro_left #[])
    | throwError "IPM left: goal is not `Q1 ∨ₛ Q2`"
  return [g']

def rightCore (mvarId : MVarId) : TacticM (List MVarId) := do
  let (g, _) ← ensureIpmGoal mvarId
  let some (ctx, _, _, _) ← g.withContext do parseEnvsEntailsCtx? (← g.getType)
    | throwError "IPM right: expected EnvsEntails goal"
  let [g'] ← g.apply (ctx.mkApp ``EnvsEntails.sepOr_intro_right #[])
    | throwError "IPM right: goal is not `Q1 ∨ₛ Q2`"
  return [g']

def splitAutoCore (mvarId : MVarId) : TacticM (List MVarId) := do
  let (g, _) ← ensureIpmGoal mvarId
  let g ← normIpmGoal g
  g.withContext do
    let some (ctx, Δp, Δs, Q0) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "IPM split: expected EnvsEntails goal"
    let Q0 ← instantiateMVars Q0
    let (g, Q) ←
      if (ctx.isSepAnd? Q0).isSome || (ctx.isSepConj? Q0).isSome then
        Pure.pure (g, Q0)
      else
        match ← reduceIpmHead? Q0 with
        | some Q' => Pure.pure (← g.replaceTargetDefEq (ctx.mkEnvsEntails Δp Δs Q'), Q')
        | none => Pure.pure (g, Q0)
    if (ctx.isSepAnd? Q).isSome then
      g.apply (ctx.mkApp ``EnvsEntails.sepAnd_intro #[])
    else if let some (q1, q2) := ctx.isSepConj? Q then
      if (ctx.isPure? q1).isSome then
        g.apply (ctx.mkApp ``EnvsEntails.pure_sepConj_intro #[])
      else if (ctx.isPure? q2).isSome then
        g.apply (ctx.mkApp ``EnvsEntails.sepConj_pure_intro #[])
      else if (ctx.isPers? q1).isSome || (← trySynthPersistentCtx? ctx q1).isSome then
        let [g1, g2] ← g.apply (ctx.mkApp ``EnvsEntails.sepConj_intro_left_empty #[])
          | throwError "IPM split: sepConj_intro_left_empty failed"
        return [← normIpmGoal g1, ← normIpmGoal g2]
      else if (ctx.isPers? q2).isSome || (← trySynthPersistentCtx? ctx q2).isSome then
        let [g1, g2] ← g.apply (ctx.mkApp ``EnvsEntails.sepConj_intro_right_empty #[])
          | throwError "IPM split: sepConj_intro_right_empty failed"
        return [← normIpmGoal g1, ← normIpmGoal g2]
      else
        throwError "IPM split: for spatial `Q1 ∗ Q2`, specify which hypotheses go left or right"
    else
      throwError "IPM split: goal is not `∧ₛ`, `⌜φ⌝ ∗ Q`, `Q ∗ ⌜φ⌝`, or persistent-sided `∗`, got `{Q}`"

def splitPartitionCore (mvarId : MVarId) (sendLeft : Bool) (names : Array String) :
    TacticM (List MVarId) := do
  let (g, _) ← ensureIpmGoal mvarId
  let g ← normIpmGoal g
  g.withContext do
    let some (ctx, Δp, Δs, Q0) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "IPM split: expected EnvsEntails goal"
    let Q0 ← instantiateMVars Q0
    let (g, Q) ← match ctx.isSepConj? Q0 with
      | some _ => Pure.pure (g, Q0)
      | none =>
        match ← reduceIpmHead? Q0 with
        | some Q' => Pure.pure (← g.replaceTargetDefEq (ctx.mkEnvsEntails Δp Δs Q'), Q')
        | none => Pure.pure (g, Q0)
    if let some (q1, q2) := ctx.isSepConj? Q then
      let pred := if sendLeft then (fun n => names.contains n) else (fun n => !names.contains n)
      let (Δs1, Δs2, hsplit) ← splitEnvCtxBy ctx Δs pred
      let prf := ctx.mkApp ``EnvsEntails.sepConj_intro
        #[Δp, Δs, Δs1, Δs2, q1, q2, hsplit]
      let [g1, g2] ← g.apply prf | throwError "IPM split: sepConj_intro failed"
      return [← normIpmGoal g1, ← normIpmGoal g2]
    else
      throwError "IPM split: goal is not `Q1 ∗ Q2`, got `{Q}`"

def exactHypCore (mvarId : MVarId) (hName : String) : TacticM (List MVarId) := do
  let (g, _) ← ensureIpmGoal mvarId
  let g ← normIpmGoal g
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "IPM exact: expected EnvsEntails goal"
    if let some (p, Δs', hpull) ← pullEnvName? Δs hName then
      if !(← atomsMatch p Q) && !(← isDefEqSafe p Q) then
        throwError "IPM exact: hypothesis `{hName}` has type `{p}`, expected `{Q}`"
      let prf := ctx.mkApp ``EnvsEntails.elim_spatial_exact
        #[Δp, Δs, Δs', p, Q, hpull, ctx.mkEntailsRefl p]
      let _ ← g.apply prf
      return []
    else if let some (p, Δp', hpull) ← pullEnvName? Δp hName then
      if let some q1 := ctx.isPers? Q then
        if !(← atomsMatch p q1) && !(← isDefEqSafe p q1) then
          throwError "IPM exact: persistent hypothesis `{hName}` has type `{p}`, expected `{q1}`"
        let prf := ctx.mkApp ``EnvsEntails.elim_pers_exact_box
          #[Δp, Δp', Δs, p, Q, hpull, ctx.mkEntailsRefl (ctx.mkPers p)]
        let _ ← g.apply prf
        return []
      else
        if !(← atomsMatch p Q) && !(← isDefEqSafe p Q) then
          throwError "IPM exact: persistent hypothesis `{hName}` has type `{p}`, expected `{Q}`"
        let prf := ctx.mkApp ``EnvsEntails.elim_pers_exact
          #[Δp, Δp', Δs, p, Q, hpull, ctx.mkEntailsRefl p]
        let _ ← g.apply prf
        return []
    else
      throwError "IPM exact: hypothesis `{hName}` not found"

def assumptionCore (mvarId : MVarId) : TacticM (List MVarId) := do
  let (g, _) ← ensureIpmGoal mvarId
  let g ← normIpmGoal g
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "IPM assumption: expected EnvsEntails goal"
    let Q ← instantiateMVars Q
    if ctx.isEmp Q then
      let _ ← g.apply (ctx.mkApp ``EnvsEntails.emp_intro #[])
      return []
    if let some (isPers, p, rem, hpull) ← findMatchingHyp? Δp Δs Q none then
      let he := ctx.mkEntailsRefl p
      let prf :=
        if isPers then
          ctx.mkApp ``EnvsEntails.elim_pers_exact #[Δp, rem, Δs, p, Q, hpull, he]
        else
          ctx.mkApp ``EnvsEntails.elim_spatial_exact #[Δp, Δs, rem, p, Q, hpull, he]
      let _ ← g.apply prf
      return []
    else
      throwError "IPM assumption: no matching hypothesis for `{Q}`"

/-- Peel leading `∀ₛ`, `∧ₛ`, and `□` from `p` to match `Q` directly, returning `proof : p ⊢ Q`. -/
private partial def peelExactToGoal? (ctx : IpmCtx) (p Q : Expr) :
    MetaM (Option Expr) := do
  let p ← instantiateMVars p
  let saved ← saveState
  if (← atomsMatch p Q) || (← isDefEqSafe p Q) then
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
    if (← atomsMatch post Q) || (← isDefEqSafe post Q) then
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

def applyHypCore (mvarId : MVarId) (hName : String) : TacticM (List MVarId) := do
  let (g, _) ← ensureIpmGoal mvarId
  let g ← normIpmGoal g
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "IPM apply: expected EnvsEntails goal"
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
            | throwError "IPM apply: copy_pers_entails failed"
          let g1 ← normIpmGoal g1
          let some (ctx1, Δp1, Δs1, Q1) ← g1.withContext do parseEnvsEntailsCtx? (← g1.getType)
            | throwError "IPM apply: expected EnvsEntails"
          let some (_, Δp1', hpull1) ← g1.withContext do pullEnvName? Δp1 tmp
            | throwError "IPM apply: missing __wand"
          let prf := ctx1.mkApp ``EnvsEntails.apply_pers_wand
            #[Δp1, Δp1', Δs1, pre, post, Q1, hpull1, hq]
          let gPre :: _ ← g1.apply prf { newGoals := .nonDependentOnly }
            | throwError "IPM apply: wand application failed"
          return [← normIpmGoal gPre]
        else
          let tmp ← freshName Δp rem "__wand"
          let prfEnt := ctx.mkApp ``EnvsEntails.elim_spatial_entails
            #[mkStrLit tmp, Δp, Δs, rem, p, uncurriedP, Q, hpull, hunc]
          let g1 :: _ ← g.apply prfEnt { newGoals := .nonDependentOnly }
            | throwError "IPM apply: elim_spatial_entails failed"
          let g1 ← normIpmGoal g1
          let some (ctx1, Δp1, Δs1, Q1) ← g1.withContext do parseEnvsEntailsCtx? (← g1.getType)
            | throwError "IPM apply: expected EnvsEntails"
          let some (_, Δs1', hpull1) ← g1.withContext do pullEnvName? Δs1 tmp
            | throwError "IPM apply: missing __wand"
          let prf := ctx1.mkApp ``EnvsEntails.apply_spatial_wand
            #[Δp1, Δs1, Δs1', pre, post, Q1, hpull1, hq]
          let gPre :: _ ← g1.apply prf { newGoals := .nonDependentOnly }
            | throwError "IPM apply: wand application failed"
          return [← normIpmGoal gPre]
      else
        restoreState saved
        let some hInst ← peelExactToGoal? ctx p Q
          | do
              restoreState saved
              if !(← isDefEqSafe p Q) then
                throwError "IPM apply: hypothesis `{hName}` has type `{p}`, expected `{Q}`"
              let he := ctx.mkEntailsRefl p
              let prf :=
                if isPers then
                  ctx.mkApp ``EnvsEntails.elim_pers_exact #[Δp, rem, Δs, p, Q, hpull, he]
                else
                  ctx.mkApp ``EnvsEntails.elim_spatial_exact #[Δp, Δs, rem, p, Q, hpull, he]
              let _ ← g.apply prf
              return []
        let hInst ← instantiateMVars hInst
        let prf :=
          if isPers then
            ctx.mkApp ``EnvsEntails.elim_pers_exact #[Δp, rem, Δs, p, Q, hpull, hInst]
          else
            ctx.mkApp ``EnvsEntails.elim_spatial_exact #[Δp, Δs, rem, p, Q, hpull, hInst]
        let _ ← g.apply prf
        return []
    if let some (p, Δs', hpull) ← pullEnvName? Δs hName then
      tryApply false p Δs' hpull
    else if let some (p, Δp', hpull) ← pullEnvName? Δp hName then
      tryApply true p Δp' hpull
    else
      throwError "IPM apply: hypothesis `{hName}` not found"

def applyLemmaCore (mvarId : MVarId) (e : Term) : TacticM (List MVarId) := do
  let (g, _) ← ensureIpmGoal mvarId
  let g ← normIpmGoal g
  g.withContext do
    let gTy ← g.getType
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? gTy
      | throwError "IPM apply: expected EnvsEntails goal"
    let targetMvars ← getMVarsNoDelayed gTy
    let pSrcMv ← mkFreshExprMVar ctx.propTy
    let eVal ← elabTermWithEntails ctx e pSrcMv Q
    let eTy ← instantiateMVars (← inferType eVal)
    let (mvars, _, bodyTy0) ← forallMetaTelescopeReducing eTy
    let eApp := mkAppN eVal mvars
    let bodyTy ← whnfRZeta (← instantiateMVars bodyTy0)
    let parseBody (bt : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
      if let some (a, b) := ctx.isEntails? bt then
        return some (a, b, eApp)
      else match bt.getAppFnArgs with
        | (``Eq, #[_, a, b]) =>
          return some (a, b, ctx.mkEntailsOfEq a b eApp)
        | _ => return none
    let parsed? ← match ← parseBody bodyTy with
      | some r => Pure.pure (some r)
      | none =>
        let env ← getEnv
        if exprHasLargeBlob env bodyTy then Pure.pure none
        else parseBody (← whnf bodyTy)
    let some (pSrc, pDst, he) := parsed?
      | throwError "IPM apply: term must have type `P ⊢ Q` or `P = Q`, got `{bodyTy}`"
    if !(← atomsMatch pDst Q) && !(← isDefEqSafe pDst Q) then
      throwError "IPM apply: conclusion `{← instantiateMVars pDst}` does not match goal `{Q}`"
    let mut sideGoals : List MVarId := []
    for mv in mvars do
      let mvid := mv.mvarId!
      if !(← mvid.isAssigned) then
        let mvTy ← instantiateMVars (← mvid.getType)
        if ← isProp mvTy then
          if !(← solvePureObligation mvid) then
            sideGoals := sideGoals ++ [mvid]
        else
          sideGoals := sideGoals ++ [mvid]
    let pSrc ← instantiateMVars pSrc
    let he ← instantiateMVars he
    let prf := ctx.mkApp ``EnvsEntails.conseq_goal #[Δp, Δs, Q, pSrc, he]
    let g' :: extra ← g.apply prf | throwError "IPM apply: conseq_goal failed"
    let extraHoles ← filterExtraHoles sideGoals targetMvars extra
    return ((← normIpmGoal g') :: extraHoles) ++ sideGoals

def clearHypsCore (mvarId : MVarId) (names : List String) : TacticM (List MVarId) := do
  let (g, _) ← ensureIpmGoal mvarId
  let mut cur ← normIpmGoal g
  for hName in names do
    cur ← cur.withContext do
      let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← cur.getType)
        | throwError "IPM clear: expected EnvsEntails goal"
      if let some (p, Δs', hpull) ← pullEnvName? Δs hName then
        let prf := ctx.mkApp ``EnvsEntails.elim_spatial_clear #[Δp, Δs, Δs', p, Q, hpull]
        let [g'] ← cur.apply prf | throwError "IPM clear: spatial clear failed"
        normIpmGoal g'
      else if let some (p, Δp', hpull) ← pullEnvName? Δp hName then
        let prf := ctx.mkApp ``EnvsEntails.elim_pers_clear #[Δp, Δp', Δs, p, Q, hpull]
        let [g'] ← cur.apply prf | throwError "IPM clear: persistent clear failed"
        normIpmGoal g'
      else
        throwError "IPM clear: hypothesis `{hName}` not found"
  return [cur]

def renameHypCore (mvarId : MVarId) (h1 h2 : String) : TacticM (List MVarId) := do
  let (g, _) ← ensureIpmGoal mvarId
  let g ← normIpmGoal g
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "IPM rename: expected EnvsEntails goal"
    if (← pullEnvName? Δs h1).isSome then
      destructSpatialHyp g h1 (.ident (Name.mkSimple h2))
    else if let some (p, Δp', hpull) ← pullEnvName? Δp h1 then
      let prf := ctx.mkApp ``EnvsEntails.copy_pers_entails
        #[mkStrLit h2, Δp, Δp', Δs, p, p, Q, hpull, ctx.mkEntailsRefl p]
      let [g1] ← g.apply prf | throwError "IPM rename: persistent copy failed"
      clearHypsCore g1 [h1]
    else
      throwError "IPM rename: hypothesis `{h1}` not found"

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

private partial def collectEnvLeafNames (env : Expr) : List String :=
  match env.getAppFnArgs with
  | (``Env.leaf, #[_, nameExpr, _]) =>
    match nameExpr with
    | .lit (.strVal s) => [s]
    | _ => []
  | (``Env.node, #[_, l, r]) | (``Env.mkNode, #[_, l, r]) =>
    collectEnvLeafNames l ++ collectEnvLeafNames r
  | _ => []

def normCore (mvarId : MVarId) : TacticM (List MVarId) := do
  let (g, _) ← ensureIpmGoal mvarId
  let mut cur ← normIpmGoal g
  let (pNames, sNames) ← cur.withContext do
    let some (_, Δp, Δs, _) ← parseEnvsEntailsCtx? (← cur.getType) | return ([], [])
    return (collectEnvLeafNames Δp, collectEnvLeafNames Δs)
  for n in pNames do
    cur ← autoSplitPers cur n
  for n in sNames do
    cur ← autoSplitSpatial cur n
  return [← normIpmGoal cur]

end AtomSep.IPM.CoreOps
