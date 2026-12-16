/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Lean -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Auto.AstMetric -- proof-setup: allow-public-import

/-!
# O(|DAG|) Proof-Producing Static AST Metric Tactic (`Compile/Auto/AstTactic`)

Untrusted, proof-only, `std3`-axiom-clean (`0` `native_decide`, `0` `bv_decide`), generic over
any Reduction-DSL signature `S`, operator table `O`, and interface `I`. Provides `auto_ast`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Auto.AstTactic

open AstMetric (AstCostSpec astCompM astCompM_renameM_le astCompQF astCompQF_anyM_le
  astCompQF_anyM_true_le astCompQF_caseOpt_le astCompQF_caseOpt_true_le astCompQF_caseSum_le
  astCompQF_caseSum_true_le astCompQF_consumeFirstM_le astCompQF_consumeFirstM_true_le
  astCompQF_findM_le astCompQF_findM_true_le astCompQF_foldM_le astCompQF_foldM_true_le
  astCompQF_ite_le astCompQF_ite_true_le astCompQF_iter_le astCompQF_iter_true_le
  astCompQF_mapM_le astCompQF_mapM_true_le astCompQF_renameM_le astCompW astCompW_renameM_le
  astExprM astExprM_renameM_le astExprQF astExprQF_add_le astExprQF_and_le astExprQF_anyB_le
  astExprQF_appendL_le astExprQF_caseOpt_le astExprQF_caseSum_le astExprQF_cons_le
  astExprQF_divK_le astExprQF_eqN_le astExprQF_findB_le astExprQF_foldrB_le astExprQF_fst_le
  astExprQF_inl_le astExprQF_inr_le astExprQF_ite_le astExprQF_len_le astExprQF_letE_le
  astExprQF_lt_le astExprQF_mapB_le astExprQF_modK_le astExprQF_mulK_le astExprQF_not_le
  astExprQF_of_qFree_le astExprQF_op_le astExprQF_pair_le astExprQF_renameM_le astExprQF_snd_le
  astExprQF_some_le astExprQF_sub_le astExprQF_take_le astExprQF_tconst_le astExprQF_tget_le
  astExprQF_tset_le astExprW astExprW_renameM_le exprQFree exprQFree_and2_true
  exprQFree_and3_true exprQFree_cond_true exprQFree_ite_true exprQFree_op_true
  exprQFree_renameM_true macroLenSpec metric_bool_casesOn_le metric_cond_le metric_dite_le
  metric_ite_le metric_option_casesOn_le metric_sum_casesOn_le nat_add1_le nat_add2_le
  nat_add2_mul_le nat_add3_le nat_add_max2_le nat_add_mul_add_le nat_add_mul_le nat_le_of_ble
  tightLenSpec tightLenSpec_compLe_macroLenSpec)

open Lean Meta Elab Tactic

/-! ## §0. Shared MetaM Walker Helpers (used by `SessionWalker` and `UnifiedWalker`) -/

theorem le_of_zero_add_le {a c : Nat} (h : a ≤ c) : 0 + a ≤ c := by rw [Nat.zero_add]; exact h
theorem le_of_add_zero_le {a c : Nat} (h : a ≤ c) : a + 0 ≤ c := by rw [Nat.add_zero]; exact h
theorem le_of_zero_add_zero_le {c : Nat} : 0 + 0 ≤ c := Nat.zero_le c

meta def natLit? (e : Expr) : Option Nat :=
  match e.cleanupAnnotations with
  | .lit (.natVal n) => some n
  | .app (.app (.app (.const ``OfNat.ofNat _) _) (.lit (.natVal n))) _ => some n
  | .const ``Nat.zero _ => some 0
  | _ => none

meta def isNatZero (e : Expr) : MetaM Bool := do return natLit? (← instantiateMVars e) == some 0

meta def splitNatAdd (e : Expr) : Option (Expr × Expr) :=
  let e := e.cleanupAnnotations
  if e.isAppOf ``HAdd.hAdd && e.getAppArgs.size == 6 then some (e.getAppArgs[4]!, e.getAppArgs[5]!)
  else if e.isAppOf ``Nat.add && e.getAppArgs.size == 2 then some (e.getAppArgs[0]!, e.getAppArgs[1]!)
  else none

meta partial def unfoldToCtorStop (stopHeads : NameSet) (e : Expr) (fuel : Nat := 32) : MetaM Expr := do
  let mut cur ← whnfCore (e.cleanupAnnotations)
  for _ in [:fuel] do
    cur := cur.cleanupAnnotations
    if let some n := cur.getAppFn.constName? then
      if stopHeads.contains n then return cur
      if let some (.ctorInfo _) := (← getEnv).find? n then return cur
    let some next ← unfoldDefinition? cur | return cur
    cur ← whnfCore next.cleanupAnnotations
  return cur

meta def stripZeroAddLhs (g : MVarId) : MetaM (Option (MVarId × Expr × Expr)) := do
  if ← g.isAssigned then return none
  let ty := (← g.withContext do instantiateMVars (← g.getType)).cleanupAnnotations
  unless ty.isAppOf ``LE.le && ty.getAppArgs.size == 4 do return none
  let (lhs, rhs) := (ty.getAppArgs[2]!.cleanupAnnotations, ty.getAppArgs[3]!.cleanupAnnotations)
  let some (a, b) := splitNatAdd lhs | return some (g, lhs, rhs)
  let (za, zb) := (← isNatZero a, ← isNatZero b)
  if za && zb && !rhs.isMVar then let _ ← g.applyConst ``le_of_zero_add_zero_le; return none
  if za then
    let [g'] ← g.applyConst ``le_of_zero_add_le | return some (g, lhs, rhs)
    return some (g', b, rhs)
  if zb then
    let [g'] ← g.applyConst ``le_of_add_zero_le | return some (g, lhs, rhs)
    return some (g', a, rhs)
  return some (g, lhs, rhs)

meta def tryAssumptionHead (g : MVarId) : MetaM Bool :=
  g.withContext do
    let gTy := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let gHead := gTy.getAppFn.constName?
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      let rawTy := ldecl.type.cleanupAnnotations
      if rawTy.getAppFn.constName? == gHead || rawTy.isMVar then
        let hTy := (← instantiateMVars rawTy).cleanupAnnotations
        if hTy.getAppFn.constName? == gHead && hTy == gTy then g.assign ldecl.toExpr; return true
    if gHead.isSome && gHead != some `MainSecurity.Fits then
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        let hTy := (← instantiateMVars ldecl.type).cleanupAnnotations
        if hTy.getAppFn.constName? == gHead then
          let saved ← saveState
          if ← withTransparency .reducible (isDefEq hTy gTy) then g.assign ldecl.toExpr; return true
          restoreState saved
    return false

meta partial def peelBindersNoUnfold (e : Expr) : Expr :=
  match e.consumeMData with
  | .forallE _ _ body _ | .letE _ _ _ body _ => peelBindersNoUnfold body
  | e =>
      if e.getAppFn.consumeMData.isConstOf ``letFun && e.getAppArgs.size == 4 then
        match e.getAppArgs[3]!.consumeMData with | .lam _ _ body _ => peelBindersNoUnfold body | _ => e
      else e

/-! ## §1. Arithmetic & Literal Helpers -/

meta def whnfNatLit? (e : Expr) : MetaM (Option Nat) := do
  if let some n := natLit? e then return some n
  return natLit? (← withTransparency .default (whnf e))

meta def mkBleRefl (a b : Nat) : Expr :=
  mkApp3 (mkConst ``nat_le_of_ble) (mkRawNatLit a) (mkRawNatLit b)
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))

meta def mkNatAddExpr (a b : Expr) : MetaM Expr := mkAppM ``HAdd.hAdd #[a, b]

meta def mkLeRefl (e : Expr) : Expr := mkApp (mkConst ``Nat.le_refl) e

meta def combineAdd2 (e1 e2 : Expr) : MetaM (Expr × Expr) := do
  match natLit? e1, natLit? e2 with
  | some n1, some n2 => let s := mkRawNatLit (n1 + n2); return (s, mkLeRefl s)
  | some 0, none => return (e2, ← mkAppM ``Nat.le_of_eq #[← mkAppM ``Nat.zero_add #[e2]])
  | none, some 0 => return (e1, ← mkAppM ``Nat.le_of_eq #[← mkAppM ``Nat.add_zero #[e1]])
  | _, _ => let s ← mkNatAddExpr e1 e2; return (s, mkLeRefl s)

meta def combineAdd3 (c a b : Expr) : MetaM (Expr × Expr) := do
  match natLit? c, natLit? a, natLit? b with
  | some nc, some na, some nb => let s := mkRawNatLit (nc + na + nb); return (s, mkLeRefl s)
  | _, _, _ =>
      let (ab, hab) ← combineAdd2 c a; let (res, hres) ← combineAdd2 ab b
      return (res, ← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.add_le_add_right #[hab, b], hres])

meta def combineAdd4 (c a b d : Expr) : MetaM (Expr × Expr) := do
  match natLit? c, natLit? a, natLit? b, natLit? d with
  | some nc, some na, some nb, some nd =>
      let s := mkRawNatLit (nc + na + nb + nd); return (s, mkLeRefl s)
  | _, _, _, _ =>
      let (cab, hcab) ← combineAdd3 c a b; let (res, hres) ← combineAdd2 cab d
      return (res, ← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.add_le_add_right #[hcab, d], hres])

meta def combineMax2 (b1 b2 : Expr) : MetaM (Expr × Expr × Expr) := do
  match natLit? b1, natLit? b2 with
  | some n1, some n2 => let m := max n1 n2; return (mkRawNatLit m, mkBleRefl n1 m, mkBleRefl n2 m)
  | _, _ =>
      if b1 == b2 then return (b1, mkLeRefl b1, mkLeRefl b2)
      return (← mkAppM ``Max.max #[b1, b2], ← mkAppM ``Nat.le_max_left #[b1, b2],
        ← mkAppM ``Nat.le_max_right #[b1, b2])

meta def combineMul (k e : Expr) : MetaM (Expr × Expr) := do
  match (← whnfNatLit? k), natLit? e with
  | some nk, some ne => let p := mkRawNatLit (nk * ne); return (p, mkLeRefl p)
  | some 0, none => return (mkRawNatLit 0, ← mkAppM ``Nat.le_of_eq #[← mkAppM ``Nat.zero_mul #[e]])
  | none, some 0 => return (mkRawNatLit 0, ← mkAppM ``Nat.le_of_eq #[← mkAppM ``Nat.mul_zero #[k]])
  | some 1, none => return (e, ← mkAppM ``Nat.le_of_eq #[← mkAppM ``Nat.one_mul #[e]])
  | _, _ => let p ← mkAppM ``HMul.hMul #[k, e]; return (p, mkLeRefl p)

meta def combineAddMulCore (preRes prePrf k b : Expr) : MetaM (Expr × Expr) := do
  let (kb, hkb) ← combineMul k b; let (res, hres) ← combineAdd2 preRes kb
  return (res, ← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.add_le_add #[prePrf, hkb], hres])

meta def combineAdd2Mul (c a k b : Expr) : MetaM (Expr × Expr) := do
  let (ca, hca) ← combineAdd2 c a; combineAddMulCore ca hca k b

meta def combineAdd3Mul (c a d k b : Expr) : MetaM (Expr × Expr) := do
  let (cad, hcad) ← combineAdd3 c a d; combineAddMulCore cad hcad k b

meta def combineAdd2MulAdd (c l k p mk : Expr) : MetaM (Expr × Expr) := do
  let (pm, hpm) ← combineAdd2 p mk; let (kpm, hkpm) ← combineMul k pm
  let hkpm' ← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.mul_le_mul_left #[k, hpm], hkpm]
  let (cl, hcl) ← combineAdd2 c l; let (res, hres) ← combineAdd2 cl kpm
  return (res, ← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.add_le_add #[hcl, hkpm'], hres])

/-! ## §2. Metric Context & DAG Memoization State -/

inductive MetricKind where
  | exprM (hdr : Array Expr) (sp : Expr)
  | compM (hdr : Array Expr) (sp : Expr)
  | exprQF (hdr : Array Expr) (qOp spT spM hTM : Expr)
  | compQF (hdr : Array Expr) (qOp spT spM hTM : Expr)
  | exprW (hdr : Array Expr) (sp : Expr)
  | compW (hdr : Array Expr) (sp : Expr)

meta def MetricKind.tag : MetricKind → Nat
  | .exprM _ _ => 0 | .compM _ _ => 1 | .exprQF _ _ _ _ _ => 2
  | .compQF _ _ _ _ _ => 3 | .exprW _ _ => 4 | .compW _ _ => 5

meta def MetricKind.isWork : MetricKind → Bool
  | .exprW _ _ | .compW _ _ => true | _ => false

meta def MetricKind.isComp : MetricKind → Bool
  | .compM _ _ | .compQF _ _ _ _ _ | .compW _ _ => true | _ => false

meta def MetricKind.header : MetricKind → Array Expr
  | .exprM hdr _ | .compM hdr _ | .exprQF hdr _ _ _ _ | .compQF hdr _ _ _ _
  | .exprW hdr _ | .compW hdr _ => hdr

meta def MetricKind.specForNode : MetricKind → Expr
  | .exprM _ sp | .compM _ sp | .exprW _ sp | .compW _ sp => sp
  | .exprQF _ _ _ spM _ | .compQF _ _ _ spM _ => spM

meta def MetricKind.memoKey (k : MetricKind) (ast : Expr) : Nat × Expr × Expr :=
  match k with
  | .exprM _ sp | .compM _ sp | .exprW _ sp | .compW _ sp => (k.tag, sp, ast)
  | .exprQF _ qOp spT spM _ | .compQF _ qOp spT spM _ => (k.tag, mkApp2 qOp spT spM, ast)

meta def MetricKind.toExprKind : MetricKind → MetricKind
  | .exprM h s | .compM h s => .exprM h s
  | .exprQF h q t m l | .compQF h q t m l => .exprQF h q t m l
  | .exprW h s | .compW h s => .exprW h s

meta def MetricKind.mkAppOn (k : MetricKind) (ast : Expr) : MetaM Expr :=
  let h := k.header; let pfx := #[some h[0]!, some h[1]!, some h[2]!, some h[3]!, some h[4]!]
  match k with
  | .exprM _ sp => mkAppOptM ``astExprM (pfx ++ #[some sp, none, none, some ast])
  | .compM _ sp => mkAppOptM ``astCompM (pfx ++ #[some sp, none, none, some ast])
  | .exprQF _ qOp spT spM _ =>
      mkAppOptM ``astExprQF (pfx ++ #[some qOp, some spT, some spM, none, none, some ast])
  | .compQF _ qOp spT spM _ =>
      mkAppOptM ``astCompQF (pfx ++ #[some qOp, some spT, some spM, none, none, some ast])
  | .exprW _ sp => mkAppOptM ``astExprW (pfx ++ #[some sp, none, none, some ast])
  | .compW _ sp => mkAppOptM ``astCompW (pfx ++ #[some sp, none, none, some ast])

structure AstState where
  goal : MVarId
  hoistLCtx : LocalContext
  branchDecls : Array (FVarId × Name × Expr) := #[]
  hoisted : Array (FVarId × Name × Expr × Expr) := #[]
  memo : Std.HashMap (Nat × Expr × Expr) (Expr × Expr) := {}
  qfMemo : Std.HashMap Expr (Option Expr) := {}
  costMemo : Std.HashMap Expr (Expr × Expr) := {}
  localBounds : Std.HashMap Expr (Expr × Expr) := {}
  localPolyBounds : Std.HashMap Name (Array (Expr × Bool)) := {}
  localQF : Std.HashMap Expr Expr := {}
  freshIdx : Nat := 0
  visitCount : Nat := 0

abbrev AstM := StateRefT AstState MetaM

meta def withLatestCtx {α : Type} (k : AstM α) : AstM α := do
  let st ← get; let cur ← getLCtx
  if st.branchDecls.isEmpty then
    if cur.decls.size == st.hoistLCtx.decls.size then return ← k
    withLCtx st.hoistLCtx (← getLocalInstances) k
  else
    if cur.decls.size == st.hoistLCtx.decls.size + st.branchDecls.size &&
        cur.contains st.branchDecls.back!.1 then return ← k
    let lctx := st.branchDecls.foldl (init := st.hoistLCtx) fun lc (id, nm, ty) =>
      lc.mkLocalDecl id nm ty
    withLCtx lctx (← getLocalInstances) k

meta def canHoist (e : Expr) : AstM Bool := do
  let st ← get
  if st.branchDecls.isEmpty then return true
  return !e.hasAnyFVar (fun fv => st.branchDecls.any (fun (id, _, _) => id == fv))

meta def hoistProof (prop prf : Expr) : AstM Expr := do
  let st ← get; let fvId ← mkFreshFVarId
  let name := Name.mkSimple s!"_autoAst_{st.freshIdx}"
  modify fun s =>
    { s with hoistLCtx := s.hoistLCtx.mkLocalDecl fvId name prop
             hoisted := s.hoisted.push (fvId, name, prop, prf)
             freshIdx := s.freshIdx + 1 }
  return mkFVar fvId

meta def wrapHoisted (hoisted : Array (FVarId × Name × Expr × Expr)) (body : Expr) : Expr :=
  if hoisted.isEmpty then body
  else Id.run do
    let allFVars := hoisted.map fun (fvId, _, _, _) => mkFVar fvId
    let mut acc := body.abstract allFVars
    let n := hoisted.size
    for idx in [:n] do
      let k := n - 1 - idx; let (_, nm, prop, prf) := hoisted[k]!
      acc := mkApp (Expr.lam nm prop acc .default) (prf.abstractRange k allFVars)
    return acc

private meta def abstractFVars (fvs : Array (FVarId × Name × Expr)) (e : Expr) : Expr :=
  fvs.reverse.foldl (init := e) fun acc (fvId, bName, bTy) =>
    Expr.lam bName bTy (acc.abstract #[mkFVar fvId]) .default

private meta def withBranchBinders {α : Type} (n : Nat) (fnExpr : Expr) (f : Expr → AstM α) :
    AstM (Array (FVarId × Name × Expr) × α) := do
  let mut cur := fnExpr.consumeMData; let mut fvs : Array (FVarId × Name × Expr) := #[]
  for _ in [:n] do
    let fvId ← mkFreshFVarId
    if cur.isLambda then
      let (bName, bTy) := (cur.bindingName!, cur.bindingDomain!)
      fvs := fvs.push (fvId, bName, bTy)
      modify fun s => { s with branchDecls := s.branchDecls.push (fvId, bName, bTy) }
      cur := (cur.bindingBody!.instantiate1 (mkFVar fvId)).consumeMData
    else
      let (bName, bTy) ← withLatestCtx do
        let ty ← withTransparency .default (whnf (← inferType cur))
        unless ty.isForall do
          throwError "auto_ast: expected function type for branch minor, got:{indentD ty}"
        return (ty.bindingName!, ty.bindingDomain!)
      fvs := fvs.push (fvId, bName, bTy)
      modify fun s => { s with branchDecls := s.branchDecls.push (fvId, bName, bTy) }
      cur := mkApp cur (mkFVar fvId)
  let res ← f cur
  modify fun s => { s with branchDecls := s.branchDecls.shrink (s.branchDecls.size - fvs.size) }
  return (fvs, res)

meta def withBranchArity (n : Nat) (fnExpr : Expr) (f : Expr → AstM (Expr × Expr)) :
    AstM (Expr × Expr) := do
  let (fvs, (b, h)) ← withBranchBinders n fnExpr f
  if b.hasAnyFVar (fun fv => fvs.any (fun (id, _, _) => id == fv)) then
    throwError "auto_ast: branch bound depends on branch-local variable"
  return (b, abstractFVars fvs h)

private meta def getIndElimInfo? (nm : Name) (args : Array Expr) :
    MetaM (Option (InductiveVal × Bool × Nat × Nat × Nat × Nat)) := do
  let sfx := nm.getString!
  if sfx != "casesOn" && sfx != "rec" then return none
  let isRec := sfx == "rec"
  let some (.inductInfo indInfo) := (← getEnv).find? nm.getPrefix | return none
  let numParams := indInfo.numParams; let numMinors := indInfo.ctors.length
  if (!isRec || !indInfo.isRec) && indInfo.numIndices == 0 && numMinors ≥ 1 &&
      args.size == numParams + 1 + numMinors + 1 then
    let majorIdx := if isRec then numParams + 1 + numMinors else numParams + 1
    let minorStart := if isRec then numParams + 1 else numParams + 2
    return some (indInfo, isRec, numParams, numMinors, majorIdx, minorStart)
  return none

private meta def mkIndElimProof (fn : Expr) (nm : Name) (args : Array Expr)
    (isRec : Bool) (numParams majorIdx : Nat) (motive : Expr) (prfMinors : Array Expr) : Expr :=
  let lvls := fn.constLevels!
  let lvlsProp := if lvls.isEmpty then lvls else Level.zero :: lvls.tail!
  let pfx := (args[:numParams].toArray).push motive
  let rest := if isRec then prfMinors.push args[majorIdx]! else #[args[majorIdx]!] ++ prfMinors
  mkAppN (mkConst nm lvlsProp) (pfx ++ rest)

meta def isAstExprOrComp (e : Expr) : MetaM Bool := do
  let fn := (← inferType e).getAppFn
  return fn.isConstOf ``ReductionDsl.Expr || fn.isConstOf ``ReductionDsl.Comp

meta partial def unfoldHeadOne? (e : Expr) : MetaM (Option Expr) := do
  let e := e.consumeMData
  if e.isLet then return some (e.letBody!.instantiate1 e.letValue!)
  let fn := e.getAppFn.consumeMData; let args := e.getAppArgs
  if fn.isLambda then return some e.headBeta
  if fn.isLet then return some (mkAppN (fn.letBody!.instantiate1 fn.letValue!) args).headBeta
  if let .proj s idx inner := fn then
    let mut curInner := inner.consumeMData
    for _ in [:6] do
      let p := Expr.proj s idx curInner
      let fn' ← withTransparency .default (whnfCore p)
      if fn' != p then return some (mkAppN fn' args).headBeta
      let some nextInner ← unfoldHeadOne? curInner | break
      curInner := nextInner.consumeMData
    return none
  if let .const nm _ := fn then
    if nm == ``ReductionDsl.Expr.renameM || nm == ``ReductionDsl.Comp.renameM ||
       nm == ``ite || nm == ``dite || nm == ``cond ||
       nm.getString! == "casesOn" || nm.getString! == "recOn" || nm.getString! == "rec" then
      return none
    if nm.getRoot == `ReductionDsl &&
        (nm.toString.startsWith "ReductionDsl.Expr." || nm.toString.startsWith "ReductionDsl.Comp.") then
      if let some (.ctorInfo _) := (← getEnv).find? nm then return none
    if let some e' ← unfoldDefinition? e then
      let e' := e'.headBeta; if e' != e then return some e'
    if ← isMatcher nm then
      if let some (.defnInfo di) := (← getEnv).find? nm then
        let e' := (mkAppN (di.value.instantiateLevelParams di.levelParams fn.constLevels!) args).headBeta
        if e' != e then return some e'
    let e' ← withTransparency .default (whnfCore e)
    if e' != e then return some e'
    if args.size > 0 then
      let lastIdx := args.size - 1; let mut curLast := args[lastIdx]!.consumeMData
      if ← isAstExprOrComp curLast then
        for _ in [:8] do
          let lFn := curLast.getAppFn.consumeMData
          let nextLast? ←
            if lFn.isConstOf ``ReductionDsl.Expr.renameM || lFn.isConstOf ``ReductionDsl.Comp.renameM then
              let w ← withTransparency .default (whnfCore curLast)
              if w != curLast then pure (some w)
              else
                let rArgs := curLast.getAppArgs
                if rArgs.size > 0 then
                  if let some inner' ← unfoldHeadOne? rArgs.back! then
                    pure (some (← withTransparency .default (whnfCore (mkAppN lFn (rArgs.set! (rArgs.size - 1) inner')))))
                  else pure none
                else pure none
            else unfoldHeadOne? curLast
          let some nextLast := nextLast? | break
          curLast := nextLast.consumeMData
          let e1 := mkAppN fn (args.set! lastIdx curLast)
          let e2 ← withTransparency .default (whnfCore e1)
          if e2 != e1 then return some e2
  return none

meta def decKnownBool? (decExpr : Expr) : MetaM (Option Bool) := do
  let decWhnf ← withTransparency .default (whnf decExpr)
  if decWhnf.isAppOf ``Decidable.isTrue then return some true
  if decWhnf.isAppOf ``Decidable.isFalse then return some false
  if decWhnf.isAppOfArity ``Decidable.intro 3 then
    let bWhnf ← withTransparency .default (whnf (decWhnf.getArg! 1))
    if bWhnf.isConstOf ``Bool.true then return some true
    if bWhnf.isConstOf ``Bool.false then return some false
  return none

private meta def splitBinNat? (e : Expr) : Option (Bool × Expr × Expr) :=
  if e.isAppOfArity ``HAdd.hAdd 6 then some (true, e.getArg! 4, e.getArg! 5)
  else if e.isAppOfArity ``Nat.add 2 then some (true, e.getArg! 0, e.getArg! 1)
  else if e.isAppOfArity ``HMul.hMul 6 then some (false, e.getArg! 4, e.getArg! 5)
  else if e.isAppOfArity ``Nat.mul 2 then some (false, e.getArg! 0, e.getArg! 1)
  else none

meta partial def evalNat? (e : Expr) : MetaM (Option Nat) := do
  let e := e.consumeMData
  if let some n := natLit? e then return some n
  if let some (isAdd, x, y) := splitBinNat? e then
    if let (some a, some b) := (← evalNat? x, ← evalNat? y) then
      return some (if isAdd then a + b else a * b)
  if e.isAppOfArity ``Nat.succ 1 then
    if let some a ← evalNat? (e.getArg! 0) then return some (a + 1)
  let w ← withTransparency .default (whnf e)
  if let some n := natLit? w then return some n
  if w != e && ((splitBinNat? w).isSome || w.isAppOfArity ``Nat.succ 1) then return ← evalNat? w
  return none

meta def evalCost (cExpr : Expr) : AstM (Expr × Expr) := do
  if let some hit := (← get).costMemo.get? cExpr then return hit
  if let some hit := (← get).localBounds.get? cExpr then
    modify fun s => { s with costMemo := s.costMemo.insert cExpr hit }; return hit
  let mkLit (n : Nat) := let l := mkRawNatLit n; (l, mkLeRefl l)
  let res ← do
    if let some n ← evalNat? cExpr then pure (mkLit n)
    else
      let w ← withTransparency .default (whnf cExpr)
      if let some n := natLit? w then pure (mkLit n)
      else
        try
          let (r, _) ← dsimp w (← Simp.mkContext)
          pure (if let some n := natLit? r then mkLit n else (r, mkLeRefl r))
        catch _ => pure (w, mkLeRefl w)
  modify fun s => { s with costMemo := s.costMemo.insert cExpr res }
  return res

meta def evalSpecField (sp : Expr) (projName : Name) (extraArg? : Option Expr := none) :
    AstM (Expr × Expr) := do
  let base ← mkAppM projName #[sp]
  evalCost (match extraArg? with | some a => mkApp base a | none => base)

/-! ## §3. `exprQFree` Synthesis -/

meta def mkQFreeProp (S O qOp e : Expr) : MetaM Expr := do
  mkEq (← mkAppOptM ``exprQFree #[some S, some O, some qOp, none, none, some e]) (mkConst ``Bool.true)

private meta def wrapId (prop prf : Expr) : Expr := mkApp2 (mkConst ``id [Level.zero]) prop prf

meta partial def synthQFree (S O qOp e : Expr) : AstM (Option Expr) := withLatestCtx do
  let e := e.consumeMData
  if let some hit := (← get).qfMemo.get? e then return hit
  if let some prf := (← get).localQF.get? e then return some prf
  let mut cur := e; let mut steps := 0; let mut res : Option Expr := none
  while steps < 64 do
    steps := steps + 1
    if cur.isLet then
      let val := cur.letValue!.consumeMData
      if cur.letType!.isAppOf ``ReductionDsl.Expr && ((← get).qfMemo.get? val).isNone then
        if let some vPrf ← synthQFree S O qOp val then
          if ← canHoist val then
            let fv ← withLatestCtx (do hoistProof (← mkQFreeProp S O qOp val) vPrf)
            modify fun s => { s with qfMemo := s.qfMemo.insert val (some fv) }
      cur := (cur.letBody!.instantiate1 cur.letValue!).consumeMData; continue
    let fn := cur.getAppFn; let args := cur.getAppArgs
    match fn.constName? with
    | some ``ReductionDsl.Expr.var | some ``ReductionDsl.Expr.unit | some ``ReductionDsl.Expr.bool
    | some ``ReductionDsl.Expr.nat | some ``ReductionDsl.Expr.none | some ``ReductionDsl.Expr.nil =>
        res := some (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)); break
    | some ``ReductionDsl.Expr.op =>
        let (o, a) := (args[args.size - 2]!, args[args.size - 1]!)
        if (← withTransparency .default (whnf (mkApp qOp o))).isConstOf ``Bool.false then
          if let some ha ← synthQFree S O qOp a then
            res := some (← withLatestCtx do
              let ho := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false)
              mkAppOptM ``exprQFree_op_true #[some S, some O, some qOp, none, some o, some a, some ho, some ha])
        break
    | some ``ReductionDsl.Expr.not | some ``ReductionDsl.Expr.fst | some ``ReductionDsl.Expr.snd
    | some ``ReductionDsl.Expr.inl | some ``ReductionDsl.Expr.inr | some ``ReductionDsl.Expr.some
    | some ``ReductionDsl.Expr.len | some ``ReductionDsl.Expr.tconst
    | some ``ReductionDsl.Expr.mulK | some ``ReductionDsl.Expr.divK | some ``ReductionDsl.Expr.modK =>
        res ← synthQFree S O qOp args.back!; break
    | some ``ReductionDsl.Expr.add | some ``ReductionDsl.Expr.sub | some ``ReductionDsl.Expr.lt
    | some ``ReductionDsl.Expr.eqN | some ``ReductionDsl.Expr.and | some ``ReductionDsl.Expr.pair
    | some ``ReductionDsl.Expr.cons | some ``ReductionDsl.Expr.take | some ``ReductionDsl.Expr.tget
    | some ``ReductionDsl.Expr.letE | some ``ReductionDsl.Expr.appendL
    | some ``ReductionDsl.Expr.findB | some ``ReductionDsl.Expr.anyB | some ``ReductionDsl.Expr.mapB =>
        if let some ha ← synthQFree S O qOp args[args.size - 2]! then
          if let some hb ← synthQFree S O qOp args[args.size - 1]! then
            res := some (← withLatestCtx (mkAppM ``exprQFree_and2_true #[ha, hb]))
        break
    | some ``ReductionDsl.Expr.ite | some ``ReductionDsl.Expr.caseOpt
    | some ``ReductionDsl.Expr.caseSum | some ``ReductionDsl.Expr.tset | some ``ReductionDsl.Expr.foldrB =>
        if let some hc ← synthQFree S O qOp args[args.size - 3]! then
          if let some ha ← synthQFree S O qOp args[args.size - 2]! then
            if let some hb ← synthQFree S O qOp args[args.size - 1]! then
              res := some (← withLatestCtx (mkAppM ``exprQFree_and3_true #[hc, ha, hb]))
        break
    | some ``ReductionDsl.Expr.renameM =>
        let (rDelta, rFn, rInner) := (args[args.size - 4]!, args[args.size - 3]!, args[args.size - 1]!)
        if let some ha ← synthQFree S O qOp rInner then
          res := some (← withLatestCtx do
            let haT := wrapId (← mkQFreeProp S O qOp rInner) ha
            mkAppOptM ``exprQFree_renameM_true
              #[some S, some O, some qOp, none, some rDelta, some rFn, none, some rInner, some haT])
        break
    | some ``ite =>
        if args.size == 5 then
          match ← decKnownBool? args[2]! with
          | some true => cur := args[3]!; continue
          | some false => cur := args[4]!; continue
          | none => pure ()
          if let some h1 ← synthQFree S O qOp args[3]! then
            if let some h2 ← synthQFree S O qOp args[4]! then
              res := some (← withLatestCtx do
                let h1T := wrapId (← mkQFreeProp S O qOp args[3]!) h1
                let h2T := wrapId (← mkQFreeProp S O qOp args[4]!) h2
                mkAppOptM ``exprQFree_ite_true #[some S, some O, some qOp, none, none,
                  some args[1]!, some args[2]!, some args[3]!, some args[4]!, some h1T, some h2T])
        break
    | some ``cond =>
        if args.size == 4 then
          let cWhnf ← withTransparency .default (whnf args[1]!)
          if cWhnf.isConstOf ``Bool.true then cur := args[2]!; continue
          if cWhnf.isConstOf ``Bool.false then cur := args[3]!; continue
          if let some h1 ← synthQFree S O qOp args[2]! then
            if let some h2 ← synthQFree S O qOp args[3]! then
              res := some (← withLatestCtx do
                let h1T := wrapId (← mkQFreeProp S O qOp args[2]!) h1
                let h2T := wrapId (← mkQFreeProp S O qOp args[3]!) h2
                mkAppOptM ``exprQFree_cond_true #[some S, some O, some qOp, none, none,
                  some args[1]!, some args[2]!, some args[3]!, some h1T, some h2T])
        break
    | some nm =>
        let sfx := nm.getString!
        if sfx == "rec" || sfx == "casesOn" then
          let curReduced ← withTransparency .default (whnfCore cur)
          if curReduced != cur then cur := curReduced; continue
          if let some (indInfo, isRec, numParams, numMinors, majorIdx, minorStart) ←
              getIndElimInfo? nm args then
            let env ← getEnv; let mut prfMinors : Array Expr := #[]; let mut allOk := true
            for i in [:numMinors] do
              let numFields := match env.find? indInfo.ctors[i]! with
                | some (.ctorInfo ci) => ci.numFields | _ => 0
              let (fvs, r) ← withBranchBinders numFields args[minorStart + i]! (synthQFree S O qOp)
              match r with
              | some h => prfMinors := prfMinors.push (abstractFVars fvs h)
              | none => allOk := false; break
            if allOk then
              res := some (← withLatestCtx do
                let majorTy ← inferType args[majorIdx]!
                let motive ← withLocalDeclD `_v majorTy fun v => do
                  mkLambdaFVars #[v] (← mkQFreeProp S O qOp (mkAppN fn (args.set! majorIdx v)))
                return mkIndElimProof fn nm args isRec numParams majorIdx motive prfMinors)
          break
        if let some cur' ← unfoldHeadOne? cur then cur := cur' else break
    | _ => if let some cur' ← unfoldHeadOne? cur then cur := cur' else break
  if ← canHoist e then
    if let some prf := res then
      if e != cur then
        let fv ← withLatestCtx (do hoistProof (← mkQFreeProp S O qOp e) prf)
        res := some fv
    modify fun s => { s with qfMemo := s.qfMemo.insert e res }
  return res

meta def synthQFreeTyped (S O qOp e : Expr) : AstM (Option Expr) := do
  let some prf ← synthQFree S O qOp e | return none
  withLatestCtx do
    let ty ← inferType prf
    if ty.isAppOfArity ``Eq 3 && (ty.getArg! 1).isAppOf ``exprQFree then return some prf
    return some (wrapId (← mkQFreeProp S O qOp e) prf)

/-! ## §4. Core O(|DAG|) Metric Synthesizer -/

meta def mkExprLeOfCompLe (hTM : Expr) : MetaM Expr := do
  if (← inferType hTM).isAppOf ``AstCostSpec.ExprLe then return hTM
  mkAppM ``AstCostSpec.CompLe.toExprLe #[hTM]

meta def mkAppQFBase (lem : Name) (prefixArgs astArgs : Array Expr)
    (nNatBounds : Nat) (explicits : Array Expr) : MetaM Expr := do
  let nBinders ← forallTelescope (← getConstInfo lem).type fun xs _ => pure xs.size
  let nMid := nBinders - prefixArgs.size - astArgs.size - nNatBounds - explicits.size
  let mut opts : Array (Option Expr) := prefixArgs.map some
  for _ in [:nMid] do opts := opts.push none
  for a in astArgs do opts := opts.push (some a)
  for _ in [:nNatBounds] do opts := opts.push none
  for e in explicits do opts := opts.push (some e)
  mkAppOptM lem opts

meta def mkAppQF (lem : Name) (hdr : Array Expr) (qOp spT spM : Expr)
    (astArgs : Array Expr) (nNatBounds : Nat) (explicits : Array Expr) : MetaM Expr :=
  mkAppQFBase lem (hdr[:5].toArray ++ #[qOp, spT, spM]) astArgs nNatBounds explicits

meta def mkAppQFLe (lem : Name) (hdr : Array Expr) (qOp spT spM hTM : Expr)
    (astArgs : Array Expr) (nNatBounds : Nat) (explicits : Array Expr) : MetaM Expr :=
  mkAppQFBase lem (hdr[:5].toArray ++ #[qOp, spT, spM, hTM]) astArgs nNatBounds explicits

meta def exprCtorMeta? (nm : Name) (args : Array Expr) :
    Option (Name × Name × Option Expr × Array Expr) :=
  let a (i : Nat) := args[args.size - i]!
  match nm with
  | ``ReductionDsl.Expr.op => some (``AstCostSpec.cOp, ``astExprQF_op_le, some (a 2), #[a 1])
  | ``ReductionDsl.Expr.not => some (``AstCostSpec.cNot, ``astExprQF_not_le, none, #[a 1])
  | ``ReductionDsl.Expr.fst => some (``AstCostSpec.cFst, ``astExprQF_fst_le, none, #[a 1])
  | ``ReductionDsl.Expr.snd => some (``AstCostSpec.cSnd, ``astExprQF_snd_le, none, #[a 1])
  | ``ReductionDsl.Expr.inl => some (``AstCostSpec.cInl, ``astExprQF_inl_le, none, #[a 1])
  | ``ReductionDsl.Expr.inr => some (``AstCostSpec.cInr, ``astExprQF_inr_le, none, #[a 1])
  | ``ReductionDsl.Expr.some => some (``AstCostSpec.cSome, ``astExprQF_some_le, none, #[a 1])
  | ``ReductionDsl.Expr.len => some (``AstCostSpec.cLen, ``astExprQF_len_le, none, #[a 1])
  | ``ReductionDsl.Expr.tconst => some (``AstCostSpec.cTconst, ``astExprQF_tconst_le, none, #[a 1])
  | ``ReductionDsl.Expr.mulK => some (``AstCostSpec.cMulK, ``astExprQF_mulK_le, some (a 2), #[a 1])
  | ``ReductionDsl.Expr.divK => some (``AstCostSpec.cDivK, ``astExprQF_divK_le, some (a 2), #[a 1])
  | ``ReductionDsl.Expr.modK => some (``AstCostSpec.cModK, ``astExprQF_modK_le, some (a 2), #[a 1])
  | ``ReductionDsl.Expr.add => some (``AstCostSpec.cAdd, ``astExprQF_add_le, none, #[a 2, a 1])
  | ``ReductionDsl.Expr.sub => some (``AstCostSpec.cSub, ``astExprQF_sub_le, none, #[a 2, a 1])
  | ``ReductionDsl.Expr.lt => some (``AstCostSpec.cLt, ``astExprQF_lt_le, none, #[a 2, a 1])
  | ``ReductionDsl.Expr.eqN => some (``AstCostSpec.cEqN, ``astExprQF_eqN_le, none, #[a 2, a 1])
  | ``ReductionDsl.Expr.and => some (``AstCostSpec.cAnd, ``astExprQF_and_le, none, #[a 2, a 1])
  | ``ReductionDsl.Expr.pair => some (``AstCostSpec.cPair, ``astExprQF_pair_le, none, #[a 2, a 1])
  | ``ReductionDsl.Expr.cons => some (``AstCostSpec.cCons, ``astExprQF_cons_le, none, #[a 2, a 1])
  | ``ReductionDsl.Expr.take => some (``AstCostSpec.cTake, ``astExprQF_take_le, none, #[a 2, a 1])
  | ``ReductionDsl.Expr.tget => some (``AstCostSpec.cTget, ``astExprQF_tget_le, none, #[a 2, a 1])
  | ``ReductionDsl.Expr.letE => some (``AstCostSpec.cLetE, ``astExprQF_letE_le, none, #[a 2, a 1])
  | ``ReductionDsl.Expr.appendL => some (``AstCostSpec.cAppendL, ``astExprQF_appendL_le, some (a 3), #[a 2, a 1])
  | ``ReductionDsl.Expr.findB => some (``AstCostSpec.cFindB, ``astExprQF_findB_le, some (a 3), #[a 2, a 1])
  | ``ReductionDsl.Expr.anyB => some (``AstCostSpec.cAnyB, ``astExprQF_anyB_le, some (a 3), #[a 2, a 1])
  | ``ReductionDsl.Expr.mapB => some (``AstCostSpec.cMapB, ``astExprQF_mapB_le, some (a 3), #[a 2, a 1])
  | ``ReductionDsl.Expr.ite => some (``AstCostSpec.cIte, ``astExprQF_ite_le, none, #[a 3, a 2, a 1])
  | ``ReductionDsl.Expr.caseOpt => some (``AstCostSpec.cCaseOpt, ``astExprQF_caseOpt_le, none, #[a 3, a 2, a 1])
  | ``ReductionDsl.Expr.caseSum => some (``AstCostSpec.cCaseSum, ``astExprQF_caseSum_le, none, #[a 3, a 2, a 1])
  | ``ReductionDsl.Expr.tset => some (``AstCostSpec.cTset, ``astExprQF_tset_le, none, #[a 3, a 2, a 1])
  | ``ReductionDsl.Expr.foldrB => some (``AstCostSpec.cFoldrB, ``astExprQF_foldrB_le, some (a 4), #[a 3, a 2, a 1])
  | _ => none

meta def isRawExprCtor (e : Expr) : MetaM Bool := do
  if let some nm := e.getAppFn.constName? then
    if nm.getRoot == `ReductionDsl && nm.toString.startsWith "ReductionDsl.Expr." then
      if let some (.ctorInfo _) := (← getEnv).find? nm then return true
  return false

private meta def hoistAndMemo (k : MetricKind) (ast b prf : Expr) : AstM (Expr × Expr) :=
  withLatestCtx do
    let prop ← mkAppM ``LE.le #[← k.mkAppOn ast, b]
    let fv ← hoistProof prop prf
    modify fun s => { s with memo := s.memo.insert (k.memoKey ast) (b, fv) }
    return (b, fv)

meta partial def synthMetric (k : MetricKind) (ast : Expr) : AstM (Expr × Expr) := withLatestCtx do
  modify fun s => { s with visitCount := s.visitCount + 1 }
  let ast := ast.consumeMData; let key := k.memoKey ast
  if let some hit := (← get).memo.get? key then return hit
  if !(← get).localBounds.isEmpty then
    if let some hit := (← get).localBounds.get? (← k.mkAppOn ast) then return hit
  if let some headNm := ast.getAppFn.constName? then
    if let some cands := (← get).localPolyBounds.get? headNm then
      let mApp ← k.mkAppOn ast
      for (hypExpr, isEq) in cands do
        let saved ← Meta.saveState
        let matched? ← do
          let (mvars, _, body) ← forallMetaTelescopeReducing (← inferType hypExpr)
          let (lhs, rhs) := if isEq then (body.getArg! 1, body.getArg! 2) else (body.getArg! 2, body.getArg! 3)
          if ← withTransparency .reducible (isDefEq lhs mApp) then
            if ← mvars.allM (·.mvarId!.isAssigned) then
              let prf0 ← instantiateMVars (mkAppN hypExpr mvars)
              let prf ← if isEq then mkAppM ``Nat.le_of_eq #[prf0] else pure prf0
              pure (some (← instantiateMVars rhs, prf))
            else pure none
          else pure none
        if let some (rhs', prf) := matched? then
          let rFn := rhs'.getAppFn; let rArgs := rhs'.getAppArgs
          let sub? : Option (MetricKind × Expr) :=
            if rArgs.size ≥ 9 then
              let h := rArgs[0:5].toArray; let sp := rArgs[5]!; let sub := rArgs.back!
              if rFn.isConstOf ``astExprM then some (.exprM h sp, sub)
              else if rFn.isConstOf ``astCompM then some (.compM h sp, sub)
              else if rFn.isConstOf ``astExprW then some (.exprW h sp, sub)
              else if rFn.isConstOf ``astCompW then some (.compW h sp, sub)
              else none
            else none
          if let some (kSub, astSub) := sub? then
            let (bSub, prfSub) ← synthMetric kSub astSub
            return ← withLatestCtx do return (bSub, ← mkAppM ``Nat.le_trans #[prf, prfSub])
          return (rhs', prf)
        else saved.restore
  let letParts? : Option (Expr × Expr × Expr) :=
    if ast.isLet then some (ast.letValue!.consumeMData, ast.letType!.consumeMData, ast.letBody!.instantiate1 ast.letValue!)
    else if ast.isAppOfArity ``letFun 4 then
      let val := (ast.getArg! 2).consumeMData
      some (val, (ast.getArg! 0).consumeMData, (mkApp (ast.getArg! 3) val).headBeta)
    else none
  if let some (val, valTy, body) := letParts? then
    let vArgs := valTy.getAppArgs
    let valKind? : Option MetricKind ←
      if valTy.isAppOfArity ``ReductionDsl.Expr 4 then
        pure (if ← withTransparency .reducible (isDefEq vArgs[1]! k.header[1]!) then some k.toExprKind else none)
      else if k.isComp && valTy.isAppOfArity ``ReductionDsl.Comp 7 then
        if (← withTransparency .reducible (isDefEq vArgs[1]! k.header[1]!)) &&
           (← withTransparency .reducible (isDefEq vArgs[4]! k.header[4]!)) then pure (some k)
        else pure none
      else pure none
    if let some vk := valKind? then
      if ((← get).memo.get? (vk.memoKey val)).isNone && (← canHoist val) then
        let v0 := (← get).visitCount; let (vb, vPrf) ← synthMetric vk val
        if (← get).visitCount - v0 ≥ 16 then let _ ← hoistAndMemo vk val vb vPrf
    return ← synthMetric k body
  if let .exprQF hdr qOp spT spM _ := k then
    if let some hqf ← synthQFreeTyped hdr[0]! hdr[1]! qOp ast then
      let v0 := (← get).visitCount; let (b, ht) ← synthMetric (.exprM hdr spT) ast
      let v1 := (← get).visitCount
      let prf ← withLatestCtx do
        mkAppOptM ``astExprQF_of_qFree_le #[some hdr[0]!, some hdr[1]!, some hdr[2]!,
          some hdr[3]!, some hdr[4]!, some qOp, some spT, some spM, none, none, some ast, some b,
          some hqf, some ht]
      if v1 - v0 ≥ 8 && !(← isRawExprCtor ast) && (← canHoist ast) then
        return ← hoistAndMemo k ast b prf
      return (b, prf)
  let fn := ast.getAppFn; let args := ast.getAppArgs
  if fn.isConstOf ``ReductionDsl.Expr.renameM || fn.isConstOf ``ReductionDsl.Comp.renameM then
    let (rDelta, rFn, inner) := (args[args.size - 4]!, args[args.size - 3]!, args[args.size - 1]!)
    let (b, h) ← synthMetric k inner
    return ← withLatestCtx do
      let hdr := k.header; let pfx := hdr[:5].toArray.map some
      let tail := #[none, some rDelta, some rFn, none, some inner, some b, some h]
      let prf ← match k with
        | .exprM _ sp => mkAppOptM ``astExprM_renameM_le (pfx ++ #[some sp] ++ tail)
        | .exprQF _ qOp spT spM _ => mkAppOptM ``astExprQF_renameM_le (pfx ++ #[some qOp, some spT, some spM] ++ tail)
        | .exprW _ sp => mkAppOptM ``astExprW_renameM_le (pfx ++ #[some sp] ++ tail)
        | .compM _ sp => mkAppOptM ``astCompM_renameM_le (pfx ++ #[some sp] ++ tail)
        | .compQF _ qOp spT spM _ => mkAppOptM ``astCompQF_renameM_le (pfx ++ #[some qOp, some spT, some spM] ++ tail)
        | .compW _ sp => mkAppOptM ``astCompW_renameM_le (pfx ++ #[some sp] ++ tail)
      return (b, prf)
  if fn.isConstOf ``ite && args.size == 5 then
    match ← decKnownBool? args[2]! with
    | some true => return ← synthMetric k args[3]!
    | some false => return ← synthMetric k args[4]!
    | none => pure ()
  if fn.isConstOf ``dite && args.size == 5 then
    if (← decKnownBool? args[2]!).isSome then
      if let some ast' ← unfoldDefinition? ast then
        let ast'' ← withTransparency .default (whnfCore ast')
        if ast'' != ast then return ← synthMetric k ast''
  if fn.isConstOf ``cond && args.size == 4 then
    let cWhnf ← withTransparency .default (whnf args[1]!)
    if cWhnf.isConstOf ``Bool.true then return ← synthMetric k args[2]!
    if cWhnf.isConstOf ``Bool.false then return ← synthMetric k args[3]!
  if fn.isConstOf ``ite || fn.isConstOf ``dite || fn.isConstOf ``cond ||
      (fn.constName?.map (fun n => n.getString! == "casesOn" || n.getString! == "rec") |>.getD false) then
    let astReduced ← withTransparency .default (whnfCore ast)
    if astReduced != ast then return ← synthMetric k astReduced
  let synthBranch2 (lem : Name) (tyPfx midArgs : Array Expr) (a1 a2 : Expr) (ar1 ar2 : Nat) :
      AstM (Expr × Expr) := do
    let (b1, h1) ← if ar1 == 0 then synthMetric k a1 else withBranchArity ar1 a1 (synthMetric k)
    let (b2, h2) ← if ar2 == 0 then synthMetric k a2 else withBranchArity ar2 a2 (synthMetric k)
    withLatestCtx do
      let astTy ← inferType ast
      let fLam ← withLocalDeclD `_x astTy fun x => do mkLambdaFVars #[x] (← k.mkAppOn x)
      let (bm, hm1, hm2) ← combineMax2 b1 b2
      let all := (tyPfx ++ #[astTy, fLam] ++ midArgs ++ #[a1, a2, b1, b2, bm, h1, h2, hm1, hm2]).map some
      return (bm, ← mkAppOptM lem all)
  if fn.isConstOf ``ite && args.size == 5 then
    return ← synthBranch2 ``metric_ite_le #[] #[args[1]!, args[2]!] args[3]! args[4]! 0 0
  if fn.isConstOf ``dite && args.size == 5 then
    return ← synthBranch2 ``metric_dite_le #[] #[args[1]!, args[2]!] args[3]! args[4]! 1 1
  if fn.isConstOf ``cond && args.size == 4 then
    return ← synthBranch2 ``metric_cond_le #[] #[args[1]!] args[2]! args[3]! 0 0
  if fn.isConstOf ``Bool.casesOn && args.size == 4 then
    let mWhnf ← withTransparency .reducible (whnf args[1]!)
    if mWhnf.isConstOf ``Bool.false then return ← synthMetric k args[2]!
    if mWhnf.isConstOf ``Bool.true then return ← synthMetric k args[3]!
    return ← synthBranch2 ``metric_bool_casesOn_le #[] #[args[1]!] args[2]! args[3]! 0 0
  if fn.isConstOf ``Option.casesOn && args.size == 5 then
    let mWhnf ← withTransparency .reducible (whnf args[2]!)
    if mWhnf.isAppOf ``Option.none then return ← synthMetric k args[3]!
    if mWhnf.isAppOfArity ``Option.some 2 then return ← synthMetric k (mkApp args[4]! (mWhnf.getArg! 1)).headBeta
    return ← synthBranch2 ``metric_option_casesOn_le #[args[0]!] #[args[2]!] args[3]! args[4]! 0 1
  if fn.isConstOf ``Sum.casesOn && args.size == 6 then
    return ← synthBranch2 ``metric_sum_casesOn_le #[args[0]!, args[1]!] #[args[3]!] args[4]! args[5]! 1 1
  if let some nm := fn.constName? then
    if let some (indInfo, isRec, numParams, numMinors, majorIdx, minorStart) ← getIndElimInfo? nm args then
      let major := args[majorIdx]!
      let majorWhnf ← withTransparency .reducible (whnf major)
      if majorWhnf != major then
        let ast' ← withTransparency .default (whnfCore (mkAppN fn (args.set! majorIdx majorWhnf)))
        if ast' != ast then return ← synthMetric k ast'
      let majorTy ← inferType major; let env ← getEnv
      let mut branchRes : Array (Nat × Expr × Expr) := #[]
      for i in [:numMinors] do
        let numFields := match env.find? indInfo.ctors[i]! with | some (.ctorInfo ci) => ci.numFields | _ => 0
        let (b, hLam) ← withBranchArity numFields args[minorStart + i]! (synthMetric k)
        branchRes := branchRes.push (numFields, b, hLam)
      return ← withLatestCtx do
        let mut bm := branchRes[0]!.2.1; let mut branchHles : Array Expr := #[mkLeRefl bm]
        for i in [1:branchRes.size] do
          let (bm', hm1, hm2) ← combineMax2 bm branchRes[i]!.2.1
          if bm' == bm then branchHles := branchHles.push hm2
          else
            branchHles := (← branchHles.mapM fun hPrev => mkAppM ``Nat.le_trans #[hPrev, hm1]).push hm2
          bm := bm'
        let motive ← withLocalDeclD `_v majorTy fun v => do
          mkLambdaFVars #[v] (← mkAppM ``LE.le #[← k.mkAppOn (mkAppN fn (args.set! majorIdx v)), bm])
        let mut prfMinors : Array Expr := #[]
        for i in [:branchRes.size] do
          let (numFields, b, hLam) := branchRes[i]!
          let hle := match natLit? b, natLit? bm with
            | some nb, some nmVal => mkBleRefl nb nmVal
            | _, _ => if b == bm then mkLeRefl b else branchHles[i]!
          let mut cur := hLam; let mut fvs : Array (FVarId × Name × Expr) := #[]
          for _ in [:numFields] do
            let fvId ← mkFreshFVarId
            fvs := fvs.push (fvId, cur.bindingName!, cur.bindingDomain!)
            cur := cur.bindingBody!.instantiate1 (mkFVar fvId)
          let h' ← withLCtx (fvs.foldl (init := ← getLCtx) fun lc (id, n, t) => lc.mkLocalDecl id n t)
            (← getLocalInstances) (mkAppM ``Nat.le_trans #[cur, hle])
          prfMinors := prfMinors.push (abstractFVars fvs h')
        return (bm, mkIndElimProof fn nm args isRec numParams majorIdx motive prfMinors)
  let sp := k.specForNode
  let isExprQF := match k with | .exprQF _ _ _ _ _ => true | _ => false
  let mkExprRes (projName qfLem : Name) (extraArg? : Option Expr)
      (children : Array Expr) (extraQFPrefix : Array Expr := #[]) : AstM (Expr × Expr) := do
    let (nc, hc) ← evalSpecField sp projName extraArg?; let ek := k.toExprKind
    let qfAstArgs := extraQFPrefix ++ (match extraArg? with | some a => #[a] ++ children | none => children)
    let mkQF (nB : Nat) (exps : Array Expr) : MetaM Expr := do
      let .exprQF hdr qOp spT spM hTM := ek | unreachable!
      mkAppQFLe qfLem hdr qOp spT spM (← mkExprLeOfCompLe hTM) qfAstArgs nB exps
    match children.size with
    | 1 =>
        let (n1, h1) ← synthMetric ek children[0]!
        withLatestCtx do
          let (ntot, hs) ← combineAdd2 nc n1
          return (ntot, ← if isExprQF then mkQF 3 #[hc, h1, hs] else mkAppM ``nat_add1_le #[hc, h1, hs])
    | 2 =>
        let (n1, h1) ← synthMetric ek children[0]!; let (n2, h2) ← synthMetric ek children[1]!
        withLatestCtx do
          let (ntot, hs) ← combineAdd3 nc n1 n2
          return (ntot, ← if isExprQF then mkQF 4 #[hc, h1, h2, hs] else mkAppM ``nat_add2_le #[hc, h1, h2, hs])
    | 3 =>
        let (n1, h1) ← synthMetric ek children[0]!; let (n2, h2) ← synthMetric ek children[1]!
        let (n3, h3) ← synthMetric ek children[2]!
        withLatestCtx do
          let (ntot, hs) ← combineAdd4 nc n1 n2 n3
          return (ntot, ← if isExprQF then mkQF 5 #[hc, h1, h2, h3, hs] else mkAppM ``nat_add3_le #[hc, h1, h2, h3, hs])
    | _ => unreachable!
  match fn.constName? with
  | some ``ReductionDsl.Expr.var => return ← evalSpecField sp ``AstCostSpec.cVar
  | some ``ReductionDsl.Expr.unit => return ← evalSpecField sp ``AstCostSpec.cUnit
  | some ``ReductionDsl.Expr.bool => return ← evalSpecField sp ``AstCostSpec.cBool
  | some ``ReductionDsl.Expr.nat => return ← evalSpecField sp ``AstCostSpec.cNat (some args.back!)
  | some ``ReductionDsl.Expr.none => return ← evalSpecField sp ``AstCostSpec.cNone
  | some ``ReductionDsl.Expr.nil => return ← evalSpecField sp ``AstCostSpec.cNil
  | some nm =>
      if let some (projNm, qfLem, extraArg?, children) := exprCtorMeta? nm args then
        if k.isWork then
          if nm == ``ReductionDsl.Expr.findB || nm == ``ReductionDsl.Expr.anyB || nm == ``ReductionDsl.Expr.mapB then
            let (nc, hc) ← evalSpecField sp projNm extraArg?
            let (nl, hl) ← synthMetric k.toExprKind children[0]!; let (np, hp) ← synthMetric k.toExprKind children[1]!
            return ← withLatestCtx do
              let (ntot, hs) ← combineAdd2Mul nc nl extraArg?.get! np
              return (ntot, ← mkAppM ``nat_add_mul_le #[hc, hl, hp, hs])
          if nm == ``ReductionDsl.Expr.ite || nm == ``ReductionDsl.Expr.caseOpt || nm == ``ReductionDsl.Expr.caseSum then
            let (nc, hc) ← evalSpecField sp projNm; let (ne, he) ← synthMetric k.toExprKind children[0]!
            let (n1, h1) ← synthMetric k.toExprKind children[1]!; let (n2, h2) ← synthMetric k.toExprKind children[2]!
            return ← withLatestCtx do
              let (nmB, hm1, hm2) ← combineMax2 n1 n2; let (ntot, hs) ← combineAdd3 nc ne nmB
              return (ntot, ← mkAppM ``nat_add_max2_le #[hc, he, h1, h2, hm1, hm2, hs])
          if nm == ``ReductionDsl.Expr.foldrB then
            let (nc, hc) ← evalSpecField sp projNm extraArg?
            let (nl, hl) ← synthMetric k.toExprKind children[0]!; let (nz, hz) ← synthMetric k.toExprKind children[1]!
            let (nf, hf) ← synthMetric k.toExprKind children[2]!
            return ← withLatestCtx do
              let (ntot, hs) ← combineAdd3Mul nc nl nz extraArg?.get! nf
              return (ntot, ← mkAppM ``nat_add2_mul_le #[hc, hl, hz, hf, hs])
        let qfPre := if nm == ``ReductionDsl.Expr.inl || nm == ``ReductionDsl.Expr.inr then
          #[args[args.size - 3]!, args[args.size - 2]!] else #[]
        return ← mkExprRes projNm qfLem extraArg? children qfPre
      let a (i : Nat) := args[args.size - i]!
      match nm with
      | ``ReductionDsl.Comp.ret | ``ReductionDsl.Comp.sample | ``ReductionDsl.Comp.query =>
          let (projNm, extra?) := match nm with
            | ``ReductionDsl.Comp.ret => (``AstCostSpec.cRet, none)
            | ``ReductionDsl.Comp.sample => (``AstCostSpec.cSample, some (a 2))
            | _ => (``AstCostSpec.cQuery, some (a 2))
          let (nc, hc) ← evalSpecField sp projNm extra?; let (ne, he) ← synthMetric k.toExprKind (a 1)
          return ← withLatestCtx do
            let (ntot, hs) ← combineAdd2 nc ne; return (ntot, ← mkAppM ``nat_add1_le #[hc, he, hs])
      | ``ReductionDsl.Comp.bind =>
          let (nc, hc) ← evalSpecField sp ``AstCostSpec.cBind
          let (n1, h1) ← synthMetric k (a 2); let (n2, h2) ← synthMetric k (a 1)
          return ← withLatestCtx do
            let (ntot, hs) ← combineAdd3 nc n1 n2; return (ntot, ← mkAppM ``nat_add2_le #[hc, h1, h2, hs])
      | ``ReductionDsl.Comp.ite | ``ReductionDsl.Comp.caseOpt | ``ReductionDsl.Comp.caseSum =>
          let (e, c1, c2) := (a 3, a 2, a 1)
          let (projNm, qfTrueLem, qfLem) := match nm with
            | ``ReductionDsl.Comp.ite => (``AstCostSpec.cCIte, ``astCompQF_ite_true_le, ``astCompQF_ite_le)
            | ``ReductionDsl.Comp.caseOpt => (``AstCostSpec.cCCaseOpt, ``astCompQF_caseOpt_true_le, ``astCompQF_caseOpt_le)
            | _ => (``AstCostSpec.cCCaseSum, ``astCompQF_caseSum_true_le, ``astCompQF_caseSum_le)
          let (n1, h1) ← synthMetric k c1; let (n2, h2) ← synthMetric k c2
          match k with
          | .compQF hdr qOp spT spM hTM =>
              let hqf? ← synthQFreeTyped hdr[0]! hdr[1]! qOp e
              let (spUse, ekUse) := if hqf?.isSome then (spT, .exprM hdr spT) else (spM, k.toExprKind)
              let (nk, hk) ← evalSpecField spUse projNm; let (ne, he) ← synthMetric ekUse e
              return ← withLatestCtx do
                let (ntot, hs) ← combineAdd4 nk ne n1 n2
                let prf ← match hqf? with
                  | some hqf => mkAppQF qfTrueLem hdr qOp spT spM #[e, c1, c2] 5 #[hqf, hk, he, h1, h2, hs]
                  | none => mkAppQFLe qfLem hdr qOp spT spM hTM #[e, c1, c2] 5 #[hk, he, h1, h2, hs]
                return (ntot, prf)
          | _ =>
              let (nk, hk) ← evalSpecField sp projNm; let (ne, he) ← synthMetric k.toExprKind e
              return ← withLatestCtx do
                if k.isWork then
                  let (nmB, hm1, hm2) ← combineMax2 n1 n2; let (ntot, hs) ← combineAdd3 nk ne nmB
                  return (ntot, ← mkAppM ``nat_add_max2_le #[hk, he, h1, h2, hm1, hm2, hs])
                let (ntot, hs) ← combineAdd4 nk ne n1 n2; return (ntot, ← mkAppM ``nat_add3_le #[hk, he, h1, h2, hs])
      | ``ReductionDsl.Comp.iter | ``ReductionDsl.Comp.findM
      | ``ReductionDsl.Comp.anyM | ``ReductionDsl.Comp.mapM =>
          let (kArg, e, b) := (a 3, a 2, a 1)
          let (projNm, qfTrueLem, qfLem) := match nm with
            | ``ReductionDsl.Comp.iter => (``AstCostSpec.cIter, ``astCompQF_iter_true_le, ``astCompQF_iter_le)
            | ``ReductionDsl.Comp.findM => (``AstCostSpec.cFindM, ``astCompQF_findM_true_le, ``astCompQF_findM_le)
            | ``ReductionDsl.Comp.anyM => (``AstCostSpec.cAnyM, ``astCompQF_anyM_true_le, ``astCompQF_anyM_le)
            | _ => (``AstCostSpec.cMapM, ``astCompQF_mapM_true_le, ``astCompQF_mapM_le)
          let (nb, hb) ← synthMetric k b
          match k with
          | .compQF hdr qOp spT spM hTM =>
              let hqf? ← synthQFreeTyped hdr[0]! hdr[1]! qOp e
              let (spUse, ekUse) := if hqf?.isSome then (spT, .exprM hdr spT) else (spM, k.toExprKind)
              let (nk, hk) ← evalSpecField spUse projNm (some kArg); let (ne, he) ← synthMetric ekUse e
              return ← withLatestCtx do
                let (ntot, hs) ← combineAdd3 nk ne nb
                let prf ← match hqf? with
                  | some hqf => mkAppQF qfTrueLem hdr qOp spT spM #[kArg, e, b] 4 #[hqf, hk, he, hb, hs]
                  | none => mkAppQFLe qfLem hdr qOp spT spM hTM #[kArg, e, b] 4 #[hk, he, hb, hs]
                return (ntot, prf)
          | _ =>
              let (nk, hk) ← evalSpecField sp projNm (some kArg); let (ne, he) ← synthMetric k.toExprKind e
              return ← withLatestCtx do
                if k.isWork then
                  let (ntot, hs) ← combineAdd2Mul nk ne kArg nb
                  return (ntot, ← mkAppM ``nat_add_mul_le #[hk, he, hb, hs])
                let (ntot, hs) ← combineAdd3 nk ne nb; return (ntot, ← mkAppM ``nat_add2_le #[hk, he, hb, hs])
      | ``ReductionDsl.Comp.consumeFirstM | ``ReductionDsl.Comp.foldM =>
          let isCfm := nm == ``ReductionDsl.Comp.consumeFirstM
          let (kArg, l, x2, x3) := (a 4, a 3, a 2, a 1)
          let (projNm, qfTrueLem, qfLem, e2, cArg) :=
            if isCfm then (``AstCostSpec.cConsumeFirstM, ``astCompQF_consumeFirstM_true_le,
              ``astCompQF_consumeFirstM_le, x3, x2)
            else (``AstCostSpec.cFoldM, ``astCompQF_foldM_true_le, ``astCompQF_foldM_le, x2, x3)
          let (nc, hc) ← synthMetric k cArg
          match k with
          | .compQF hdr qOp spT spM hTM =>
              let qfBoth? ← do
                match (← synthQFreeTyped hdr[0]! hdr[1]! qOp l), (← synthQFreeTyped hdr[0]! hdr[1]! qOp e2) with
                | some hql, some hq2 => pure (some (hql, hq2)) | _, _ => pure none
              let (spUse, ekUse) := if qfBoth?.isSome then (spT, .exprM hdr spT) else (spM, k.toExprKind)
              let (nk, hk) ← evalSpecField spUse projNm (some kArg)
              let (nl, hl) ← synthMetric ekUse l; let (ne2, he2) ← synthMetric ekUse e2
              return ← withLatestCtx do
                let (ntot, hs) ← if isCfm then combineAdd4 nk nl nc ne2 else combineAdd4 nk nl ne2 nc
                let mid := if isCfm then #[hk, hl, hc, he2, hs] else #[hk, hl, he2, hc, hs]
                let prf ← match qfBoth? with
                  | some (hql, hq2) => mkAppQF qfTrueLem hdr qOp spT spM #[kArg, l, x2, x3] 5 (#[hql, hq2] ++ mid)
                  | none => mkAppQFLe qfLem hdr qOp spT spM hTM #[kArg, l, x2, x3] 5 mid
                return (ntot, prf)
          | _ =>
              let (nk, hk) ← evalSpecField sp projNm (some kArg)
              let (nl, hl) ← synthMetric k.toExprKind l; let (ne2, he2) ← synthMetric k.toExprKind e2
              return ← withLatestCtx do
                if k.isWork then
                  if isCfm then
                    let (ntot, hs) ← combineAdd2MulAdd nk nl kArg nc ne2
                    return (ntot, ← mkAppM ``nat_add_mul_add_le #[hk, hl, hc, he2, hs])
                  let (ntot, hs) ← combineAdd3Mul nk nl ne2 kArg nc
                  return (ntot, ← mkAppM ``nat_add2_mul_le #[hk, hl, he2, hc, hs])
                let (ntot, hs) ← if isCfm then combineAdd4 nk nl nc ne2 else combineAdd4 nk nl ne2 nc
                let mid := if isCfm then #[hk, hl, hc, he2, hs] else #[hk, hl, he2, hc, hs]
                return (ntot, ← mkAppM ``nat_add3_le mid)
      | _ => pure ()
  | none => pure ()
  if let some ast' ← unfoldHeadOne? ast then
    let v0 := (← get).visitCount; let (b, prf) ← synthMetric k ast'
    if (← get).visitCount - v0 ≥ 32 && (← canHoist ast) then return ← hoistAndMemo k ast b prf
    return (b, prf)
  let mApp ← k.mkAppOn ast; return (mApp, mkLeRefl mApp)

/-! ## §5. Goal Recognition, Sum Splitting & User-Facing Tactics -/

meta def findLeProof (spT spM : Expr) : MetaM (Option Expr) := do
  let tgtComp ← mkAppM ``AstCostSpec.CompLe #[spT, spM]
  let tgtExpr ← mkAppM ``AstCostSpec.ExprLe #[spT, spM]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if (← isDefEq ty tgtComp) || (← isDefEq ty tgtExpr) then return some d.toExpr
  return none

meta def resolveLeProof (spT spM : Expr) (hTMOpt : Option Expr) : MetaM Expr := do
  match hTMOpt with
  | some h =>
      let ty ← inferType h
      if ty.isAppOf ``AstCostSpec.CompLe || ty.isAppOf ``AstCostSpec.ExprLe then return h
      let spT' ← withTransparency .reducible (whnf spT)
      let spM' ← withTransparency .reducible (whnf spM)
      if spT'.isAppOf ``tightLenSpec && spM'.isAppOf ``macroLenSpec then
        let (aT, aM) := (spT'.getAppArgs, spM'.getAppArgs)
        if aT.size == 8 && aM.size == 8 then
          return mkAppN (mkConst ``tightLenSpec_compLe_macroLenSpec spT'.getAppFn.constLevels!)
            #[aT[0]!, aT[1]!, aT[2]!, aT[3]!, aT[4]!, aT[5]!, aM[5]!, aT[6]!, aM[6]!, aT[7]!, aM[7]!, h]
      let tgt ← mkAppM ``AstCostSpec.CompLe #[spT, spM]
      let hWrapped ← mkAppM ``tightLenSpec_compLe_macroLenSpec #[h]
      if ← isDefEq (← inferType hWrapped) tgt then return hWrapped
      throwError "auto_ast: provided proof has type{indentD ty}\nexpected `AstCostSpec.CompLe` or `∀ o, opL o ≤ opW o` for{indentD tgt}"
  | none =>
      let some h ← findLeProof spT spM |
        throwError "auto_ast: need `AstCostSpec.CompLe` or `∀ o, opL o ≤ opW o` proof (pass `auto_ast [h]`)"
      return h

meta def parseMetricApp (lhs : Expr) (hTMOpt : Option Expr) : MetaM (Option (MetricKind × Expr)) := do
  let lhs := lhs.consumeMData; let fn := lhs.getAppFn; let args := lhs.getAppArgs
  if args.size ≥ 9 then
    let hdr := args[0:5].toArray; let ast := args.back!
    if fn.isConstOf ``astExprM then return some (.exprM hdr args[5]!, ast)
    if fn.isConstOf ``astCompM then return some (.compM hdr args[5]!, ast)
    if fn.isConstOf ``astExprW then return some (.exprW hdr args[5]!, ast)
    if fn.isConstOf ``astCompW then return some (.compW hdr args[5]!, ast)
    if args.size ≥ 11 && (fn.isConstOf ``astExprQF || fn.isConstOf ``astCompQF) then
      let hTM ← resolveLeProof args[6]! args[7]! hTMOpt
      return some (if fn.isConstOf ``astExprQF then .exprQF hdr args[5]! args[6]! args[7]! hTM
        else .compQF hdr args[5]! args[6]! args[7]! hTM, ast)
  return none

meta partial def synthLhs (lhs : Expr) (hTMOpt : Option Expr) : AstM (Expr × Expr) := withLatestCtx do
  let lhs := lhs.consumeMData
  if lhs.isAppOfArity ``HAdd.hAdd 6 then
    let (na, ha) ← synthLhs (lhs.getArg! 4) hTMOpt; let (nb, hb) ← synthLhs (lhs.getArg! 5) hTMOpt
    return ← withLatestCtx do
      let (ntot, hs) ← combineAdd2 na nb
      return (ntot, ← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.add_le_add #[ha, hb], hs])
  if lhs.isAppOfArity ``HMul.hMul 6 then
    let (kExpr, a) := (lhs.getArg! 4, lhs.getArg! 5); let (na, ha) ← synthLhs a hTMOpt
    return ← withLatestCtx do
      let prf0 ← mkAppM ``Nat.mul_le_mul_left #[kExpr, ha]
      match (← whnfNatLit? kExpr), natLit? na with
      | some kv, some nv =>
          let lit := mkRawNatLit (kv * nv)
          return (lit, ← mkAppM ``Nat.le_trans #[prf0, mkLeRefl lit])
      | _, _ => return (← mkAppM ``HMul.hMul #[kExpr, na], prf0)
  if let some (mk, ast) ← parseMetricApp lhs hTMOpt then return ← synthMetric mk ast
  if let some n ← whnfNatLit? lhs then let lit := mkRawNatLit n; return (lit, mkLeRefl lit)
  return (lhs, mkLeRefl lhs)

meta def metricAstHead? (lhs : Expr) : Option Name :=
  let fn := lhs.getAppFn; let args := lhs.getAppArgs
  if ((fn.isConstOf ``astExprM || fn.isConstOf ``astCompM ||
       fn.isConstOf ``astExprW || fn.isConstOf ``astCompW) && args.size ≥ 9) ||
     ((fn.isConstOf ``astExprQF || fn.isConstOf ``astCompQF) && args.size ≥ 11) then
    args.back!.consumeMData.getAppFn.constName?
  else none

meta def initAstState (g : MVarId) : MetaM AstState := do
  let lctx ← getLCtx
  let mut lb : Std.HashMap Expr (Expr × Expr) := {}
  let mut lpb : Std.HashMap Name (Array (Expr × Bool)) := {}
  let mut lqf : Std.HashMap Expr Expr := {}
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    if ty.isForall then
      let mut body := ty
      while body.isForall do body := body.bindingBody!.consumeMData
      if body.isAppOfArity ``LE.le 4 then
        if let some hNm := metricAstHead? (body.getArg! 2) then
          lpb := lpb.insert hNm ((lpb.getD hNm #[]).push (d.toExpr, false))
      else if body.isAppOfArity ``Eq 3 then
        if let some hNm := metricAstHead? (body.getArg! 1) then
          lpb := lpb.insert hNm ((lpb.getD hNm #[]).push (d.toExpr, true))
    else if ty.isAppOfArity ``LE.le 4 then
      lb := lb.insert (ty.getArg! 2) (ty.getArg! 3, d.toExpr)
    else if ty.isAppOfArity ``Eq 3 then
      let (lhs, rhs) := (ty.getArg! 1, ty.getArg! 2)
      if rhs.isConstOf ``Bool.true && lhs.isAppOf ``exprQFree then
        lqf := lqf.insert lhs.getAppArgs.back! d.toExpr
      else if (← inferType lhs).isConstOf ``Nat then
        lb := lb.insert lhs (rhs, ← mkAppM ``Nat.le_of_eq #[d.toExpr])
  return { goal := g, hoistLCtx := lctx, localBounds := lb, localPolyBounds := lpb, localQF := lqf }

meta partial def normForOmega (e : Expr) : MetaM Expr := do
  match e.consumeMData with
  | .lit (.natVal n) => return mkNatLit n
  | e' =>
      if e'.isAppOfArity ``Nat.succ 1 then
        return ← mkAppM ``HAdd.hAdd #[← normForOmega (e'.getArg! 0), mkNatLit 1]
      if let some (isAdd, a, b) := splitBinNat? e' then
        return ← mkAppM (if isAdd then ``HAdd.hAdd else ``HMul.hMul) #[← normForOmega a, ← normForOmega b]
      if e'.isAppOfArity ``Max.max 4 then
        return ← mkAppM ``Max.max #[← normForOmega (e'.getArg! 2), ← normForOmega (e'.getArg! 3)]
      return e'

meta partial def runAutoAst (hTMOpt : Option Expr) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let ty0 := (← instantiateMVars (← g.getType)).consumeMData
    let ty ← if ty0.isAppOfArity ``LE.le 4 || ty0.isAppOfArity ``Eq 3 then pure ty0 else pure (← whnfR ty0).consumeMData
    if ty.isAppOfArity ``Eq 3 && (ty.getArg! 2).isConstOf ``Bool.true && (ty.getArg! 1).isAppOf ``exprQFree then
      let args := (ty.getArg! 1).getAppArgs; let e := args.back!
      let (res, st) ← (synthQFreeTyped args[0]! args[1]! args[2]! e).run (← initAstState g)
      let some prf := res | throwError "auto_qfree: expression is not provably qFree:{indentD e}"
      g.assign (wrapHoisted st.hoisted prf); setGoals []; return
    if ty.isAppOfArity ``Eq 3 then
      if let some 0 ← whnfNatLit? (ty.getArg! 2) then
        let [g'] ← g.apply (mkConst ``Nat.eq_zero_of_le_zero) |
          throwError "auto_ast: failed to apply `Nat.eq_zero_of_le_zero`"
        setGoals [g']; runAutoAst hTMOpt; return
    unless ty.isAppOfArity ``LE.le 4 do
      throwError "auto_ast: expected a `≤` (or `= 0` / `exprQFree ... = true`) goal, got:{indentD ty}"
    let (lhs, rhs) := (ty.getArg! 2, ty.getArg! 3)
    let ((b, prf), st) ← (synthLhs lhs hTMOpt).run (← initAstState g)
    let closed ← withLCtx st.hoistLCtx (← getLocalInstances) do
      match (← whnfNatLit? b), (← whnfNatLit? rhs) with
      | some nb, some nr =>
          if nb ≤ nr then
            g.assign (wrapHoisted st.hoisted (← mkAppM ``Nat.le_trans #[prf, mkBleRefl nb nr]))
            return true
          throwError "auto_ast: synthesized bound {nb} exceeds target {nr}"
      | _, _ => return false
    if closed then setGoals []; return
    let bNorm ← normForOmega b
    let m ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[bNorm, rhs])
    g.assign (wrapHoisted st.hoisted (← withLCtx st.hoistLCtx (← getLocalInstances) (mkAppM ``Nat.le_trans #[prf, m])))
    setGoals [m.mvarId!]
    try evalTactic (← `(tactic| omega))
    catch ex =>
      throwError "auto_ast: synthesized bound `{bNorm}` did not close `{bNorm} ≤ {rhs}` via `omega`:\n{ex.toMessageData}"

syntax (name := autoAstTac) "auto_ast" (ppSpace "[" term "]")? : tactic

elab_rules : tactic
  | `(tactic| auto_ast) => runAutoAst none
  | `(tactic| auto_ast [$h:term]) => do runAutoAst (some (← elabTerm h none))

end Computational.Proofs.WordRAM.Compile.Auto.AstTactic
