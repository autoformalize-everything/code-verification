/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Solvers.BoundSolveLemmas
public import ProofLib.Solvers.ListSlice
public import ProofLib.Solvers.NatAlgebra
public import ProofLib.Solvers.ListSum
public meta import Lean
public meta import ProofLib.Solvers.BoundSolveLemmas
public meta import ProofLib.Solvers.ListSlice
public meta import ProofLib.Solvers.NatAlgebra
public meta import ProofLib.Solvers.ListSum

/-!
# Deterministic `Nat` Monotone-Inequality & Budget Solver (`ProofLib.Solvers.BoundSolve`)

- **Layer / Role**: Untrusted pure `Nat` bound solver (`ProofLib:Proof`, zero Mathlib/ISA/Iris
  imports, zero extra axioms, zero `ofReduceBool`).
- **Purpose**: Exports `bound_norm` and `bound_solve` (both accepting optional `[extra, ...]`
  unfold/lemma lists plus extensible `@[bound_simp]` rules):
  - Normalizes `List.length` and `2 ^ a * 2 ^ b = 2 ^ (a + b)` / `2 ^ a ≤ 2 ^ b ↔ a ≤ b`.
  - Automatically harvests `BitVec.isLt`, `Fin.isLt`, `List.length_filter_le`, `min`/`max`,
    `Nat.div_le_self`, `1 ≤ 2 ^ k`, and `Nat.log2_le_self` bounds into the local context.
  - Performs bounded monotone congruence decomposition over `+`, `*`, `-` (left-mono / right-anti),
    `Nat.pow`, `Nat.div`, `min`, `max`, and `Nat.log2`.
  - Proves concrete and product-vs-`2 ^ K` inequalities (e.g. `(q + 1) * 25001 < 2 ^ 60` from
    `2 * (q + 1) + 25002 < 2 ^ 32`) without expanding huge `2 ^ 60` literals.
  - Discharges leaves via `rfl`, `assumption`, `omega`, `list_sum_solve`, `nat_divmod`, and
    `nat_ring`.
-/

set_option autoImplicit false

public section

attribute [bound_simp]
  List.length_nil List.length_cons List.length_append List.length_map
  List.length_replicate List.length_reverse List.length_take List.length_drop
  List.length_set List.length_range List.length_ofFn
  AtomSep.Solvers.two_pow_mul_two_pow
  AtomSep.Solvers.two_pow_le_two_pow_iff
  AtomSep.Solvers.two_pow_lt_two_pow_iff
  Nat.mul_one Nat.one_mul Nat.add_zero Nat.zero_add
  Nat.mul_zero Nat.zero_mul Nat.pow_zero Nat.pow_one Nat.one_pow

end

public meta section

namespace AtomSep.Solvers

open Lean Meta Elab Tactic Term

/-! ## 1. Expression Matchers & Fact Harvesting -/

/-- Collect subexpressions matching `pred` (without loose bvars). -/
private def collectBoundSubExprs (e : Expr) (pred : Expr → Bool) : Array Expr :=
  let rec go (sub : Expr) (out : Array Expr) : Array Expr :=
    if sub.hasLooseBVars then out
    else
      let out :=
        if pred sub && !out.any (· == sub) then out.push sub else out
      match sub with
      | .app f a => go a (go f out)
      | .letE _ t v b _ => go b (go v (go t out))
      | .mdata _ inner | .proj _ _ inner => go inner out
      | .lam _ d b _ | .forallE _ d b _ => go b (go d out)
      | _ => out
  go e #[]

/-- Check whether a hypothesis with syntactically equal type is already in the local context. -/
private def hasBoundHypType (prop : Expr) : MetaM Bool := do
  for d in (← getLCtx) do
    if !d.isImplementationDetail then
      if (← instantiateMVars d.type) == prop then
        return true
  return false

/-- Assert a derived fact `prf` unless its exact type is already present. -/
private def assertBoundFact (baseName : Name) (prf : Expr) : TacticM Unit := do
  try
    let hTy ← withMainContext do instantiateMVars (← inferType prf)
    if ← withMainContext (hasBoundHypType hTy) then return
    let hName ← mkFreshUserName baseName
    let g ← getMainGoal
    let g' ← g.assert hName hTy prf
    let (_, g'') ← g'.intro1P
    replaceMainGoal [g'']
  catch _ => pure ()

/-- Extract a concrete `Nat` literal from a `Nat` expression. -/
private def getBoundNatLit? (e : Expr) : Option Nat :=
  if let .lit (.natVal n) := e then some n
  else if e.isAppOfArity ``OfNat.ofNat 3 then
    if e.getAppArgs[0]!.isConstOf ``Nat then
      match e.getAppArgs[1]! with
      | .lit (.natVal n) => some n
      | _ => none
    else none
  else if e.isConstOf ``Nat.zero then some 0
  else none

private def matchNatAdd? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``HAdd.hAdd 6 then
    if e.getAppArgs[0]!.isConstOf ``Nat then some (e.getAppArgs[4]!, e.getAppArgs[5]!) else none
  else if e.isAppOfArity ``Nat.add 2 then some (e.getAppArgs[0]!, e.getAppArgs[1]!)
  else none

private def matchNatMul? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``HMul.hMul 6 then
    if e.getAppArgs[0]!.isConstOf ``Nat then some (e.getAppArgs[4]!, e.getAppArgs[5]!) else none
  else if e.isAppOfArity ``Nat.mul 2 then some (e.getAppArgs[0]!, e.getAppArgs[1]!)
  else none

private def matchNatSub? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``HSub.hSub 6 then
    if e.getAppArgs[0]!.isConstOf ``Nat then some (e.getAppArgs[4]!, e.getAppArgs[5]!) else none
  else if e.isAppOfArity ``Nat.sub 2 then some (e.getAppArgs[0]!, e.getAppArgs[1]!)
  else none

private def matchNatDiv? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``HDiv.hDiv 6 then
    if e.getAppArgs[0]!.isConstOf ``Nat then some (e.getAppArgs[4]!, e.getAppArgs[5]!) else none
  else if e.isAppOfArity ``Nat.div 2 then some (e.getAppArgs[0]!, e.getAppArgs[1]!)
  else none

private def matchNatPow? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``HPow.hPow 6 then
    if e.getAppArgs[0]!.isConstOf ``Nat then some (e.getAppArgs[4]!, e.getAppArgs[5]!) else none
  else if e.isAppOfArity ``Nat.pow 2 then some (e.getAppArgs[0]!, e.getAppArgs[1]!)
  else none

private def matchTwoPow? (e : Expr) : Option Expr :=
  match matchNatPow? e with
  | some (base, exp) => if getBoundNatLit? base == some 2 then some exp else none
  | none => none

private def matchNatMin? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``Min.min 4 then
    if e.getAppArgs[0]!.isConstOf ``Nat then some (e.getAppArgs[2]!, e.getAppArgs[3]!) else none
  else none

private def matchNatMax? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``Max.max 4 then
    if e.getAppArgs[0]!.isConstOf ``Nat then some (e.getAppArgs[2]!, e.getAppArgs[3]!) else none
  else none

private def matchNatLog2? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``Nat.log2 1 then some e.getAppArgs[0]! else none

/-- Match `a ≤ b` or `a < b` on `Nat`, returning `(isStrict, lhs, rhs)`. -/
private def matchNatIneq? (e : Expr) : Option (Bool × Expr × Expr) :=
  if e.isAppOfArity ``LE.le 4 then
    if e.getAppArgs[0]!.isConstOf ``Nat then some (false, e.getAppArgs[2]!, e.getAppArgs[3]!) else none
  else if e.isAppOfArity ``LT.lt 4 then
    if e.getAppArgs[0]!.isConstOf ``Nat then some (true, e.getAppArgs[2]!, e.getAppArgs[3]!) else none
  else if e.isAppOfArity ``Nat.le 2 then
    some (false, e.getAppArgs[0]!, e.getAppArgs[1]!)
  else if e.isAppOfArity ``Nat.lt 2 then
    some (true, e.getAppArgs[0]!, e.getAppArgs[1]!)
  else none

/-- Run `simp only [bound_simp, list_solve_len, extra...]` at `*` without failing. -/
private def runBoundSimp (extra : Array (TSyntax `Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  if (← getGoals).isEmpty then return
  if extra.isEmpty then
    evalTactic (← `(tactic| try simp only [bound_simp, list_solve_len] at *))
  else
    evalTactic (← `(tactic| try simp only [bound_simp, list_solve_len, $extra,*] at *))

/-- Harvest `BitVec.isLt`, `Fin.isLt`, `List.length_filter_le`, `min`/`max`, `div_le_self`,
    `1 ≤ 2^k`, and `log2_le_self` bounds from target and hypotheses. -/
private def harvestBoundFacts : TacticM Unit := do
  if (← getGoals).isEmpty then return
  let roots : Array Expr ← withMainContext do
    let tgt ← instantiateMVars (← getMainTarget)
    let mut acc : Array Expr := #[tgt]
    for decl in (← getLCtx) do
      if !decl.isImplementationDetail then
        let ty ← instantiateMVars decl.type
        if ← isProp ty then
          acc := acc.push ty
    pure acc
  for root in roots do
    for sub in collectBoundSubExprs root (fun e => e.isAppOfArity ``BitVec.toNat 2) do
      try
        let prf ← withMainContext do mkAppM ``BitVec.isLt #[sub.getAppArgs[1]!]
        assertBoundFact `hbv_lt prf
      catch _ => pure ()
    for sub in collectBoundSubExprs root (fun e => e.isAppOfArity ``Fin.val 2) do
      try
        let prf ← withMainContext do mkAppM ``Fin.isLt #[sub.getAppArgs[1]!]
        assertBoundFact `hfin_lt prf
      catch _ => pure ()
    for sub in collectBoundSubExprs root (fun e => e.isAppOfArity ``List.length 2) do
      let inner := sub.getAppArgs[1]!
      if inner.isAppOfArity ``List.filter 3 then
        try
          let prf ← withMainContext do
            mkAppM ``AtomSep.Solvers.list_length_filter_le #[inner.getAppArgs[1]!, inner.getAppArgs[2]!]
          assertBoundFact `hfilt_le prf
        catch _ => pure ()
    for sub in collectBoundSubExprs root (fun e => (matchNatMin? e).isSome) do
      if let some (a, b) := matchNatMin? sub then
        try
          assertBoundFact `hmin_l (← withMainContext do mkAppM ``Nat.min_le_left #[a, b])
          assertBoundFact `hmin_r (← withMainContext do mkAppM ``Nat.min_le_right #[a, b])
        catch _ => pure ()
    for sub in collectBoundSubExprs root (fun e => (matchNatMax? e).isSome) do
      if let some (a, b) := matchNatMax? sub then
        try
          assertBoundFact `hmax_l (← withMainContext do mkAppM ``Nat.le_max_left #[a, b])
          assertBoundFact `hmax_r (← withMainContext do mkAppM ``Nat.le_max_right #[a, b])
        catch _ => pure ()
    for sub in collectBoundSubExprs root (fun e => (matchNatDiv? e).isSome) do
      if let some (a, d) := matchNatDiv? sub then
        try
          assertBoundFact `hdiv_le (← withMainContext do mkAppM ``Nat.div_le_self #[a, d])
        catch _ => pure ()
    for sub in collectBoundSubExprs root (fun e => (matchTwoPow? e).isSome) do
      if let some k := matchTwoPow? sub then
        try
          assertBoundFact `hpow_pos (← withMainContext do mkAppM ``AtomSep.Solvers.one_le_two_pow #[k])
        catch _ => pure ()
    for sub in collectBoundSubExprs root (fun e => (matchNatLog2? e).isSome) do
      if let some a := matchNatLog2? sub then
        try
          assertBoundFact `hlog_le (← withMainContext do mkAppM ``AtomSep.Solvers.log2_le_self #[a])
        catch _ => pure ()

/-- Non-failing bound normalizer: simplifies `bound_simp` + `list_solve_len` + optional extras
    and harvests structural upper/lower bounds into the local context. -/
def boundNormCore (extra : Array (TSyntax `Lean.Parser.Tactic.simpLemma)) : TacticM Unit := focus do
  runBoundSimp extra
  if (← getGoals).isEmpty then return
  harvestBoundFacts

/-! ## 2. Concrete & Product-vs-`2^K` Power Bounding (Zero Large-Literal Expansion) -/

/-- O(1) simproc folding concrete `Nat` addition `lit1 + lit2` (e.g. `25000 + 1` → `25001`) so
    `commMulLitSimproc` catches `expr * (25000 + 1)` before `omega`. -/
private def foldAddLitSimproc : Simp.Simproc := fun e => do
  if let some (a, b) := matchNatAdd? e then
    if let (some va, some vb) := (getBoundNatLit? a, getBoundNatLit? b) then
      let rhs := mkNatLit (va + vb)
      let eqTy ← mkEq e rhs
      let prf ← mkAppOptM ``Eq.refl #[some (mkConst ``Nat), some rhs]
      if ← isDefEq (← inferType prf) eqTy then
        return .done { expr := rhs, proof? := some prf }
  return .continue

/-- O(1) simproc commuting `nonLit * lit` → `lit * nonLit` on `Nat` without any `isDefEq` unfolding. -/
private def commMulLitSimproc : Simp.Simproc := fun e => do
  if let some (a, b) := matchNatMul? e then
    if (getBoundNatLit? a).isNone && (getBoundNatLit? b).isSome then
      let rhs ← mkAppM ``HMul.hMul #[b, a]
      let prf ← mkAppM ``Nat.mul_comm #[a, b]
      return .visit { expr := rhs, proof? := some prf }
  return .continue

/-- Close the main goal from a local hypothesis using ONLY syntactic equality or reducible defeq
    (never unfolding `Nat.mul`/`Nat.pow` on large literals like `25001` or `2 ^ 60`). -/
private def trySafeAssumption : TacticM Bool := do
  if (← getGoals).isEmpty then return true
  let g ← getMainGoal
  let found? ← g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    for d in (← getLCtx) do
      if !d.isImplementationDetail then
        let dTy ← instantiateMVars d.type
        if dTy == tgt then
          return some d.fvarId
    for d in (← getLCtx) do
      if !d.isImplementationDetail then
        let dTy ← instantiateMVars d.type
        if ← withReducible (isDefEq dTy tgt) then
          return some d.fvarId
    return none
  if let some fv := found? then
    g.assign (mkFVar fv)
    replaceMainGoal []
    return true
  return false

/-- Try reducible `rfl` (on `Eq` only), safe reducible `assumption`, or `omega`
    (after commuting any `expr * lit` to `lit * expr` via an O(1) simproc). -/
def boundSafeDirectClose : TacticM Bool := do
  if (← getGoals).isEmpty then return true
  if ← trySafeAssumption then return true
  let tgt ← withMainContext do instantiateMVars (← getMainTarget)
  if let some (_, lhs, rhs) := tgt.eq? then
    let eqOk ← withMainContext do
      if lhs == rhs then return true
      withReducible (isDefEq lhs rhs)
    if eqOk then
      let saved ← saveState
      try
        let prf ← withMainContext do mkEqRefl lhs
        (← getMainGoal).assign prf
        replaceMainGoal []
        return true
      catch _ => restoreState saved
  -- Fold concrete `lit1 + lit2` and commute `nonLit * lit` → `lit * nonLit` in O(1) before `omega`
  let savedOmega ← saveState
  try
    let mut sprocs : Simp.Simprocs := {}
    sprocs := sprocs.addCore
      #[.const ``HAdd.hAdd 6, .star, .star, .star, .star, .star, .star]
      `boundFoldHAddLit true (.inl foldAddLitSimproc)
    sprocs := sprocs.addCore
      #[.const ``Nat.add 2, .star, .star]
      `boundFoldNatAddLit true (.inl foldAddLitSimproc)
    sprocs := sprocs.addCore
      #[.const ``HMul.hMul 6, .star, .star, .star, .star, .star, .star]
      `boundCommHMulLit true (.inl commMulLitSimproc)
    sprocs := sprocs.addCore
      #[.const ``Nat.mul 2, .star, .star]
      `boundCommNatMulLit true (.inl commMulLitSimproc)
    let g ← getMainGoal
    let res? ← g.withContext do
      let ctx ← Simp.mkContext (config := { decide := false, failIfUnchanged := false })
        (simpTheorems := #[]) (congrTheorems := ← getSimpCongrTheorems)
      let mut fvs : Array FVarId := #[]
      for d in (← getLCtx) do
        if !d.isImplementationDetail && !d.isLet then
          if ← isProp (← instantiateMVars d.type) then
            fvs := fvs.push d.fvarId
      let (r?, _) ← simpGoal g ctx (simprocs := #[sprocs])
        (fvarIdsToSimp := fvs) (simplifyTarget := true)
      return r?
    match res? with
    | none => replaceMainGoal []; return true
    | some (_, g') => replaceMainGoal [g']
    evalTactic (← `(tactic| omega))
    if (← getGoals).isEmpty then return true
    restoreState savedOmega
    return false
  catch _ =>
    restoreState savedOmega
    return false

/-- Prove a simple `Nat` proposition `prop` via `trySafeDirectClose`. -/
private def tryQuickNat (prop : Expr) : TermElabM (Option Expr) := do
  let mvar ← mkFreshExprSyntheticOpaqueMVar prop
  let ok ← try
    let gs ← Tactic.run mvar.mvarId! do
      let closed ← boundSafeDirectClose
      if !closed then throwError "tryQuickNat failed"
    pure gs.isEmpty
  catch _ =>
    pure false
  if ok then return some (← instantiateMVars mvar)
  return none

/-- Prove concrete `n < 2 ^ b` where `b = if n = 0 then 0 else n.log2 + 1` in chunks of 16 bits,
    never expanding powers larger than `2 ^ 16 = 65536`. -/
private partial def proveLitLtTwoPowSmall (n : Nat) : TermElabM (Nat × Expr) := do
  if n == 0 then
    return (0, ← mkAppM ``AtomSep.Solvers.two_pow_pos #[mkNatLit 0])
  if n < 65536 then
    let b := n.log2 + 1
    let lhs := mkNatLit n
    let rhs ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit b]
    let ty ← mkAppM ``LT.lt #[lhs, rhs]
    let mvar ← mkFreshExprSyntheticOpaqueMVar ty
    let _ ← Tactic.run mvar.mvarId! do
      evalTactic (← `(tactic| omega))
    return (b, ← instantiateMVars mvar)
  let q := n / 65536
  let (kq, hq) ← proveLitLtTwoPowSmall q
  let prf ← mkAppOptM ``AtomSep.Solvers.nat_lt_two_pow_add_of_div
    #[some (mkNatLit n), some (mkNatLit 16), some (mkNatLit kq), some hq]
  return (kq + 16, prf)

/-- Try to prove `n < 2 ^ kExpr` (or `n ≤ 2 ^ kExpr` when `isStrict = false`) for concrete `n`. -/
private def tryProveLitBoundTwoPow (isStrict : Bool) (n : Nat) (kExpr : Expr) :
    TermElabM (Option Expr) := do
  if n == 0 then
    if isStrict then
      return some (← mkAppM ``AtomSep.Solvers.two_pow_pos #[kExpr])
    else
      let rhs ← mkAppM ``HPow.hPow #[mkNatLit 2, kExpr]
      return some (← mkAppM ``Nat.zero_le #[rhs])
  let (b, hSmall) ← proveLitLtTwoPowSmall n
  let bLeK ← mkAppM ``LE.le #[mkNatLit b, kExpr]
  if let some hExp ← tryQuickNat bLeK then
    let hLt ← mkAppM ``AtomSep.Solvers.nat_lt_two_pow_of_lt_of_le #[hSmall, hExp]
    if isStrict then return some hLt
    else return some (← mkAppM ``Nat.le_of_lt #[hLt])
  if !isStrict && n == 2 ^ n.log2 then
    let logLeK ← mkAppM ``LE.le #[mkNatLit n.log2, kExpr]
    if let some hExp ← tryQuickNat logLeK then
      let hPow ← mkAppM ``AtomSep.Solvers.two_pow_le_two_pow #[hExp]
      let target ← mkAppM ``LE.le #[mkNatLit n, ← mkAppM ``HPow.hPow #[mkNatLit 2, kExpr]]
      if ← isDefEq (← inferType hPow) target then
        return some hPow
  return none

/-- Collect candidate exponent expressions `m` from every `2 ^ m` subterm in the local context. -/
private def collectContextTwoPowExps : MetaM (Array Expr) := do
  let mut exps : Array Expr := #[]
  for d in (← getLCtx) do
    if !d.isImplementationDetail then
      let ty ← instantiateMVars d.type
      if ← isProp ty then
        for sub in collectBoundSubExprs ty (fun e => (matchTwoPow? e).isSome) do
          if let some m := matchTwoPow? sub then
            if !exps.any (· == m) then exps := exps.push m
  return exps

/-- Synthesize a power-of-two upper bound `(isStrict, expExpr, proof)` for a `Nat` factor `e`,
    meaning either `e < 2 ^ expExpr` (`isStrict = true`) or `e ≤ 2 ^ expExpr` (`isStrict = false`). -/
private def findFactorTwoPowBound (e : Expr) (ctxExps : Array Expr) :
    TermElabM (Option (Bool × Expr × Expr)) := do
  -- 1. Concrete `Nat` literal
  if let some n := getBoundNatLit? e then
    let (b, prf) ← proveLitLtTwoPowSmall n
    return some (true, mkNatLit b, prf)
  -- 2. Already `2 ^ k`
  if let some k := matchTwoPow? e then
    return some (false, k, ← mkAppM ``Nat.le_refl #[e])
  -- 3. `BitVec.toNat x`
  if e.isAppOfArity ``BitVec.toNat 2 then
    let w := e.getAppArgs[0]!
    let x := e.getAppArgs[1]!
    return some (true, w, ← mkAppM ``BitVec.isLt #[x])
  -- 4. Test `e < 2 ^ m`, `e < 2 ^ (m - 1)`, and `e ≤ 2 ^ m` against exponents appearing in context
  for m in ctxExps do
    if let some mv := getBoundNatLit? m then
      if mv > 0 then
        let m1 := mkNatLit (mv - 1)
        let pLt1 ← mkAppM ``LT.lt #[e, ← mkAppM ``HPow.hPow #[mkNatLit 2, m1]]
        if let some prf ← tryQuickNat pLt1 then
          return some (true, m1, prf)
    let pLt ← mkAppM ``LT.lt #[e, ← mkAppM ``HPow.hPow #[mkNatLit 2, m]]
    if let some prf ← tryQuickNat pLt then
      return some (true, m, prf)
    let pLe ← mkAppM ``LE.le #[e, ← mkAppM ``HPow.hPow #[mkNatLit 2, m]]
    if let some prf ← tryQuickNat pLe then
      return some (false, m, prf)
  return none

/-- Try to prove `a * b < 2 ^ K` or `a * b ≤ 2 ^ K` by bounding `a` and `b` by powers of two. -/
private def tryProveMulBoundTwoPow (isStrict : Bool) (a b kExpr : Expr) :
    TermElabM (Option Expr) := do
  let ctxExps ← collectContextTwoPowExps
  let some (sa, ka, ha) ← findFactorTwoPowBound a ctxExps | return none
  let some (sb, kb, hb) ← findFactorTwoPowBound b ctxExps | return none
  let sumK ← mkAppM ``HAdd.hAdd #[ka, kb]
  if !isStrict then
    let hLeK ← mkAppM ``LE.le #[sumK, kExpr]
    let some hk ← tryQuickNat hLeK | return none
    let ha' ← if sa then mkAppM ``Nat.le_of_lt #[ha] else pure ha
    let hb' ← if sb then mkAppM ``Nat.le_of_lt #[hb] else pure hb
    return some (← mkAppM ``AtomSep.Solvers.nat_mul_le_two_pow_of_le_le #[ha', hb', hk])
  -- Strict `<`:
  if sa && sb then
    if let some hk ← tryQuickNat (← mkAppM ``LE.le #[sumK, kExpr]) then
      return some (← mkAppM ``AtomSep.Solvers.nat_mul_lt_two_pow_of_lt_lt #[ha, hb, hk])
  else if !sa && sb then
    if let some hk ← tryQuickNat (← mkAppM ``LE.le #[sumK, kExpr]) then
      return some (← mkAppM ``AtomSep.Solvers.nat_mul_lt_two_pow_of_le_lt #[ha, hb, hk])
  else if sa && !sb then
    if let some hk ← tryQuickNat (← mkAppM ``LE.le #[sumK, kExpr]) then
      return some (← mkAppM ``AtomSep.Solvers.nat_mul_lt_two_pow_of_lt_le #[ha, hb, hk])
  else
    if let some hk ← tryQuickNat (← mkAppM ``LT.lt #[sumK, kExpr]) then
      return some (← mkAppM ``AtomSep.Solvers.nat_mul_lt_two_pow_of_le_le_lt #[ha, hb, hk])
  return none

/-! ## 3. Recursive Monotone Congruence & Transitivity Engine -/

/-- Try applying a lemma term `lem` and recursively closing all resulting subgoals. -/
private def tryApplyAndRecurse (lem : Expr) (recSolve : TacticM Unit) : TacticM Bool := do
  let saved ← saveState
  try
    let gs ← withMainContext do (← getMainGoal).apply lem
    replaceMainGoal gs
    for _ in [:gs.length] do
      focus recSolve
    if (← getGoals).isEmpty then return true
    restoreState saved
    return false
  catch _ =>
    restoreState saved
    return false

/-- Try applying a named constant `decl` (via `mkConstWithFreshMVarLevels`) and recursing. -/
private def tryApplyConstAndRecurse (decl : Name) (recSolve : TacticM Unit) : TacticM Bool := do
  let saved ← saveState
  try
    let c ← withMainContext do mkConstWithFreshMVarLevels decl
    let gs ← withMainContext do (← getMainGoal).apply c
    replaceMainGoal gs
    for _ in [:gs.length] do
      focus recSolve
    if (← getGoals).isEmpty then return true
    restoreState saved
    return false
  catch _ =>
    restoreState saved
    return false

/-- Core recursive solver for `bound_solve`. -/
private partial def boundSolveClose
    (extra : Array (TSyntax `Lean.Parser.Tactic.simpLemma)) (depth : Nat) : TacticM Unit := do
  if (← getGoals).isEmpty then return
  -- 1. Direct fast closers
  if ← boundSafeDirectClose then return
  -- 2. Split top-level `∧`
  let tgt ← withMainContext do pure (← instantiateMVars (← getMainTarget)).headBeta
  if tgt.isAppOfArity ``And 2 then
    evalTactic (← `(tactic| constructor))
    let gs ← getGoals
    for _ in [:gs.length] do
      focus (boundSolveClose extra depth)
    return
  -- 3. `Nat` inequality rules (`≤` / `<`)
  if let some (isStrict, lhs, rhs) := matchNatIneq? tgt then
    -- 3a. RHS is `2 ^ K`: concrete literal, `2 ^ a`, or `a * b` power-of-two factor bounding
    if let some kExpr := matchTwoPow? rhs then
      if let some n := getBoundNatLit? lhs then
        let prf? ← withMainContext do tryProveLitBoundTwoPow isStrict n kExpr
        if let some prf := prf? then
          let savedLit ← saveState
          try
            let gs ← withMainContext do (← getMainGoal).apply prf
            if gs.isEmpty then replaceMainGoal []; return
            restoreState savedLit
          catch _ => restoreState savedLit
      if (matchTwoPow? lhs).isSome then
        let decl := if isStrict then ``AtomSep.Solvers.two_pow_lt_two_pow else ``AtomSep.Solvers.two_pow_le_two_pow
        if ← tryApplyConstAndRecurse decl (boundSolveClose extra depth) then return
      if let some (a, b) := matchNatMul? lhs then
        let prf? ← withMainContext do tryProveMulBoundTwoPow isStrict a b kExpr
        if let some prf := prf? then
          let savedMul ← saveState
          try
            let gs ← withMainContext do (← getMainGoal).apply prf
            if gs.isEmpty then replaceMainGoal []; return
            restoreState savedMul
          catch _ => restoreState savedMul
    if depth > 0 then
      let recStep := boundSolveClose extra (depth - 1)
      -- 3b. `min` / `max` structural rules
      if (matchNatMin? rhs).isSome then
        let d := if isStrict then ``AtomSep.Solvers.lt_min_intro else ``AtomSep.Solvers.le_min_intro
        if ← tryApplyConstAndRecurse d recStep then return
      if (matchNatMax? lhs).isSome then
        let d := if isStrict then ``AtomSep.Solvers.max_lt_intro else ``AtomSep.Solvers.max_le_intro
        if ← tryApplyConstAndRecurse d recStep then return
      if (matchNatMin? lhs).isSome && (matchNatMin? rhs).isSome && !isStrict then
        if ← tryApplyConstAndRecurse ``AtomSep.Solvers.min_le_min_mono recStep then return
      if (matchNatMax? lhs).isSome && (matchNatMax? rhs).isSome && !isStrict then
        if ← tryApplyConstAndRecurse ``AtomSep.Solvers.max_le_max_mono recStep then return
      if (matchNatMin? lhs).isSome then
        let dL := if isStrict then ``AtomSep.Solvers.min_lt_of_left else ``AtomSep.Solvers.min_le_of_left
        let dR := if isStrict then ``AtomSep.Solvers.min_lt_of_right else ``AtomSep.Solvers.min_le_of_right
        if ← tryApplyConstAndRecurse dL recStep then return
        if ← tryApplyConstAndRecurse dR recStep then return
      if (matchNatMax? rhs).isSome then
        let dL := if isStrict then ``AtomSep.Solvers.lt_max_of_left else ``AtomSep.Solvers.le_max_of_left
        let dR := if isStrict then ``AtomSep.Solvers.lt_max_of_right else ``AtomSep.Solvers.le_max_of_right
        if ← tryApplyConstAndRecurse dL recStep then return
        if ← tryApplyConstAndRecurse dR recStep then return
      -- 3c. Same-operator monotone congruence (`+`, `*`, `-`, `^`, `/`, `log2`)
      if (matchNatAdd? lhs).isSome && (matchNatAdd? rhs).isSome then
        if !isStrict then
          if ← tryApplyConstAndRecurse ``AtomSep.Solvers.add_le_add_mono recStep then return
        else
          if ← tryApplyConstAndRecurse ``AtomSep.Solvers.add_lt_add_left_mono recStep then return
          if ← tryApplyConstAndRecurse ``AtomSep.Solvers.add_lt_add_right_mono recStep then return
      if (matchNatMul? lhs).isSome && (matchNatMul? rhs).isSome then
        if !isStrict then
          if ← tryApplyConstAndRecurse ``AtomSep.Solvers.mul_le_mul_mono recStep then return
        else
          if ← tryApplyConstAndRecurse ``AtomSep.Solvers.mul_lt_mul_left_mono recStep then return
          if ← tryApplyConstAndRecurse ``AtomSep.Solvers.mul_lt_mul_right_mono recStep then return
          if ← tryApplyConstAndRecurse ``AtomSep.Solvers.mul_lt_mul_both_mono recStep then return
      if !isStrict && (matchNatSub? lhs).isSome && (matchNatSub? rhs).isSome then
        if ← tryApplyConstAndRecurse ``AtomSep.Solvers.sub_le_sub_mono recStep then return
      if let (some (b1, e1), some (b2, e2)) := (matchNatPow? lhs, matchNatPow? rhs) then
        if !isStrict then
          if e1 == e2 then
            if ← tryApplyConstAndRecurse ``AtomSep.Solvers.pow_le_pow_left_mono recStep then return
          if b1 == b2 then
            if ← tryApplyConstAndRecurse ``AtomSep.Solvers.pow_le_pow_right_mono recStep then return
          if ← tryApplyConstAndRecurse ``AtomSep.Solvers.pow_le_pow_both_mono recStep then return
        else if b1 == b2 then
          if ← tryApplyConstAndRecurse ``AtomSep.Solvers.pow_lt_pow_right_mono recStep then return
      if !isStrict then
        if let (some (a1, d1), some (a2, d2)) := (matchNatDiv? lhs, matchNatDiv? rhs) then
          if d1 == d2 then
            if ← tryApplyConstAndRecurse ``AtomSep.Solvers.div_le_div_right_mono recStep then return
          if a1 == a2 then
            if ← tryApplyConstAndRecurse ``AtomSep.Solvers.div_le_div_left_mono recStep then return
          if ← tryApplyConstAndRecurse ``AtomSep.Solvers.div_le_div_both_mono recStep then return
      if (matchNatLog2? lhs).isSome && (matchNatLog2? rhs).isSome && !isStrict then
        if ← tryApplyConstAndRecurse ``AtomSep.Solvers.log2_mono recStep then return
      if (matchNatLog2? lhs).isSome && isStrict then
        if ← tryApplyConstAndRecurse ``AtomSep.Solvers.log2_lt_of_lt_two_pow recStep then return
      -- 3d. Transitivity through local inequality hypotheses (and `a * b < c → a < c`)
      let hyps : Array (FVarId × Bool × Expr × Expr) ← withMainContext do
        let mut hs : Array (FVarId × Bool × Expr × Expr) := #[]
        for d in (← getLCtx) do
          if !d.isImplementationDetail then
            let dTy ← instantiateMVars d.type
            if let some (hsStrict, hL, hR) := matchNatIneq? dTy then
              hs := hs.push (d.fvarId, hsStrict, hL, hR)
        pure hs
      for (fv, hsStrict, hL, hR) in hyps do
        -- Exact LHS match: `h : lhs ≤ mid` or `h : lhs < mid`
        if hL == lhs && hR != rhs then
          let lem? ← withMainContext do
            try
              if !isStrict && !hsStrict then
                some <$> mkAppOptM ``Nat.le_trans #[some lhs, some hR, some rhs, some (mkFVar fv), none]
              else if !isStrict && hsStrict then
                let hLe ← mkAppM ``Nat.le_of_lt #[mkFVar fv]
                some <$> mkAppOptM ``Nat.le_trans #[some lhs, some hR, some rhs, some hLe, none]
              else if isStrict && hsStrict then
                some <$> mkAppOptM ``Nat.lt_of_lt_of_le #[some lhs, some hR, some rhs, some (mkFVar fv), none]
              else
                some <$> mkAppOptM ``Nat.lt_of_le_of_lt #[some lhs, some hR, some rhs, some (mkFVar fv), none]
            catch _ => pure none
          if let some lem := lem? then
            if ← tryApplyAndRecurse lem recStep then return
        -- Exact RHS match: `h : mid ≤ rhs` or `h : mid < rhs`
        if hR == rhs && hL != lhs then
          let lem? ← withMainContext do
            try
              if !isStrict && !hsStrict then
                some <$> mkAppOptM ``Nat.le_trans #[some lhs, some hL, some rhs, none, some (mkFVar fv)]
              else if !isStrict && hsStrict then
                let hLe ← mkAppM ``Nat.le_of_lt #[mkFVar fv]
                some <$> mkAppOptM ``Nat.le_trans #[some lhs, some hL, some rhs, none, some hLe]
              else if isStrict && hsStrict then
                some <$> mkAppOptM ``Nat.lt_of_le_of_lt #[some lhs, some hL, some rhs, none, some (mkFVar fv)]
              else
                some <$> mkAppOptM ``Nat.lt_of_lt_of_le #[some lhs, some hL, some rhs, none, some (mkFVar fv)]
            catch _ => pure none
          if let some lem := lem? then
            if ← tryApplyAndRecurse lem recStep then return
        -- Factor extraction from `h : lhs * b < rhs` / `a * lhs < rhs` (and `≤`)
        if hR == rhs && isStrict == hsStrict then
          if let some (fa, fb) := matchNatMul? hL then
            if fa == lhs then
              let dName := if isStrict then ``AtomSep.Solvers.lt_of_mul_lt_right else ``AtomSep.Solvers.le_of_mul_le_right
              let lem? ← withMainContext do
                try some <$> mkAppOptM dName #[some fa, some fb, some rhs, none, some (mkFVar fv)]
                catch _ => pure none
              if let some lem := lem? then
                if ← tryApplyAndRecurse lem recStep then return
            if fb == lhs then
              let dName := if isStrict then ``AtomSep.Solvers.lt_of_mul_lt_left else ``AtomSep.Solvers.le_of_mul_le_left
              let lem? ← withMainContext do
                try some <$> mkAppOptM dName #[some fa, some fb, some rhs, none, some (mkFVar fv)]
                catch _ => pure none
              if let some lem := lem? then
                if ← tryApplyAndRecurse lem recStep then return
      -- 3e. Expand `Nat.add_mul` / `Nat.mul_add` (never `Nat.mul_succ`, which unwinds literals!)
      let savedDist ← saveState
      try
        evalTactic (← `(tactic|
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at *))
        if ← boundSafeDirectClose then return
        restoreState savedDist
      catch _ => restoreState savedDist
  -- 4. Fallback leaf solvers (guarded to avoid triggering `omega` on unrelated large-mul goals)
  let tgtFin ← withMainContext do instantiateMVars (← getMainTarget)
  if !(collectBoundSubExprs tgtFin (fun e => e.isConstOf ``List.sum)).isEmpty then
    let savedListSum ← saveState
    try
      listSumSolveCore
      if (← getGoals).isEmpty then return
      restoreState savedListSum
    catch _ => restoreState savedListSum
  let hasDivMod := !(collectBoundSubExprs tgtFin (fun e =>
    e.isConstOf ``HDiv.hDiv || e.isConstOf ``Nat.div ||
    e.isConstOf ``HMod.hMod || e.isConstOf ``Nat.mod)).isEmpty
  if hasDivMod then
    let savedDivMod ← saveState
    try
      natDivModCore
      if (← getGoals).isEmpty then return
      restoreState savedDivMod
    catch _ => restoreState savedDivMod
  if tgtFin.isEq then
    let savedRing ← saveState
    try
      natRingCore
      if (← getGoals).isEmpty then return
      restoreState savedRing
    catch _ => restoreState savedRing
  withMainContext do
    throwError "bound_solve: could not close goal\n  {← instantiateMVars (← getMainTarget)}"

/-- Core closing entry point for `bound_solve`. -/
def boundSolveCore (extra : Array (TSyntax `Lean.Parser.Tactic.simpLemma)) : TacticM Unit := focus do
  boundNormCore extra
  if (← getGoals).isEmpty then return
  boundSolveClose extra 5

/-- Normalize `bound_simp` / `List.length` / `2^k` expressions and harvest `BitVec.isLt`,
    `Fin.isLt`, `List.length_filter_le`, `min`/`max`, and `Nat.div_le_self` bounds without failing. -/
syntax "bound_norm" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

elab_rules : tactic
  | `(tactic| bound_norm) => boundNormCore #[]
  | `(tactic| bound_norm [ $xs,* ]) => boundNormCore xs.getElems

/-- Deterministic `Nat` monotone-inequality & `2^k` budget solver (Mathlib-free, zero `ofReduceBool`).
    Accepts optional `[def1, lem2, ...]` unfold/simp lemmas. -/
syntax "bound_solve" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

elab_rules : tactic
  | `(tactic| bound_solve) => boundSolveCore #[]
  | `(tactic| bound_solve [ $xs,* ]) => boundSolveCore xs.getElems

end AtomSep.Solvers
