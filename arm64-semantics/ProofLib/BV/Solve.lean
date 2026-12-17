/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.BV.BitExt
public import ProofLib.BV.KernelSat
public import ProofLib.BV.BvSmt
public import ProofLib.BV.Addr
public meta import Lean
public meta import ProofLib.BV.BitExt
public meta import ProofLib.BV.KernelSat
public meta import ProofLib.BV.BvSmt
public meta import ProofLib.BV.Addr

/-!
# Tiered Kernel `BitVec` Solver (`ProofLib.BV.Solve`)

- **Layer / Role**: Untrusted bitvector proof automation (`ProofLib:Proof`, zero extra axioms).
- **Purpose**: Exports `bv_norm`, `bv_arith`, `bv_solve_fast`, and the tiered kernel solver `bv_solve`:
  - **Tier 0**: `BitVec`-safe `rfl` (`tryFastRfl?`) / closed ground `decide +kernel`.
  - **Tier 0b**: `< 1 ms` zero-`LCtx` reflective affine `BitVec w` equality (`tryCloseBvAffineEq?`).
  - **Tier 1**: domain normalization (`bv_norm` with `@[bv_norm]` + concrete-mask simprocs).
  - **Tier 2**: width-independent bitwise extensionality (`bv_bits`).
  - **Tier 3**: modular arithmetic & E-graph (`grind` / `bv_omega`).
  - **Tier 4**: hybrid pipeline (`bv_norm` + `bv_disjoint_or` + `bv_arith` / `bv_normalize` / `grind` / `bv_bits`).
  - **Tier 5**: direct proof-term AIG + trimmed-LRAT kernel check (`bv_kernel`).
  - **Tier 6**: proof-producing custom `QF_UFBVLIA` solver + zero-TCB hybrid Lean importer
    (`bv_smt`, enabled by default; toggle with `proofLib.bv.useSmt`).
-/

set_option autoImplicit false

public section

namespace AtomSep.BV

/-- Normalize `(BitVec.ofNat w (2 ^ k - 1) &&& x).toNat` to `x.toNat % 2 ^ k` (`k ≤ w`). -/
theorem toNat_two_pow_sub_one_and {w k : Nat} (x : BitVec w) (hk : k ≤ w) :
    (BitVec.ofNat w (2 ^ k - 1) &&& x).toNat = x.toNat % 2 ^ k := by
  rw [BitVec.and_comm]
  exact toNat_and_two_pow_sub_one x hk

attribute [bv_norm]
  BitVec.shiftLeft_eq'
  BitVec.ushiftRight_eq'
  AtomSep.BV.toNat_and_two_pow_sub_one
  AtomSep.BV.toNat_two_pow_sub_one_and

end AtomSep.BV

end

public meta section

namespace AtomSep.BV

open Lean Meta Elab Tactic

/-- Simproc: rewrite `BitVec.setWidth v m` for any concrete `BitVec` literal `m` and concrete
    target width `v` directly to `BitVec.ofNat v (m.toNat % 2 ^ v)`. -/
simproc_decl bvSetWidthLitSimproc (BitVec.setWidth _ _) := fun e => do
  unless e.isAppOfArity ``BitVec.setWidth 3 do return .continue
  let vExpr := e.getArg! 1
  let mExpr := e.getArg! 2
  let some v ← getNatValue? vExpr | return .continue
  if v > 256 then return .continue
  let some ⟨_, bv⟩ ← evalConcreteBV? mExpr | return .continue
  let resVal := bv.toNat % (1 <<< v)
  let res := mkApp2 (mkConst ``BitVec.ofNat) vExpr (mkNatLit resVal)
  let prf ← mkKernelDecideProof (← mkEq e res)
  return .done { expr := res, proof? := some prf }

/-- Simproc: rewrite `(BitVec.setWidth v x).toNat` to `x.toNat` whenever `w ≤ v` is concrete,
    before the general `BitVec.toNat_setWidth` fallback leaves `% 2 ^ v`. -/
simproc_decl bvSetWidthToNatSimproc (BitVec.toNat _) := fun e => do
  unless e.isAppOfArity ``BitVec.toNat 2 do return .continue
  let arg := e.appArg!
  unless arg.isAppOfArity ``BitVec.setWidth 3 do return .continue
  let wExpr := arg.getArg! 0
  let vExpr := arg.getArg! 1
  let x := arg.getArg! 2
  let some w ← getNatValue? wExpr | return .continue
  let some v ← getNatValue? vExpr | return .continue
  unless w ≤ v do return .continue
  let hle ← mkKernelDecideProof (← mkAppM ``LE.le #[wExpr, vExpr])
  let prf := mkAppN (mkConst ``BitVec.toNat_setWidth_of_le) #[wExpr, vExpr, x, hle]
  let res := mkApp2 (mkConst ``BitVec.toNat) wExpr x
  return .visit { expr := res, proof? := some prf }

attribute [bv_norm] bvSetWidthLitSimproc bvSetWidthToNatSimproc

/-- When `true`, `bv_solve` logs which tier closed the goal and its elapsed wall time. -/
register_option proofLib.bv.trace : Bool := {
  defValue := false
  descr := "Log which tier of `bv_solve` closed each goal and elapsed wall time in milliseconds."
}

/-- When `true`, `bv_solve` falls back to Tier 5 (`bv_kernel`, direct proof-term AIG + trimmed LRAT)
    if Tiers 0–4 do not close the goal. -/
register_option proofLib.bv.useKernelSat : Bool := {
  defValue := true
  descr := "Enable Tier 5 (`bv_kernel` direct proof-term AIG + trimmed LRAT) fallback in `bv_solve`."
}

/-- When `true`, `bv_solve` falls back to Tier 6 (`bv_smt`, custom proof-producing `QF_UFBVLIA`
    solver + zero-TCB Lean proof importer) if Tiers 0–5 do not close the goal. -/
register_option proofLib.bv.useSmt : Bool := {
  defValue := true
  descr := "Enable Tier 6 (`bv_smt` proof-producing BV+LIA+EUF SMT solver + zero-TCB Lean importer) fallback in `bv_solve`."
}

/-! ## 1. `bv_norm` Tactic -/

/-- Normalize `BitVec` width casts, AArch64 `AddWithCarry` flags, Hacker's Delight identities,
    widening multiplies, and concrete power-of-two masks across target and hypotheses. -/
def bvNormCore : TacticM Unit := do
  evalTactic (← `(tactic|
    try simp only [bv_norm] at *))
  if (← getGoals).isEmpty then return
  evalTactic (← `(tactic|
    try simp (discharger := assumption) only [
      AtomSep.BV.toNat_and_two_pow_sub_one,
      AtomSep.BV.toNat_two_pow_sub_one_and,
      AtomSep.BV.bv_toNat_setWidth_of_le] at *))

elab "bv_norm" : tactic => bvNormCore

/-! ## 2. Power-of-Two & Product Bound Saturation for `bv_arith` -/

/-- Collect non-literal exponent expressions `e` appearing in `2 ^ e` inside `expr`. -/
private partial def collectPow2Exps (expr : Expr) : MetaM (Array Expr) := do
  let rec visit (cur : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
    let mut out := acc
    if !cur.hasLooseBVars then
      if cur.isAppOfArity ``HPow.hPow 6 then
        let base := cur.getArg! 4
        let exp := cur.getArg! 5
        if (← getNatValue? base) == some 2 then
          if (← getNatValue? exp).isNone then
            if !out.any (· == exp) then
              out := out.push exp
    match cur with
    | .app f x =>
      out ← visit f out
      visit x out
    | .lam _ d b _ =>
      out ← visit d out
      visit b out
    | .forallE _ d b _ =>
      out ← visit d out
      visit b out
    | .letE _ t v b _ =>
      out ← visit t out
      out ← visit v out
      visit b out
    | .mdata _ inner => visit inner out
    | .proj _ _ inner => visit inner out
    | _ => return out
  visit expr #[]

/-- Collect non-literal product pairs `(a, b)` appearing in `a * b : Nat` inside `expr`. -/
private partial def collectNatMuls (expr : Expr) : MetaM (Array (Expr × Expr)) := do
  let rec visit (cur : Expr) (acc : Array (Expr × Expr)) : MetaM (Array (Expr × Expr)) := do
    let mut out := acc
    if !cur.hasLooseBVars then
      if cur.isAppOfArity ``HMul.hMul 6 then
        let a := cur.getArg! 4
        let b := cur.getArg! 5
        let ty ← whnf (← inferType cur)
        if ty.isConstOf ``Nat then
          if (← getNatValue? a).isNone && (← getNatValue? b).isNone then
            if !out.any (fun (a', b') => a == a' && b == b') then
              out := out.push (a, b)
    match cur with
    | .app f x =>
      out ← visit f out
      visit x out
    | .lam _ d b _ =>
      out ← visit d out
      visit b out
    | .forallE _ d b _ =>
      out ← visit d out
      visit b out
    | .letE _ t v b _ =>
      out ← visit t out
      out ← visit v out
      visit b out
    | .mdata _ inner => visit inner out
    | .proj _ _ inner => visit inner out
    | _ => return out
  visit expr #[]

/-- Scan local hypotheses for simple concrete `Nat` upper bounds `e ≤ c` or `e < c` (returning `c` or `c - 1`). -/
private def findConcreteUpperBound (lctx : LocalContext) (e : Expr) : MetaM (Option Nat) := do
  let mut best : Option Nat := none
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if ty.isAppOfArity ``LT.lt 4 then
      let lhs := ty.getArg! 2
      let rhs := ty.getArg! 3
      if lhs == e then
        if let some c ← getNatValue? rhs then
          if c > 0 then
            let ub := c - 1
            best := some (match best with | some b => min b ub | none => ub)
    else if ty.isAppOfArity ``LE.le 4 then
      let lhs := ty.getArg! 2
      let rhs := ty.getArg! 3
      if lhs == e then
        if let some c ← getNatValue? rhs then
          best := some (match best with | some b => min b c | none => c)
  return best

/-- If `e` is `2 ^ exp` (for non-literal `exp : Nat`), return `some exp`. -/
private def matchPow2? (e : Expr) : MetaM (Option Expr) := do
  if e.isAppOfArity ``HPow.hPow 6 then
    let base := e.getArg! 4
    let exp := e.getArg! 5
    if (← getNatValue? base) == some 2 then
      if (← getNatValue? exp).isNone then
        return some exp
  return none

/-- Scan local hypotheses for symbolic upper bounds `x < 2 ^ e` or `x ≤ 2 ^ e` where exponent `e`
    has a known concrete `2 ^ e ≤ ub` entry in `powBounds`. -/
private def findDerivedUpperBound (lctx : LocalContext) (x : Expr)
    (powBounds : Array (Expr × Nat)) : MetaM (Option Nat) := do
  if let some c ← findConcreteUpperBound lctx x then
    return some c
  -- Direct check if `x` itself is `2 ^ exp` with `exp` in `powBounds` (e.g. `2 ^ bitsIn`).
  if let some exp ← matchPow2? x then
    for (pe, pub) in powBounds do
      if pe == exp then
        return some pub
  let mut best : Option Nat := none
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if ty.isAppOfArity ``LT.lt 4 then
      let lhs := ty.getArg! 2
      let rhs := ty.getArg! 3
      if lhs == x then
        if let some exp ← matchPow2? rhs then
          for (pe, pub) in powBounds do
            if exp == pe && pub > 0 then
              let ub := pub - 1
              best := some (match best with | some b => min b ub | none => ub)
    else if ty.isAppOfArity ``LE.le 4 then
      let lhs := ty.getArg! 2
      let rhs := ty.getArg! 3
      if lhs == x then
        if let some exp ← matchPow2? rhs then
          for (pe, pub) in powBounds do
            if exp == pe then
              best := some (match best with | some b => min b pub | none => pub)
  return best

/-- Assert concrete `2 ^ e ≤ 2 ^ C` and `a * b ≤ A * B` bounds into the local context so
    linear solvers (`omega`) can discharge no-overflow `% 2^w` side conditions on symbolic shifts. -/
private def saturatePowAndMulBounds : TacticM Unit := do
  let mut mvar ← getMainGoal
  let mut powBounds : Array (Expr × Nat) := #[]
  -- Collect exponents across target and hypotheses.
  let exps ← mvar.withContext do
    let mut acc ← collectPow2Exps (← instantiateMVars (← mvar.getType))
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      for e in ← collectPow2Exps (← instantiateMVars ldecl.type) do
        if !acc.any (· == e) then acc := acc.push e
    return acc
  -- For each exponent `e` with a concrete upper bound `c ≤ 64`, assert `2 ^ e ≤ 2 ^ c`.
  for e in exps do
    let ub? ← mvar.withContext do findConcreteUpperBound (← getLCtx) e
    let some c := ub? | continue
    if c > 64 then continue
    let s ← saveState
    try
      let prf ← mvar.withContext do
        let twoExpr ← mkNumeral (mkConst ``Nat) 2
        let powE ← mkAppM ``HPow.hPow #[twoExpr, e]
        let valC := 1 <<< c
        let boundC ← mkNumeral (mkConst ``Nat) valC
        let leTy ← mkAppM ``LE.le #[powE, boundC]
        let cExpr ← mkNumeral (mkConst ``Nat) c
        let hLe ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[e, cExpr])
        let gs ← Tactic.run hLe.mvarId! (evalTactic (← `(tactic| omega)))
        unless gs.isEmpty do throwError "failed"
        let hLePrf ← instantiateMVars hLe
        let hPos ← mkKernelDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit 2])
        let hPow := mkAppN (mkConst ``Nat.pow_le_pow_right) #[mkNatLit 2, hPos, e, cExpr, hLePrf]
        mkExpectedTypeHint hPow leTy
      let (_, mvar') ← (← mvar.assert (← mkFreshBinderNameForTactic `hpow) (← mvar.withContext (inferType prf)) prf).intro1P
      mvar := mvar'
      powBounds := powBounds.push (e, 1 <<< c)
    catch _ =>
      restoreState s
  -- Collect symbolic `Nat` multiplications and derive `a * b ≤ A * B` when both factors are bounded.
  let muls ← mvar.withContext do
    let mut acc ← collectNatMuls (← instantiateMVars (← mvar.getType))
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      for p in ← collectNatMuls (← instantiateMVars ldecl.type) do
        if !acc.any (fun (a', b') => p.1 == a' && p.2 == b') then acc := acc.push p
    return acc
  for (a, b) in muls do
    let bounds? ← mvar.withContext do
      let lctx ← getLCtx
      let some ubA ← findDerivedUpperBound lctx a powBounds | return none
      let some ubB ← findDerivedUpperBound lctx b powBounds | return none
      return some (ubA, ubB)
    let some (ubA, ubB) := bounds? | continue
    let s ← saveState
    try
      let prf ← mvar.withContext do
        let ubAExpr ← mkNumeral (mkConst ``Nat) ubA
        let ubBExpr ← mkNumeral (mkConst ``Nat) ubB
        let leA ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[a, ubAExpr])
        let gsA ← Tactic.run leA.mvarId! (evalTactic (← `(tactic| omega)))
        unless gsA.isEmpty do throwError "failed"
        let leB ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[b, ubBExpr])
        let gsB ← Tactic.run leB.mvarId! (evalTactic (← `(tactic| omega)))
        unless gsB.isEmpty do throwError "failed"
        let prfA ← instantiateMVars leA
        let prfB ← instantiateMVars leB
        let prod ← mkAppM ``HMul.hMul #[a, b]
        let leTy ← mkAppM ``LE.le #[prod, ← mkNumeral (mkConst ``Nat) (ubA * ubB)]
        let hMul ← mkAppM ``Nat.mul_le_mul #[prfA, prfB]
        mkExpectedTypeHint hMul leTy
      let (_, mvar') ← (← mvar.assert (← mkFreshBinderNameForTactic `hmul) (← mvar.withContext (inferType prf)) prf).intro1P
      mvar := mvar'
    catch _ =>
      restoreState s
  replaceMainGoal [mvar]

/-! ## 3. Heartbeat Caps, Goal Predicates, & `bv_arith` Tactic -/

/-- Default tight heartbeat cap (in Lean `maxHeartbeats` units) for `grind` calls inside
    `bv_solve` Tiers 3b–4b so failing `grind` searches fall through promptly to `bv_kernel`. -/
private def bvSolveGrindMaxHB : Nat := 15000

/-- Heartbeat cap for `grind` on goals containing non-linear bitwise operations (`&&&`, `|||`,
    `^^^`, etc.): large enough for congruence and wrapper-projection reduction (e.g. `match`/
    `List.getElem?` around `0#64 ||| x`) while still failing over promptly to `bv_kernel`. -/
private def bvSolveBitwiseGrindMaxHB : Nat := 15000

/-- Return `true` if `e` contains non-linear bitwise operations (`&&&`, `|||`, `^^^`,
    `extractLsb'`, `sshiftRight`, `rotateLeft`, `rotateRight`) where linear solvers are unproductive. -/
private partial def hasNonLinearBitwiseOp (e : Expr) : Bool :=
  let rec go (cur : Expr) : Bool :=
    if cur.isAppOf ``HAnd.hAnd || cur.isAppOf ``BitVec.and ||
       cur.isAppOf ``HOr.hOr || cur.isAppOf ``BitVec.or ||
       cur.isAppOf ``HXor.hXor || cur.isAppOf ``BitVec.xor ||
       cur.isAppOf ``BitVec.extractLsb' || cur.isAppOf ``BitVec.sshiftRight ||
       cur.isAppOf ``BitVec.rotateLeft || cur.isAppOf ``BitVec.rotateRight then
      true
    else
      match cur with
      | .app f x => go f || go x
      | .lam _ d b _ => go d || go b
      | .forallE _ d b _ => go d || go b
      | .letE _ t v b _ => go t || go v || go b
      | .mdata _ inner => go inner
      | .proj _ _ inner => go inner
      | _ => false
  go e

/-- Return `true` if `e` contains bitwise OR (`|||` / `BitVec.or`). -/
private partial def hasOrOp (e : Expr) : Bool :=
  let rec go (cur : Expr) : Bool :=
    if cur.isAppOf ``HOr.hOr || cur.isAppOf ``BitVec.or then
      true
    else
      match cur with
      | .app f x => go f || go x
      | .lam _ d b _ => go d || go b
      | .forallE _ d b _ => go d || go b
      | .letE _ t v b _ => go t || go v || go b
      | .mdata _ inner => go inner
      | .proj _ _ inner => go inner
      | _ => false
  go e

/-- Run `tac` with a dedicated heartbeat cap (in Lean `maxHeartbeats` units).
    Catches both ordinary tactic errors and local `maxHeartbeat` runtime exceptions,
    restores tactic state and message log, and returns `true` iff `tac` closes all goals
    cleanly with no new error messages. -/
private def tryWithHeartbeats (maxHB : Nat) (tac : TacticM Unit) : TacticM Bool := do
  let s ← saveState
  let msgs ← Core.getMessageLog
  let prevErrCount : Nat := msgs.toList.foldl (fun acc m => if m.severity == .error then acc + 1 else acc) 0
  let curr ← IO.getNumHeartbeats
  let ctx0 ← readThe Core.Context
  let outerMax := ctx0.toCold.maxHeartbeats
  let outerInit := ctx0.toCold.initHeartbeats
  if outerMax > 0 && curr - outerInit ≥ outerMax then
    return false
  let localLim := maxHB * 1000
  let rem := if outerMax == 0 then localLim else outerMax - (curr - outerInit)
  let cappedLocally := outerMax == 0 || localLim < rem
  let cap := Nat.min rem localLim
  if cap == 0 then
    return false
  let ok ←
    MonadRuntimeException.tryCatchRuntimeEx
      (do
        withOptions (fun opts => maxHeartbeats.set opts (cap / 1000)) do
          withTheReader Core.Context
            (fun ctx => { ctx with toCold := { ctx.toCold with initHeartbeats := curr, maxHeartbeats := cap } }) do
            try
              withoutRecover tac
              let curMsgs ← Core.getMessageLog
              let curErrCount : Nat := curMsgs.toList.foldl (fun acc m => if m.severity == .error then acc + 1 else acc) 0
              if curErrCount > prevErrCount then
                return false
              return (← getGoals).isEmpty
            catch _ =>
              return false)
      (fun ex => do
        restoreState s
        Core.setMessageLog msgs
        if ex.isInterrupt then
          throw ex
        if ex.isMaxHeartbeat && !cappedLocally then
          throw ex
        return false)
  if ok then
    return true
  else
    restoreState s
    Core.setMessageLog msgs
    return false

/-- Run `grind` under a tight local heartbeat cap so failing searches fall through quickly. -/
private def tryGrindCapped (maxHB : Nat := bvSolveGrindMaxHB) : TacticM Bool := do
  tryWithHeartbeats maxHB (evalTactic (← `(tactic| grind)))

/-- Snapshot the main goal's `(mvarId, target, non-impl hypothesis types)` to detect no-op passes. -/
private def snapshotMainGoal : TacticM (MVarId × Expr × Array Expr) := do
  let g ← getMainGoal
  g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    let mut hyps : Array Expr := #[]
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      hyps := hyps.push (← instantiateMVars ldecl.type)
    return (g, tgt, hyps)

/-- Return `true` iff the goal list or the single main goal's target/hypotheses changed since `snap`. -/
private def mainGoalChangedFrom (snap : MVarId × Expr × Array Expr) : TacticM Bool := do
  let gs ← getGoals
  if gs.length != 1 then return true
  let (g0, tgt0, hyps0) := snap
  let g1 := gs.head!
  if g1 == g0 then return false
  g1.withContext do
    let tgt1 ← instantiateMVars (← g1.getType)
    if tgt1 != tgt0 then return true
    let mut hyps1 : Array Expr := #[]
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      hyps1 := hyps1.push (← instantiateMVars ldecl.type)
    return hyps1 != hyps0

/-- Lower `BitVec` equalities, signed/unsigned comparisons, shifts, and concrete masks to
    `Nat`/`Int` linear arithmetic and close via `omega` / `grind`. When `grindCap?` is set,
    each internal `grind` call runs under that heartbeat cap. -/
def bvArithCore (grindCap? : Option Nat := none) : TacticM Unit := do
  evalTactic (← `(tactic| intros))
  evalTactic (← `(tactic| try simp only [bv_norm] at *))
  if (← getGoals).isEmpty then return
  let _ ← bvDisjointOrCore
  evalTactic (← `(tactic| try simp only [bv_norm] at *))
  if (← getGoals).isEmpty then return
  saturatePowAndMulBounds
  -- Lower signed/unsigned comparisons across target and hypotheses.
  evalTactic (← `(tactic|
    try simp only [
      BitVec.slt_eq_decide, BitVec.sle_eq_decide, BitVec.le_def, BitVec.lt_def,
      BitVec.saddOverflow_eq, BitVec.msb_eq_toInt,
      decide_eq_true_iff, decide_eq_false_iff_not,
      bv_norm] at *))
  if (← getGoals).isEmpty then return
  let closeOneArith : TacticM Unit := do
    let s ← saveState
    try
      evalTactic (← `(tactic| omega))
      if (← getGoals).isEmpty then return
      restoreState s
    catch _ =>
      restoreState s
    match grindCap? with
    | some cap =>
      unless ← tryGrindCapped cap do
        throwError "bv_arith: capped grind failed"
    | none =>
      evalTactic (← `(tactic| grind))
  -- Helper: finish after lowering `.toNat` / `.toInt`.
  let finishArith : TacticM Unit := do
    evalTactic (← `(tactic|
      try simp only [
        bv_norm,
        BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat,
        BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
        BitVec.toNat_not, BitVec.toInt_ofNat, BitVec.toInt_eq_toNat_cond,
        Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
        AtomSep.BV.nat_div_mod_eq_mod_div] at *))
    if (← getGoals).isEmpty then return
    -- 1. Try cheap `omega` before splitting or invoking `grind`.
    let sOm ← saveState
    try
      evalTactic (← `(tactic| omega))
      if (← getGoals).isEmpty then return
      restoreState sOm
    catch _ =>
      restoreState sOm
    -- 2. If `split` applies (e.g. `BitVec.toInt_eq_toNat_cond` `if`s), split all subgoals and
    --    try `omega` first on each branch before falling back to `grind`.
    let sSplit ← saveState
    let didSplit ←
      try
        evalTactic (← `(tactic| (first | split at * | split)))
        evalTactic (← `(tactic| repeat (any_goals (first | split at * | split))))
        pure true
      catch _ =>
        restoreState sSplit
        pure false
    if didSplit then
      let gs ← getGoals
      let mut rem : List MVarId := []
      for g in gs do
        setGoals [g]
        closeOneArith
        rem := rem ++ (← getGoals)
      setGoals rem
      if (← getGoals).isEmpty then return
      restoreState sSplit
    -- 3. No `split` applied (or split failed): run `grind` at most once (never twice).
    match grindCap? with
    | some cap =>
      unless ← tryGrindCapped cap do
        throwError "bv_arith: capped grind failed"
    | none =>
      evalTactic (← `(tactic| grind))
  -- If goal is `a = b` on `BitVec w`, try `BitVec.eq_of_toNat_eq` first, then `BitVec.eq_of_toInt_eq`.
  let mvar ← getMainGoal
  let target ← mvar.withContext do whnf (← mvar.getType)
  if let some (ty, _, _) := target.eq? then
    let tyW ← mvar.withContext (whnf ty)
    if tyW.isAppOfArity ``BitVec 1 then
      let s ← saveState
      try
        evalTactic (← `(tactic| apply BitVec.eq_of_toNat_eq))
        finishArith
        if (← getGoals).isEmpty then return
        restoreState s
      catch _ =>
        restoreState s
      let s2 ← saveState
      try
        evalTactic (← `(tactic| apply BitVec.eq_of_toInt_eq))
        finishArith
        if (← getGoals).isEmpty then return
        restoreState s2
      catch _ =>
        restoreState s2
  finishArith

elab "bv_arith" : tactic => bvArithCore

/-! ## 4. Tiered Kernel Solver (`bv_solve`) -/

/-- Return `true` if `e` contains `Arm64.evalBitfield` or `Arm64.ConditionHolds`. -/
private partial def hasEvalBitfieldOrFlags (e : Expr) : Bool :=
  let rec go (cur : Expr) : Bool :=
    if cur.isConstOf ``Arm64.evalBitfield || cur.isConstOf ``Arm64.ConditionHolds then
      true
    else
      match cur with
      | .app f x => go f || go x
      | .lam _ d b _ => go d || go b
      | .forallE _ d b _ => go d || go b
      | .letE _ t v b _ => go t || go v || go b
      | .mdata _ inner => go inner
      | .proj _ _ inner => go inner
      | _ => false
  go e

/-- Return `true` if the main goal's target or any local hypothesis contains
    `Arm64.evalBitfield` or `Arm64.ConditionHolds`. -/
private def goalHasEvalBitfieldOrFlags : TacticM Bool := do
  let mvar ← getMainGoal
  mvar.withContext do
    if hasEvalBitfieldOrFlags (← instantiateMVars (← mvar.getType)) then
      return true
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      if hasEvalBitfieldOrFlags (← instantiateMVars ldecl.type) then
        return true
    return false

/-- Run `tac` with a dedicated heartbeat cap (in Lean `maxHeartbeats` units), optionally
    logging the winning tier and elapsed wall time when `proofLib.bv.trace` is enabled. -/
private def tryTier (tierName : String) (maxHB : Nat) (tac : TacticM Unit) : TacticM Bool := do
  let startNs ← IO.monoNanosNow
  if ← tryWithHeartbeats maxHB tac then
    if proofLib.bv.trace.get (← getOptions) then
      let elapsedMs := (← IO.monoNanosNow) - startNs
      let ms := elapsedMs / 1000000
      let tenths := (elapsedMs % 1000000) / 100000
      logInfo m!"[bv_solve] closed by {tierName} in {ms}.{tenths} ms"
    return true
  return false

/-- Collect all free variable IDs occurring in `e`. -/
private def collectExprFVars (e : Expr) : Array FVarId :=
  (Lean.collectFVars {} e).fvarIds

/-- Introduce leading universal binders, `let` bindings, and non-negation implications without
    unpacking `¬P` into `P ⊢ False`. -/
private partial def introSafeForBv8Decide : TacticM Unit := do
  let mvar ← getMainGoal
  let tgt ← mvar.withContext do instantiateMVars (← mvar.getType)
  if tgt.isLet ||
      (tgt.isForall && !(tgt.isArrow && tgt.bindingBody!.isConstOf ``False) && !tgt.isAppOf ``Not) then
    let (_, mvar') ← mvar.intro1
    replaceMainGoal [mvar']
    introSafeForBv8Decide

/-- Zeta-unfold `let`-bound local declarations whose types are NOT `BitVec w` (`w ≤ 8`), leaving
    small-width `let`-bound `BitVec w` FVars abstracted. -/
private def zetaNonSmallBitVecLets (lctx : LocalContext) (e : Expr) : MetaM Expr := do
  let mut cur := e
  for _ in [:4] do
    let fvs := collectExprFVars cur
    let mut changed := false
    for fv in fvs do
      let some ldecl := lctx.find? fv | continue
      let some val := ldecl.value? | continue
      let isSmallBv ← match ← isConcreteBitVecType? ldecl.type with
        | some w => pure (decide (w ≤ 8))
        | none => pure false
      if !isSmallBv then
        let next := cur.replaceFVarId fv val
        if next != cur then
          cur := next
          changed := true
    if !changed then break
  return cur

/-- Replace a target small-`BitVec` FVar (if present) and/or its defining expression (if present)
    with `freshB`. -/
private def abstractBv8Target (e : Expr) (bFVar? : Option FVarId) (bVal? : Option Expr)
    (freshB : Expr) : Expr :=
  let e1 := match bFVar? with
    | some fv => e.replaceFVarId fv freshB
    | none => e
  match bVal? with
  | some val =>
    if val.isFVar then e1
    else e1.replace fun sub => if sub == val then some freshB else none
  | none => e1

/-- True if `nm` is an algebraic/bitwise `BitVec` operator rather than a leaf byte-producing term
    (such as `GetElem.getElem`, `List.getD`, or a user function). -/
private def isPureBvOpHead (nm : Name) : Bool :=
  nm == ``HAdd.hAdd || nm == ``HSub.hSub || nm == ``HMul.hMul || nm == ``HDiv.hDiv ||
  nm == ``HMod.hMod || nm == ``HAnd.hAnd || nm == ``HOr.hOr || nm == ``HXor.hXor ||
  nm == ``HShiftLeft.hShiftLeft || nm == ``HShiftRight.hShiftRight ||
  nm == ``Complement.complement || nm == ``Neg.neg ||
  nm == ``BitVec.add || nm == ``BitVec.sub || nm == ``BitVec.mul || nm == ``BitVec.udiv ||
  nm == ``BitVec.umod || nm == ``BitVec.and || nm == ``BitVec.or || nm == ``BitVec.xor ||
  nm == ``BitVec.not || nm == ``BitVec.neg || nm == ``BitVec.ofNat || nm == ``BitVec.ofInt ||
  nm == ``OfNat.ofNat || nm == ``BitVec.setWidth || nm == ``BitVec.zeroExtend ||
  nm == ``BitVec.signExtend || nm == ``BitVec.truncate || nm == ``BitVec.extractLsb'

/-- Collect candidate non-FVar small-`BitVec` (`w ≤ 8`) leaf subterms containing FVars (e.g.
    `inBytes[h0.pos + 1]`) so `tryBv8DecideCore` can abstract a single byte expression directly. -/
private partial def findBv8SubtermCandidates (e : Expr) : MetaM (Array (Expr × Expr)) := do
  let mut out : Array (Expr × Expr) := #[]
  let rec go (cur : Expr) (acc : Array (Expr × Expr)) : MetaM (Array (Expr × Expr)) := do
    if acc.size ≥ 4 then return acc
    let c := cur.cleanupAnnotations
    if !c.hasFVar || c.hasLooseBVars then return acc
    if !c.isFVar then
      let headPure := match c.getAppFn.constName? with
        | some nm => isPureBvOpHead nm
        | none => false
      if !headPure then
        try
          let ty ← inferType c
          if let some w ← isConcreteBitVecType? ty then
            if w ≤ 8 then
              if acc.any (fun (prev, _) => prev == c) then
                return acc
              return acc.push (c, ty)
        catch _ => Pure.pure ()
    match c with
    | .app f a =>
      let acc ← go f acc
      go a acc
    | .proj _ _ b => go b acc
    | _ => return acc
  go e out

/-- Attempt to close `mvar` (with target `tgt` and zeta-expanded target `tgtZ`) by abstracting
    `(bExpr, bTy, bFVar?, bVal?)` into a fresh `BitVec w` (`w ≤ 8`) variable in an empty local
    context and running `decide +kernel`. -/
private def tryCloseSingleBv8Candidate (mvar : MVarId) (tgt tgtZ : Expr)
    (bExpr bTy : Expr) (bFVar? : Option FVarId) (bVal? : Option Expr) : TacticM Bool := do
  let lctx ← getLCtx
  let closedAndHyps? ← withLocalDeclD `b bTy fun freshB => do
    let tgtA := abstractBv8Target tgtZ bFVar? bVal? freshB
    let tgtAFVs := collectExprFVars tgtA
    if tgtAFVs.any (· != freshB.fvarId!) then
      return none
    if (← synthInstance? (← mkAppM ``Decidable #[tgtA])).isNone then
      return none
    let mut hypFVars : Array FVarId := #[]
    let mut hypTypesA : Array Expr := #[]
    for ldecl in lctx do
      if ldecl.isImplementationDetail || ldecl.isLet then continue
      if bFVar? == some ldecl.fvarId then continue
      if hypFVars.size ≥ 16 then break
      let hty ← instantiateMVars ldecl.type
      if hty.hasMVar then continue
      if !(← Meta.isProp hty) then continue
      let htyZ ← zetaNonSmallBitVecLets lctx hty
      let htyA := abstractBv8Target htyZ bFVar? bVal? freshB
      let hfvs := collectExprFVars htyA
      if !hfvs.isEmpty && hfvs.all (· == freshB.fvarId!) then
        if (← synthInstance? (← mkAppM ``Decidable #[htyA])).isSome then
          hypFVars := hypFVars.push ldecl.fvarId
          hypTypesA := hypTypesA.push htyA
    let mut body := tgtA
    for i in [0:hypTypesA.size] do
      let idx := hypTypesA.size - 1 - i
      body := mkForall `_ .default hypTypesA[idx]! body
    let closedProp ← mkForallFVars #[freshB] body
    if closedProp.hasFVar || closedProp.hasMVar then
      return none
    return some (closedProp, hypFVars)
  let some (closedProp, hypFVars) := closedAndHyps? | return false
  let s ← saveState
  try
    let auxPrf ← Meta.withLCtx {} {} do
      let auxMv ← mkFreshExprSyntheticOpaqueMVar closedProp
      let rem ← Tactic.run auxMv.mvarId! do
        evalTactic (← `(tactic| simp only [AtomSep.BV.forall_bitVec_iff_fin]))
        evalTactic (← `(tactic| decide +kernel))
      unless rem.isEmpty do throwError "bv8_decide: decide +kernel failed"
      instantiateMVars auxMv
    let prf := mkAppN auxPrf (#[bExpr] ++ hypFVars.map mkFVar)
    unless ← isDefEq (← inferType prf) tgt do
      restoreState s
      return false
    mvar.assign prf
    return true
  catch _ =>
    restoreState s
    return false

/-- Fast 1-variable `BitVec w` (`w ≤ 8`, ≤ 256 states) exhaustive `decide +kernel` closer.
    Works inside arbitrary crowded proof contexts (including spatial hypotheses and `let`-bound
    `BitVec w` declarations such as `let b := bs[i]`, or direct byte-indexing subterms) by
    proving `∀ b : BitVec w, H₁ b → ... → target b` in an empty local context over ONLY the
    decidable pure hypotheses whose free variables reduce to `{b}`. -/
private def tryBv8DecideCore : TacticM Unit := do
  introSafeForBv8Decide
  if (← getGoals).isEmpty then return
  let mvar ← getMainGoal
  let closed ← mvar.withContext do
    let lctx ← getLCtx
    let tgt ← instantiateMVars (← mvar.getType)
    if tgt.hasMVar then throwError "bv8_decide: target has metavariables"
    let tgtZ ← zetaNonSmallBitVecLets lctx tgt
    let tgtFVars := collectExprFVars tgtZ
    let mut bvVar? : Option (FVarId × Expr × Option Expr) := none
    let mut hasOtherVar := false
    for fv in tgtFVars do
      let some ldecl := lctx.find? fv | hasOtherVar := true; break
      if ← Meta.isProp ldecl.type then
        hasOtherVar := true; break
      if let some w ← isConcreteBitVecType? ldecl.type then
        if w ≤ 8 then
          match bvVar? with
          | none => bvVar? := some (fv, ldecl.type, ldecl.value?)
          | some _ => hasOtherVar := true; break
        else
          hasOtherVar := true; break
      else
        hasOtherVar := true; break
    -- Path 1: single `BitVec w` (`w ≤ 8`) FVar (plain or `let`-bound) in target.
    if !hasOtherVar then
      if let some (bFVar, bTy, bVal?) := bvVar? then
        if ← tryCloseSingleBv8Candidate mvar tgt tgtZ (mkFVar bFVar) bTy (some bFVar) bVal? then
          return true
        throwError "bv8_decide: decide +kernel failed"
      else
        -- Zero-FVar target (e.g. `False`): try small `BitVec` variables (including `let`s) in `lctx`.
        let mut cands : Array (FVarId × Expr × Option Expr) := #[]
        for ldecl in lctx do
          if ldecl.isImplementationDetail then continue
          if let some w ← isConcreteBitVecType? ldecl.type then
            if w ≤ 8 then cands := cands.push (ldecl.fvarId, ldecl.type, ldecl.value?)
        for (bFVar, bTy, bVal?) in cands.reverse.extract 0 4 do
          if ← tryCloseSingleBv8Candidate mvar tgt tgtZ (mkFVar bFVar) bTy (some bFVar) bVal? then
            return true
        throwError "bv8_decide: no small BitVec variable closed target"
    -- Path 2: target mentions the RHS of a `let`-bound `BitVec w` (`w ≤ 8`) decl, or directly
    -- mentions a unique byte-valued subterm (e.g. `bs[i]`).
    let mut triedExprs : Array Expr := #[]
    for ldecl in lctx do
      if ldecl.isImplementationDetail then continue
      let some val := ldecl.value? | continue
      if val.isFVar then continue
      if let some w ← isConcreteBitVecType? ldecl.type then
        if w ≤ 8 then
          if (tgtZ.find? (· == val)).isSome then
            triedExprs := triedExprs.push val
            if ← tryCloseSingleBv8Candidate mvar tgt tgtZ (mkFVar ldecl.fvarId) ldecl.type
                (some ldecl.fvarId) (some val) then
              return true
    let subCands ← findBv8SubtermCandidates tgtZ
    for (subExpr, subTy) in subCands do
      if triedExprs.any (· == subExpr) then continue
      if ← tryCloseSingleBv8Candidate mvar tgt tgtZ subExpr subTy none (some subExpr) then
        return true
    return false
  unless closed do
    throwError "bv8_decide: could not abstract target to a single small BitVec variable"
  setGoals []

/-- Prune the main goal's local context to FVars reachable from the goal and relevant compact
    non-spatial `Prop` hypotheses, recording whether any `Prop` hypothesis was dropped. -/
private def pruneMainGoalForBvSolve (didPruneRef : IO.Ref Bool) (maxHyps : Nat := 32) :
    TacticM Unit := do
  let g ← getMainGoal
  let (g', didDropProp) ← Addr.pruneRelevantBvContext g (maxHyps := maxHyps)
  if didDropProp then
    didPruneRef.set true
  if g' != g then
    replaceMainGoal [g']

/-- Strip spatial/program/VDec hypotheses from the main goal while keeping ALL pure `Prop`
    hypotheses (no 32-hyp cap), used by the full-context fallback tiers. -/
private def pruneSpatialOnlyMainGoal : TacticM Unit := do
  let g ← getMainGoal
  let g' ← Addr.pruneSpatialOnlyContext g
  if g' != g then
    replaceMainGoal [g']

/-- Fast `BitVec`-safe replacement for `first | rfl | trivial | assumption`:
    checks `tryFastRflGoal?`, `tryCloseBvAffineEq?`, `True.intro`, and `with_reducible assumption`
    without ever invoking default-transparency `rfl` (directly or through `trivial`). -/
private def tryFastTrivialMain? : TacticM Bool := do
  if (← getGoals).isEmpty then return true
  if ← Addr.tryFastRflGoal? then return true
  let g ← getMainGoal
  if ← Addr.tryCloseBvAffineEq? g then
    replaceMainGoal []
    return true
  let s ← saveState
  try
    evalTactic (← `(tactic| first | apply True.intro | (with_reducible assumption)))
    if (← getGoals).isEmpty then return true
    restoreState s
  catch _ =>
    restoreState s
  return false

/-- Tiered purely-kernel `BitVec` solver (`[propext, Classical.choice, Quot.sound]` only):
    - **Tier 0** (10k hb): `BitVec`-safe `rfl` (`tryFastRfl?`) / closed ground `decide +kernel`.
    - **Tier 0b** (10k hb): `< 1 ms` zero-`LCtx` reflective affine `BitVec w` equality
      (`Addr.tryCloseBvAffineEq?`).
    - **Tier 1** (30k hb): domain normalizer (`bv_norm`) on pruned context.
    - **Tier 2** (80k hb): width-independent bitwise extensionality (`bv_bits`, skips arithmetic).
    - **Tier 3a** (20k hb): context-pruned `bv_addr` (skipping raw bitwise goals; isolated so
      exhausting its local cap always falls through cleanly to Tier 3b).
    - **Tier 3b** (60k hb): context-pruned `bv_omega` / `grind` (skipping `bv_omega` on raw
      bitwise goals), with full-context fallback only when pruning dropped hypotheses.
    - **Tier 4** (80k hb): context-pruned hybrid `bv_norm` + `bv_disjoint_or` + `bv_arith` /
      `bv_normalize` / `grind`, with full-context fallback only when pruning dropped hypotheses.
      When `useSat := true` and `proofLib.bv.useKernelSat := true`, non-linear bitwise goals
      defer `bv_arith` / `grind` / `bv_bits` past Tier 5 (`bv_kernel`) and Tier 6 (`bv_smt`).
    - **Tier 5** (250k hb, when `useSat := true` and `proofLib.bv.useKernelSat := true`):
      direct proof-term AIG + trimmed-LRAT kernel reconstructor (`bv_kernel`).
    - **Tier 6** (250k hb, when `useSat := true` and `proofLib.bv.useSmt := true`):
      proof-producing `QF_UFBVLIA` SMT solver + zero-TCB importer (`bv_smt`).
    - **Post-Tier-6 fallback**: entered only when Tier 4 deferred a bitwise goal to `bv_kernel`
      and both Tier 5 and Tier 6 failed; runs the deferred Tier 4 `bv_arith | grind | bv_bits`
      passes (pruned, then full-pure if pruning dropped hypotheses). -/
def bvSolveCore (useSat : Bool := true) : TacticM Unit := do
  -- Tier 0: `BitVec`-safe `rfl`, or `decide +kernel` only when truly closed ground
  if ← tryTier "Tier 0 (ground)" 10000 (do
      if ← Addr.tryFastRflGoal? then return
      let mvar ← getMainGoal
      let tgt ← mvar.withContext do instantiateMVars (← mvar.getType)
      if !tgt.isForall && !tgt.hasFVar then
        evalTactic (← `(tactic| decide +kernel))
      else
        throwError "not ground/rfl") then
    return
  -- Tier 0b: `< 1 ms` zero-`LCtx` reflective affine `BitVec w` equality (`b + c1 + c2 = b + c3`)
  if ← tryTier "Tier 0b (bv_affine)" 10000 (do
      let mvar ← getMainGoal
      let tgt ← mvar.withContext do instantiateMVars (← mvar.getType)
      if tgt.isForall then
        evalTactic (← `(tactic| intros))
        if (← getGoals).isEmpty then return
        if ← Addr.tryFastRflGoal? then return
      let g ← getMainGoal
      if ← Addr.tryCloseBvAffineEq? g then
        setGoals []
      else
        throwError "not affine") then
    return
  let didPruneRef ← IO.mkRef false
  -- Tier 1: curated domain normalization on context-pruned goal
  if ← tryTier "Tier 1 (bv_norm)" 30000 (do
      evalTactic (← `(tactic| intros))
      if (← getGoals).isEmpty then return
      pruneMainGoalForBvSolve didPruneRef
      bvNormCore
      if (← getGoals).isEmpty then return
      if ← tryFastTrivialMain? then return
      throwError "Tier 1 did not close goal") then
    return
  -- Tier 1b: fast 1-variable `BitVec w` (`w ≤ 8`, ≤ 256 states) exhaustive `decide +kernel`
  if ← tryTier "Tier 1b (bv8 decide)" 30000 tryBv8DecideCore then
    return
  -- Tier 1c: fast disjoint-OR (`|||` → `+` via `omega`-only probe) + `with_reducible bv_omega`
  -- before `bv_bits` / `grind`, so shifted-tag goals never burn time in failing `grind`.
  if ← tryTier "Tier 1c (disjoint-OR bv_omega)" 20000 (do
      evalTactic (← `(tactic| intros))
      if (← getGoals).isEmpty then return
      pruneMainGoalForBvSolve didPruneRef
      let tgt ← (← getMainGoal).withContext do instantiateMVars (← (← getMainGoal).getType)
      unless hasOrOp tgt do
        throwError "no bitwise OR"
      let disjChanged ← bvDisjointOrCore (fastOnly := true)
      unless disjChanged do
        throwError "no fast disjoint OR"
      evalTactic (← `(tactic| try simp only [bv_norm] at *))
      if (← getGoals).isEmpty then return
      if ← Addr.tryFastRflGoal? then return
      let tgtAfter ← (← getMainGoal).withContext do instantiateMVars (← (← getMainGoal).getType)
      if !hasNonLinearBitwiseOp tgtAfter then
        evalTactic (← `(tactic| with_reducible bv_omega))
      else
        evalTactic (← `(tactic| try apply BitVec.eq_of_toNat_eq))
        evalTactic (← `(tactic|
          try simp only [
            bv_norm, BitVec.lt_def, BitVec.le_def,
            BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat,
            BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
            Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq] at *))
        if (← getGoals).isEmpty then return
        let tgtLowered ← (← getMainGoal).withContext do instantiateMVars (← (← getMainGoal).getType)
        if hasNonLinearBitwiseOp tgtLowered then
          throwError "still bitwise after concrete-mask toNat lowering"
        evalTactic (← `(tactic| omega))) then
    return
  -- Tier 2: width-independent bitwise extensionality & small-width kernel decide
  if ← tryTier "Tier 2 (bv_bits)" 80000 bvBitsCore then
    return
  -- Tier 3a: context-pruned `bv_addr` (isolated cap so local cap hit falls through to Tier 3b)
  if ← tryTier "Tier 3a (bv_addr)" 20000 (do
      evalTactic (← `(tactic| intros))
      if (← getGoals).isEmpty then return
      if ← goalHasEvalBitfieldOrFlags then
        evalTactic (← `(tactic| try simp only [AtomSep.BV.bvEvalBitfieldSimproc, bv_norm] at *))
        if (← getGoals).isEmpty then return
      let tgt ← (← getMainGoal).withContext do instantiateMVars (← (← getMainGoal).getType)
      if hasNonLinearBitwiseOp tgt then
        throwError "skip bv_addr on bitwise goal"
      else
        evalTactic (← `(tactic| bv_addr))) then
    return
  let canUseKernelSat := useSat && proofLib.bv.useKernelSat.get (← getOptions)
  let tier4DeferredRef ← IO.mkRef false
  -- Tier 3b (pruned): fast `bv_omega` / tightly-capped `grind` over pruned goal
  -- (disjoint-OR + `bv_omega` already ran in Tier 1c with `fastOnly := true`).
  if ← tryTier "Tier 3b (pruned bv_omega/grind)" 60000 (do
      evalTactic (← `(tactic| intros))
      if (← getGoals).isEmpty then return
      pruneMainGoalForBvSolve didPruneRef
      if ← goalHasEvalBitfieldOrFlags then
        evalTactic (← `(tactic| try simp only [AtomSep.BV.bvEvalBitfieldSimproc, bv_norm] at *))
        if (← getGoals).isEmpty then return
      let tgt ← (← getMainGoal).withContext do instantiateMVars (← (← getMainGoal).getType)
      if hasNonLinearBitwiseOp tgt then
        unless ← tryGrindCapped bvSolveBitwiseGrindMaxHB do
          throwError "Tier 3b capped grind failed"
      else
        let sOm ← saveState
        try
          evalTactic (← `(tactic| bv_omega))
          if (← getGoals).isEmpty then return
          restoreState sOm
        catch _ =>
          restoreState sOm
        unless ← tryGrindCapped do
          throwError "Tier 3b capped grind failed") then
    return
  -- Tier 4a (pruned): hybrid normalization + disjoint-OR + bv_arith / capped grind / bv_bits
  if ← tryTier "Tier 4 (pruned hybrid)" 80000 (do
      evalTactic (← `(tactic| intros))
      if (← getGoals).isEmpty then return
      pruneMainGoalForBvSolve didPruneRef
      let snap0 ← snapshotMainGoal
      evalTactic (← `(tactic| try simp only [bv_norm] at *))
      if (← getGoals).isEmpty then return
      let disjChanged ← bvDisjointOrCore (fastOnly := canUseKernelSat)
      evalTactic (← `(tactic| try simp only [bv_norm] at *))
      if (← getGoals).isEmpty then return
      if ← Addr.tryFastRflGoal? then return
      let changed ← mainGoalChangedFrom snap0
      let tgt ← (← getMainGoal).withContext do instantiateMVars (← (← getMainGoal).getType)
      let isBitwise := hasNonLinearBitwiseOp tgt
      if isBitwise && canUseKernelSat then
        tier4DeferredRef.set true
      if disjChanged && !isBitwise then
        if ← tryWithHeartbeats 25000 (evalTactic (← `(tactic| with_reducible bv_omega))) then
          return
      if !isBitwise then
        if ← tryWithHeartbeats 50000 (bvArithCore (grindCap? := some bvSolveGrindMaxHB)) then
          return
      if changed && (!isBitwise || !canUseKernelSat) then
        if ← tryGrindCapped (if isBitwise then bvSolveBitwiseGrindMaxHB else bvSolveGrindMaxHB) then
          return
      if changed then
        unless ← tryWithHeartbeats 5000 bvBitsCore do
          throwError "Tier 4a bv_bits failed"
      else
        throwError "Tier 4a did not close goal") then
    return
  -- Tier 4b (pruned): fallback with built-in `bv_normalize` pre-pass (purely kernel, zero `ofReduceBool`)
  if ← tryTier "Tier 4b (pruned bv_normalize+hybrid)" 40000 (do
      evalTactic (← `(tactic| intros))
      if (← getGoals).isEmpty then return
      pruneMainGoalForBvSolve didPruneRef
      let snap0 ← snapshotMainGoal
      evalTactic (← `(tactic| try bv_normalize))
      if (← getGoals).isEmpty then return
      if ← Addr.tryFastRflGoal? then return
      unless ← mainGoalChangedFrom snap0 do
        throwError "Tier 4b bv_normalize no-op"
      let tgt ← (← getMainGoal).withContext do instantiateMVars (← (← getMainGoal).getType)
      let isBitwise := hasNonLinearBitwiseOp tgt
      if isBitwise && canUseKernelSat then
        tier4DeferredRef.set true
      if !isBitwise then
        if ← tryWithHeartbeats 25000 (bvArithCore (grindCap? := some bvSolveGrindMaxHB)) then
          return
      if !isBitwise || !canUseKernelSat then
        if ← tryGrindCapped (if isBitwise then bvSolveBitwiseGrindMaxHB else bvSolveGrindMaxHB) then
          return
        unless ← tryWithHeartbeats 5000 bvBitsCore do
          throwError "Tier 4b bv_bits failed"
      else
        throwError "Tier 4b deferred bitwise goal to bv_kernel") then
    return
  -- Full-pure-context fallbacks when pruning dropped at least one non-spatial `Prop` hypothesis
  -- (still strips spatial/program/VDec hypotheses so `bv_omega` and `grind` never walk them).
  if ← didPruneRef.get then
    if ← tryTier "Tier 3b (full pure grind/bv_omega)" 60000 (do
        evalTactic (← `(tactic| intros))
        if (← getGoals).isEmpty then return
        pruneSpatialOnlyMainGoal
        if ← goalHasEvalBitfieldOrFlags then
          evalTactic (← `(tactic| try simp only [AtomSep.BV.bvEvalBitfieldSimproc, bv_norm] at *))
          if (← getGoals).isEmpty then return
        let tgt ← (← getMainGoal).withContext do instantiateMVars (← (← getMainGoal).getType)
        if hasOrOp tgt then
          let sDisj ← saveState
          let disjChanged ← bvDisjointOrCore (fastOnly := true)
          if disjChanged then
            evalTactic (← `(tactic| try simp only [bv_norm] at *))
            if (← getGoals).isEmpty then return
            if ← Addr.tryFastRflGoal? then return
            let tgtAfter ← (← getMainGoal).withContext do instantiateMVars (← (← getMainGoal).getType)
            if !hasNonLinearBitwiseOp tgtAfter then
              if ← tryWithHeartbeats 25000 (evalTactic (← `(tactic| with_reducible bv_omega))) then
                return
          restoreState sDisj
        if hasNonLinearBitwiseOp tgt then
          unless ← tryGrindCapped bvSolveBitwiseGrindMaxHB do
            throwError "Tier 3b full-pure capped grind failed"
        else
          if ← tryGrindCapped then
            return
          evalTactic (← `(tactic| bv_omega))) then
      return
    if ← tryTier "Tier 4 (full pure hybrid)" 80000 (do
        evalTactic (← `(tactic| intros))
        if (← getGoals).isEmpty then return
        pruneSpatialOnlyMainGoal
        let snap0 ← snapshotMainGoal
        evalTactic (← `(tactic| try simp only [bv_norm] at *))
        if (← getGoals).isEmpty then return
        let disjChanged ← bvDisjointOrCore (fastOnly := canUseKernelSat)
        evalTactic (← `(tactic| try simp only [bv_norm] at *))
        if (← getGoals).isEmpty then return
        if ← tryFastTrivialMain? then return
        let changed ← mainGoalChangedFrom snap0
        let tgt ← (← getMainGoal).withContext do instantiateMVars (← (← getMainGoal).getType)
        let isBitwise := hasNonLinearBitwiseOp tgt
        if isBitwise && canUseKernelSat then
          tier4DeferredRef.set true
        if disjChanged && !isBitwise then
          if ← tryWithHeartbeats 25000 (evalTactic (← `(tactic| with_reducible bv_omega))) then
            return
        if !isBitwise then
          if ← tryWithHeartbeats 50000 (bvArithCore (grindCap? := some bvSolveGrindMaxHB)) then
            return
        if changed && (!isBitwise || !canUseKernelSat) then
          if ← tryGrindCapped (if isBitwise then bvSolveBitwiseGrindMaxHB else bvSolveGrindMaxHB) then
            return
        if changed then
          unless ← tryWithHeartbeats 5000 bvBitsCore do
            throwError "Tier 4a full-pure bv_bits failed"
        else
          throwError "Tier 4a full-pure did not close goal") then
      return
    if ← tryTier "Tier 4b (full pure bv_normalize+hybrid)" 40000 (do
        evalTactic (← `(tactic| intros))
        if (← getGoals).isEmpty then return
        pruneSpatialOnlyMainGoal
        let snap0 ← snapshotMainGoal
        evalTactic (← `(tactic| try bv_normalize))
        if (← getGoals).isEmpty then return
        if ← Addr.tryFastRflGoal? then return
        unless ← mainGoalChangedFrom snap0 do
          throwError "Tier 4b full-pure bv_normalize no-op"
        let tgt ← (← getMainGoal).withContext do instantiateMVars (← (← getMainGoal).getType)
        let isBitwise := hasNonLinearBitwiseOp tgt
        if isBitwise && canUseKernelSat then
          tier4DeferredRef.set true
        if !isBitwise then
          if ← tryWithHeartbeats 25000 (bvArithCore (grindCap? := some bvSolveGrindMaxHB)) then
            return
        if !isBitwise || !canUseKernelSat then
          if ← tryGrindCapped (if isBitwise then bvSolveBitwiseGrindMaxHB else bvSolveGrindMaxHB) then
            return
          unless ← tryWithHeartbeats 5000 bvBitsCore do
            throwError "Tier 4b full-pure bv_bits failed"
        else
          throwError "Tier 4b full-pure deferred bitwise goal to bv_kernel") then
      return
  -- Tier 5: direct proof-term AIG + trimmed-LRAT kernel reconstructor (`bv_kernel`)
  if canUseKernelSat then
    if ← tryTier "Tier 5 (bv_kernel)" 250000 (do
        let g ← getMainGoal
        ProofLib.BV.KernelSat.Meta.bvKernelGoal g (useNormalize := true)
        setGoals []) then
      return
  -- Tier 6: proof-producing custom BV+LIA+EUF SMT solver + zero-TCB importer (`bv_smt`)
  let useSmtOpt := useSat && proofLib.bv.useSmt.get (← getOptions)
  if useSmtOpt then
    if ← tryTier "Tier 6 (bv_smt)" 250000 (do
        let g ← getMainGoal
        ProofLib.BV.BvSmt.bvSmtGoal g (timeoutMsOverride? := some 2000)
        setGoals []) then
      return
  -- Post-Tier-6 fallback: entered only when Tier 4a/4b deferred a bitwise goal to `bv_kernel`
  -- (`isBitwise && canUseKernelSat`) and both Tier 5 (`bv_kernel`) and Tier 6 (`bv_smt`)
  -- failed (e.g. mixed `Nat`/`BitVec`/`ConditionHolds`/non-bitblastable goals).
  if ← tier4DeferredRef.get then
    let runDeferredTier4 (fullPure : Bool) : TacticM Bool := do
      let mode := if fullPure then "full pure" else "pruned"
      let prepContext : TacticM Unit :=
        if fullPure then pruneSpatialOnlyMainGoal else pruneMainGoalForBvSolve didPruneRef
      if ← tryTier s!"Tier 4 (post-SAT {mode} hybrid)" 120000 (do
          evalTactic (← `(tactic| intros))
          if (← getGoals).isEmpty then return
          prepContext
          evalTactic (← `(tactic| try simp only [bv_norm] at *))
          if (← getGoals).isEmpty then return
          let disjChanged ← bvDisjointOrCore
          evalTactic (← `(tactic| try simp only [bv_norm] at *))
          if (← getGoals).isEmpty then return
          if ← tryFastTrivialMain? then return
          if disjChanged then
            if ← tryWithHeartbeats 25000 (evalTactic (← `(tactic| with_reducible bv_omega))) then
              return
          if ← tryWithHeartbeats 45000 (bvArithCore (grindCap? := some 30000)) then
            return
          if ← tryWithHeartbeats 50000 (evalTactic (← `(tactic| grind))) then
            return
          unless ← tryWithHeartbeats 15000 bvBitsCore do
            throwError "Tier 4a post-SAT deferred hybrid failed") then
        return true
      if ← tryTier s!"Tier 4b (post-SAT {mode} bv_normalize+hybrid)" 90000 (do
          evalTactic (← `(tactic| intros))
          if (← getGoals).isEmpty then return
          prepContext
          let snap0 ← snapshotMainGoal
          evalTactic (← `(tactic| try bv_normalize))
          if (← getGoals).isEmpty then return
          if ← Addr.tryFastRflGoal? then return
          unless ← mainGoalChangedFrom snap0 do
            throwError "Tier 4b post-SAT bv_normalize no-op"
          if ← tryWithHeartbeats 30000 (bvArithCore (grindCap? := some 20000)) then
            return
          if ← tryWithHeartbeats 40000 (evalTactic (← `(tactic| grind))) then
            return
          unless ← tryWithHeartbeats 15000 bvBitsCore do
            throwError "Tier 4b post-SAT deferred hybrid failed") then
        return true
      return false
    if ← runDeferredTier4 (fullPure := false) then
      return
    if ← didPruneRef.get then
      if ← runDeferredTier4 (fullPure := true) then
        return
  if useSmtOpt then
    throwError "bv_solve: all kernel tiers (0–6) failed to close the goal"
  throwError "bv_solve: all kernel tiers (0–5) failed to close the goal"

/-- Tiered purely-kernel `BitVec` solver (`[propext, Classical.choice, Quot.sound]` only). -/
elab "bv_solve" : tactic => bvSolveCore (useSat := true)

/-- Fast purely-in-Lean variant of `bv_solve` (Tiers 0–4 only, never invokes `bv_kernel`). -/
elab "bv_solve_fast" : tactic => bvSolveCore (useSat := false)

end AtomSep.BV

end
