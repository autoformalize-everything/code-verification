/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public meta import Lean.Meta.Sym.Grind
public import ProofLib.Core.V5.MidProg.Rules
public import ProofLib.Core.V5.CorePureEval

/-!
# Persistent `Sym.Grind` Verification Engine for ProofLib V5 (`ProofLib.Core.V5.SymGrind`)

- **Layer / Role**: ISA-agnostic V5 tactic foundation (`prooflib-core`, `Role::Proof`, zero target-ISA
  imports, zero extra axioms).
- **Design**:
  Carries a live Lean `v4.36.0` `Lean.Meta.Grind.Goal` E-graph across V5 Tier-0 (`MidProg`) and
  Tier-1 (`BufReaches`) symbolic execution loops:
  1. **Silent dead-branch pruning**: `v5GrindSync` + `v5GrindCheckInconsistent` internalizes new
     hypotheses incrementally via `Grind.processHypotheses` and closes inconsistent branches without
     emitting subgoals.
  2. **Contextual side-condition discharge**: `v5GrindDischarge?` proves `Prop` obligations (branch
     conditions, `BitVec` address equalities, slice/`BufCell` bounds, `bs.length = w.bytes`,
     measure decreases `m' < m`) against the already-internalized E-graph, with lightweight V5
     `evalCmpPred` / `BitVec` normalization.
  3. **E-graph pointer-offset resolution**: `v5ResolveAddrOffset?` decomposes both syntactic
     (`base + 4#64`, `base + offBv`) and E-graph-equivalent (`h.ctrl + (posRaw &&& mask)`,
     hypothesis-aliased pointers) addresses into `(off : Nat, addr = base + BitVec.ofNat 64 off)`.
-/

set_option autoImplicit false

namespace ProofLib.Core.V5

open ProofLib.V4

public section

/-! ## 1. Pointer-Offset & Branch-Split Kernel Helper Lemmas -/

theorem bv64_add_ofNat_toNat (base off : BitVec 64) :
    base + off = base + BitVec.ofNat 64 off.toNat := by
  simp [BitVec.ofNat_toNat]

theorem bv64_eq_add_sub_toNat (base addr : BitVec 64) :
    addr = base + BitVec.ofNat 64 (addr - base).toNat := by
  rw [← bv64_add_ofNat_toNat, BitVec.add_comm, BitVec.sub_add_cancel]

theorem bv64_add_zero_ofNat (base : BitVec 64) :
    base = base + BitVec.ofNat 64 0 := by
  simp

theorem bv64_eq_add_zero_of_eq {base addr : BitVec 64} (h : addr = base) :
    addr = base + BitVec.ofNat 64 0 := by
  rw [h]; simp

theorem bv64_add_eq_of_base_eq {base base' : BitVec 64} (off : BitVec 64) (h : base' = base) :
    base' + off = base + BitVec.ofNat 64 off.toNat := by
  rw [h]; simp [BitVec.ofNat_toNat]

theorem bv64_add_ofNat_eq_of_base_eq {base base' : BitVec 64} (off : Nat) (h : base' = base) :
    base' + BitVec.ofNat 64 off = base + BitVec.ofNat 64 off := by
  rw [h]

theorem bv64_add_lit_eq_of_base_eq {base base' : BitVec 64} {off : Nat} {lit : BitVec 64}
    (hBase : base' = base) (hLit : lit = BitVec.ofNat 64 off) :
    base' + lit = base + BitVec.ofNat 64 off := by
  rw [hBase, hLit]

theorem ite_bool_split_prop {c : Bool} {t e : Prop}
    (ht : c = true → t) (hf : c = false → e) :
    (if c = true then t else e) := by
  cases hc : c with
  | true => simp [ht hc]
  | false => simp [hf hc]

theorem entails_ite_bool_split {Prop_ : Type} {L : AtomSep.IPM.IpmLogic Prop_}
    {P T E : Prop_} {c : Bool}
    (ht : c = true → L.Entails P T) (hf : c = false → L.Entails P E) :
    L.Entails P (if c = true then T else E) := by
  cases hc : c with
  | true => simpa [hc] using ht hc
  | false => simpa [hc] using hf hc

theorem bv64_toNat_and_le_right (a b : BitVec 64) : (a &&& b).toNat ≤ b.toNat := by
  rw [BitVec.toNat_and]; exact Nat.and_le_right

theorem bv64_toNat_and_le_left (a b : BitVec 64) : (a &&& b).toNat ≤ a.toNat := by
  rw [BitVec.toNat_and]; exact Nat.and_le_left

end

/-! ## 2. Persistent `Sym.Grind.Goal` MetaM / GrindM Utilities -/

public meta section

open Lean Meta Elab Tactic
open Lean.Meta.Grind (GrindM)

/-- Quiet, non-reverting `Grind.Config` tailored for persistent symbolic execution. -/
def v5GrindConfig : Grind.Config :=
  { verbose := false, revert := false, clean := false, splits := 4, ematch := 8 }

/-- Run a `Grind.GrindM` computation inside `MetaM` with `v5GrindConfig`. -/
def withV5Grind {α : Type} (x : GrindM α) : MetaM α := do
  let params ← Grind.mkDefaultParams v5GrindConfig
  Grind.GrindM.run x params

/-- Check whether `mvarId`'s local context monotonically extends `prev`'s local context without
    holes so `Grind.processHypotheses` can incrementally reuse `prev`'s E-graph. -/
def canExtendGrindGoal (prev : Grind.Goal) (mvarId : MVarId) : MetaM Bool := do
  if ← prev.mvarId.isAssigned then return false
  let prevDecl ← prev.mvarId.getDecl
  let curDecl ← mvarId.getDecl
  if curDecl.lctx.numIndices < prevDecl.lctx.numIndices then return false
  if curDecl.lctx.decls.size < prevDecl.lctx.decls.size then return false
  -- Verify no holes were introduced after `prev.nextDeclIdx` and prefix indices still match.
  let mut ok := true
  for i in [prev.nextDeclIdx : curDecl.lctx.decls.size] do
    if curDecl.lctx.decls[i]!.isNone then
      ok := false
      break
  if !ok then return false
  -- Verify the last declaration before `prev.nextDeclIdx` (if any) still has the same `fvarId`.
  if prev.nextDeclIdx > 0 && prev.nextDeclIdx ≤ prevDecl.lctx.decls.size then
    let idx := prev.nextDeclIdx - 1
    match prevDecl.lctx.decls[idx]?, curDecl.lctx.decls[idx]? with
    | some (some d1), some (some d2) => return d1.fvarId == d2.fvarId
    | some none, some none => return true
    | _, _ => return false
  return true

/-- Check whether a hypothesis type mentions heavy separation-logic / WP / architecture terms that
    can never help discharge pure `Nat`/`BitVec`/`Bool`/`List` side conditions and would waste
    heartbeats if internalized into `Grind`'s E-graph. -/
private def isHeavySepHypType (ty : Expr) : Bool :=
  (ty.find? fun e =>
    match e with
    | .const nm _ =>
      nm == ``AtomSep.IPM.IpmLogic.Entails || nm == ``ProofLib.V4.wpBlockTerm ||
      nm == ``ProofLib.V4.wpFnTerm || nm == ``ProofLib.V4.wpOps || nm == ``ProofLib.V4.wpTerm ||
      nm == ``ProofLib.Core.V5.wpProgCall || nm == ``ProofLib.Core.V5.wpProgCallN ||
      nm == ``ProofLib.Core.V5.MidBlockCtx || nm == ``ProofLib.V4.V4Arch ||
      nm == ``AtomSep.IPM.EnvsEntails || nm.toString == "AtomSep.Entails" ||
      nm.toString == "AtomSep.SepProp"
    | _ => false).isSome

/-- Clear heavy separation-logic / WP hypotheses and `let`-bound contexts (`MidBlockCtx`,
    `V4Arch`, `T : ... → SepProp`, `hJump`) from a pure side-goal `mvarId` before handing it to
    `Grind` so `Grind.processHypotheses` never unfolds `V4Arch` or `SepProp`. -/
def clearHeavySepHyps (mvarId : MVarId) : MetaM MVarId := do
  let heavyFVars ← mvarId.withContext do
    let mut arr : Array FVarId := #[]
    for decl in (← getLCtx) do
      if decl.isImplementationDetail then continue
      if isHeavySepHypType decl.type then
        arr := arr.push decl.fvarId
    return arr
  let mut cur := mvarId
  for fv in heavyFVars.reverse do
    cur ← cur.tryClear fv
  return cur

/-- Safely synchronize a persistent `Grind.Goal` to `mvarId` and internalize any new hypotheses.
    Falls back cleanly to a fresh `Grind.mkGoalCore` if the local context was reordered/cleared. -/
def v5GrindSync (prev? : Option Grind.Goal) (mvarId : MVarId) : GrindM Grind.Goal := do
  let goal0 ← match prev? with
    | some prev =>
      if ← canExtendGrindGoal prev mvarId then
        pure { prev with mvarId }
      else
        Grind.mkGoalCore mvarId
    | none =>
      Grind.mkGoalCore mvarId
  try
    Grind.processHypotheses goal0
  catch _ =>
    -- If incremental internalization hits a corner case (e.g. modified decl), retry fresh.
    let fresh ← Grind.mkGoalCore mvarId
    try Grind.processHypotheses fresh catch _ => pure fresh

/-- Check whether `goal` is inconsistent; if so, ensure `goal.mvarId` is assigned a proof and
    return `true`. -/
def v5GrindCheckInconsistent (goal : Grind.Goal) : GrindM Bool := do
  if ← goal.mvarId.isAssigned then return true
  if goal.inconsistent then
    -- `GoalM` usually already assigned `mvarId`, but verify via `goal.grind` if still unassigned.
    if !(← goal.mvarId.isAssigned) then
      let _ ← goal.grind
    return ← goal.mvarId.isAssigned
  return false

/-- Bounded-heartbeat wrapper in `MetaM` (`heartbeats` is in Lean heartbeat units, e.g. `40000`
    for 20% of the default `200000` budget). -/
private def withMetaHeartbeats {α : Type} (heartbeats : Nat) (x : MetaM α) : MetaM α := do
  let cur ← IO.getNumHeartbeats
  withTheReader Core.Context (fun ctx =>
    let cap := heartbeats * 1000
    let rem := if ctx.maxHeartbeats == 0 then cap
               else min cap (ctx.maxHeartbeats - (cur - ctx.initHeartbeats))
    { ctx with initHeartbeats := cur, maxHeartbeats := rem }) x

/-- Bounded-heartbeat wrapper in `GrindM` (`heartbeats` in Lean heartbeat units). -/
def withGrindHeartbeats {α : Type} (heartbeats : Nat) (x : GrindM α) : GrindM α := do
  let cur ← IO.getNumHeartbeats
  withTheReader Core.Context (fun ctx =>
    let cap := heartbeats * 1000
    let rem := if ctx.maxHeartbeats == 0 then cap
               else min cap (ctx.maxHeartbeats - (cur - ctx.initHeartbeats))
    { ctx with initHeartbeats := cur, maxHeartbeats := rem }) x

/-- Run a tactic script on `mvarId` with a heartbeat budget, returning `true` iff `mvarId` is closed
    with no remaining subgoals. Speculative: restores `Core` message log on failure so failed
    attempts never leak diagnostics. -/
def tryCloseMVarWithTactic (mvarId : MVarId) (tac : TSyntax `tactic)
    (budget : Nat := 40000) : MetaM Bool := do
  let st ← saveState
  let savedMsgs ← Core.getMessageLog
  try
    let rem ← withMetaHeartbeats budget do
      Lean.Elab.runTactic mvarId tac
    let hasNewErrors := (← Core.getMessageLog).hasErrors && !savedMsgs.hasErrors
    if !hasNewErrors && rem.1.isEmpty && (← mvarId.isAssigned) then
      return true
    Core.setMessageLog savedMsgs
    restoreState st
    return false
  catch _ =>
    Core.setMessageLog savedMsgs
    restoreState st
    return false

/-- Attempt to prove `propTy : Prop` in the current local context using the persistent `Grind.Goal`
    E-graph (plus fast `rfl`/`assumption` and V5 `evalCmpPred`/`BitVec` normalization fallback).
    Speculative: leaves `Sym.State.issues` and metavariable assignments untouched on failure. -/
def v5GrindDischarge? (goal : Grind.Goal) (propTy : Expr)
    (budget : Nat := 50000) : GrindM (Option Expr) := do
  let propTy ← instantiateMVars propTy
  -- Fast path 1: definitional reflexivity for equalities (reducible first to avoid unfolding V4Arch).
  if let some (_, lhs, rhs) := propTy.eq? then
    let st ← saveState
    try
      if ← withMetaHeartbeats 10000 (withTransparency .reducible <| isDefEq lhs rhs) then
        return some (← mkEqRefl lhs)
      restoreState st
    catch _ => restoreState st
  -- Fast path 2: direct local assumption.
  let mvar ← mkFreshExprSyntheticOpaqueMVar propTy
  let mv0 := mvar.mvarId!
  if ← mv0.assumptionCore then
    return some (← instantiateMVars mvar)
  -- Strip heavy SepProp / V4Arch / WP hypotheses before running `Grind` / tactics on pure `propTy`.
  let mv ← clearHeavySepHyps mv0
  -- Core path: persistent `Grind.Goal` E-graph solver (`Sym.Grind`).
  let savedIssues ← Sym.getIssues
  let savedMsgs ← Core.getMessageLog
  let stGrind ← saveState
  try
    let closed ← withGrindHeartbeats budget do
      let g ← v5GrindSync (some goal) mv
      if ← v5GrindCheckInconsistent g then
        return true
      match ← g.grind with
      | .closed => return true
      | .failed _ => return false
    if closed && (← mv0.isAssigned) then
      Core.setMessageLog savedMsgs
      modifyThe Sym.State fun s => { s with issues := savedIssues }
      return some (← instantiateMVars mvar)
    Core.setMessageLog savedMsgs
    restoreState stGrind
  catch _ =>
    Core.setMessageLog savedMsgs
    restoreState stGrind
  modifyThe Sym.State fun s => { s with issues := savedIssues }
  -- Fallback path: normalize V5 `evalCmpPred` / `BitVec` / `MemW.bytes` / `List.length` and retry
  -- `omega` / `grind` / `decide` (plus `Nat.and_le_right` for masked-offset bounds like `(pos &&& mask).toNat < 16`).
  let fallbackTac ← `(tactic|
    first
    | decide
    | (try simp only [ProofLib.V4.evalCmpPred,
          ProofLib.Core.V5.cmp_hi_iff, ProofLib.Core.V5.cmp_ls_iff,
          ProofLib.Core.V5.cmp_sub_eq_zero_iff, ProofLib.Core.V5.cmp_lt_signed_iff,
          ProofLib.Core.V5.cmp_ge_signed_iff, ProofLib.Core.V5.cmp_gt_signed_iff,
          ProofLib.Core.V5.cmp_le_signed_iff,
          ProofLib.V4.MemW.bytes, ProofLib.V4.Val.encodeLE_length,
          List.length_cons, List.length_nil, List.length_append, List.length_take, List.length_drop,
          BitVec.ult, BitVec.ule, BitVec.slt, BitVec.sle,
          BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_and,
          BitVec.toNat_mul, BitVec.toNat_zeroExtend,
          beq_iff_eq, bne_iff_ne, Bool.eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not]
       first | rfl | assumption | decide | omega | grind | (exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega))))
  if ← tryCloseMVarWithTactic mv fallbackTac budget then
    if ← mv0.isAssigned then
      return some (← instantiateMVars mvar)
  -- Also handle `c = false` goals by rewriting `Bool.eq_false_iff; intro h; simp at h; ...`
  if let some (_, _, rhs) := propTy.eq? then
    if rhs.isConstOf ``Bool.false then
      let falseTac ← `(tactic|
        (rw [Bool.eq_false_iff]; intro hV5Br
         try simp only [ProofLib.V4.evalCmpPred,
           ProofLib.Core.V5.cmp_hi_iff, ProofLib.Core.V5.cmp_ls_iff,
           ProofLib.Core.V5.cmp_sub_eq_zero_iff, ProofLib.Core.V5.cmp_lt_signed_iff,
           ProofLib.Core.V5.cmp_ge_signed_iff, ProofLib.Core.V5.cmp_gt_signed_iff,
           ProofLib.Core.V5.cmp_le_signed_iff,
           BitVec.ult, BitVec.ule, BitVec.slt, BitVec.sle,
           beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hV5Br
         first
         | omega
         | grind
         | (have hToNat := congrArg BitVec.toNat hV5Br
            simp only [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_sub,
              BitVec.toNat_and] at hToNat
            omega)))
      if ← tryCloseMVarWithTactic mv falseTac budget then
        if ← mv0.isAssigned then
          return some (← instantiateMVars mvar)
  return none

/-- Attempt to close the current pure `Prop` goal `goal` using the persistent E-graph. -/
def v5GrindClosePure? (goal : Grind.Goal) (budget : Nat := 50000) : GrindM Bool := do
  if ← goal.mvarId.isAssigned then return true
  if ← v5GrindCheckInconsistent goal then return true
  let ty ← goal.mvarId.withContext do instantiateMVars (← goal.mvarId.getType)
  if !(← goal.mvarId.withContext (isProp ty)) then return false
  let savedIssues ← Sym.getIssues
  let st ← saveState
  try
    let closed ← withGrindHeartbeats budget do
      match ← goal.grind with
      | .closed => return true
      | .failed _ => return false
    if closed && (← goal.mvarId.isAssigned) then
      modifyThe Sym.State fun s => { s with issues := savedIssues }
      return true
    restoreState st
  catch _ =>
    restoreState st
  modifyThe Sym.State fun s => { s with issues := savedIssues }
  -- Try `v5GrindDischarge?` on the target inside the goal's context.
  if let some pf ← goal.mvarId.withContext (v5GrindDischarge? goal ty budget) then
    goal.mvarId.assign pf
    return true
  return false

/-- Extract a candidate `(offNatExpr, hEq : addrExpr = baseExpr + BitVec.ofNat 64 offNatExpr)`
    matching `addrExpr` against buffer base `baseExpr`, trying clean syntactic decompositions first
    and falling back to E-graph equality (`addr = base`, `base' = base`, or `(addr - base).toNat`). -/
def v5ResolveAddrCandidates (goal : Grind.Goal) (addrExpr baseExpr : Expr) :
    GrindM (Array (Expr × Expr)) := do
  let mut out : Array (Expr × Expr) := #[]
  let addrC := addrExpr.consumeMData
  let baseC := baseExpr.consumeMData
  -- Helper: check if `e1 = e2` definitionally or via E-graph.
  let eqProof? (e1 e2 : Expr) : GrindM (Option Expr) := do
    if ← withTransparency .reducible <| isDefEq e1 e2 then
      return some (← mkEqRefl e1)
    v5GrindDischarge? goal (← mkEq e1 e2) 25000
  -- Candidate 1: `addr = base` (offset 0) — syntactic defeq first.
  if ← withTransparency .reducible <| isDefEq addrC baseC then
    out := out.push (mkNatLit 0, mkApp (mkConst ``bv64_add_zero_ofNat) baseC)
  -- Candidate 2: `addr` is `lhs + rhs` (e.g. `base + 4#64`, `base + BitVec.ofNat 64 off`,
  -- `base + (posRaw &&& mask)`).
  if addrC.isAppOfArity ``HAdd.hAdd 6 then
    let addA := addrC.getAppArgs
    let lhs := addA[4]!.consumeMData
    let rhs := addA[5]!.consumeMData
    if let some hBase ← eqProof? lhs baseC then
      if let some (_, kOff) ← extractBvLit? rhs then
        let offNat := mkNatLit kOff
        let hLit ← mkEqRefl rhs
        let pf ← mkAppOptM ``bv64_add_lit_eq_of_base_eq
          #[some baseC, some lhs, some offNat, some rhs, some hBase, some hLit]
        out := out.push (offNat, pf)
      else if rhs.isAppOfArity ``BitVec.ofNat 2 then
        let offNat := rhs.getArg! 1
        let pf ← mkAppOptM ``bv64_add_ofNat_eq_of_base_eq
          #[some baseC, some lhs, some offNat, some hBase]
        out := out.push (offNat, pf)
      else
        -- General symbolic BitVec offset (e.g. `posRaw &&& mask`, `idx * 8#64`):
        let offNat := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) rhs
        let pf ← mkAppOptM ``bv64_add_eq_of_base_eq
          #[some baseC, some lhs, some rhs, some hBase]
        out := out.push (offNat, pf)
    -- Also check commutative `rhs + lhs` (in case offset is on the left).
    else if (← eqProof? rhs baseC).isSome then
      let offNat := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) lhs
      let eqTy ← mkEq addrC (← mkAppM ``HAdd.hAdd #[baseC, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) offNat])
      if let some pf ← v5GrindDischarge? goal eqTy 25000 then
        out := out.push (offNat, pf)
  -- Candidate 3: E-graph equality `addr = base` (non-syntactic alias, e.g. `h : p = base`).
  if out.isEmpty then
    if let some hEq ← v5GrindDischarge? goal (← mkEq addrC baseC) 25000 then
      let pf ← mkAppOptM ``bv64_eq_add_zero_of_eq #[some baseC, some addrC, some hEq]
      out := out.push (mkNatLit 0, pf)
  -- Candidate 4: General unconditional offset `(addr - base).toNat` (succeeds downstream only when
  -- `Grind.Goal` can prove `(addr - base).toNat + w.bytes ≤ bs.length` from context hypotheses!).
  let diffBv ← mkAppM ``HSub.hSub #[addrC, baseC]
  let diffNat := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) diffBv
  let pfDiff := mkApp2 (mkConst ``bv64_eq_add_sub_toNat) baseC addrC
  out := out.push (diffNat, pfDiff)
  return out

/-- Try to prove `condExpr = true` or `condExpr = false` using the persistent `Grind.Goal`.
    Returns `some (true, pf)` if `condExpr = true`, `some (false, pf)` if `condExpr = false`,
    or `none` if the branch is genuinely live on both sides. -/
def v5GrindDecideBool? (goal : Grind.Goal) (condExpr : Expr)
    (budget : Nat := 40000) : GrindM (Option (Bool × Expr)) := do
  let condExpr ← instantiateMVars condExpr
  let condW ← whnfR condExpr
  if condW.isConstOf ``Bool.true then
    return some (true, ← mkEqRefl condExpr)
  if condW.isConstOf ``Bool.false then
    return some (false, ← mkEqRefl condExpr)
  let eqTrue ← mkEq condExpr (mkConst ``Bool.true)
  if let some pf ← v5GrindDischarge? goal eqTrue budget then
    return some (true, pf)
  let eqFalse ← mkEq condExpr (mkConst ``Bool.false)
  if let some pf ← v5GrindDischarge? goal eqFalse budget then
    return some (false, pf)
  return none

/-- Safely reduce a `let`-bound CFG table application (`T <lit> ...`) or `match <lit> ...` to its
    selected branch expression without unfolding `SepProp` primitives. -/
partial def reduceV5TableHead (e : Expr) (fuel : Nat := 8) : MetaM Expr := do
  if fuel == 0 then return e
  let eC := e.consumeMData
  if let .fvar fv := eC.getAppFn then
    let decl ← fv.getDecl
    if let some val := decl.value? then
      let args ← eC.getAppArgs.mapM fun a => do
        let aTy ← whnfR (← inferType a)
        if aTy.isConstOf ``Nat then
          let aW ← whnf a
          if aW.rawNatLit?.isSome || aW.isAppOfArity ``OfNat.ofNat 3 then return aW
        return a
      let expanded := (mkAppN val args).headBeta
      return ← reduceV5TableHead expanded (fuel - 1)
  match ← Meta.reduceMatcher? eC with
  | .reduced e' => return ← reduceV5TableHead e'.headBeta (fuel - 1)
  | _ =>
    let eW ← whnfR eC
    if eW != eC then
      let headNm := eC.getAppFn.constName?
      let isProtected := match headNm with
        | some nm =>
          nm == ``AtomSep.IPM.IpmLogic.sepConj || nm == ``AtomSep.IPM.IpmLogic.ptsTo ||
          nm == ``AtomSep.IPM.IpmLogic.ptsToUninit || nm == ``AtomSep.IPM.IpmLogic.pure ||
          nm == ``AtomSep.IPM.IpmLogic.emp || nm == ``AtomSep.IPM.IpmLogic.sepExistsT ||
          nm == ``AtomSep.IPM.IpmLogic.bupd || nm == ``AtomSep.IPM.IpmLogic.pers ||
          nm.toString.startsWith "AtomSep."
        | none => false
      if !isProtected then
        return ← reduceV5TableHead eW (fuel - 1)
    return eC

end

end ProofLib.Core.V5
