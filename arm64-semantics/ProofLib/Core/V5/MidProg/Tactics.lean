/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import ProofLib.Core.V5.MidProg.Rules
public import ProofLib.Core.V5.CorePureEval
public import ProofLib.Core.V4.Tactics.ErasedStep

/-!
# Compositional Lifted-Call, Stepping, Framing, & Alloca Tactics (`ProofLib.Core.V5.MidProg.Tactics`)

- **Layer / Role**: ISA-agnostic tactic library (`prooflib-core`, `Role::Proof`, ZERO target-ISA
  imports, ZERO TCB edits).
- **Design**:
  - Reuses `CorePureEval` (`evalCorePureOpSafe` / `evalV5PureDefEq`, `whnfDefault`,
    `evalEnvGetPf`, `evalEnvGetListPf`, `unpackListPrefix`, `packListPrefix`, `unpackNatList?`,
    `evalNatLit?`, `extractBvLit?`) with ZERO duplicated pure-op evaluator.
  - Preserves concrete backend entailment heads (`AtomSep.Entails` `⊢`) across all `prog_*`
    tactics via `restoreConcreteEntailsGoal`.
  - Bounds `whnf` / `isDefEq` transparency (`withTransparency .reducible` + head-only
    `whnfDefault`) in `autoFramePre?` so `prog_call!` stays `O(1)` on large dependent multi-block
    specs without heartbeat blowup.
  - Handles BOTH abstract `IpmLogic.ptsToUninit` / `midAllocaRes` AND concrete
    `AtomSep.ptsToUninit` / `allocaRes` in `prog_reclaim` (`prog_alloca_reclaim`) and
    `prog_alloca_split ... into [...]`.
- **Exports**:
  - Stepping & entry: `prog_enter`, `prog_steps`, `prog_steps_block`, `prog_pure`, `prog_pure_n`,
    `prog_term`.
  - Compositional calls: `prog_inline`, `prog_call`, `prog_call!`, `prog_ext_call`,
    `prog_ext_call!`.
  - Memory, alloca & branching: `prog_load`, `prog_load_uninit`, `prog_store`, `prog_reclaim`,
    `prog_alloca_reclaim`, `prog_alloca_split`, `prog_branch`, `prog_branch_true`,
    `prog_branch_false`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Core.V5

open AtomSep AtomSep.IPM
open ProofLib.V4
open ProofLib.V4.Tactics

/-! ## 1. Argument-Substitution Helper, Stepper Lemmas, & Offset-Flat Alloca Layout -/

theorem subst_arg {α : Type} {P : α → Prop} {a b : α} (h : a = b) (hp : P b) : P a :=
  h ▸ hp

theorem wpTerm_condBr_erased_eq {Prop_ : Type} {A : V4Arch Prop_} {envCtx : A.EnvCtx}
    {blkId tTgt fTgt : BlockId} {jump : BlockId → List Val → Prop_} {post tailPost : List Val → Prop_}
    {cVar : VarId} {tVars fVars : List VarId} {env tVals fVals : List Val} {cond : Bool}
    {inst : Decidable (cond = true)} {Pre T F : Prop_}
    (hCond : (envGet env cVar).asBool = cond) (hT : envGetList env tVars = tVals)
    (hF : envGetList env fVars = fVals) (hTNext : jump tTgt tVals = T) (hFNext : jump fTgt fVals = F)
    (hNext : A.logic.Entails Pre (@ite Prop_ (cond = true) inst T F)) :
    A.logic.Entails Pre
      (wpTerm A .erased envCtx blkId jump post tailPost (.condBr cVar tTgt tVars fTgt fVars) env) := by
  have hSub : inst = instDecidableEqBool cond true := Subsingleton.elim _ _
  rw [hSub, ← hTNext, ← hFNext, ← hCond, ← hT, ← hF] at hNext
  exact wpTerm_condBr_erased hNext

theorem wpBlockTerm_enter_erased_eq {Prop_ : Type} {A : V4Arch Prop_} {envCtx : A.EnvCtx}
    {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → Prop_}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {blkId : BlockId} {args revArgs : List Val} {blk : V4Block} {Pre : Prop_}
    (hBlk : fn.blocks[blkId]? = some blk) (hRev : args.reverse = revArgs)
    (hNext : A.logic.Entails Pre
      (wpOps A .erased envCtx cfg ab onExit blk.ops revArgs
        (fun env' => wpTerm A .erased envCtx blkId
          (wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit)
          post tailPost blk.term env'))) :
    A.logic.Entails Pre (wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit blkId args) := by
  letI : IpmLogic Prop_ := A.logic
  refine A.logic.entails_trans ?_ (wpBlockTerm_unfold A .erased envCtx cfg fn ab post tailPost onExit blkId args)
  unfold wpBlockStep; rw [hBlk]; dsimp only
  rw [hRev, A.emitLeak_erased, A.logic.emp_sepConj]; exact hNext

theorem wpFnTerm_enter_erased_eq {Prop_ : Type} {A : V4Arch Prop_} {envCtx : A.EnvCtx}
    {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → Prop_}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {args revArgs : List Val} {blk : V4Block} {Pre : Prop_}
    (hBlk : fn.blocks[fn.entry]? = some blk) (hRev : args.reverse = revArgs)
    (hNext : A.logic.Entails Pre
      (wpOps A .erased envCtx cfg ab onExit blk.ops revArgs
        (fun env' => wpTerm A .erased envCtx fn.entry
          (wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit)
          post tailPost blk.term env'))) :
    A.logic.Entails Pre (wpFnTerm A .erased envCtx cfg fn ab post tailPost onExit args) :=
  wpBlockTerm_enter_erased_eq hBlk hRev hNext

theorem entails_pure_sepConj_left {Prop_ : Type} (L : IpmLogic Prop_) (lhs : Prop_) {φ : Prop}
    (h : φ) : L.Entails lhs (L.sepConj (L.pure φ) lhs) :=
  L.pure_sepConj_intro_left h (L.entails_refl lhs)

theorem entails_bupd_sepConj_frame_step {Prop_ : Type} (L : IpmLogic Prop_)
    (lhs a r1 b f : Prop_)
    (h1 : L.Entails lhs (L.bupd (L.sepConj a r1)))
    (h2 : L.Entails r1 (L.bupd (L.sepConj b f))) :
    L.Entails lhs (L.bupd (L.sepConj (L.sepConj a b) f)) := by
  letI : IpmLogic Prop_ := L
  refine L.entails_trans h1 (L.entails_trans (L.bupd_mono ?_) (L.bupd_idemp _))
  refine L.entails_trans (L.sepConj_mono (L.entails_refl a) h2) ?_
  refine L.entails_trans (bupd_frame_l a (L.sepConj b f)) (L.bupd_mono ?_)
  rw [L.sepConj_assoc]; exact L.entails_refl _

theorem entails_bupd_wrap_left {Prop_ : Type} (L : IpmLogic Prop_) (lhs inner f : Prop_)
    (h : L.Entails lhs (L.sepConj inner f)) :
    L.Entails lhs (L.sepConj (L.bupd inner) f) :=
  L.entails_trans h (L.sepConj_mono (L.bupd_intro inner) (L.entails_refl f))

theorem entails_bupd_wrap_left_bupd {Prop_ : Type} (L : IpmLogic Prop_) (lhs inner f : Prop_)
    (h : L.Entails lhs (L.bupd (L.sepConj inner f))) :
    L.Entails lhs (L.bupd (L.sepConj (L.bupd inner) f)) :=
  L.entails_trans h (L.bupd_mono (L.sepConj_mono (L.bupd_intro inner) (L.entails_refl f)))

theorem entails_bupd_peel_lhs {Prop_ : Type} (L : IpmLogic Prop_) (inner q : Prop_)
    (h : L.Entails inner (L.bupd q)) :
    L.Entails (L.bupd inner) (L.bupd q) :=
  L.entails_trans (L.bupd_mono h) (L.bupd_idemp q)

theorem entails_ptsTo_to_uninit_frame {Prop_ : Type} (L : IpmLogic Prop_)
    (lhs f : Prop_) (a : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    (hPull : lhs = L.sepConj (L.ptsTo a .full bs) f) (hLen : bs.length = n) :
    L.Entails lhs (L.bupd (L.sepConj (L.ptsToUninit a n) f)) := by
  subst hLen; rw [hPull]
  exact L.entails_trans (L.sepConj_mono (L.ptsTo_uninit_of_full a bs) (L.entails_refl f))
    (L.bupd_frame_r _ f)

theorem entails_sepExists_intro_frame {Prop_ α : Type} (L : IpmLogic Prop_)
    (lhs f : Prop_) (Φ : α → Prop_) (x : α)
    (h : L.Entails lhs (L.sepConj (Φ x) f)) :
    L.Entails lhs (L.sepConj (L.sepExistsT Φ) f) :=
  L.entails_trans h (L.sepConj_mono (L.sepExistsT_intro Φ x) (L.entails_refl f))

theorem entails_sepExists_intro_frame_bupd {Prop_ α : Type} (L : IpmLogic Prop_)
    (lhs f : Prop_) (Φ : α → Prop_) (x : α)
    (h : L.Entails lhs (L.bupd (L.sepConj (Φ x) f))) :
    L.Entails lhs (L.bupd (L.sepConj (L.sepExistsT Φ) f)) :=
  L.entails_trans h (L.bupd_mono (L.sepConj_mono (L.sepExistsT_intro Φ x) (L.entails_refl f)))

theorem entails_pers_dup_pull {Prop_ : Type} (L : IpmLogic Prop_)
    (lhs p rest : Prop_) [IsPersistent (L := L) p]
    (hPull : lhs = L.sepConj p rest) :
    L.Entails lhs (L.sepConj p lhs) := by
  rw [hPull]
  refine L.entails_trans (L.sepConj_mono (IsPersistent.dup (L := L) p) (L.entails_refl rest)) ?_
  rw [L.sepConj_assoc]; exact L.entails_refl _

theorem entails_bupd_pull_uninit_materialize {Prop_ : Type} (L : IpmLogic Prop_)
    (lhs f rhs : Prop_) (addr : BitVec 64) (len : Nat)
    (hPull : lhs = L.sepConj (L.ptsToUninit addr len) f)
    (hMat : L.Entails (L.sepConj (L.ptsToUninit addr len) f) rhs) :
    L.Entails lhs rhs := by
  rwa [hPull]

theorem bupd_reclaim_match_atom {Prop_ : Type} (L : IpmLogic Prop_)
    (lhs fL rhsBody fR a : Prop_)
    (hL : lhs = L.sepConj a fL) (hR : rhsBody = L.sepConj a fR)
    (hRest : L.Entails fL (L.bupd fR)) :
    L.Entails lhs (L.bupd rhsBody) := by
  rw [hL, hR]
  exact L.entails_trans (L.sepConj_mono (L.entails_refl a) hRest) (bupd_frame_l a fR)

/-- Offset-accumulating uninitialized layout with flat `base + BitVec.ofNat 64 off` addresses and
    no trailing `emp` on non-empty layouts (works for both abstract `IpmLogic` and concrete
    `AtomSep` backends). -/
@[expose] def allocaLayoutAt {Prop_ : Type} (L : IpmLogic Prop_) (base : BitVec 64) :
    Nat → List Nat → Prop_
  | _, [] => L.emp
  | 0, [n] => L.ptsToUninit base n
  | off, [n] => L.ptsToUninit (base + BitVec.ofNat 64 off) n
  | 0, n :: m :: rest =>
      L.sepConj (L.ptsToUninit base n) (allocaLayoutAt L base n (m :: rest))
  | off, n :: m :: rest =>
      L.sepConj (L.ptsToUninit (base + BitVec.ofNat 64 off) n)
        (allocaLayoutAt L base (off + n) (m :: rest))

theorem ptsToUninit_eq_layoutAt_aux {Prop_ : Type} (L : IpmLogic Prop_) (base : BitVec 64)
    (off : Nat) (ns : List Nat) (hSum : ns.sum ≤ 2 ^ 64) :
    L.ptsToUninit (base + BitVec.ofNat 64 off) ns.sum = allocaLayoutAt L base off ns := by
  induction ns generalizing off with
  | nil => simpa [allocaLayoutAt] using L.ptsToUninit_zero (base + BitVec.ofNat 64 off)
  | cons n rest ih =>
      cases rest with
      | nil => cases off <;> simp [allocaLayoutAt]
      | cons m rest' =>
          simp only [List.sum_cons] at hSum ih ⊢
          have hSplit : L.ptsToUninit (base + BitVec.ofNat 64 off) (n + (m + rest'.sum)) =
              L.sepConj (L.ptsToUninit (base + BitVec.ofNat 64 off) n)
                (L.ptsToUninit ((base + BitVec.ofNat 64 off) + BitVec.ofNat 64 n) (m + rest'.sum)) :=
            L.ptsToUninit_add hSum
          have hAddr : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 n = base + BitVec.ofNat 64 (off + n) := by
            rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]
          rw [hSplit, hAddr, ih (off + n) (by omega)]
          cases off with | zero => simp [allocaLayoutAt] | succ _ => rfl

theorem ptsToUninit_eq_layoutAt {Prop_ : Type} (L : IpmLogic Prop_) (base : BitVec 64)
    {total : Nat} (ns : List Nat) (hEq : total = ns.sum) (hSum : ns.sum ≤ 2 ^ 64) :
    L.ptsToUninit base total = allocaLayoutAt L base 0 ns := by
  subst hEq
  simpa [bv_add_zero] using ptsToUninit_eq_layoutAt_aux L base 0 ns hSum

/-! ## 2. Concrete-Entailment & Alloca-Container MetaM Infrastructure -/

meta section

open Lean Meta Elab Tactic

def mkEntailsExpr (ops : IpmOps) (lhs rhs : Expr) : Expr :=
  ops.entailsFn?.elim (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs rhs) (mkApp2 · lhs rhs)

def mkSepConjExpr (ops : IpmOps) (p q : Expr) : Expr :=
  ops.sepConjFn?.elim (mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic p q) (mkApp2 · p q)

def mkConcreteEntailsMVar (ops : IpmOps) (lhs rhs : Expr) (tag : Name) : MetaM Expr :=
  mkFreshExprSyntheticOpaqueMVar (mkEntailsExpr ops lhs rhs) tag

/-- Extended `extractIpmEntails?` recognizing `wpProgCall` RHSs and concrete backend entailments
    (`AtomSep.Entails`) when `IpmLogic` is imported privately under Lean 4.35 `module`. -/
def extractProgEntails? (goal : Expr) : MetaM (Option (IpmOps × Expr × Expr)) := do
  let g := (← instantiateMVars goal).consumeMData
  if let some res ← extractIpmEntails? g then return some res
  let args := g.getAppArgs
  if args.size ≥ 2 then
    let (lhs, rhs) := (args[args.size - 2]!, args[args.size - 1]!)
    let (lhsTy, rhsTy) := (← inferType lhs, ← inferType rhs)
    if ← isDefEq lhsTy rhsTy then
      let rhsW ← whnfR rhs
      let archPair? := extractArchFromWp? rhsW <|> (matchApp? rhsW ``wpProgCall 11).map (fun ca => (ca[1]!, ca[0]!))
      let mut logic? : Option Expr := none
      if let some (arch, propTy) := archPair? then
        if ← isDefEq propTy lhsTy then logic? := some (mkApp2 (mkConst ``ProofLib.V4.V4Arch.logic) propTy arch)
      if logic?.isNone then logic? ← synthInstance? (mkApp (mkConst ``IpmLogic) lhsTy)
      if let some logic := logic? then
        let expected := mkApp4 (mkConst ``IpmLogic.Entails) lhsTy logic lhs rhs
        if ← withoutExporting <| withTransparency .all <| isDefEq g expected then
          return some (← mkIpmOps lhsTy logic, lhs, rhs)
  return none

/-- Strip outer `Expr.mdata` and convert a concrete backend entailment (`AtomSep.Entails P Q`)
    into `IpmLogic.Entails P Q` when `extractIpmEntails?` would otherwise fail. -/
def ensureIpmEntailsGoal : TacticM Unit := do
  if (← getGoals).isEmpty then return
  withMainContext do
    let goal ← getMainGoal
    let target ← instantiateMVars (← goal.getType)
    if (← extractIpmEntails? target).isSome then return
    let targetClean := target.consumeMData
    if (← extractIpmEntails? targetClean).isSome then replaceMainGoal [← goal.change targetClean]; return
    if let some (ops, lhs, rhs) ← extractProgEntails? targetClean then
      replaceMainGoal [← goal.change (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs rhs)]

/-- Restore concrete backend entailment notation (`AtomSep.Entails` `⊢`) across all remaining
    goals (safe no-op when all goals are closed). -/
def restoreConcreteEntailsGoal : TacticM Unit := do
  setGoals <| ← (← getGoals).mapM fun g => g.withContext do
    let target ← instantiateMVars (← g.getType)
    if let some (ops, lhs, rhs) ← extractProgEntails? target then
      if ops.entailsFn?.isSome then
        let concrete := mkEntailsExpr ops lhs rhs
        if concrete != target then return ← try g.change concrete catch _ => pure g
    return g

private def extractProgArch? (archExpr : Expr) :
    MetaM (Option (Expr × Expr × Expr × Expr × Expr × Expr × Option Expr)) := do
  let archW ← whnfR archExpr
  if let some pa := matchApp? archW ``progArch 7 then
    return some (pa[1]!, pa[2]!, pa[3]!, pa[4]!, pa[5]!, pa[6]!, none)
  if let some pa := matchApp? archW ``progArchN 8 then
    return some (pa[1]!, pa[2]!, pa[3]!, pa[4]!, pa[5]!, pa[6]!, some pa[7]!)
  if let some ma := matchApp? archW ``midArch 3 then
    if let some ca := matchApp? ma[2]! ``wpProgCall 7 then
      return some (ca[1]!, ca[2]!, ca[3]!, ca[4]!, ca[5]!, ca[6]!, none)
    if let some ca := matchApp? ma[2]! ``wpProgCallN 8 then
      return some (ca[1]!, ca[2]!, ca[3]!, ca[4]!, ca[5]!, ca[6]!, some ca[7]!)
  return none

private def isAllocaContainerName (n : Name) : Bool :=
  n.getString! ∈ ["midAllocaRes", "midAllocaResAux", "allocaRes", "allocaResAux", "allocasUninit"]

/-- Recursively expand alloca containers (`midAllocaRes`, `allocaRes`, `allocasUninit`, ...)
    inside `sepConj` / `bupd` trees without unfolding `SepProp` or `wp*`. -/
private partial def expandAllocaContainersInExpr (ops : IpmOps) (e : Expr) (fuel : Nat := 16) :
    MetaM (Expr × Bool) := do
  if fuel == 0 then return (e, false)
  let eC := e.consumeMData
  if let some fnName := eC.getAppFn.constName? then
    if isAllocaContainerName fnName then
      let e' ← whnfDefault eC
      if e' != eC then return ((← expandAllocaContainersInExpr ops e' (fuel - 1)).1, true)
  if let some (a, b) := matchSepConj? ops eC then
    let ((a', ca), (b', cb)) := (← expandAllocaContainersInExpr ops a (fuel - 1), ← expandAllocaContainersInExpr ops b (fuel - 1))
    if ca || cb then
      let combined := if !eC.getAppFn.isConstOf ``IpmLogic.sepConj && ops.sepConjFn?.isSome then mkSepConjExpr ops a' b'
        else mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic a' b'
      return (combined, true)
  if let some (uAddr, uLen) := matchPtsToUninit? ops eC then
    let uLenW ← whnfDefault uLen
    if uLenW != uLen then
      let rebuilt := match ops.ptsToUninitFn? with
        | some fn => if !eC.getAppFn.isConstOf ``IpmLogic.ptsToUninit then mkApp2 fn uAddr uLenW
                     else mkApp4 (mkConst ``IpmLogic.ptsToUninit) ops.propTy ops.logic uAddr uLenW
        | none => mkApp4 (mkConst ``IpmLogic.ptsToUninit) ops.propTy ops.logic uAddr uLenW
      return (rebuilt, true)
  if let some body := matchBupd? ops eC then
    let (body', cb) ← expandAllocaContainersInExpr ops body (fuel - 1)
    if cb then
      let wrapped := if !eC.getAppFn.isConstOf ``IpmLogic.bupd && ops.bupdFn?.isSome then mkApp ops.bupdFn?.get! body'
        else mkApp3 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic body'
      return (wrapped, true)
  return (e, false)

private def isIpmEmp (ops : IpmOps) (e : Expr) : Bool :=
  let fn := e.consumeMData.getAppFn
  fn.isConstOf ``IpmLogic.emp || ops.empHead?.any fn.isConstOf

private def tryCloseGoalWith (mv : MVarId) (tac : Syntax) : TacticM Bool := do
  let gs ← getGoals
  try
    setGoals [mv]; evalTactic tac
    let rem ← getGoals; setGoals gs; return rem.isEmpty
  catch _ =>
    setGoals gs; return false

/-- Evaluate `envGetList env argVars`, eagerly unpacking `[v].reverse ++ env` prefixes so
    back-to-back calls reduce arguments cleanly without needing intermediate pure ops. -/
private def evalEnvGetListNorm (envExpr argVarsExpr : Expr) : MetaM (Expr × Expr) := do
  let (elems, tail?) ← unpackListPrefix envExpr
  let normEnv := packListPrefix (mkConst ``Val) elems tail?
  let (vals, pf) ← evalEnvGetListPf normEnv argVarsExpr
  let rawTy ← mkEq (mkApp2 (mkConst ``envGetList) envExpr argVarsExpr) vals
  if ← isDefEq (← inferType pf) rawTy then return (vals, pf)
  evalEnvGetListPf envExpr argVarsExpr

private def valListTy : Expr := mkApp (mkConst ``List [Level.zero]) (mkConst ``Val)

private def mkSubstArgPf (a b hEq pfB : Expr) (mkPred : Expr → MetaM Expr) : MetaM Expr := do
  let pred ← withLocalDeclD `vs valListTy fun vs => do mkLambdaFVars #[vs] (← mkPred vs)
  return mkApp6 (mkConst ``subst_arg) valListTy pred a b hEq pfB

/-! ## 3. Shared `CallSite` Extraction & `prog_inline` Tactic (Rule 1) -/

private structure CallSite where
  isTail : Bool
  archExpr : Expr
  archArgs : Array Expr -- #[A, lm, P, ext, cfg, onExit]
  depth? : Option Expr
  sym : Expr
  cc : Expr
  argVars : Expr
  env : Expr
  argVals : Expr
  rawArgs : Expr
  hArgs : Expr
  extra : Array Expr -- #[ab, rest, k] if !isTail, else #[blkId, jump, post, tailPost]

private def extractCallSite? (rhsW : Expr) (tacName : String) : TacticM (Option CallSite) := do
  let parsed? : Option (Bool × Expr × Array Expr × Option Expr × Expr × Expr × Expr × Expr × Array Expr) ←
    if let some wa := matchApp? rhsW ``wpOps 10 then
      let some (A, lm, P, ext, cfg, onExit, depth?) ← extractProgArch? wa[1]!
        | throwError "{tacName}: `wpOps` architecture must be `progArch` or `progArchN`"
      let some (opHead, rest) ← matchOpCons? wa[7]!
        | throwError "{tacName}: expected non-empty ops list"
      let some ca := matchApp? (← whnfR opHead) ``Op.call 3
        | throwError "{tacName}: head op is not `Op.call`"
      pure (some (false, wa[1]!, #[A, lm, P, ext, cfg, onExit], depth?, ca[0]!, ca[1]!, ca[2]!, wa[8]!, #[wa[5]!, rest, wa[9]!]))
    else if let some ta := matchApp? rhsW ``wpTerm 10 then
      let some (A, lm, P, ext, cfg, onExit, depth?) ← extractProgArch? ta[1]!
        | throwError "{tacName}: `wpTerm` architecture must be `progArch` or `progArchN`"
      let some ca := matchApp? (← whnfR ta[8]!) ``Term.tailCall 3
        | throwError "{tacName}: terminator is not `Term.tailCall`"
      pure (some (true, ta[1]!, #[A, lm, P, ext, cfg, onExit], depth?, ca[0]!, ca[1]!, ca[2]!, ta[9]!, #[ta[4]!, ta[5]!, ta[6]!, ta[7]!]))
    else pure none
  let some (isTail, archExpr, archArgs, depth?, sym, cc, argVars, env, extra) := parsed? | return none
  let (argVals, hArgs) ← evalEnvGetListNorm env argVars
  let rawArgs := mkApp2 (mkConst ``envGetList) env argVars
  return some { isTail, archExpr, archArgs, depth?, sym, cc, argVars, env, argVals, rawArgs, hArgs, extra }

private def mkCallContRhs (ops : IpmOps) (s : CallSite) (rets : Expr) : MetaM Expr := do
  if s.isTail then return mkApp s.extra[3]! rets
  let nextEnv ← mkAppM ``HAppend.hAppend #[← mkAppM ``List.reverse #[rets], s.env]
  return mkApp10 (mkConst ``wpOps) ops.propTy s.archExpr s.archArgs[1]! s.archArgs[3]! s.archArgs[4]! s.extra[0]! s.archArgs[5]! s.extra[1]! nextEnv s.extra[2]!

private def resolveMidFn? (P sym : Expr) : MetaM (Option (Expr × Expr × Bool)) := do
  let reduced ← whnfDefault (mkApp2 (mkConst ``MidProg.fns) P sym)
  let some someArgs := matchApp? reduced ``Option.some 2 | return none
  let mf := someArgs[1]!
  let optTy := mkApp (mkConst ``Option [Level.zero]) (mkConst ``MidFn)
  let lookupPf := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) optTy reduced
  let allocasExpr ← whnfDefault (mkApp (mkConst ``V4Fn.allocas) (mkApp (mkConst ``MidFn.fn) mf))
  return some (mf, lookupPf, (matchApp? allocasExpr ``List.nil 1).isSome)

private def mkInlineBodyTy (ops : IpmOps) (archExpr lm ext cfg onExit mf pre post tailPost : Expr)
    (noAllocas : Bool) (argVals : Expr) : MetaM Expr := do
  let abTy ← mkArrow (mkConst ``AllocaId) (mkApp (mkConst ``BitVec) (mkNatLit 64))
  withLocalDeclD `ab abTy fun ab => do
    let predTy := mkApp2 (mkConst ``MidFn.abPred) mf ab
    let fnExpr ← whnfR (mkApp (mkConst ``MidFn.fn) mf)
    if noAllocas then
      let wpRhs := mkApp (mkApp10 (mkConst ``wpFnTerm) ops.propTy archExpr lm ext cfg fnExpr ab post tailPost onExit) argVals
      mkForallFVars #[ab] (← mkArrow predTy (mkEntailsExpr ops pre wpRhs))
    else
      let allocaR := mkApp4 (mkConst ``midAllocaRes) ops.propTy ops.logic (mkApp (mkConst ``V4Fn.allocas) fnExpr) ab
      let bupdFn := ops.bupdFn?.getD (mkApp2 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic)
      let wrapPost (p : Expr) : MetaM Expr :=
        withLocalDeclD `rets valListTy fun rets =>
          mkLambdaFVars #[rets] (mkApp bupdFn (mkSepConjExpr ops allocaR (mkApp p rets)))
      let wpRhs := mkApp (mkApp10 (mkConst ``wpFnTerm) ops.propTy archExpr lm ext cfg fnExpr ab
        (← wrapPost post) (← wrapPost tailPost) onExit) argVals
      mkForallFVars #[ab] (← mkArrow predTy (mkEntailsExpr ops (mkSepConjExpr ops pre allocaR) wpRhs))

private def runProgInline : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let some (ops, pre, rhs) ← extractProgEntails? (← instantiateMVars (← goal.getType))
    | throwError "prog_inline: goal must be an entailment `P ⊢ Q`"
  let rhsW ← whnfR rhs
  let nilAlloca := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``AllocaSlot)
  if let some ca := matchApp? rhsW ``wpProgCall 11 then
    let (A, lm, P, ext, cfg, onExit, sym, cc, args, k) :=
      (ca[1]!, ca[2]!, ca[3]!, ca[4]!, ca[5]!, ca[6]!, ca[7]!, ca[8]!, ca[9]!, ca[10]!)
    let some (mf, lookupPf, noAllocas) ← resolveMidFn? P sym
      | throwError "prog_inline: `{P}.fns {sym}` did not reduce to `some mf`"
    let pArch := mkApp7 (mkConst ``progArch) ops.propTy A lm P ext cfg onExit
    let bodyMVar ← mkFreshExprSyntheticOpaqueMVar (← mkInlineBodyTy ops pArch lm ext cfg onExit mf pre k k noAllocas args) `inline
    let pf ← if noAllocas then
      mkAppOptM ``wpProgCall_enter_noAllocas
        #[none, some A, some lm, some P, some ext, some cfg, some onExit, some sym, some cc,
          some mf, some args, some pre, some k, some lookupPf, some (← mkEqRefl cc), some (← mkEqRefl nilAlloca), some bodyMVar]
    else
      mkAppOptM ``wpProgCall_enter
        #[none, some A, some lm, some P, some ext, some cfg, some onExit, some sym, some cc,
          some mf, some args, some pre, some k, some lookupPf, some (← mkEqRefl cc), some bodyMVar]
    goal.assign pf; replaceMainGoal [bodyMVar.mvarId!]; return
  if let some ca := matchApp? rhsW ``wpProgCallN 12 then
    let (A, lm, P, ext, cfg, onExit, dExpr, sym, cc, args, k) :=
      (ca[1]!, ca[2]!, ca[3]!, ca[4]!, ca[5]!, ca[6]!, ca[7]!, ca[8]!, ca[9]!, ca[10]!, ca[11]!)
    let dPred? : Option Expr ← do
      let dW ← whnfR dExpr
      if let some sa := matchApp? dW ``Nat.succ 1 then pure (some sa[0]!)
      else if let some aa := matchApp? dW ``HAdd.hAdd 6 then
        if (← evalNatLit? aa[5]!) == some 1 then pure (some aa[4]!) else pure none
      else if let some n ← evalNatLit? dW then
        if n > 0 then pure (some (mkNatLit (n - 1))) else pure none
      else pure none
    let some dPred := dPred?
      | throwError "prog_inline: `wpProgCallN` depth `{dExpr}` must be a successor `d + 1`"
    let some (mf, lookupPf, noAllocas) ← resolveMidFn? P sym
      | throwError "prog_inline: `{P}.fns {sym}` did not reduce to `some mf`"
    let pArch := mkApp8 (mkConst ``progArchN) ops.propTy A lm P ext cfg onExit dPred
    let bodyMVar ← mkFreshExprSyntheticOpaqueMVar (← mkInlineBodyTy ops pArch lm ext cfg onExit mf pre k k noAllocas args) `inline
    let pf ← if noAllocas then
      mkAppOptM ``wpProgCallN_enter_noAllocas
        #[none, some A, some lm, some P, some ext, some cfg, some onExit, some dPred, some sym, some cc,
          some args, some k, some mf, some pre, some lookupPf, some (← mkEqRefl cc), some (← mkEqRefl nilAlloca), some bodyMVar]
    else
      mkAppOptM ``wpProgCallN_enter
        #[none, some A, some lm, some P, some ext, some cfg, some onExit, some dPred, some sym, some cc,
          some args, some k, some mf, some pre, some lookupPf, some (← mkEqRefl cc), some bodyMVar]
    goal.assign pf; replaceMainGoal [bodyMVar.mvarId!]; return
  let some s ← extractCallSite? rhsW "prog_inline"
    | throwError "prog_inline: unsupported goal head (expected `wpProgCall`, `wpOps (.call :: _)`, or `wpTerm (.tailCall _)`)"
  let (A, lm, P, ext, cfg, onExit) := (s.archArgs[0]!, s.archArgs[1]!, s.archArgs[2]!, s.archArgs[3]!, s.archArgs[4]!, s.archArgs[5]!)
  let some (mf, lookupPf, noAllocas) ← resolveMidFn? P s.sym
    | throwError "prog_inline: `{P}.fns {s.sym}` did not reduce to `some mf`"
  let ccPf ← mkEqRefl s.cc
  let pArch := mkApp7 (mkConst ``progArch) ops.propTy A lm P ext cfg onExit
  let contFn ← if s.isTail then pure s.extra[3]!
    else withLocalDeclD `rets valListTy fun rets => do mkLambdaFVars #[rets] (← mkCallContRhs ops s rets)
  let mkBody := mkInlineBodyTy ops pArch lm ext cfg onExit mf pre contFn contFn noAllocas
  let bodyMVar ← mkFreshExprSyntheticOpaqueMVar (← mkBody s.argVals) `inline
  let hBody ← mkSubstArgPf s.rawArgs s.argVals s.hArgs bodyMVar mkBody
  let headArgs : Array (Option Expr) :=
    if !s.isTail then
      #[none, some A, some lm, some P, some ext, some cfg, some s.extra[0]!, some onExit,
        some s.sym, some s.cc, some mf, some s.argVars, some s.extra[1]!, some s.env, some s.extra[2]!, some pre]
    else
      #[none, some A, some lm, some P, some ext, some cfg, some s.extra[0]!, some onExit,
        some s.extra[1]!, some s.extra[2]!, some s.extra[3]!, some s.sym, some s.cc, some mf, some s.argVars, some s.env, some pre]
  let tailArgs : Array (Option Expr) ←
    if noAllocas then pure #[some lookupPf, some ccPf, some (← mkEqRefl nilAlloca), some hBody]
    else pure #[some lookupPf, some ccPf, some hBody]
  let lem := match s.isTail, noAllocas with
    | false, true  => ``wpProgOps_call_inline_noAllocas
    | false, false => ``wpProgOps_call_inline
    | true,  true  => ``wpProgTerm_tailCall_inline_noAllocas
    | true,  false => ``wpProgTerm_tailCall_inline
  goal.assign (← mkAppOptM lem (headArgs ++ tailArgs)); replaceMainGoal [bodyMVar.mvarId!]

elab "prog_inline" : tactic => runProgInline

/-! ## 4. Bounded-Transparency Auto-Framing & `prog_call` / `prog_ext_call` Tactics -/

/-- Reduce only reducible heads, `let`s, and known spec wrappers (`MidSpec.pre`, `V4CallSpec.pre`,
    `matchGprList`, `mkV4GprSpec`, `v4SpecExact`, `ofCallSpecExact`) via `whnfDefault` — never
    unfolding arbitrary user `SepProp` definitions. -/
private partial def whnfPreHead (ops : IpmOps) (e : Expr) (fuel : Nat := 8) : MetaM Expr := do
  if fuel == 0 then return e
  let e1 ← withTransparency .reducible <| whnf e
  if isIpmEmp ops e1 || (matchSepConj? ops e1).isSome ||
     (matchPure? ops e1).isSome || (matchBupd? ops e1).isSome then
    return e1
  match e1.getAppFn with
  | .proj ``MidSpec _ _ | .proj ``V4CallSpec _ _
  | .const ``MidSpec.pre _ | .const ``MidSpec.post _
  | .const ``V4CallSpec.pre _ | .const ``V4CallSpec.post _ =>
      let e2 ← whnfDefault e1
      if e2 == e1 then return e1 else whnfPreHead ops e2 (fuel - 1)
  | .const nm _ =>
      let s := nm.getString!
      if s == "matchGprList" || s == "mkV4GprSpec" || s == "mkV4SretSpec" ||
         s == "v4SpecExact" || s == "ofCallSpecExact" || s == "ofCallSpecSret" ||
         s == "ofAbiSpecGpr" || s == "pre" || s == "post" || s == "a64" || s == "listGetD" ||
         s == "as64" || s == "fnN" || s.startsWith "fn" && s.length == 3 ||
         s.startsWith "sret" && s.length == 5 || (← isMatcher nm) then
        let e2 ← whnfDefault e1
        if e2 == e1 then return e1 else whnfPreHead ops e2 (fuel - 1)
      else return e1
  | _ => return e1

private def matchSepExists? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e' := e.consumeMData
  if let some a := matchApp? e' ``IpmLogic.sepExistsT 4 then
    return some (a[2]!, a[3]!)
  let fn := e'.getAppFn
  if let some nm := fn.constName? then
    let s := nm.getString!
    if (s == "sepExists" || s == "sepExistsT") && e'.getAppNumArgs ≥ 2 then
      let args := e'.getAppArgs
      return some (args[args.size - 2]!, args[args.size - 1]!)
  return none

private def isPtsToHead (ops : IpmOps) (e : Expr) : Bool :=
  let fn := e.consumeMData.getAppFn
  fn.isConstOf ``IpmLogic.ptsTo ||
    match ops.ptsToHead? with | some h => fn.isConstOf h | none => false

private def isScalarPtsToHead (e : Expr) : Bool :=
  match e.consumeMData.getAppFn.constName? with
  | some n =>
      let s := n.getString!
      s == "ptsToU8" || s == "ptsToU16" || s == "ptsToU32" || s == "ptsToU64"
  | none => false

/-- Bounded leaf-atom matcher at `.reducible` transparency: skips composite `sepConj` nodes,
    short-circuits exact equality and incompatible head categories, and compares IPM atoms
    (`ptsTo`, `ptsToUninit`, `pure`, scalar `ptsToU*`) component-wise at `.reducible` only. -/
private def matchLeafAtomBounded (ops : IpmOps) (atom target : Expr) : MetaM Bool := do
  let (a, t) := (atom.consumeMData, target.consumeMData)
  if (matchSepConj? ops a).isSome then return false
  if a == t then return true
  if let (some (a1, l1), some (a2, l2)) := (matchPtsToUninit? ops a, matchPtsToUninit? ops t) then
    return ← withTransparency .reducible <| (isDefEq a1 a2 <&&> isDefEq l1 l2)
  if (matchPtsToUninit? ops a).isSome || (matchPtsToUninit? ops t).isSome then return false
  if let (some p1, some p2) := (matchPure? ops a, matchPure? ops t) then
    return ← withTransparency .reducible <| isDefEq p1 p2
  if (matchPure? ops a).isSome || (matchPure? ops t).isSome then return false
  let (aPts, tPts) := (isPtsToHead ops a || isScalarPtsToHead a, isPtsToHead ops t || isScalarPtsToHead t)
  if aPts && tPts then
    if let (some (aa, adq, abs, _), some (ta, tdq, tbs, _)) :=
        (← matchPtsTo? ops a, ← matchPtsTo? ops t) then
      if ← withTransparency .reducible <| (isDefEq aa ta <&&> isDefEq adq tdq <&&> isDefEq abs tbs) then
        return true
    return ← withTransparency .reducible <| isDefEq a t
  if aPts || tPts then return false
  match a.getAppFn.constName?, t.getAppFn.constName? with
  | some na, some nt =>
      if na != nt && !(← isReducible na) && !(← isReducible nt) then return false
  | _, _ => pure ()
  withTransparency .reducible <| isDefEq a t

private def pullAtomBounded? (ops : IpmOps) (lhs target : Expr) : MetaM (Option (Expr × Expr)) := do
  match ← buildSepPullBy? ops lhs (fun atom => matchLeafAtomBounded ops atom target) with
  | some (_, rest, pf) => return some (rest, pf)
  | none => return none

/-- Recursively pull every conjunct of `pCallee` out of `lhs`, returning `(frame, hPre, pureGoals, needsBupd)`
    where `hPre : L.Entails lhs (L.sepConj pCallee frame)` (or wrapped in `L.bupd` when `needsBupd = true`).
    Handles unfolded `spec.pre`, pure guards `⌜φ⌝`, `|==>` modalities, `∃ₛ` existentials, and
    `ptsTo a .full bs ⊢ |==> ptsToUninit a n` reclamation cleanly. -/
private partial def autoFramePreWithGoals? (ops : IpmOps) (lhs pCallee : Expr) :
    TacticM (Option (Expr × Expr × List MVarId × Bool)) := do
  if let some lhsInner := matchBupd? ops lhs then
    let some (f, hIn, gs, bIn) ← autoFramePreWithGoals? ops lhsInner pCallee | return none
    let sepPf := mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic pCallee f
    let hInB := if bIn then hIn else
      mkAppN (mkConst ``IpmLogic.entails_trans)
        #[ops.propTy, ops.logic, lhsInner, sepPf, mkApp3 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic sepPf,
          hIn, mkApp3 (mkConst ``IpmLogic.bupd_intro) ops.propTy ops.logic sepPf]
    let hPf := mkAppN (mkConst ``entails_bupd_peel_lhs) #[ops.propTy, ops.logic, lhsInner, sepPf, hInB]
    return some (f, hPf, gs, true)
  let p ← whnfPreHead ops pCallee
  if isIpmEmp ops p then
    return some (lhs, mkApp3 (mkConst ``entails_emp_sepConj_self) ops.propTy ops.logic lhs, [], false)
  if let some (a, b) := matchSepConj? ops p then
    let some (r1, h1, g1, b1) ← autoFramePreWithGoals? ops lhs a | return none
    let some (f, h2, g2, b2) ← autoFramePreWithGoals? ops r1 b | return none
    if !b1 && !b2 then
      return some (f, mkAppN (mkConst ``entails_sepConj_frame_step)
        #[ops.propTy, ops.logic, lhs, a, r1, b, f, h1, h2], g1 ++ g2, false)
    let liftB (src dst h : Expr) (already : Bool) : Expr :=
      if already then h else
        mkAppN (mkConst ``IpmLogic.entails_trans)
          #[ops.propTy, ops.logic, src, dst, mkApp3 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic dst,
            h, mkApp3 (mkConst ``IpmLogic.bupd_intro) ops.propTy ops.logic dst]
    let h1b := liftB lhs (mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic a r1) h1 b1
    let h2b := liftB r1 (mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic b f) h2 b2
    let hPf := mkAppN (mkConst ``entails_bupd_sepConj_frame_step)
      #[ops.propTy, ops.logic, lhs, a, r1, b, f, h1b, h2b]
    return some (f, hPf, g1 ++ g2, true)
  if let some φ := matchPure? ops p then
    if let some (f, hPull) ← pullAtomBounded? ops lhs p then
      let pf := mkAppN (mkConst ``entails_of_eq)
        #[ops.propTy, ops.logic, lhs, mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic p f, hPull]
      return some (f, pf, [], false)
    let hPhi ← mkFreshExprMVar (some φ) (userName := `pure_guard)
    let closed ← tryCloseGoalWith hPhi.mvarId! (← `(tactic| first | rfl | trivial | assumption | decide | omega))
    let pf := mkAppN (mkConst ``entails_pure_sepConj_left) #[ops.propTy, ops.logic, lhs, φ, hPhi]
    return some (lhs, pf, if closed then [] else [hPhi.mvarId!], false)
  if let some inner := matchBupd? ops p then
    let some (f, hIn, gs, bIn) ← autoFramePreWithGoals? ops lhs inner | return none
    let lem := if bIn then ``entails_bupd_wrap_left_bupd else ``entails_bupd_wrap_left
    let pf := mkAppN (mkConst lem) #[ops.propTy, ops.logic, lhs, inner, f, hIn]
    return some (f, pf, gs, bIn)
  if let some (α, Φ) ← matchSepExists? p then
    let xMv ← mkFreshExprMVar (some α)
    let instBody := Expr.beta Φ #[xMv]
    let some (f, hIn, gs, bIn) ← autoFramePreWithGoals? ops lhs instBody | return none
    let lem := if bIn then ``entails_sepExists_intro_frame_bupd else ``entails_sepExists_intro_frame
    let pf := mkAppN (mkConst lem) #[ops.propTy, α, ops.logic, lhs, f, Φ, xMv, hIn]
    return some (f, pf, gs, bIn)
  if let some (f, hPull) ← pullAtomBounded? ops lhs p then
    let persInst? ← try
      -- Direct fast path for `.discarded` read-only `ptsTo` (`.rodata`), independent of backend `IpmLogic` alias
      let directDisc? : Option Expr ← do
        if let some (pAddr, dq, bs, _) ← matchPtsTo? ops p then
          if ← withTransparency .reducible <| isDefEq dq (mkConst ``Dfrac.discarded) then
            let inst := mkApp4 (mkConst ``instIsPersistentPtsToDiscarded) ops.propTy ops.logic pAddr bs
            if ← isDefEq (← inferType inst) (mkApp3 (mkConst ``IsPersistent) ops.propTy ops.logic p) then
              pure (some inst)
            else pure none
          else pure none
        else pure none
      match directDisc? with
      | some inst => pure (some inst)
      | none =>
          let logicW ← whnfDefault ops.logic
          let cur ← IO.getNumHeartbeats
          withTheReader Core.Context (fun ctx =>
            let cap := 5000 * 1000
            let rem := if ctx.maxHeartbeats == 0 then cap else min cap (ctx.maxHeartbeats - (cur - ctx.initHeartbeats))
            { ctx with initHeartbeats := cur, maxHeartbeats := rem }) do
            if let some i ← synthInstance? (mkApp3 (mkConst ``IsPersistent) ops.propTy ops.logic p) then
              pure (some i)
            else
              synthInstance? (mkApp3 (mkConst ``IsPersistent) ops.propTy logicW p)
    catch _ => pure none
    if let some inst := persInst? then
      let pf := mkAppN (mkConst ``entails_pers_dup_pull) #[ops.propTy, ops.logic, lhs, p, f, inst, hPull]
      if ← isDefEq (← inferType pf) (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs
          (mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic p lhs)) then
        return some (lhs, pf, [], false)
    let pf := mkAppN (mkConst ``entails_of_eq)
      #[ops.propTy, ops.logic, lhs, mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic p f, hPull]
    return some (f, pf, [], false)
  if let some (uAddr, uLen) := matchPtsToUninit? ops p then
    for atom in flattenSepConj ops lhs do
      if let some (pAddr, dq, bs, _) ← matchPtsTo? ops atom then
        if ← (withTransparency .reducible <| isDefEq pAddr uAddr) <&&>
             (withTransparency .reducible <| isDefEq dq (mkConst ``Dfrac.full)) then
          let bv8Ty := mkApp (mkConst ``BitVec) (mkNatLit 8)
          let lenTy ← mkEq (mkApp2 (mkConst ``List.length [Level.zero]) bv8Ty bs) uLen
          let hLenMv ← mkFreshExprMVar (some lenTy)
          let ok ← tryCloseGoalWith hLenMv.mvarId! (← `(tactic|
            first | rfl | assumption
                  | (simp only [List.length_cons, List.length_nil, ProofLib.V4.Val.encodeLE_length,
                      ProofLib.V4.MemW.bytes, AsmCore.leBytes16, AsmCore.leBytes32,
                      AsmCore.leBytes64, AsmCore.leBytes128]; try rfl)
                  | decide | omega))
          if let some (f, hPull) ← buildSepPullExact? ops lhs atom then
            let pf := mkAppN (mkConst ``entails_ptsTo_to_uninit_frame)
              #[ops.propTy, ops.logic, lhs, f, uAddr, bs, uLen, hPull, ← instantiateMVars hLenMv]
            return some (f, pf, if ok then [] else [hLenMv.mvarId!], true)
  return none

/-- Recursively pull every conjunct of `pCallee` out of `lhs`, returning `(frame, hPre)` where
    `hPre : L.Entails lhs (L.sepConj pCallee frame)` in `O(N)` time with strictly bounded
    transparency (`withTransparency .reducible` + head-only `whnfDefault`). -/
partial def autoFramePre? (ops : IpmOps) (lhs pCallee : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let p ← whnfPreHead ops pCallee
  if isIpmEmp ops p then
    return some (lhs, mkApp3 (mkConst ``entails_emp_sepConj_self) ops.propTy ops.logic lhs)
  if let some (a, b) := matchSepConj? ops p then
    let some (r1, h1) ← autoFramePre? ops lhs a | return none
    let some (f, h2) ← autoFramePre? ops r1 b | return none
    return some (f, mkAppN (mkConst ``entails_sepConj_frame_step)
      #[ops.propTy, ops.logic, lhs, a, r1, b, f, h1, h2])
  if let some (f, hPull) ← pullAtomBounded? ops lhs p then
    let pf := mkAppN (mkConst ``entails_of_eq)
      #[ops.propTy, ops.logic, lhs, mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic p f, hPull]
    return some (f, pf)
  return none

private def buildCallFrame (ops : IpmOps) (pre pCallee : Expr) (frameOpt? : Option Syntax)
    (autoFrame : Bool) (hTerm : Syntax) (tacName : String) :
    TacticM (Expr × Expr × List MVarId × Bool) := do
  if autoFrame then
    let some (f, hp, pureGs, needsBupd) ← autoFramePreWithGoals? ops pre pCallee
      | throwError "{tacName}: could not automatically pull callee precondition\n  {pCallee}\nfrom LHS\n  {pre}\n(pass explicit `with F` for `{hTerm}` instead)"
    let mut remPureGs : List MVarId := []
    for g in pureGs do
      if !(← g.isAssigned) then
        let closed ← tryCloseGoalWith g (← `(tactic| first | rfl | trivial | assumption | decide | omega))
        if !closed then remPureGs := remPureGs ++ [g]
    return (← denormalizeIpmExpr ops f, hp, remPureGs, needsBupd)
  let f ← match frameOpt? with
    | some fStx => elabTerm fStx (some ops.propTy)
    | none => mkFreshExprMVar (some ops.propTy)
  let preGoal ← mkConcreteEntailsMVar ops pre (mkSepConjExpr ops pCallee f) `pre
  return (f, preGoal, [preGoal.mvarId!], false)

private def resolveCallSpecExpr (hTerm : Syntax) (argValsExpr : Expr) (depth? : Option Expr) (tacName : String) :
    TacticM (Expr × Expr × Expr) := do
  let hSpecRaw ← elabTerm hTerm none
  let hSpecTy ← whnfR (← inferType hSpecRaw)
  let hSpec := if (matchApp? hSpecTy ``MidSpecOk 10).isSome then mkApp hSpecRaw argValsExpr else hSpecRaw
  let some (_, pCallee, wpRhs) ← extractProgEntails? (← instantiateMVars (← inferType hSpec))
    | throwError "{tacName}: `{hTerm}` must prove `P_callee ⊢ wpProgCall ...` or `wpProgCallN ...` or `MidSpecOk ...`"
  let wpRhsW ← whnfR wpRhs
  if depth?.isSome then
    if let some ca := matchApp? wpRhsW ``wpProgCallN 12 then
      return (hSpec, pCallee, ca[11]!)
    throwError "{tacName}: `{hTerm}` RHS must be `wpProgCallN ...` (matching `progArchN`)"
  let some ca := matchApp? wpRhsW ``wpProgCall 11
    | throwError "{tacName}: `{hTerm}` RHS must be `wpProgCall ...`"
  return (hSpec, pCallee, ca[10]!)

/-- Auto-resolve `A.hasCall ext sym cc spec` by walking `*.withCall` chains in `ext`
    (unfolding user wrapper `def`s like `myEnv` without unfolding `withCall` itself). -/
private partial def autoResolveWithCall? (ops : IpmOps) (A ext sym cc : Expr) (fuel : Nat := 32) :
    MetaM (Option (Expr × Expr)) := do
  if fuel == 0 then return none
  let extW ← whnfR ext
  let fn := extW.getAppFn
  let args := extW.getAppArgs
  if let some nm := fn.constName? then
    if nm.getString! == "withCall" && args.size == 4 then
      let (baseEnv, sym', cc', spec') := (args[0]!, args[1]!, args[2]!, args[3]!)
      let mkBranchProps (sp : Expr) : MetaM (Expr × Expr) := do
        let eqS ← mkEq sym sym'
        let eqC ← mkEq cc cc'
        let eqSp ← mkEq sp spec'
        let pLeft ← mkAppM ``And #[eqS, ← mkAppM ``And #[eqC, eqSp]]
        let pRight ← mkAppOptM ``V4Arch.hasCall #[some ops.propTy, some A, some baseEnv, some sym, some cc, some sp]
        pure (pLeft, pRight)
      if ← (withTransparency .default <| isDefEq sym' sym) <&&>
           (withTransparency .default <| isDefEq cc' cc) then
        let expected ← mkAppOptM ``V4Arch.hasCall #[some ops.propTy, some A, some ext, some sym, some cc, some spec']
        let (pLeft, pRight) ← mkBranchProps spec'
        let hAnd ← mkAppM ``And.intro #[← mkEqRefl sym, ← mkAppM ``And.intro #[← mkEqRefl cc, ← mkEqRefl spec']]
        let pf := mkApp3 (mkConst ``Or.inl) pLeft pRight hAnd
        if ← isDefEq (← inferType pf) expected then
          return some (pf, spec')
      if let some (prevPf, prevSpec) ← autoResolveWithCall? ops A baseEnv sym cc (fuel - 1) then
        let expected ← mkAppOptM ``V4Arch.hasCall #[some ops.propTy, some A, some ext, some sym, some cc, some prevSpec]
        let (pLeft, pRight) ← mkBranchProps prevSpec
        let pf := mkApp3 (mkConst ``Or.inr) pLeft pRight prevPf
        if ← isDefEq (← inferType pf) expected then
          return some (pf, prevSpec)
      return none
    if let some extUnf ← unfoldDefinition? extW then
      if extUnf != extW then
        if let some (pf, sp) ← autoResolveWithCall? ops A extUnf sym cc (fuel - 1) then
          let expected ← mkAppOptM ``V4Arch.hasCall #[some ops.propTy, some A, some ext, some sym, some cc, some sp]
          if ← isDefEq (← inferType pf) expected then
            return some (pf, sp)
  return none

private def resolveExtSpec (ops : IpmOps) (A ext sym cc : Expr) (hTerm? : Option Syntax) (tacName : String) :
    TacticM (Expr × Expr) := do
  match hTerm? with
  | none =>
      if let some hit ← autoResolveWithCall? ops A ext sym cc then
        return hit
      throwError "{tacName}: could not auto-resolve external callee `(sym={sym}, cc={cc})` from `withCall` chain in `{ext}`; pass `hExt` explicitly"
  | some hTerm =>
      let hExt ← elabTerm hTerm none
      let specMVar ← mkFreshExprMVar (some (mkApp (mkConst ``V4CallSpec) ops.propTy))
      let hExtTy ← inferType hExt
      let extExpected ← mkAppOptM ``V4Arch.hasCall #[some ops.propTy, some A, some ext, some sym, some cc, some specMVar]
      unless ← isDefEq hExtTy extExpected do
        throwError "{tacName}: `{hTerm}` has type\n  {hExtTy}\nexpected\n  {extExpected}"
      return (hExt, ← instantiateMVars specMVar)

/-- Unpack `∀ rets, (spec.post args rets ∗ F) ⊢ ...` according to optional `as` binders (`as _`,
    `as r0`, `as r0 r1`), closing impossible `Val`/length branches (`⌜False⌝ ∗ F ⊢ _`) automatically. -/
private def unpackCallRetsGoal (contMv : MVarId) (binders : Array (Option Ident)) : TacticM Unit := do
  let gs ← getGoals
  setGoals [contMv]
  let st ← saveState
  try
    let closeFalse : TacticM Unit := withMainContext do
      let g ← getMainGoal
      let gTy ← instantiateMVars (← g.getType)
      let some (ops, lhs, rhs) ← extractProgEntails? gTy
        | throwError "not entails"
      let lhsW ← whnfPreHead ops lhs
      if let some (a, b) := matchSepConj? ops lhsW then
        let aW ← whnfPreHead ops a
        if let some φ := matchPure? ops aW then
          if (← whnfR φ).isConstOf ``False then
            let lam ← withLocalDeclD `hF φ fun hF =>
              mkLambdaFVars #[hF] (mkApp2 (mkConst ``False.elim [Level.zero]) (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic b rhs) hF)
            let pf ← mkAppOptM ``IpmLogic.pure_sepConj_elim_left #[some ops.propTy, some ops.logic, some φ, some b, some rhs, some lam]
            if ← isDefEq (← inferType pf) gTy then
              g.assign pf; setGoals []; return
      ensureIpmEntailsGoal
      evalTactic (← `(tactic|
        first | exact IpmLogic.pure_sepConj_elim_left _ False.elim
              | (refine IpmLogic.entails_trans _ (IpmLogic.sepConj_mono_left _ (by dsimp only; exact IpmLogic.entails_refl _ _)) ?_; exact IpmLogic.pure_sepConj_elim_left _ False.elim)))
    let reducePostHead : TacticM Unit := withMainContext do
      let g ← getMainGoal
      let some (ops, lhs, rhs) ← extractProgEntails? (← instantiateMVars (← g.getType)) | return
      if let some (a, b) := matchSepConj? ops lhs then
        let a' ← whnfPreHead ops a
        if a' != a then
          let newLhs := mkSepConjExpr ops a' b
          replaceMainGoal [← g.change (mkEntailsExpr ops newLhs rhs)]
    let rec unpackList (g : MVarId) (listFVar : FVarId) (rem : List Name) : TacticM MVarId := do
      match rem with
      | [] =>
          let #[nilSg, consSg] ← g.cases listFVar | throwError "unexpected list split"
          setGoals [consSg.mvarId]; closeFalse
          return nilSg.mvarId
      | rName :: rest =>
          let #[nilSg, consSg] ← g.cases listFVar | throwError "unexpected list split"
          setGoals [nilSg.mvarId]; closeFalse
          if consSg.fields.size < 2 then throwError "unexpected cons fields"
          let vFVar := consSg.fields[0]!.fvarId!
          let tlFVar := consSg.fields[1]!.fvarId!
          let #[intSg, v128Sg, boolSg] ← consSg.mvarId.cases vFVar #[⟨false, [`wRet, rName]⟩, ⟨false, []⟩, ⟨false, []⟩]
            | throwError "unexpected Val split"
          setGoals [v128Sg.mvarId]; closeFalse
          setGoals [boolSg.mvarId]; closeFalse
          let wFVar := intSg.fields[0]!.fvarId!
          let tlAfterV := (intSg.subst.apply (mkFVar tlFVar)).fvarId!
          let #[w8Sg, w16Sg, w32Sg, w64Sg] ← intSg.mvarId.cases wFVar | throwError "unexpected W split"
          setGoals [w8Sg.mvarId]; closeFalse
          setGoals [w16Sg.mvarId]; closeFalse
          setGoals [w32Sg.mvarId]; closeFalse
          let tlAfterW := (w64Sg.subst.apply (mkFVar tlAfterV)).fvarId!
          unpackList w64Sg.mvarId tlAfterW rest
    let (retsFVar, g0) ← contMv.intro `rets
    let finalG ← match binders.toList with
      | [none] => unpackList g0 retsFVar []
      | [some r0] => unpackList g0 retsFVar [r0.getId]
      | [some r0, some r1] => unpackList g0 retsFVar [r0.getId, r1.getId]
      | _ => throwError "unsupported binder arity"
    setGoals [finalG]
    reducePostHead; restoreConcreteEntailsGoal
    let finalCont ← getGoals
    setGoals (gs.filter (· != contMv) ++ finalCont)
  catch _ =>
    restoreState st
    setGoals gs

private def runProgCallCore (isExt : Bool) (hTerm? : Option Syntax) (frameOpt? : Option Syntax)
    (autoFrame : Bool) (asBinders? : Option (Array (Option Ident)) := none) :
    TacticM Unit :=
  withOptions (fun o => maxRecDepth.set o (Nat.max (maxRecDepth.get o) 65536)) <| withMainContext do
  let tacName := match isExt, autoFrame with
    | false, true  => "prog_call!"
    | false, false => "prog_call"
    | true,  true  => "prog_ext_call!"
    | true,  false => "prog_ext_call"
  let goal ← getMainGoal
  let some (ops, pre, rhs) ← extractProgEntails? (← instantiateMVars (← goal.getType))
    | throwError "{tacName}: goal must be an entailment `P ⊢ Q`"
  let some s ← extractCallSite? (← whnfR rhs) tacName
    | throwError "{tacName}: unsupported goal head (expected `wpOps (.call :: _)` or `wpTerm (.tailCall _)`)"
  let (A, lm, P, ext, cfg, onExit) := (s.archArgs[0]!, s.archArgs[1]!, s.archArgs[2]!, s.archArgs[3]!, s.archArgs[4]!, s.archArgs[5]!)
  let depthHead : Array (Option Expr) := match s.depth? with | some d => #[some d] | none => #[]
  let headArgs : Array (Option Expr) :=
    if !s.isTail then
      #[none, some A, some lm, some P, some ext, some cfg, some s.extra[0]!, some onExit] ++ depthHead ++
      #[some s.sym, some s.cc, some s.argVars, some s.extra[1]!, some s.env, some s.extra[2]!]
    else
      #[none, some A, some lm, some P, some ext, some cfg, some s.extra[0]!, some onExit,
        some s.extra[1]!, some s.extra[2]!, some s.extra[3]!] ++ depthHead ++
      #[some s.sym, some s.cc, some s.argVars, some s.env]
  let hTermDisplay : Syntax := hTerm?.getD (← `(term| _))
  if !isExt then
    let some hTerm := hTerm? | throwError "{tacName}: missing callee lemma argument"
    let (hSpecRaw, pCallee, qCallee) ← resolveCallSpecExpr hTerm s.argVals s.depth? tacName
    let (frameExpr, hPre, extraGoals, needsBupd) ← buildCallFrame ops pre pCallee frameOpt? autoFrame hTerm tacName
    let contTy ← withLocalDeclD `rets valListTy fun rets => do
      mkForallFVars #[rets] (mkEntailsExpr ops (mkSepConjExpr ops (Expr.beta qCallee #[rets]) frameExpr) (← mkCallContRhs ops s rets))
    let contGoal ← mkFreshExprSyntheticOpaqueMVar contTy `cont
    let hSpec ← mkSubstArgPf s.rawArgs s.argVals s.hArgs hSpecRaw fun vs => do
      let wp := match s.depth? with
        | some d => mkAppN (mkConst ``wpProgCallN) #[ops.propTy, A, lm, P, ext, cfg, onExit, d, s.sym, s.cc, vs, qCallee]
        | none   => mkAppN (mkConst ``wpProgCall) #[ops.propTy, A, lm, P, ext, cfg, onExit, s.sym, s.cc, vs, qCallee]
      return mkEntailsExpr ops pCallee wp
    let lem := match s.depth?.isSome, s.isTail, needsBupd with
      | false, false, false => ``wpProgOps_call_lemma
      | false, false, true  => ``wpProgOps_call_lemma_bupd
      | false, true,  false => ``wpProgTerm_tailCall_lemma
      | false, true,  true  => ``wpProgTerm_tailCall_lemma_bupd
      | true,  false, false => ``wpProgOps_call_depth_lemma
      | true,  false, true  => ``wpProgOps_call_depth_lemma_bupd
      | true,  true,  false => ``wpProgTerm_tailCall_depth_lemma
      | true,  true,  true  => ``wpProgTerm_tailCall_depth_lemma_bupd
    let pf ← mkAppOptM lem (headArgs ++ #[some pre, some pCallee, some frameExpr, some qCallee, none, some hSpec, some hPre, some contGoal])
    goal.assign pf; replaceMainGoal (extraGoals ++ [contGoal.mvarId!])
    if let some bs := asBinders? then unpackCallRetsGoal contGoal.mvarId! bs
    restoreConcreteEntailsGoal
  else
    let noneExpr := mkApp (mkConst ``Option.none [Level.zero]) (mkConst ``MidFn)
    let fnsEqTy ← mkEq (mkApp2 (mkConst ``MidProg.fns) P s.sym) noneExpr
    let (hNone, noneGoals) ← do
      let reflPf := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero])
        (mkApp (mkConst ``Option [Level.zero]) (mkConst ``MidFn)) noneExpr
      if ← isDefEq (← inferType reflPf) fnsEqTy then
        pure (reflPf, ([] : List MVarId))
      else
        let mv ← mkFreshExprMVar (some fnsEqTy) (userName := `ext_none)
        let ok ← tryCloseGoalWith mv.mvarId! (← `(tactic|
          first | rfl | (simp only [MidProg.lookup_add_ne, MidProg.lookup_empty, MidProg.fns]; try rfl)))
        pure (← instantiateMVars mv, if ok then [] else [mv.mvarId!])
    let (hExt, spec) ← resolveExtSpec ops A ext s.sym s.cc hTerm? tacName
    let specPre (vs : Expr) := mkApp3 (mkConst ``V4CallSpec.pre) ops.propTy spec vs
    let (frameExpr, hPreRaw, extraGoals, needsBupd) ← buildCallFrame ops pre (specPre s.argVals) frameOpt? autoFrame hTermDisplay tacName
    let mkContTy (vs : Expr) : MetaM Expr :=
      withLocalDeclD `rets valListTy fun rets => do
        let specPost := mkApp4 (mkConst ``V4CallSpec.post) ops.propTy spec vs rets
        mkForallFVars #[rets] (mkEntailsExpr ops (mkSepConjExpr ops specPost frameExpr) (← mkCallContRhs ops s rets))
    let contGoal ← mkFreshExprSyntheticOpaqueMVar (← mkContTy s.argVals) `cont
    let hPre ← mkSubstArgPf s.rawArgs s.argVals s.hArgs hPreRaw fun vs => do
      let rhsPre := mkSepConjExpr ops (specPre vs) frameExpr
      let rhsPre := if needsBupd then mkApp3 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic rhsPre else rhsPre
      pure (mkEntailsExpr ops pre rhsPre)
    let hCont ← mkSubstArgPf s.rawArgs s.argVals s.hArgs contGoal mkContTy
    let lem := match s.depth?.isSome, s.isTail, needsBupd with
      | false, false, false => ``wpProgOps_call_ext
      | false, false, true  => ``wpProgOps_call_ext_bupd
      | false, true,  false => ``wpProgTerm_tailCall_ext
      | false, true,  true  => ``wpProgTerm_tailCall_ext_bupd
      | true,  false, false => ``wpProgOps_call_depth_ext
      | true,  false, true  => ``wpProgOps_call_depth_ext_bupd
      | true,  true,  false => ``wpProgTerm_tailCall_depth_ext
      | true,  true,  true  => ``wpProgTerm_tailCall_depth_ext_bupd
    let pf ← mkAppOptM lem (headArgs ++ #[some spec, some pre, some frameExpr, some hNone, some hExt, some hPre, some hCont])
    goal.assign pf; replaceMainGoal (noneGoals ++ extraGoals ++ [contGoal.mvarId!])
    if let some bs := asBinders? then unpackCallRetsGoal contGoal.mvarId! bs
    restoreConcreteEntailsGoal

/-- Materialize a `ptsToUninit addr len` atom in the LHS into `∀ bs, bs.length = len → ptsTo addr .full bs`
    at any `wpProgCall`, `wpOps (.call :: _)`, or `wpTerm (.tailCall _)` goal head. -/
private def runProgMaterialize (addrOpt? : Option Syntax) : TacticM Unit :=
  withOptions (fun o => maxRecDepth.set o (Nat.max (maxRecDepth.get o) 65536)) <| withMainContext do
  let goal ← getMainGoal
  let some (ops, pre, rhs) ← extractProgEntails? (← instantiateMVars (← goal.getType))
    | throwError "prog_materialize: goal must be an entailment `P ⊢ Q`"
  let targetAddr? ← addrOpt?.mapM (fun stx => elabTerm stx (some (mkApp (mkConst ``BitVec) (mkNatLit 64))))
  let mut matched? : Option (Expr × Expr × Expr × Expr) := none
  for atom in flattenSepConj ops pre do
    if let some (uAddr, uLen) := matchPtsToUninit? ops atom then
      let addrOk ← match targetAddr? with
        | some ta => withTransparency .reducible <| isDefEq uAddr ta
        | none => pure true
      if addrOk then
        if let some (frame, hPull) ← buildSepPullExact? ops pre atom then
          matched? := some (uAddr, uLen, frame, hPull)
          break
  let some (uAddr, uLen, frame, hPull) := matched?
    | throwError "prog_materialize: no matching `ptsToUninit` atom found in LHS"
  let bv8Ty := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let mkPts (bs : Expr) := match ops.ptsToFn? with
    | some fn => mkApp3 fn uAddr (mkConst ``Dfrac.full) bs
    | none => mkApp5 (mkConst ``IpmLogic.ptsTo) ops.propTy ops.logic uAddr (mkConst ``Dfrac.full) bs
  let frameClean ← denormalizeIpmExpr ops frame
  let contTy ← withLocalDeclD `bs (mkApp (mkConst ``List [Level.zero]) bv8Ty) fun bs => do
    let lenEq ← mkEq (mkApp2 (mkConst ``List.length [Level.zero]) bv8Ty bs) uLen
    mkForallFVars #[bs] (← mkArrow lenEq (mkEntailsExpr ops (mkSepConjExpr ops (mkPts bs) frameClean) rhs))
  let contMv ← mkFreshExprSyntheticOpaqueMVar contTy `materialize
  let rhsW ← whnfR rhs
  let matPf ← do
    if let some ca := matchApp? rhsW ``wpProgCall 11 then
      pure (mkAppN (mkConst ``wpProgCall_materialize_uninit)
        #[ops.propTy, ca[1]!, ca[2]!, ca[3]!, ca[4]!, ca[5]!, ca[6]!, ca[7]!, ca[8]!, ca[9]!, ca[10]!,
          uAddr, uLen, frame, contMv])
    else if let some ca := matchApp? rhsW ``wpProgCallN 12 then
      pure (mkAppN (mkConst ``wpProgCallN_materialize_uninit)
        #[ops.propTy, ca[1]!, ca[2]!, ca[3]!, ca[4]!, ca[5]!, ca[6]!, ca[7]!, ca[8]!, ca[9]!, ca[10]!, ca[11]!,
          uAddr, uLen, frame, contMv])
    else
      let elimInst ← synthInstance (mkApp3 (mkConst ``ElimUninit) ops.propTy ops.logic rhs)
      pure (mkAppN (mkConst ``ElimUninit.elim_uninit) #[ops.propTy, ops.logic, rhs, elimInst, uAddr, uLen, frame, contMv])
  let pf := mkAppN (mkConst ``entails_bupd_pull_uninit_materialize) #[ops.propTy, ops.logic, pre, frame, rhs, uAddr, uLen, hPull, matPf]
  goal.assign pf; replaceMainGoal [contMv.mvarId!]; restoreConcreteEntailsGoal

syntax "prog_call " term (" with " term)? : tactic
syntax "prog_call! " term : tactic
syntax "prog_call! " term " => " "_" : tactic
syntax "prog_call! " term " => " ident : tactic
syntax "prog_call! " term " => " "(" ident ", " ident ")" : tactic
syntax "prog_ext_call " term (" with " term)? : tactic
syntax "prog_ext_call!" : tactic
syntax "prog_ext_call! " "=>" " _" : tactic
syntax "prog_ext_call! " "=>" ident : tactic
syntax "prog_ext_call! " "=>" "(" ident ", " ident ")" : tactic
syntax "prog_ext_call! " term : tactic
syntax "prog_ext_call! " term " => " "_" : tactic
syntax "prog_ext_call! " term " => " ident : tactic
syntax "prog_ext_call! " term " => " "(" ident ", " ident ")" : tactic
syntax "prog_materialize" (ppSpace term)? : tactic

elab_rules : tactic
  | `(tactic| prog_call $h $[with $f]?) => runProgCallCore false (some h) f false
  | `(tactic| prog_call! $h) => runProgCallCore false (some h) none true
  | `(tactic| prog_call! $h => _) => runProgCallCore false (some h) none true (some #[none])
  | `(tactic| prog_call! $h => $r0:ident) => runProgCallCore false (some h) none true (some #[some r0])
  | `(tactic| prog_call! $h => ($r0:ident, $r1:ident)) => runProgCallCore false (some h) none true (some #[some r0, some r1])
  | `(tactic| prog_ext_call $h $[with $f]?) => runProgCallCore true (some h) f false
  | `(tactic| prog_ext_call!) => runProgCallCore true none none true
  | `(tactic| prog_ext_call! => _) => runProgCallCore true none none true (some #[none])
  | `(tactic| prog_ext_call! => $r0:ident) => runProgCallCore true none none true (some #[some r0])
  | `(tactic| prog_ext_call! => ($r0:ident, $r1:ident)) => runProgCallCore true none none true (some #[some r0, some r1])
  | `(tactic| prog_ext_call! $h) => runProgCallCore true (some h) none true
  | `(tactic| prog_ext_call! $h => _) => runProgCallCore true (some h) none true (some #[none])
  | `(tactic| prog_ext_call! $h => $r0:ident) => runProgCallCore true (some h) none true (some #[some r0])
  | `(tactic| prog_ext_call! $h => ($r0:ident, $r1:ident)) => runProgCallCore true (some h) none true (some #[some r0, some r1])
  | `(tactic| prog_materialize $[$a]?) => runProgMaterialize a

/-! ## 5. `remapV4Fn` Reduction, `CorePureEval` Pure Prefix, & `.erased` Block Stepping -/

private partial def evalRemapOpList (opsExpr : Expr) (fuel : Nat := 256) : MetaM Expr := do
  if fuel == 0 then return opsExpr
  let w ← whnfDefault opsExpr
  if (matchApp? w ``List.nil 1).isSome then return w
  if let some c := matchApp? w ``List.cons 3 then
    let hd ← whnfDefault c[1]!
    let hd ←
      if let some pa := matchApp? hd ``Op.pure 2 then
        let p' ← whnfDefault pa[0]!
        let p' ←
          if let some sa := matchApp? p' ``CorePureOp.symAddr 2 then
            pure (mkApp2 (mkConst ``CorePureOp.symAddr) (← whnfDefault sa[0]!) sa[1]!)
          else pure p'
        pure (mkApp2 (mkConst ``Op.pure) p' pa[1]!)
      else if let some ca := matchApp? hd ``Op.call 3 then
        pure (mkApp3 (mkConst ``Op.call) (← whnfDefault ca[0]!) (← whnfDefault ca[1]!) ca[2]!)
      else pure hd
    return mkApp3 (mkConst ``List.cons [Level.zero]) c[0]! hd (← evalRemapOpList c[2]! (fuel - 1))
  return opsExpr

def normalizeRemapInGoal : TacticM Bool := withMainContext do
  let goal ← getMainGoal
  let some (ops, pre, rhs) ← extractProgEntails? (← instantiateMVars (← goal.getType)) | return false
  let rhsW := rhs.consumeMData
  if let some wa := matchApp? rhsW ``wpOps 10 then
    let opList := wa[7]!
    let needsRemap :=
      (matchApp? opList ``List.map 4).isSome ||
      (match matchApp? opList ``List.cons 3 with | some c => (matchApp? c[1]! ``remapOp 3).isSome | none => false)
    if needsRemap then
      let opList' ← evalRemapOpList opList
      let k' ← match wa[9]! with
        | .lam n ty body bi =>
          if let some ta := matchApp? body ``wpTerm 10 then
            if (matchApp? ta[8]! ``remapTerm 3).isSome then
              pure (.lam n ty (mkAppN (mkConst ``wpTerm) (ta.set! 8 (← whnfDefault ta[8]!))) bi)
            else pure wa[9]!
          else pure wa[9]!
        | other => pure other
      if opList' == opList && k' == wa[9]! then return false
      replaceMainGoal [← goal.change (mkEntailsExpr ops pre (mkAppN (mkConst ``wpOps) ((wa.set! 7 opList').set! 9 k')))]
      return true
  if let some ta := matchApp? rhsW ``wpTerm 10 then
    if (matchApp? ta[8]! ``remapTerm 3).isSome then
      let term' ← whnfDefault ta[8]!
      if term' == ta[8]! then return false
      replaceMainGoal [← goal.change (mkEntailsExpr ops pre (mkAppN (mkConst ``wpTerm) (ta.set! 8 term')))]
      return true
  return false

/-- Linear `O(N)` pure-prefix stepper powered by `CorePureEval.evalCorePureOpSafe`. -/
def runProgPurePrefix (maxSteps : Nat := 512) : TacticM Bool := withMainContext do
  let goal ← getMainGoal
  let some (ops, pre, rhs) ← extractProgEntails? (← instantiateMVars (← goal.getType)) | return false
  let some wa := matchApp? rhs ``wpOps 10 | return false
  if !(← whnfR wa[2]!).isConstOf ``LeakModel.erased then return false
  let (arch, envCtx, cfg, ab, onExit, k) := (wa[1]!, wa[3]!, wa[4]!, wa[5]!, wa[6]!, wa[9]!)
  let symAddr := mkApp3 (mkConst ``V4Arch.symAddr) ops.propTy arch envCtx
  let tlsBase := mkApp3 (mkConst ``V4Arch.tlsBase) ops.propTy arch cfg
  let valTy := mkConst ``Val
  let (initElems, tail?) ← unpackListPrefix wa[8]!
  let mut curOps := wa[7]!
  let mut curElems := initElems
  let mut steps : Array (Expr × Expr × Expr × Expr × Expr × Expr) := #[]
  for _ in [:maxSteps] do
    let some ca := matchApp? (← whnfR curOps) ``List.cons 3 | break
    let some pa := matchApp? (← whnfR ca[1]!) ``Op.pure 2 | break
    let some argIdxs ← unpackNatList? pa[1]! | break
    let curEnvExpr := packListPrefix valTy curElems tail?
    let argVals := argIdxs.map (lookupEnvVal curElems curEnvExpr)
    let (newVal, hVal) ← evalCorePureOpSafe symAddr ab tlsBase pa[0]! argVals
    steps := steps.push (pa[0]!, pa[1]!, ca[2]!, curEnvExpr, newVal, hVal)
    curElems := newVal :: curElems
    curOps := ca[2]!
  if steps.isEmpty then return false
  let contWp := mkAppN (mkConst ``wpOps)
    #[ops.propTy, arch, mkConst ``LeakModel.erased, envCtx, cfg, ab, onExit, curOps,
      packListPrefix valTy curElems tail?, k]
  let mv ← mkFreshExprMVar (mkEntailsExpr ops pre contWp)
  let mut pf : Expr := mv
  for idx in [:steps.size] do
    let (pop, argVarsExpr, nextOps, curEnvExpr, newVal, hVal) := steps[steps.size - 1 - idx]!
    pf := mkAppN (mkConst ``wpOps_pure_erased_step_val)
      #[ops.propTy, arch, envCtx, cfg, ab, onExit, pop, argVarsExpr, nextOps,
        curEnvExpr, newVal, k, pre, hVal, pf]
  goal.assign pf; replaceMainGoal [mv.mvarId!]; return true

private def defaultValExpr : Expr :=
  mkApp2 (mkConst ``Val.int) (mkConst ``W.w64) (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0))

private def extractInt64Val? (v : Expr) : MetaM (Option Expr) := do
  if let some a := matchApp? (← whnfR v) ``Val.int 2 then
    if ← withTransparency .reducible <| isDefEq a[0]! (mkConst ``W.w64) then return some a[1]!
  return none

private def extractBoolVal? (v : Expr) : MetaM (Option Expr) := do
  if let some a := matchApp? (← whnfR v) ``Val.bool 1 then return some a[0]!
  return none

private def evalEnvGetListFast? (envExpr varsExpr : Expr) : MetaM (Option (Expr × Expr)) := do
  let some idxs ← unpackNatList? varsExpr | return none
  let (elems, tail?) ← unpackListPrefix envExpr
  if tail?.isSome then
    for idx in idxs do if idx ≥ elems.length then return none
  return some (← evalEnvGetListNorm envExpr varsExpr)

/-- Run `reduceL2RaiseFnBlockProof?` with `maxRecDepth` raised to at least `65536` so 40–100+ op
    `L2.raiseFn` blocks reduce cleanly on block entry without per-file `set_option maxRecDepth`. -/
private def reduceL2RaiseFnBlockProofSafe? (fnExpr blkIdExpr : Expr) (isEntry : Bool) :
    MetaM (Option (Expr × Expr)) :=
  withOptions (fun o => maxRecDepth.set o (Nat.max (maxRecDepth.get o) 65536)) do
    ProofLib.V4.Tactics.reduceL2RaiseFnBlockProof? fnExpr blkIdExpr isEntry

/-- Fast `O(1)` `.erased` block/function entry (with linear `L2.raiseFn` block reduction) +
    `wpOps []` + `wpTerm.{ret,br,condBr}` stepper. -/
def runProgFastStep (allowBlockEnter : Bool := true) : TacticM Bool := withMainContext do
  let goal ← getMainGoal
  let some (ops, pre, rhs0) ← extractProgEntails? (← instantiateMVars (← goal.getType)) | return false
  let rhs ← whnfR rhs0
  if let some fa := matchApp? rhs ``wpFnTerm 11 then
    if (← whnfR fa[2]!).isConstOf ``LeakModel.erased then
      let (fn, args) := (fa[5]!, fa[10]!)
      if allowBlockEnter then
        let (argElems, tail?) ← unpackListPrefix args
        if tail?.isNone then
          let entryExpr := mkApp (mkConst ``V4Fn.entry) fn
          if let some (blk, hBlk) ← reduceL2RaiseFnBlockProofSafe? fn entryExpr true then
            let revArgs := packListPrefix (mkConst ``Val) argElems.reverse none
            let (opsExpr, termExpr) ←
              if blk.isAppOfArity ``V4Block.mk 3 then
                pure (blk.getAppArgs[1]!, blk.getAppArgs[2]!)
              else
                pure (← whnfDefault (mkApp (mkConst ``V4Block.ops) blk),
                      ← whnfDefault (mkApp (mkConst ``V4Block.term) blk))
            let jumpFn := mkAppN (mkConst ``wpBlockTerm)
              #[ops.propTy, fa[1]!, fa[2]!, fa[3]!, fa[4]!, fn, fa[6]!, fa[7]!, fa[8]!, fa[9]!]
            let kLam ← withLocalDeclD `env' valListTy fun env' =>
              mkLambdaFVars #[env'] (mkAppN (mkConst ``wpTerm)
                #[ops.propTy, fa[1]!, fa[2]!, fa[3]!, entryExpr, jumpFn, fa[7]!, fa[8]!, termExpr, env'])
            let nextWp := mkAppN (mkConst ``wpOps)
              #[ops.propTy, fa[1]!, fa[2]!, fa[3]!, fa[4]!, fa[6]!, fa[9]!, opsExpr, revArgs, kLam]
            let mv ← mkFreshExprMVar (mkEntailsExpr ops pre nextWp)
            goal.assign (mkAppN (mkConst ``wpFnTerm_enter_erased_eq)
              #[ops.propTy, fa[1]!, fa[3]!, fa[4]!, fn, fa[6]!, fa[7]!, fa[8]!, fa[9]!,
                args, revArgs, blk, pre, hBlk, ← mkEqRefl revArgs, mv])
            replaceMainGoal [mv.mvarId!]; return true
      let entry ← whnfDefault (mkApp (mkConst ``V4Fn.entry) fn)
      let nextWp := mkAppN (mkConst ``wpBlockTerm)
        #[ops.propTy, fa[1]!, fa[2]!, fa[3]!, fa[4]!, fn, fa[6]!, fa[7]!, fa[8]!, fa[9]!, entry, args]
      let mv ← mkFreshExprMVar (mkEntailsExpr ops pre nextWp)
      goal.assign mv; replaceMainGoal [mv.mvarId!]; return true
  if allowBlockEnter then
    if let some ba := matchApp? rhs ``wpBlockTerm 12 then
      if (← whnfR ba[2]!).isConstOf ``LeakModel.erased then
        let (fn, blkId, args) := (ba[5]!, ba[10]!, ba[11]!)
        let some blkIdx ← evalNatLit? blkId | return false
        let (argElems, tail?) ← unpackListPrefix args
        if tail?.isSome then return false
        let (blk, hBlk) ← do
          if let some (bOut, hL2) ← reduceL2RaiseFnBlockProofSafe? fn blkId false then
            pure (bOut, hL2)
          else
            let lookupW ← whnfDefault (← mkAppM ``GetElem?.getElem? #[mkApp (mkConst ``V4Fn.blocks) fn, mkNatLit blkIdx])
            let some someA := matchApp? lookupW ``Option.some 2 | return false
            pure (someA[1]!, ← mkEqRefl lookupW)
        let revArgs := packListPrefix (mkConst ``Val) argElems.reverse none
        let (opsExpr, termExpr) ←
          if blk.isAppOfArity ``V4Block.mk 3 then
            pure (blk.getAppArgs[1]!, blk.getAppArgs[2]!)
          else
            pure (← whnfDefault (mkApp (mkConst ``V4Block.ops) blk),
                  ← whnfDefault (mkApp (mkConst ``V4Block.term) blk))
        let jumpFn := mkAppN (mkConst ``wpBlockTerm)
          #[ops.propTy, ba[1]!, ba[2]!, ba[3]!, ba[4]!, fn, ba[6]!, ba[7]!, ba[8]!, ba[9]!]
        let kLam ← withLocalDeclD `env' valListTy fun env' =>
          mkLambdaFVars #[env'] (mkAppN (mkConst ``wpTerm)
            #[ops.propTy, ba[1]!, ba[2]!, ba[3]!, blkId, jumpFn, ba[7]!, ba[8]!, termExpr, env'])
        let nextWp := mkAppN (mkConst ``wpOps)
          #[ops.propTy, ba[1]!, ba[2]!, ba[3]!, ba[4]!, ba[6]!, ba[9]!, opsExpr, revArgs, kLam]
        let mv ← mkFreshExprMVar (mkEntailsExpr ops pre nextWp)
        goal.assign (mkAppN (mkConst ``wpBlockTerm_enter_erased_eq)
          #[ops.propTy, ba[1]!, ba[3]!, ba[4]!, fn, ba[6]!, ba[7]!, ba[8]!, ba[9]!,
            blkId, args, revArgs, blk, pre, hBlk, ← mkEqRefl revArgs, mv])
        replaceMainGoal [mv.mvarId!]; return true
  if let some wa := matchApp? rhs ``wpOps 10 then
    if (← whnfR wa[2]!).isConstOf ``LeakModel.erased && (matchApp? (← whnfR wa[7]!) ``List.nil 1).isSome then
      let mv ← mkFreshExprMVar (mkEntailsExpr ops pre (Expr.beta wa[9]! #[wa[8]!]))
      goal.assign (mkAppN (mkConst ``wpOps_nil_erased)
        #[ops.propTy, wa[1]!, wa[3]!, wa[4]!, wa[5]!, wa[6]!, wa[8]!, wa[9]!, pre, mv])
      replaceMainGoal [mv.mvarId!]; return true
  if let some ta := matchApp? rhs ``wpTerm 10 then
    if (← whnfR ta[2]!).isConstOf ``LeakModel.erased then
      let (termW, env) := (← whnfR ta[8]!, ta[9]!)
      if let some ra := matchApp? termW ``Term.ret 1 then
        if let some (vals, hVals) ← evalEnvGetListFast? env ra[0]! then
          let mv ← mkFreshExprMVar (mkEntailsExpr ops pre (Expr.beta ta[6]! #[vals]))
          let hPost ← mkSubstArgPf (mkApp2 (mkConst ``envGetList) env ra[0]!) vals hVals mv fun vs =>
            pure (mkEntailsExpr ops pre (mkApp ta[6]! vs))
          goal.assign (mkAppN (mkConst ``wpTerm_ret_erased)
            #[ops.propTy, ta[1]!, ta[3]!, ta[4]!, ta[5]!, ta[6]!, ta[7]!, ra[0]!, env, pre, hPost])
          replaceMainGoal [mv.mvarId!]; return true
      if let some ba := matchApp? termW ``Term.br 2 then
        if let some (vals, hVals) ← evalEnvGetListFast? env ba[1]! then
          let mv ← mkFreshExprMVar (mkEntailsExpr ops pre (Expr.beta ta[5]! #[ba[0]!, vals]))
          let hJump ← mkSubstArgPf (mkApp2 (mkConst ``envGetList) env ba[1]!) vals hVals mv fun vs =>
            pure (mkEntailsExpr ops pre (mkApp2 ta[5]! ba[0]! vs))
          goal.assign (mkAppN (mkConst ``wpTerm_br_erased)
            #[ops.propTy, ta[1]!, ta[3]!, ta[4]!, ta[5]!, ta[6]!, ta[7]!, ba[0]!, ba[1]!, env, pre, hJump])
          replaceMainGoal [mv.mvarId!]; return true
      if let some ca := matchApp? termW ``Term.condBr 5 then
        let some cIdx ← evalNatLit? ca[0]! | return false
        let (elems, tail?) ← unpackListPrefix env
        if tail?.isSome && cIdx ≥ elems.length then return false
        let some cond ← extractBoolVal? ((elems[cIdx]?).getD defaultValExpr) | return false
        let hCond ← do
          let fast? ← if cIdx == 0 then
            pure ((matchApp? (← whnfR env) ``List.cons 3).map (mkApp2 (mkConst ``envGet_zero_asBool) cond ·[2]!))
          else pure none
          match fast? with
          | some pf => pure pf
          | none =>
              let (_, hGet) ← evalEnvGetPf env ca[0]!
              mkEqTrans (← mkAppM ``congrArg #[mkConst ``Val.asBool, hGet]) (mkApp (mkConst ``val_asBool_bool) cond)
        let condW := cond.consumeMData
        if condW.isConstOf ``Bool.true || condW.isConstOf ``Bool.false then
          let isT := condW.isConstOf ``Bool.true
          let (tgt, argVs, lem) := if isT then (ca[1]!, ca[2]!, ``wpTerm_condBr_true_erased)
            else (ca[3]!, ca[4]!, ``wpTerm_condBr_false_erased)
          if let some (vals, hVs) ← evalEnvGetListFast? env argVs then
            let mv ← mkFreshExprMVar (mkEntailsExpr ops pre (Expr.beta ta[5]! #[tgt, vals]))
            let hNext ← mkSubstArgPf (mkApp2 (mkConst ``envGetList) env argVs) vals hVs mv fun vs =>
              pure (mkEntailsExpr ops pre (mkApp2 ta[5]! tgt vs))
            goal.assign (mkAppN (mkConst lem)
              #[ops.propTy, ta[1]!, ta[3]!, ta[4]!, ta[5]!, ta[6]!, ta[7]!,
                ca[0]!, ca[1]!, ca[2]!, ca[3]!, ca[4]!, env, pre, hCond, hNext])
            replaceMainGoal [mv.mvarId!]; return true
        if let (some (tVals, hT), some (fVals, hF)) :=
            (← evalEnvGetListFast? env ca[2]!, ← evalEnvGetListFast? env ca[4]!) then
          let (tNext, fNext) := (Expr.beta ta[5]! #[ca[1]!, tVals], Expr.beta ta[5]! #[ca[3]!, fVals])
          let eqCond := mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkConst ``Bool) cond (mkConst ``Bool.true)
          let decInst := mkApp2 (mkConst ``instDecidableEqBool) cond (mkConst ``Bool.true)
          let mv ← mkFreshExprMVar (mkEntailsExpr ops pre (mkApp5 (mkConst ``ite [Level.succ Level.zero]) ops.propTy eqCond decInst tNext fNext))
          goal.assign (mkAppN (mkConst ``wpTerm_condBr_erased_eq)
            #[ops.propTy, ta[1]!, ta[3]!, ta[4]!, ca[1]!, ca[3]!, ta[5]!, ta[6]!, ta[7]!,
              ca[0]!, ca[2]!, ca[4]!, env, tVals, fVals, cond, decInst, pre, tNext, fNext,
              hCond, hT, hF, ← mkEqRefl tNext, ← mkEqRefl fNext, mv])
          replaceMainGoal [mv.mvarId!]; return true
      if let some sw := matchApp? termW ``Term.switch 3 then
        let some sIdx ← evalNatLit? sw[0]! | return false
        let (elems, tail?) ← unpackListPrefix env
        if tail?.isSome && sIdx ≥ elems.length then return false
        let scrutVal := (elems[sIdx]?).getD defaultValExpr
        let idxOpt? : Option Nat ← do
          let vW ← whnfR scrutVal
          if let some ia := matchApp? vW ``Val.int 2 then
            if let some (_, k) ← extractBvLit? ia[1]! then
              if k < 2 ^ 16 then pure (some k) else pure none
            else pure none
          else pure none
        if let some idxVal := idxOpt? then
          let idxExpr := mkNatLit idxVal
          let (_, hGet) ← evalEnvGetPf env sw[0]!
          let scrutNat := mkApp (mkConst ``Val.asNat) scrutVal
          let hAsNatEq ← mkEqRefl idxExpr
          if ← isDefEq (← inferType hAsNatEq) (← mkEq scrutNat idxExpr) then
            let hScrut ← mkEqTrans (← mkAppM ``congrArg #[mkConst ``Val.asNat, hGet]) hAsNatEq
            let defThunk := Expr.lam `_ (mkConst ``Unit) sw[2]! .default
            let armLookup ← whnfDefault (← mkAppM ``HOrElse.hOrElse
              #[← mkAppM ``GetElem?.getElem? #[sw[1]!, idxExpr], defThunk])
            if let some someA := matchApp? armLookup ``Option.some 2 then
              if let some pairA := matchApp? (← whnfDefault someA[1]!) ``Prod.mk 4 then
                let (tgt, argVs) := (pairA[2]!, pairA[3]!)
                if let some (vals, hVals) ← evalEnvGetListFast? env argVs then
                  let mv ← mkFreshExprMVar (mkEntailsExpr ops pre (Expr.beta ta[5]! #[tgt, vals]))
                  let hTarget := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (← inferType armLookup) armLookup
                  goal.assign (mkAppN (mkConst ``wpTerm_switch_erased)
                    #[ops.propTy, ta[1]!, ta[3]!, ta[4]!, ta[5]!, ta[6]!, ta[7]!,
                      sw[0]!, sw[1]!, sw[2]!, env, pre, idxExpr, tgt, argVs, vals,
                      hScrut, hTarget, hVals, mv])
                  replaceMainGoal [mv.mvarId!]; return true
  return false

structure ErasedLoadSite where
  goal : MVarId
  target : Expr
  ops : IpmOps
  pre : Expr
  wa : Array Expr
  memW : Expr
  addrVar : Expr
  rest : Expr
  addrExpr : Expr
  hGetAs64 : Expr

def extractErasedLoad? (onlyW8 : Bool := false) : TacticM (Option ErasedLoadSite) := withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some (ops, pre, rhs) ← extractProgEntails? target | return none
  let some wa := matchApp? (← whnfR rhs) ``wpOps 10 | return none
  if !(← whnfR wa[2]!).isConstOf ``LeakModel.erased then return none
  let some (opHead, rest) ← matchOpCons? wa[7]! | return none
  let some la := matchApp? (← whnfR opHead) ``Op.load 2 | return none
  if onlyW8 && !(← whnfR la[0]!).isConstOf ``MemW.w8 then return none
  let (memW, addrVar, env) := (la[0]!, la[1]!, wa[8]!)
  let some addrIdx ← evalNatLit? addrVar | return none
  let (elems, tail?) ← unpackListPrefix env
  if tail?.isSome && addrIdx ≥ elems.length then return none
  let (_, hGet) ← evalEnvGetPf env addrVar
  let some addrExpr ← extractInt64Val? ((elems[addrIdx]?).getD defaultValExpr) | return none
  let hGetAs64 ← mkEqTrans (← mkAppM ``congrArg #[mkConst ``Val.as64, hGet]) (mkApp (mkConst ``val_as64_int) addrExpr)
  return some { goal, target, ops, pre, wa, memW, addrVar, rest, addrExpr, hGetAs64 }

/-- Step a leading `Op.load` against `ptsToUninit a w.bytes` in the LHS, preserving concrete `⊢`. -/
private def runProgLoadUninit : TacticM Bool := withMainContext do
  let some s ← extractErasedLoad? | return false
  let (arch, envCtx, cfg, ab, onExit, env, k) := (s.wa[1]!, s.wa[3]!, s.wa[4]!, s.wa[5]!, s.wa[6]!, s.wa[8]!, s.wa[9]!)
  let wBytes := mkApp (mkConst ``MemW.bytes) s.memW
  let bv8Ty := mkApp (mkConst ``BitVec) (mkNatLit 8)
  for atom in flattenSepConj s.ops s.pre do
    if let some (uAddr, uLen) := matchPtsToUninit? s.ops atom then
      if ← (withTransparency .reducible <| isDefEq uAddr s.addrExpr) <&&>
           (withTransparency .default <| isDefEq uLen wBytes) then
        if let some (frame, hPull) ← buildSepPullExact? s.ops s.pre atom then
          let contTy ← withLocalDeclD `bs (mkApp (mkConst ``List [Level.zero]) bv8Ty) fun bs => do
            let lenEq ← mkEq (mkApp2 (mkConst ``List.length [Level.zero]) bv8Ty bs) wBytes
            let pts := match s.ops.ptsToFn? with
              | some fn => mkApp3 fn uAddr (mkConst ``Dfrac.full) bs
              | none => mkApp5 (mkConst ``IpmLogic.ptsTo) s.ops.propTy s.ops.logic uAddr (mkConst ``Dfrac.full) bs
            let lhs' := mkSepConjExpr s.ops pts (← denormalizeIpmExpr s.ops frame)
            let env' := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Val) (mkApp2 (mkConst ``Val.decodeLE) s.memW bs) env
            let rhs' := mkApp10 (mkConst ``wpOps) s.ops.propTy arch (mkConst ``LeakModel.erased) envCtx cfg ab onExit s.rest env' k
            mkForallFVars #[bs] (← mkArrow lenEq (mkEntailsExpr s.ops lhs' rhs'))
          let contGoal ← mkFreshExprSyntheticOpaqueMVar contTy `uninit_load
          s.goal.assign (← mkAppOptM ``wpOps_load_uninit_pulled_erased
            #[none, some arch, some envCtx, some cfg, some ab, some onExit, some s.memW, some s.addrVar,
              some s.rest, some env, some k, some s.pre, some frame, some uAddr, some hPull, some s.hGetAs64, some contGoal])
          replaceMainGoal [contGoal.mvarId!]; restoreConcreteEntailsGoal; return true
  return false

private def withBoundedHeartbeats {α : Type} (budget : Nat) (x : TacticM α) : TacticM α := do
  let cur ← IO.getNumHeartbeats
  withTheReader Core.Context (fun ctx =>
    let cap := budget * 1000
    let rem := if ctx.maxHeartbeats == 0 then cap else min cap (ctx.maxHeartbeats - (cur - ctx.initHeartbeats))
    { ctx with initHeartbeats := cur, maxHeartbeats := rem }) x

/-- Step a leading `Op.load .w8` directly from byte 0 of a scalar `ptsToU64` / `ptsToU32` /
    `ptsToU16` cell (preserving the scalar `ptsToU*` atom intact on the LHS). -/
def runProgLoadScalarByte0 : TacticM Bool := withMainContext do
  let some s ← extractErasedLoad? true | return false
  let (arch, envCtx, cfg, ab, onExit, env, k) := (s.wa[1]!, s.wa[3]!, s.wa[4]!, s.wa[5]!, s.wa[6]!, s.wa[8]!, s.wa[9]!)
  for atom in flattenSepConj s.ops s.pre do
    if isScalarPtsToHead atom then
      if let some (pBase, dq, bs, true) ← matchPtsTo? s.ops atom then
        if ← withTransparency .reducible <| isDefEq pBase s.addrExpr then
          let bsC := bs.consumeMData
          let headInfo? : Option (Expr × Expr × Expr) ← do
            if let some a := matchApp? bsC ``AsmCore.leBytes64 1 then
              let v := a[0]!
              let b0 := mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 64) (mkNatLit 8) v
              let hCons := mkApp (mkConst ``leBytes64_head_eq) v
              pure (some (b0, hCons, (← inferType hCons)))
            else if let some a := matchApp? bsC ``AsmCore.leBytes32 1 then
              let v := a[0]!
              let b0 := mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 32) (mkNatLit 8) v
              let hCons := mkApp (mkConst ``leBytes32_head_eq) v
              pure (some (b0, hCons, (← inferType hCons)))
            else if let some a := matchApp? bsC ``AsmCore.leBytes16 1 then
              let v := a[0]!
              let b0 := mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 16) (mkNatLit 8) v
              let hCons := mkApp (mkConst ``leBytes16_head_eq) v
              pure (some (b0, hCons, (← inferType hCons)))
            else pure none
          if let some (b0, hCons, hConsTy) := headInfo? then
            if let some (_, _, rhsEq) := hConsTy.eq? then
              if let some consA := matchApp? rhsEq ``List.cons 3 then
                if let some (frame, hPull) ← buildSepPullExact? s.ops s.pre atom then
                  let env' := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Val)
                    (mkApp2 (mkConst ``Val.int) (mkConst ``W.w8) b0) env
                  let rhs' := mkApp10 (mkConst ``wpOps) s.ops.propTy arch (mkConst ``LeakModel.erased)
                    envCtx cfg ab onExit s.rest env' k
                  let contGoal ← mkConcreteEntailsMVar s.ops s.pre rhs' `byte0_load
                  let pf ← mkAppOptM ``wpOps_load_byte0_eq_pulled_erased
                    #[none, some arch, some envCtx, some cfg, some ab, some onExit, some s.addrVar,
                      some s.rest, some env, some k, some s.pre, some frame, some pBase, some dq,
                      some bs, some consA[2]!, some b0, some hPull, some s.hGetAs64, some hCons, some contGoal]
                  let ok ← try withBoundedHeartbeats 25000 (isDefEq (← inferType pf) s.target) catch _ => pure false
                  if ok then
                    s.goal.assign pf; replaceMainGoal [contGoal.mvarId!]; restoreConcreteEntailsGoal; return true
  return false

/-- Try stepping a leading `Op.load w` directly from a whole-buffer `ptsTo base dq bs` at
    `base + BitVec.ofNat 64 off` or `base`, discharging `off + w.bytes ≤ bs.length` via `omega`/`decide`.
    Specializes `.w8` to `Val.int .w8 bs[off]`. -/
def runProgLoadSlice : TacticM Bool := withMainContext do
  let some s ← extractErasedLoad? false | return false
  let (arch, envCtx, cfg, ab, onExit, env, k) := (s.wa[1]!, s.wa[3]!, s.wa[4]!, s.wa[5]!, s.wa[6]!, s.wa[8]!, s.wa[9]!)
  let isW8 := (← whnfR s.memW).isConstOf ``MemW.w8
  let mut candidates : Array (Expr × Expr × Option Expr) := #[]
  if let some addA := matchApp? s.addrExpr.consumeMData ``HAdd.hAdd 6 then
    if let some (_, kOff) ← extractBvLit? addA[5]! then
      candidates := candidates.push (addA[4]!, mkNatLit kOff, none)
    else if let some ofn := matchApp? addA[5]!.consumeMData ``BitVec.ofNat 2 then
      candidates := candidates.push (addA[4]!, ofn[1]!, none)
  candidates := candidates.push (s.addrExpr, mkNatLit 0, some (← mkAppM ``bv_add_zero #[s.addrExpr]))
  let bv8Ty := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let bsListTy := mkApp (mkConst ``List [Level.zero]) bv8Ty
  let getInst := mkApp (mkConst ``List.instGetElemNatLtLength [Level.zero]) bv8Ty
  let wBytes := mkApp (mkConst ``MemW.bytes) s.memW
  for atom in flattenSepConj s.ops s.pre do
    if let some (pBase, dq, bs, wasUnfolded) ← matchPtsTo? s.ops atom then
      if wasUnfolded then continue
      for (candBase, offExpr, hZero?) in candidates do
        if ← withTransparency .reducible <| isDefEq pBase candBase then
          if isW8 then
            let ltMv ← mkFreshExprMVar (some (← mkAppM ``LT.lt #[offExpr, mkApp2 (mkConst ``List.length [Level.zero]) bv8Ty bs]))
            if ← tryCloseGoalWith ltMv.mvarId! (← `(tactic| first | omega | decide)) then
              if let some (frame, hPull) ← buildSepPullExact? s.ops s.pre atom then
                let hAddr ← match hZero? with
                  | some hZ => mkEqTrans s.hGetAs64 (← mkEqSymm hZ)
                  | none => pure s.hGetAs64
                let hLt ← instantiateMVars ltMv
                let byteExpr ← mkAppOptM ``GetElem.getElem
                  #[some bsListTy, some (mkConst ``Nat), some bv8Ty, none, some getInst, some bs, some offExpr, some hLt]
                let env' := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Val) (mkApp2 (mkConst ``Val.int) (mkConst ``W.w8) byteExpr) env
                let rhs' := mkApp10 (mkConst ``wpOps) s.ops.propTy arch (mkConst ``LeakModel.erased) envCtx cfg ab onExit s.rest env' k
                let contGoal ← mkConcreteEntailsMVar s.ops s.pre rhs' `slice_load
                let pf ← mkAppOptM ``wpOps_load_slice_u8_pulled_erased
                  #[none, some arch, some envCtx, some cfg, some ab, some onExit, some s.addrVar,
                    some s.rest, some env, some k, some s.pre, some frame, some pBase, some dq, some bs,
                    some offExpr, some hPull, some hAddr, some hLt, some contGoal]
                let ok ← try withBoundedHeartbeats 25000 (isDefEq (← inferType pf) s.target) catch _ => pure false
                if ok then
                  s.goal.assign pf; replaceMainGoal [contGoal.mvarId!]; restoreConcreteEntailsGoal; return true
          else
            let boundTy ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offExpr, wBytes],
              mkApp2 (mkConst ``List.length [Level.zero]) bv8Ty bs]
            let boundMv ← mkFreshExprMVar (some boundTy)
            if ← tryCloseGoalWith boundMv.mvarId! (← `(tactic| first | (simp only [ProofLib.V4.MemW.bytes]; omega) | omega | decide)) then
              if let some (frame, hPull) ← buildSepPullExact? s.ops s.pre atom then
                let hAddr ← match hZero? with
                  | some hZ => mkEqTrans s.hGetAs64 (← mkEqSymm hZ)
                  | none => pure s.hGetAs64
                let hBound ← instantiateMVars boundMv
                let dropBs := mkApp3 (mkConst ``List.drop [Level.zero]) bv8Ty offExpr bs
                let sliceBs := mkApp3 (mkConst ``List.take [Level.zero]) bv8Ty wBytes dropBs
                let decoded := mkApp2 (mkConst ``Val.decodeLE) s.memW sliceBs
                let env' := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Val) decoded env
                let rhs' := mkApp10 (mkConst ``wpOps) s.ops.propTy arch (mkConst ``LeakModel.erased) envCtx cfg ab onExit s.rest env' k
                let contGoal ← mkConcreteEntailsMVar s.ops s.pre rhs' `slice_load
                let pf ← mkAppOptM ``wpOps_load_slice_pulled_erased
                  #[none, some arch, some envCtx, some cfg, some ab, some onExit, some s.memW, some s.addrVar,
                    some s.rest, some env, some k, some s.pre, some frame, some pBase, some dq, some bs,
                    some offExpr, some hPull, some hAddr, some hBound, some contGoal]
                let ok ← try withBoundedHeartbeats 25000 (isDefEq (← inferType pf) s.target) catch _ => pure false
                if ok then
                  s.goal.assign pf; replaceMainGoal [contGoal.mvarId!]; restoreConcreteEntailsGoal; return true
  return false

/-- Fast native `.store w addrVar valVar` stepper against exact `ptsTo a .full bs` (including scalar
    `ptsToU*`) or exact `ptsToUninit a w.bytes`, avoiding `wp_erased_step` heartbeat/recDepth blowup. -/
def runProgStoreExact : TacticM Bool := withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some (ops, pre, rhs) ← extractProgEntails? target | return false
  let some wa := matchApp? (← whnfR rhs) ``wpOps 10 | return false
  if !(← whnfR wa[2]!).isConstOf ``LeakModel.erased then return false
  let some (opHead, rest) ← matchOpCons? wa[7]! | return false
  let some sa := matchApp? (← whnfR opHead) ``Op.store 3 | return false
  let (memW, addrVar, valVar, env) := (sa[0]!, sa[1]!, sa[2]!, wa[8]!)
  let (arch, envCtx, cfg, ab, onExit, k) := (wa[1]!, wa[3]!, wa[4]!, wa[5]!, wa[6]!, wa[9]!)
  let some addrIdx ← evalNatLit? addrVar | return false
  let some valIdx ← evalNatLit? valVar | return false
  let (elems, tail?) ← unpackListPrefix env
  if tail?.isSome && (addrIdx ≥ elems.length || valIdx ≥ elems.length) then return false
  let (_, hGetA) ← evalEnvGetPf env addrVar
  let some addrExpr ← extractInt64Val? ((elems[addrIdx]?).getD defaultValExpr) | return false
  let hAddr ← mkEqTrans (← mkAppM ``congrArg #[mkConst ``Val.as64, hGetA]) (mkApp (mkConst ``val_as64_int) addrExpr)
  let (valExpr, hVal) ← evalEnvGetPf env valVar
  let wBytes := mkApp (mkConst ``MemW.bytes) memW
  let bv8Ty := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let encVal := mkApp2 (mkConst ``Val.encodeLE) memW valExpr
  let mkPtsFull (a bs : Expr) := match ops.ptsToFn? with
    | some fn => mkApp3 fn a (mkConst ``Dfrac.full) bs
    | none => mkApp5 (mkConst ``IpmLogic.ptsTo) ops.propTy ops.logic a (mkConst ``Dfrac.full) bs
  let rhs' := mkApp10 (mkConst ``wpOps) ops.propTy arch (mkConst ``LeakModel.erased) envCtx cfg ab onExit rest env k
  for atom in flattenSepConj ops pre do
    if let some (uAddr, uLen) := matchPtsToUninit? ops atom then
      if ← (withTransparency .reducible <| isDefEq uAddr addrExpr) <&&>
           (withTransparency .default <| isDefEq uLen wBytes) then
        if let some (frame, hPull) ← buildSepPullExact? ops pre atom then
          let frameClean ← denormalizeIpmExpr ops frame
          let contGoal ← mkConcreteEntailsMVar ops (mkSepConjExpr ops (mkPtsFull uAddr encVal) frameClean) rhs' `store_uninit
          let pf ← mkAppOptM ``wpOps_store_uninit_exact_pulled_erased
            #[none, some arch, some envCtx, some cfg, some ab, some onExit, some memW, some addrVar,
              some valVar, some rest, some env, some k, some pre, some frame, some uAddr, some valExpr,
              some hPull, some hAddr, some hVal, some contGoal]
          let ok ← try withBoundedHeartbeats 25000 (isDefEq (← inferType pf) target) catch _ => pure false
          if ok then
            goal.assign pf; replaceMainGoal [contGoal.mvarId!]; restoreConcreteEntailsGoal; return true
    if let some (pAddr, dq, oldBs, _) ← matchPtsTo? ops atom then
      if ← (withTransparency .reducible <| isDefEq pAddr addrExpr) <&&>
           (withTransparency .reducible <| isDefEq dq (mkConst ``Dfrac.full)) then
        let lenTy ← mkEq (mkApp2 (mkConst ``List.length [Level.zero]) bv8Ty oldBs) wBytes
        let hLenMv ← mkFreshExprMVar (some lenTy)
        if ← tryCloseGoalWith hLenMv.mvarId! (← `(tactic|
            first | rfl | assumption
                  | (simp only [List.length_cons, List.length_nil, ProofLib.V4.Val.encodeLE_length,
                      ProofLib.V4.MemW.bytes, AsmCore.leBytes16, AsmCore.leBytes32,
                      AsmCore.leBytes64, AsmCore.leBytes128]; try rfl)
                  | decide | omega)) then
          if let some (frame, hPull) ← buildSepPullExact? ops pre atom then
            let frameClean ← denormalizeIpmExpr ops frame
            let contGoal ← mkConcreteEntailsMVar ops (mkSepConjExpr ops (mkPtsFull pAddr encVal) frameClean) rhs' `store_full
            let pf ← mkAppOptM ``wpOps_store_full_pulled_erased
              #[none, some arch, some envCtx, some cfg, some ab, some onExit, some memW, some addrVar,
                some valVar, some rest, some env, some k, some pre, some frame, some pAddr, some oldBs, some valExpr,
                some hPull, some hAddr, some hVal, some (← instantiateMVars hLenMv), some contGoal]
            let ok ← try withBoundedHeartbeats 25000 (isDefEq (← inferType pf) target) catch _ => pure false
            if ok then
              goal.assign pf; replaceMainGoal [contGoal.mvarId!]; restoreConcreteEntailsGoal; return true
  return false

/-! ### Extensible `Op.isaRaw` Stepper Registry (`@[prog_isa_raw]` / `prog_isa_raw`) -/

/-- Persistent environment registry mapping optional numeric `RawId` (`some id` for exact opcode
    steppers, `none` for generic fallbacks) to deterministic `Op.isaRaw` stepper theorem names. -/
initialize progIsaRawExt :
    SimplePersistentEnvExtension (Option Nat × Name) (Std.HashMap (Option Nat) (Array Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (key, decl) =>
      m.insert key ((m.getD key #[]).push decl)
    addImportedFn := fun arr =>
      arr.foldl (init := {}) fun m entries =>
        entries.foldl (init := m) fun m' (key, decl) =>
          m'.insert key ((m'.getD key #[]).push decl)
  }

/-- Register a deterministic `Op.isaRaw` stepper theorem for `prog_isa_raw` / `prog_steps`. -/
def registerProgIsaRaw (key : Option Nat) (decl : Name) : CoreM Unit :=
  modifyEnv fun env => progIsaRawExt.addEntry env (key, decl)

syntax (name := progIsaRawAttr) "prog_isa_raw" (ppSpace num)? : attr

initialize registerBuiltinAttribute {
  name := `progIsaRawAttr
  descr := "Register a deterministic `Op.isaRaw` stepper theorem for `prog_isa_raw` and `prog_steps`"
  add := fun decl stx _ => do
    let key? : Option Nat ← match stx with
      | `(attr| prog_isa_raw $n:num) => pure (some n.getNat)
      | `(attr| prog_isa_raw) => pure none
      | _ => throwError "invalid `prog_isa_raw` attribute syntax"
    registerProgIsaRaw key? decl
}

/-- Try stepping a leading `Op.isaRaw id argVars` via registered deterministic `@[prog_isa_raw]`
    stepper theorems (exact `RawId` hits first, then generic fallbacks). -/
def runProgIsaRaw : TacticM Bool := withMainContext do
  let goal ← getMainGoal
  let target0 ← instantiateMVars (← goal.getType)
  let some (ops, pre, rhs0) ← extractProgEntails? target0 | return false
  let some wa := matchApp? (← whnfR rhs0) ``wpOps 10 | return false
  if !(← whnfR wa[2]!).isConstOf ``LeakModel.erased then return false
  let some (opHead, _) ← matchOpCons? wa[7]! | return false
  let some ra := matchApp? (← whnfR opHead) ``Op.isaRaw 2 | return false
  let some rawId ← evalNatLit? ra[0]! | return false
  let extMap := progIsaRawExt.getState (← getEnv)
  let cands := (extMap.getD (some rawId) #[]) ++ (extMap.getD none #[])
  if cands.isEmpty then return false
  let (insExpr, hIns) ← match ← evalEnvGetListFast? wa[8]! ra[1]! with
    | some p => pure p
    | none => evalEnvGetListNorm wa[8]! ra[1]!
  let ipmTarget := mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic pre rhs0
  for thmName in cands do
    let st ← saveState
    try
      let ok ← withBoundedHeartbeats 40000 do
        let thm ← mkConstWithFreshMVarLevels thmName
        let thmTy ← inferType thm
        let (mvars, bis, concl) ← forallMetaTelescopeReducing thmTy
        let matched ← (isDefEq concl target0) <||> (isDefEq concl ipmTarget)
        if !matched then return false
        -- Pass 1: synthesize typeclass instances and match `hIns : envGetList env argVars = ...`
        -- FIRST so value binders (`xn`, `vn`, `vm`, `w`, ...) are instantiated before checking
        -- remaining side conditions.
        let synthInstWithProgArchUnfold (mvTy : Expr) : MetaM (Option Expr) := do
          if let some inst ← synthInstance? mvTy then
            return some inst
          -- Unfold `progArch` → `midArch` in the last argument so typeclass instances keyed on
          -- `midArch` match regardless of `A.EnvCtx`/`A.DivW` vs concrete alias types.
          let args := mvTy.getAppArgs
          if args.size > 0 then
            let last := args[args.size - 1]!.consumeMData
            if last.isAppOfArity ``progArch 7 then
              let lastUnf ← whnfDefault last
              let mvTy' := mkAppN mvTy.getAppFn (args.set! (args.size - 1) lastUnf)
              if let some inst ← synthInstance? mvTy' then
                return some inst
          return none
        for i in [:mvars.size] do
          if bis[i]!.isInstImplicit && !(← mvars[i]!.mvarId!.isAssigned) then
            let mvTy ← instantiateMVars (← mvars[i]!.mvarId!.getType)
            if let some inst ← synthInstWithProgArchUnfold mvTy then
              let _ ← isDefEq mvars[i]! inst
        for i in [:mvars.size] do
          let mv := mvars[i]!
          if ← mv.mvarId!.isAssigned then continue
          let mvTy ← instantiateMVars (← mv.mvarId!.getType)
          if let some (_, lhsEq, rhsEq) := mvTy.eq? then
            if (matchApp? lhsEq.consumeMData ``envGetList 2).isSome then
              let hInsTy ← inferType hIns
              if ← isDefEq mvTy hInsTy then
                let _ ← isDefEq mv hIns
              else if ← isDefEq insExpr rhsEq then
                let _ ← isDefEq mv hIns
        for i in [:mvars.size] do
          if bis[i]!.isInstImplicit && !(← mvars[i]!.mvarId!.isAssigned) then
            let mvTy ← instantiateMVars (← mvars[i]!.mvarId!.getType)
            if let some inst ← synthInstWithProgArchUnfold mvTy then
              let _ ← isDefEq mvars[i]! inst
        -- Pass 2a: solve equality side conditions (`hTab`, `hEv`, ...) FIRST so output value
        -- metavars (`eff`, `timing`, `retTys`, `outs`, ...) get instantiated before checking
        -- remaining propositional side conditions and collecting the continuation goal.
        for i in [:mvars.size] do
          let mv := mvars[i]!
          if ← mv.mvarId!.isAssigned then continue
          let mvTy ← instantiateMVars (← mv.mvarId!.getType)
          if let some (_, lhsEq, rhsEq) := mvTy.eq? then
            let lhsRed ← whnfDefault lhsEq.consumeMData
            if ← isDefEq lhsRed rhsEq then
              mv.mvarId!.assign (← mkEqRefl lhsRed)
        -- Pass 2b: collect continuation goal and discharge remaining propositional side conditions.
        let mut contGoals : List MVarId := []
        let mut allOk := true
        for i in [:mvars.size] do
          let mv := mvars[i]!
          if ← mv.mvarId!.isAssigned then continue
          let mvTy ← instantiateMVars (← mv.mvarId!.getType)
          if (← extractProgEntails? mvTy).isSome then
            contGoals := contGoals ++ [mv.mvarId!]
            continue
          if !(← isProp mvTy) then
            allOk := false
            break
          if ← tryCloseGoalWith mv.mvarId! (← `(tactic| first | rfl | decide)) then
            continue
          allOk := false
          break
        if !allOk || contGoals.length > 1 then return false
        let pf ← instantiateMVars (mkAppN thm mvars)
        if ← isDefEq (← inferType pf) target0 then
          goal.assign pf
          replaceMainGoal contGoals
          restoreConcreteEntailsGoal
          return true
        return false
      if ok then return true
      restoreState st
    catch _ =>
      restoreState st
  return false

def inspectProgGoal : TacticM (Nat × Option Nat × Bool) := withMainContext do
  match ← extractProgEntails? (← instantiateMVars (← (← getMainGoal).getType)) with
  | some (_, _, r) =>
      let rW ← whnfR r
      if let some ba := matchApp? rW ``wpBlockTerm 12 then
        let isEr := (← whnfR ba[2]!).isConstOf ``LeakModel.erased
        pure (2, ← evalNatLit? ba[10]!, isEr)
      else if let some ta := matchApp? rW ``wpTerm 10 then
        pure (1, none, (← whnfR ta[2]!).isConstOf ``LeakModel.erased)
      else if let some wa := matchApp? rW ``wpOps 10 then
        pure (3, none, (← whnfR wa[2]!).isConstOf ``LeakModel.erased)
      else if let some fa := matchApp? rW ``wpFnTerm 11 then
        pure (4, none, (← whnfR fa[2]!).isConstOf ``LeakModel.erased)
      else pure (0, none, false)
  | none => pure (0, none, false)

def isNonSteppableHead : TacticM Bool := withMainContext do
  let some (_, _, rhs0) ← extractProgEntails? (← instantiateMVars (← (← getMainGoal).getType)) | return true
  let rhs ← whnfR rhs0
  if let some wa := matchApp? rhs ``wpOps 10 then
    if let some (opHead, _) ← matchOpCons? wa[7]! then
      let h ← whnfR opHead
      return (matchApp? h ``Op.call 3).isSome || (matchApp? h ``Op.callInd 3).isSome ||
             (matchApp? h ``Op.syscall 2).isSome || (matchApp? h ``Op.isaRaw 2).isSome
  if let some ta := matchApp? rhs ``wpTerm 10 then
    let t ← whnfR ta[8]!
    return (matchApp? t ``Term.tailCall 3).isSome || (matchApp? t ``Term.tailCallInd 3).isSome ||
           (matchApp? t ``Term.switch 3).isSome || t.isConstOf ``Term.unreachable
  return false

private def runProgStepsLoop (stopAtBr : Bool) (maxSteps : Nat := 128) : TacticM Unit :=
  withOptions (fun o => maxRecDepth.set o (Nat.max (maxRecDepth.get o) 65536)) <| withMainContext do
  let mut didProgress := false
  let mut enteredBlock := false
  let mut hitBr := false
  let mut visitedBlocks : Array Nat := #[]
  for _ in [:maxSteps] do
    if (← getGoals).isEmpty then break
    let oldGoal ← getMainGoal
    let oldGoalType ← instantiateMVars (← oldGoal.getType)
    let (goalKind, blkId?, isErasedWp) ← inspectProgGoal
    if !isErasedWp then break
    let isCycleBlk := goalKind == 2 && match blkId? with | some b => visitedBlocks.contains b | none => false
    if isCycleBlk then break
    let n1 ← normalizeRemapInGoal
    let n2 ← if (← getGoals).isEmpty then pure false else runProgPurePrefix
    let (goalKind', blkId'?, _) ← if (← getGoals).isEmpty then pure (0, none, false) else inspectProgGoal
    let isCycleNow := goalKind' == 2 && match blkId'? with | some b => visitedBlocks.contains b | none => false
    let canEnterBlk := !isCycleNow && (if stopAtBr then !enteredBlock && !hitBr else true)
    let n3 ← if (← getGoals).isEmpty then pure false else runProgFastStep canEnterBlk
    if n3 && (goalKind' == 2 || goalKind' == 4) && !(← getGoals).isEmpty then
      let (postKind, _, _) ← inspectProgGoal
      if postKind == 3 then
        enteredBlock := true
        if let some b := blkId'? then visitedBlocks := visitedBlocks.push b
    if n3 && goalKind' == 1 && !(← getGoals).isEmpty then
      let (postKind, _, _) ← inspectProgGoal
      if postKind == 2 && stopAtBr && enteredBlock then hitBr := true
    let mut n4 := false
    if !(n1 || n2 || n3) && !hitBr && !(← getGoals).isEmpty then
      let skipFallback := isCycleNow || (stopAtBr && (goalKind' == 2 && enteredBlock))
      if !skipFallback then n4 ← runProgIsaRaw
      if !n4 && !skipFallback then n4 ← runProgLoadScalarByte0
      if !n4 && !skipFallback then n4 ← runProgLoadSlice
      if !n4 && !skipFallback then n4 ← runProgStoreExact
      if !n4 && !skipFallback && goalKind' != 0 && !(← isNonSteppableHead) then
        let st ← saveState
        let preFallbackTy ← instantiateMVars (← (← getMainGoal).getType)
        try
          withBoundedHeartbeats 50000 do
            ensureIpmEntailsGoal; evalTactic (← `(tactic| wp_erased_step))
            restoreConcreteEntailsGoal
          if (← getGoals).isEmpty then
            n4 := true
          else
            let postFallbackTy ← instantiateMVars (← (← getMainGoal).getType)
            if postFallbackTy == preFallbackTy then
              restoreState st; n4 := false
            else n4 := true
        catch _ =>
          restoreState st; n4 := false
    if !(n1 || n2 || n3 || n4) then break
    didProgress := true
    if (← getGoals).isEmpty then break
    let newGoal ← getMainGoal
    let newGoalType ← instantiateMVars (← newGoal.getType)
    if newGoal == oldGoal && newGoalType == oldGoalType then break
    if newGoalType == oldGoalType then break
  restoreConcreteEntailsGoal
  if !didProgress then
    throwError (if stopAtBr then "prog_steps_block: no `.erased` WP step applies in current block"
                else "prog_steps: no `.erased` WP step applies at the goal head")

syntax "prog_steps" (ppSpace num)? : tactic
syntax "prog_steps_block" (ppSpace num)? : tactic
syntax "prog_pure_n" num : tactic
syntax "prog_term" : tactic
syntax "prog_enter" : tactic
syntax "prog_pure" : tactic
syntax "prog_isa_raw" : tactic

elab_rules : tactic
  | `(tactic| prog_steps) => runProgStepsLoop false
  | `(tactic| prog_steps $n:num) => runProgStepsLoop false n.getNat
  | `(tactic| prog_steps_block) => runProgStepsLoop true
  | `(tactic| prog_steps_block $n:num) => runProgStepsLoop true n.getNat
  | `(tactic| prog_pure_n $n:num) => do
      if !(← runProgPurePrefix n.getNat) then throwError "prog_pure_n: no leading `Op.pure`"
      restoreConcreteEntailsGoal
  | `(tactic| prog_term) => do
      if !(← runProgFastStep false) then ensureIpmEntailsGoal; evalTactic (← `(tactic| wp_erased_term))
      restoreConcreteEntailsGoal
  | `(tactic| prog_enter) => do
      if !(← runProgFastStep true) then
        ensureIpmEntailsGoal
        if !(← ProofLib.V4.Tactics.runWpErasedEnter none true) then
          evalTactic (← `(tactic| wp_erased_enter))
      let _ ← normalizeRemapInGoal; restoreConcreteEntailsGoal
  | `(tactic| prog_pure) => do
      if !(← runProgPurePrefix 1) then ensureIpmEntailsGoal; evalTactic (← `(tactic| wp_erased_pure1))
      restoreConcreteEntailsGoal
  | `(tactic| prog_isa_raw) => do
      if !(← runProgIsaRaw) then throwError "prog_isa_raw: no registered deterministic `Op.isaRaw` stepper matches the goal head"
      restoreConcreteEntailsGoal

/-! ## 6. Memory, Concrete+Abstract Alloca Reclaim & Split, & Branch Tactics -/

syntax "prog_load" : tactic
syntax "prog_load_uninit" : tactic
syntax "prog_store" : tactic

elab_rules : tactic
  | `(tactic| prog_load) =>
      withOptions (fun o => maxRecDepth.set o (Nat.max (maxRecDepth.get o) 65536)) do
        if ← runProgLoadScalarByte0 then return
        try
          ensureIpmEntailsGoal; evalTactic (← `(tactic| wp_erased_load)); restoreConcreteEntailsGoal; return
        catch _ => pure ()
        if ← runProgLoadSlice then return
        if ← runProgLoadUninit then return
        throwError "prog_load: no matching `ptsTo` (exact, byte-0 scalar, or slice) or `ptsToUninit` found for load address"
  | `(tactic| prog_load_uninit) =>
      withOptions (fun o => maxRecDepth.set o (Nat.max (maxRecDepth.get o) 65536)) do
        if !(← runProgLoadUninit) then throwError "prog_load_uninit: no matching `ptsToUninit` found for load address"
  | `(tactic| prog_store) =>
      withOptions (fun o => maxRecDepth.set o (Nat.max (maxRecDepth.get o) 65536)) do
        if ← runProgStoreExact then return
        ensureIpmEntailsGoal; evalTactic (← `(tactic| wp_erased_store)); restoreConcreteEntailsGoal

/-- Extract the base pointer of a `base + off` address or return `e` unchanged. -/
private def stripAddOffset (e : Expr) : Expr :=
  let eC := e.consumeMData
  if let some a := matchApp? eC ``HAdd.hAdd 6 then a[4]!.consumeMData else eC

/-- Expand scalar `ptsToU*` wrappers in `sepConj` trees ONLY when their base pointer matches one of
    the target `ptsToUninit` base addresses (leaving user-frame `ptsToU64` untouched). -/
private partial def expandTargetedScalarPtsToInExpr (ops : IpmOps) (targetBases : Array Expr)
    (e : Expr) (fuel : Nat := 24) : MetaM (Expr × Bool) := do
  if fuel == 0 || targetBases.isEmpty then return (e, false)
  let eC := e.consumeMData
  if isScalarPtsToHead eC then
    if let some (pAddr, _, _, true) ← matchPtsTo? ops eC then
      let pBase := stripAddOffset pAddr
      let mut hit := false
      for tb in targetBases do
        if ← withTransparency .reducible <| isDefEq pBase tb then
          hit := true; break
      if hit then
        if let some e' ← unfoldScalarPtsTo? eC then
          return (e', true)
  if let some (a, b) := matchSepConj? ops eC then
    let ((a', ca), (b', cb)) :=
      (← expandTargetedScalarPtsToInExpr ops targetBases a (fuel - 1),
       ← expandTargetedScalarPtsToInExpr ops targetBases b (fuel - 1))
    if ca || cb then
      let combined := if !eC.getAppFn.isConstOf ``IpmLogic.sepConj && ops.sepConjFn?.isSome then mkSepConjExpr ops a' b'
        else mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic a' b'
      return (combined, true)
  return (e, false)

/-- Reclaim stack allocas for BOTH abstract `IpmLogic.ptsToUninit` / `midAllocaRes` AND concrete
    `AtomSep.ptsToUninit` / `allocaRes` (cancelling `midAllocaRes` pure bounds and reclaiming
    targeted scalar `ptsToU*` stack slots), preserving concrete `⊢`. -/
def runProgReclaim : TacticM Unit :=
  withOptions (fun o => maxRecDepth.set o (Nat.max (maxRecDepth.get o) 65536)) <| withMainContext do
  ensureIpmEntailsGoal
  let g0 ← getMainGoal
  if let some (_, _, rhs0) ← extractProgEntails? (← instantiateMVars (← g0.getType)) then
    if let some ta := matchApp? (← whnfR rhs0) ``wpTerm 10 then
      if (matchApp? (← whnfR ta[8]!) ``Term.ret 1).isSome then
        if !(← runProgFastStep false) then
          evalTactic (← `(tactic| refine ProofLib.V4.Tactics.wpTerm_ret_erased_step ?_))
  let goal ← getMainGoal
  if let some (ops, lhs, rhs) ← extractProgEntails? (← instantiateMVars (← goal.getType)) then
    let (lhs1, cl1) ← expandAllocaContainersInExpr ops lhs
    let (rhs1, cr1) ← expandAllocaContainersInExpr ops rhs
    let mut targetBases : Array Expr := #[]
    if let some rhsBody := matchBupd? ops rhs1 then
      for ra in flattenSepConj ops rhsBody do
        if let some (uAddr, _) := matchPtsToUninit? ops ra then
          targetBases := targetBases.push (stripAddOffset uAddr)
    let (lhs2, cl2) ← expandTargetedScalarPtsToInExpr ops targetBases lhs1
    if cl1 || cl2 || cr1 then
      replaceMainGoal [← goal.change (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs2 rhs1)]
  -- Cancel matching pure bounds conjuncts (`⌜(ab i).toNat + sz ≤ 2^64⌝`) from `midAllocaRes` before
  -- calling `runWpAllocaReclaim` so `ptsToUninit` sits directly under `|==>`.
  for _ in [:16] do
    let gCur ← getMainGoal
    let some (ops, lhs, rhs) ← extractProgEntails? (← instantiateMVars (← gCur.getType)) | break
    let some rhsBody := matchBupd? ops rhs | break
    let mut matched := false
    for ra in flattenSepConj ops rhsBody do
      if (matchPure? ops ra).isSome then
        if let some (fL, hL) ← pullAtomBounded? ops lhs ra then
          if let some (fR, hR) ← pullAtomBounded? ops rhsBody ra then
            let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic fL
              (mkApp3 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic fR))
            let pf := mkAppN (mkConst ``bupd_reclaim_match_atom)
              #[ops.propTy, ops.logic, lhs, fL, rhsBody, fR, ra, hL, hR, mv]
            if ← isDefEq (← inferType pf) (← gCur.getType) then
              gCur.assign pf
              replaceMainGoal [mv.mvarId!]
              matched := true
              break
    if !matched then break
  runWpAllocaReclaim false
  restoreConcreteEntailsGoal

syntax "prog_alloca_reclaim" : tactic
syntax "prog_reclaim" : tactic
elab_rules : tactic
  | `(tactic| prog_alloca_reclaim) => runProgReclaim
  | `(tactic| prog_reclaim) => runProgReclaim

private def resolveGoalIpmOps? (target : Expr) : MetaM (Option IpmOps) := do
  if let some (ops, _, _) ← extractProgEntails? target then return some ops
  if let some (ty, _, _) := target.eq? then
    if let some logic ← synthInstance? (mkApp (mkConst ``IpmLogic) ty) then
      return some (← mkIpmOps ty logic)
  return none

private partial def findMatchingPtsToUninit? (ops : IpmOps) (e baseExpr : Expr)
    (expectedSum? : Option Nat) : MetaM (Option (Expr × Expr × Expr)) := do
  let eC := e.consumeMData
  if let some (subBase, subLen) := matchPtsToUninit? ops eC then
    if ← withTransparency .reducible <| isDefEq subBase baseExpr then
      let lenOk ← match expectedSum?, ← evalNatLit? subLen with
        | some s, some l => pure (s == l)
        | _, _ => pure true
      if lenOk then return some (eC, subBase, subLen)
  if let some (a, b) := matchSepConj? ops eC then
    if let some hit ← findMatchingPtsToUninit? ops a baseExpr expectedSum? then return some hit
    return ← findMatchingPtsToUninit? ops b baseExpr expectedSum?
  if let some body := matchBupd? ops eC then
    return ← findMatchingPtsToUninit? ops body baseExpr expectedSum?
  return none

private def buildFlatLayoutExpr (ops : IpmOps) (sub subBase : Expr) (sizeExprs : Array Expr) :
    MetaM (Option Expr) := do
  let useC := !sub.consumeMData.getAppFn.isConstOf ``IpmLogic.ptsToUninit && ops.ptsToUninitFn?.isSome
  let mkPts (a l : Expr) := if useC then mkApp2 ops.ptsToUninitFn?.get! a l else mkApp4 (mkConst ``IpmLogic.ptsToUninit) ops.propTy ops.logic a l
  let mkSep (p q : Expr) := if useC then mkSepConjExpr ops p q else mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic p q
  if sizeExprs.isEmpty then
    return some (if useC then ops.empFn?.getD (mkApp2 (mkConst ``IpmLogic.emp) ops.propTy ops.logic)
                 else mkApp2 (mkConst ``IpmLogic.emp) ops.propTy ops.logic)
  let mut pieces : Array Expr := #[]
  let mut off : Nat := 0
  for s in sizeExprs do
    let some n ← evalNatLit? s | return none
    let addr ← if off == 0 then pure subBase
      else mkAppM ``HAdd.hAdd #[subBase, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit off)]
    pieces := pieces.push (mkPts addr s)
    off := off + n
  return some (pieces.pop.foldr mkSep pieces.back!)

/-- Split `ptsToUninit base total` (abstract `IpmLogic.ptsToUninit` OR concrete
    `AtomSep.ptsToUninit`, automatically unfolding `midAllocaRes` / `allocaRes` first) into flat
    contiguous slices `[n₁, n₂, ...]` without trailing `emp` or nested `(base + n₁) + n₂`. -/
private def runProgAllocaSplit (baseStx : Syntax) (sizesStx : Array Syntax) : TacticM Unit :=
  withMainContext do
    let goal ← getMainGoal
    let target0 ← instantiateMVars (← goal.getType)
    let some ops ← resolveGoalIpmOps? target0
      | throwError "prog_alloca_split: goal must be an `IpmLogic` entailment or equality"
    let mut g := goal
    if let some (_, lhs, rhs) ← extractProgEntails? target0 then
      let (lhs', changed) ← expandAllocaContainersInExpr ops lhs
      if changed then g ← g.change (mkEntailsExpr ops lhs' rhs); replaceMainGoal [g]
    else if let some (_, lhs, rhs) := target0.eq? then
      let (lhs', changed) ← expandAllocaContainersInExpr ops lhs
      if changed then g ← g.change (← mkEq lhs' rhs); replaceMainGoal [g]
    g.withContext do
      let target ← instantiateMVars (← g.getType)
      let baseExpr ← elabTerm baseStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))
      let sizeExprs ← sizesStx.mapM (fun s => elabTerm s (some (mkConst ``Nat)))
      let nsExpr := packListPrefix (mkConst ``Nat) sizeExprs.toList none
      let searchRoot := match ← extractProgEntails? target, target.eq? with
        | some (_, lhs, _), _ => lhs
        | _, some (_, lhs, _) => lhs
        | _, _ => target
      let expectedSum? ← sizeExprs.foldlM (init := some 0) fun acc s => do
        match acc, ← evalNatLit? s with | some k, some n => pure (some (k + n)) | _, _ => pure none
      let some (sub, subBase, subLen) ← findMatchingPtsToUninit? ops searchRoot baseExpr expectedSum?
        | throwError "prog_alloca_split: no matching `ptsToUninit` found at base `{baseExpr}`"
      let sumExpr ← mkAppM ``List.sum #[nsExpr]
      let proveArith (ty : Expr) (msg : MessageData) : TacticM Expr := do
        let mv ← mkFreshExprMVar (some ty)
        if ← tryCloseGoalWith mv.mvarId! (← `(tactic| first | decide | omega)) then instantiateMVars mv
        else throwError msg
      let hEq ← if ← withTransparency .default <| isDefEq subLen sumExpr then mkEqRefl subLen
        else proveArith (← mkEq subLen sumExpr) m!"prog_alloca_split: could not prove `{subLen} = {nsExpr}.sum`"
      let hSum ← proveArith (← mkAppM ``LE.le #[sumExpr, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]])
        m!"prog_alloca_split: could not prove `{nsExpr}.sum ≤ 2 ^ 64`"
      let pfRaw ← mkAppOptM ``ptsToUninit_eq_layoutAt
        #[some ops.propTy, some ops.logic, some subBase, some subLen, some nsExpr, some hEq, some hSum]
      let tryCast (rhs : Expr) : MetaM (Option Expr) := do
        let eqTy ← mkEq sub rhs
        if ← withTransparency .default <| isDefEq (← inferType pfRaw) eqTy then
          return some (mkApp2 (mkConst ``id [Level.zero]) eqTy pfRaw)
        return none
      let cleanFlat? ← match ← buildFlatLayoutExpr ops sub subBase sizeExprs with
        | some r => tryCast r
        | none => pure none
      let eqPf ← match cleanFlat? with
        | some pf => pure pf
        | none =>
            let r ← denormalizeIpmExpr ops (mkApp5 (mkConst ``allocaLayoutAt) ops.propTy ops.logic subBase (mkNatLit 0) nsExpr)
            pure ((← tryCast r).getD pfRaw)
      let rwRes ← g.rewrite target eqPf
      replaceMainGoal [← g.replaceTargetEq rwRes.eNew rwRes.eqProof]
    restoreConcreteEntailsGoal

syntax "prog_alloca_split " term " into " "[" term,* "]" : tactic
elab_rules : tactic
  | `(tactic| prog_alloca_split $base into [$sizes,*]) =>
      runProgAllocaSplit base sizes.getElems

end

/-- Resolve or split an `if c = true then t else f` goal (produced by `Term.condBr`).
    - `prog_branch_true [by tac]`: resolves the true branch (`c = true`).
    - `prog_branch_false [by tac]`: resolves the false branch (`c = false`).
    - `prog_branch`: tries `prog_branch_true`, then `prog_branch_false`, else `split`. -/
syntax "prog_branch" : tactic
syntax "prog_branch_true" (" by " tacticSeq)? : tactic
syntax "prog_branch_false" (" by " tacticSeq)? : tactic
macro_rules
  | `(tactic| prog_branch_true) =>
      `(tactic| rw [ProofLib.Core.V5.ite_true_branch (by
        first | assumption | decide |
          (try simp only [ProofLib.V4.evalCmpPred,
            ProofLib.Core.V5.cmp_hi_iff, ProofLib.Core.V5.cmp_ls_iff,
            ProofLib.Core.V5.cmp_sub_eq_zero_iff, ProofLib.Core.V5.cmp_lt_signed_iff,
            ProofLib.Core.V5.cmp_ge_signed_iff, ProofLib.Core.V5.cmp_gt_signed_iff,
            ProofLib.Core.V5.cmp_le_signed_iff]
           try simp only [BitVec.ult, BitVec.ule, BitVec.slt, BitVec.sle, beq_iff_eq, bne_iff_ne, decide_eq_true_eq]
           first | omega | grind))])
  | `(tactic| prog_branch_true by $tac) =>
      `(tactic| rw [ProofLib.Core.V5.ite_true_branch (by $tac)])
  | `(tactic| prog_branch_false) =>
      `(tactic| rw [ProofLib.Core.V5.ite_false_branch (by
        first | assumption | decide |
          (rw [Bool.eq_false_iff]; intro hBrC
           try simp only [ProofLib.V4.evalCmpPred,
            ProofLib.Core.V5.cmp_hi_iff, ProofLib.Core.V5.cmp_ls_iff,
            ProofLib.Core.V5.cmp_sub_eq_zero_iff, ProofLib.Core.V5.cmp_lt_signed_iff,
            ProofLib.Core.V5.cmp_ge_signed_iff, ProofLib.Core.V5.cmp_gt_signed_iff,
            ProofLib.Core.V5.cmp_le_signed_iff] at hBrC
           try simp only [BitVec.ult, BitVec.ule, BitVec.slt, BitVec.sle, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hBrC
           first
           | omega
           | grind
           | (have hToNat := congrArg BitVec.toNat hBrC
              simp only [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_and] at hToNat
              omega)))])
  | `(tactic| prog_branch_false by $tac) =>
      `(tactic| rw [ProofLib.Core.V5.ite_false_branch (by $tac)])
  | `(tactic| prog_branch) =>
      `(tactic| first | prog_branch_true | prog_branch_false | split)

end ProofLib.Core.V5
